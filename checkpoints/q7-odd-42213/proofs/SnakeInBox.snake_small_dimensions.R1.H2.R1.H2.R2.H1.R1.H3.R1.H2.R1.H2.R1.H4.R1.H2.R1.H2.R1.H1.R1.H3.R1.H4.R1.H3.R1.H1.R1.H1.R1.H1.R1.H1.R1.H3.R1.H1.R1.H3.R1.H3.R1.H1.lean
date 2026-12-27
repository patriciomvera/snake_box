import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1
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
private def s2753221 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3228009) (lf 57349) (lf 57349)) (lf 127004935774343) (lf 62128917192721) (lf 68727060930661)) (node (node (lf 9887797121271134789636) (lf 138549740404776) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 16040452239) (lf 136904298930389) (lf 9445818464107209818288)) (node (lf 10268893319) (lf 136901614297257) (lf 9298167940976811278492) (lf 1153061709118554334)) (node (lf 12819112087) (lf 1630279) (lf 59930162274341) (lf 3326247))) (node (node (node (lf 4630683653) (lf 3309947) (lf 4630683653) (lf 4630683653)) (lf 468400752277372936) (lf 1728595) (lf 139104127590605)) (node (node (lf 13892722831) (lf 1884262) (lf 13892722831) (lf 13892722831)) (lf 97318524493969) (lf 4501428942933745877018) (lf 137454121795762)) (node (lf 18143619768329) (lf 16845889723) (lf 15101321435) (lf 1157564759124410592)) (node (lf 2214830097) (lf 181425459019852) (lf 61029942616135) (lf 3326269))) (node (node (node (lf 4764917767) (lf 92369177608216) (lf 4764917767) (lf 4764917767)) (lf 12483674284) (lf 50583239802900) (lf 13503584176538181550126)) (node (node (lf 7674638256168252833928) (lf 131955757547606) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1532083) (lf 68725718605853) (lf 17114833147)) (node (lf 7969822190145161576584) (lf 8523341879) (lf 53332690051153) (lf 3211529)) (node (lf 1351717) (lf 14832738501) (lf 1071984270166999238) (lf 3162443))) (node (node (node (lf 22541666230281) (lf 117658213859356) (lf 22541666230281) (lf 22541666230281)) (lf 3288719399) (lf 119311441748167) (lf 62129722499121)) (node (node (lf 10182981044251920580612) (lf 136354877866086) (lf 10182981044251920580612) (lf 10182981044251920580612)) (lf 34088551858198) (lf 139103053766869) (lf 140754468946156)) (node (lf 6241361933) (lf 401441) (lf 8302034753247350751392) (lf 3277079)) (node (lf 30239724216359) (lf 4058707078566841466894) (lf 13282196226605860044840) (lf 3244381)))) (node (node (node (node (lf 1106053) (lf 3309933) (lf 1106053) (lf 1106053)) (lf 127005875298439) (lf 12396716473473078755344) (lf 68727060930605)) (node (node (lf 112710479126669) (lf 117659958689846) (lf 112710479126669) (lf 112710479126669)) (lf 26941189333009) (lf 1117015867454570708) (lf 1007699)) (node (lf 118207768879239) (lf 16711622809) (lf 53332690034775) (lf 1148555359906676926)) (node (lf 12819062927) (lf 1468229558850871302) (lf 486444291670442020) (lf 3260715))) (node (node (node (lf 11074084997) (lf 100065222246416) (lf 11074084997) (lf 11074084997)) (lf 128104447385737) (lf 6107619411) (lf 1135039063399170220)) (node (node (lf 26940249612297) (lf 2080894) (lf 26940249612297) (lf 26940249612297)) (lf 132503030833321) (lf 14832853147) (lf 140754200363224)) (node (lf 17593863946248) (lf 483357) (lf 140202833862863) (lf 3162371)) (node (lf 6509830169) (lf 14631420108) (lf 56631493189671) (lf 3350935))) (node (node (node (lf 13355786375) (lf 117657945423896) (lf 13355786375) (lf 13355786375)) (lf 7315267629) (lf 121510599237829) (lf 140203907735759)) (node (node (lf 5570224147) (lf 125359358771296) (lf 5570224147) (lf 5570224147)) (lf 12550824083) (lf 68725987057741) (lf 17114816699)) (node (lf 1270064576834265106) (lf 11732696719070832541742) (lf 53332622934096) (lf 3293453)) (node (lf 1315106069726666756) (lf 15906480269) (lf 1071983720075411622) (lf 3293515))) (node (node (node (lf 92918464454791) (lf 131951865233436) (lf 92918464454791) (lf 92918464454791)) (lf 7449468967) (lf 122609976533143) (lf 508966138500743216)) (node (node (lf 47830433718291) (lf 138554572243056) (lf 47830433718291) (lf 47830433718291)) (lf 105015777091751) (lf 139103322218709) (lf 2089087)) (node (lf 121506840682637) (lf 46734412128261) (lf 9445746396616225063072) (lf 3326235)) (node (lf 56628540153895) (lf 14027448463) (lf 136905372803303) (lf 3162463)))) (node (node (node (node (lf 1089541) (lf 3260783) (lf 1089541) (lf 1089541)) (lf 1384489) (lf 132506252353741) (lf 13429788193594314162220)) (node (node (lf 918828891648401540) (lf 131953610063926) (lf 918828891648401540) (lf 918828891648401540)) (lf 26941055115281) (lf 1117015867454554264) (lf 679987)) (node (lf 118209782145171) (lf 516155) (lf 69825498701903) (lf 141304358969585)) (node (lf 999903581619568790) (lf 127007486173319) (lf 128108474179749) (lf 3309873))) (node (node (node (lf 13221798021) (lf 123154966773776) (lf 13221798021) (lf 13221798021)) (lf 8560118005452542083208) (lf 14698586323) (lf 62129856897103)) (node (node (lf 2951695233922430500872) (lf 126458065109076) (lf 2951695233922430500872) (lf 2951695233922430500872)) (lf 1080961229026295952) (lf 16846119067) (lf 1153058409375531192)) (node (lf 119307280507017) (lf 1024045) (lf 14967070935) (lf 3227907)) (node (lf 15100813469) (lf 7315529805) (lf 468430992672604198) (lf 3293509))) (node (node (node (lf 13355901063) (lf 131951596797976) (lf 13355901063) (lf 13355901063)) (lf 892973) (lf 120960574963908) (lf 140203773452463)) (node (node (lf 15944596496403) (lf 138553498501216) (lf 15944596496403) (lf 15944596496403)) (lf 12349489316) (lf 51132995575837) (lf 68727732019293)) (node (lf 102814874558611) (lf 12819292335) (lf 141302345490649) (lf 3178773)) (node (lf 15369314469) (lf 6376005711) (lf 57731273498665) (lf 3244369))) (node (node (node (lf 92919001325701) (lf 100066832859176) (lf 92919001325701) (lf 92919001325701)) (lf 12819243183) (lf 999917878962077846) (lf 132507057856721)) (node (node (lf 47832446984211) (lf 139654889193596) (lf 47832446984211) (lf 47832446984211)) (lf 855785096552530070) (lf 139103322218653) (lf 69827176546398)) (node (lf 990879889489084556) (lf 1459221259950268420) (lf 15504023779) (lf 3260709)) (node (lf 10846928735012546469894) (lf 16040845519) (lf 132506789388457) (lf 3293535)))) (node (node (node (node (lf 4630585349) (lf 3252619) (lf 4630585349) (lf 4630585349)) (lf 26940786647049) (lf 1080987069898670284) (lf 132507057823917)) (node (node (lf 9731956871) (lf 1736788) (lf 9731956871) (lf 9731956871)) (lf 3288670225) (lf 8255152219) (lf 2056371)) (node (lf 118209782145159) (lf 4228341787) (lf 12913288357932669026382) (lf 141304224751841)) (node (lf 1318945) (lf 126457663250566) (lf 1044961022799544484) (lf 3195197))) (node (node (node (lf 2617319431) (lf 136349106503696) (lf 2617319431) (lf 2617319431)) (lf 483375) (lf 981902380739747986) (lf 69826438291535)) (node (node (lf 7674566190327676371080) (lf 139652204838996) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 3691405331) (lf 68725987057755) (lf 8389615675)) (node (lf 828750302635278472) (lf 1564735) (lf 17114587351) (lf 3318163)) (node (lf 88521223381137) (lf 14027432133) (lf 128108608413863) (lf 3227975))) (node (node (node (lf 13745036271623) (lf 92369446043676) (lf 13745036271623) (lf 13745036271623)) (lf 15906218149) (lf 51682885648454) (lf 1144046262788145326)) (node (node (lf 46731190542357) (lf 136354743648356) (lf 46731190542357) (lf 46731190542357)) (lf 34638307680295) (lf 105181121517887267174711324) (lf 141304224768221)) (node (lf 6241361947) (lf 1144019321196298414) (lf 141302345441489) (lf 3293461)) (node (lf 125905692565637) (lf 5302181903) (lf 66528037642341) (lf 3162451))) (node (node (node (lf 756688309946753158) (lf 123156577386536) (lf 756688309946753158) (lf 756688309946753158)) (lf 11745419407) (lf 119311441764505) (lf 141303419314353)) (node (lf 10256777044238822162438) (lf 12416639145) (lf 139103053652125) (lf 141304358985967)) (node (lf 10805797007) (lf 125908377182341) (lf 59930162520133) (lf 3211559)) (node (lf 96218610196615) (lf 62128917192783) (lf 1080992019110461608) (lf 3195235))))) (node (node (node (node (node (lf 155653) (lf 3178861) (lf 155653) (lf 155653)) (lf 100617059360903) (lf 12396716473473078771788) (lf 62129722662989)) (node (node (lf 86321394720901) (lf 139649252048936) (lf 86321394720901) (lf 86321394720901)) (lf 8781505959783715618958) (lf 123709622493337) (lf 9445818464106941382832)) (node (lf 12282175639) (lf 136901614297241) (lf 9298154428528259072156) (lf 1153061709118554302)) (node (lf 14966595735) (lf 56630687948871) (lf 486445941139456068) (lf 3162411))) (node (node (node (lf 4630814725) (lf 83572547584016) (lf 4630814725) (lf 4630814725)) (lf 468400752277356552) (lf 5839167571) (lf 139104127590573)) (node (node (lf 11745222791) (lf 1966192) (lf 11745222791) (lf 11745222791)) (lf 132503030849705) (lf 14967087323) (lf 2039929)) (node (lf 18143619751945) (lf 12550824091) (lf 123710025162959) (lf 1157564759124345056)) (node (lf 6509830173) (lf 1695949) (lf 57731273252903) (lf 3211583))) (node (node (node (lf 4765048839) (lf 100065759117336) (lf 4765048839) (lf 4765048839)) (lf 1417261) (lf 46734747664404) (lf 140203907735783)) (node (node (lf 1543675923) (lf 136353804124246) (lf 1543675923) (lf 1543675923)) (lf 1466515) (lf 53332555767885) (lf 16980599003)) (node (lf 972878685320454280) (lf 8523341871) (lf 53332690051105) (lf 3227913)) (node (lf 55528357437477) (lf 15906480325) (lf 1071984270166999206) (lf 3195211))) (node (node (node (lf 9739988966106397196292) (lf 123155772080156) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 4228259887) (lf 122610110881991) (lf 508967238281003088)) (node (node (lf 10182981046450943836164) (lf 138553901154406) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 30239925518358) (lf 121510733455517) (lf 140754468946140)) (node (lf 3394345040695296950284) (lf 4161142816) (lf 9445746397716005191840) (lf 3293463)) (node (lf 25841275035655) (lf 14027448519) (lf 132506789404901) (lf 3277149)))) (node (node (node (node (lf 1204357) (lf 3342701) (lf 1204357) (lf 1204357)) (lf 819750800968704134) (lf 132506252353743) (lf 68726792429645)) (node (node (lf 95118293049477) (lf 123157516910646) (lf 95118293049477) (lf 95118293049477)) (lf 3288719377) (lf 1008925627905638552) (lf 1007667)) (node (lf 118209782161559) (lf 136901614182553) (lf 69825498701915) (lf 141304359002361)) (node (lf 12819030159) (lf 1468229559387742214) (lf 486445941139210276) (lf 3309867))) (node (node (node (lf 13221568645) (lf 1179664) (lf 13221568645) (lf 13221568645)) (lf 6789194545579406164104) (lf 5839151123) (lf 1135037413527748780)) (node (node (lf 44533509398537) (lf 117661971955796) (lf 44533509398537) (lf 44533509398537)) (lf 132503030833297) (lf 14967070931) (lf 140754200363192)) (node (lf 17593863929864) (lf 1024059) (lf 15101321423) (lf 3187075)) (node (lf 6509830161) (lf 1679437) (lf 61029808136231) (lf 3178821))) (node (node (node (lf 11208351879) (lf 123155503644696) (lf 11208351879) (lf 11208351879)) (lf 368677) (lf 990910679573217476) (lf 140203907735727)) (node (node (lf 3025491222364862709779) (lf 126458870415456) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 12416606373) (lf 53332555702301) (lf 16846119099)) (node (lf 10537361555) (lf 12819325111) (lf 53332622934048) (lf 3326221)) (node (lf 11611218085) (lf 8707854109071898083468) (lf 1908841) (lf 3342667))) (node (node (node (lf 92919001325703) (lf 136349911810076) (lf 92919001325703) (lf 92919001325703)) (lf 7449600047) (lf 999917878962176198) (lf 141303419363565)) (node (node (lf 30238247673863) (lf 139654083887216) (lf 30238247673863) (lf 30238247673863)) (lf 105015777091735) (lf 123709890928797) (lf 69827243663423)) (node (lf 87971467575436) (lf 55531042021381) (lf 1859683) (lf 3178789)) (node (lf 56627600613383) (lf 14966972615) (lf 132506789404841) (lf 3211615)))) (node (node (node (node (lf 872488965) (lf 3285391) (lf 872488965) (lf 872488965)) (lf 26940786663461) (lf 123709085556881) (lf 13429788191944442740780)) (node (node (lf 918828892453707908) (lf 136351656640566) (lf 918828892453707908) (lf 918828892453707908)) (lf 62125695672361) (lf 1794139) (lf 67076786634802)) (node (lf 12282159239) (lf 483379) (lf 69825364451415) (lf 141304358969569)) (node (lf 999903581619568782) (lf 127008023044231) (lf 130307497435301) (lf 3227955))) (node (node (node (lf 882795696314450053) (lf 125353990062096) (lf 882795696314450053) (lf 882795696314450053)) (lf 8560118009301034123400) (lf 14295916691) (lf 62129856897071)) (node (node (lf 2951695242168969052172) (lf 131955623329876) (lf 2951695242168969052172) (lf 2951695242168969052172)) (lf 1080961228892078224) (lf 9224371956933029675162) (lf 2056315)) (node (lf 119309428007063) (lf 1024029) (lf 17114587355) (lf 3252619)) (node (lf 10805780625) (lf 6241755205) (lf 495453140528185382) (lf 3342661))) (node (node (node (lf 13356032135) (lf 136349643374616) (lf 13356032135) (lf 13356032135)) (lf 11879686309) (lf 120960776315076) (lf 131407143362735)) (node (node (lf 46730922074131) (lf 139653010145376) (lf 46730922074131) (lf 46730922074131)) (lf 1458340) (lf 68725718556701) (lf 8389615709)) (node (lf 12550627475) (lf 140200551833775) (lf 123709890961617) (lf 3195157)) (node (lf 125905424130181) (lf 7449747535) (lf 66528037642343) (lf 3260753))) (node (node (node (lf 92919001391241) (lf 1376296) (lf 92919001391241) (lf 92919001391241)) (lf 11879702671) (lf 999917328870719638) (lf 132507057856689)) (node (lf 47832446984199) (lf 828762948696850582) (lf 139103053717709) (lf 69827176546366)) (node (lf 120956816408716) (lf 125908377247941) (lf 15436906723) (lf 3309861)) (node (lf 10847144907794660253702) (lf 16040714383) (lf 136904835899561) (lf 3318163)))) (node (node (node (node (lf 1409392645) (lf 3187075) (lf 1409392645) (lf 1409392645)) (lf 216195324652584968) (lf 1080978823360118928) (lf 139104396091597)) (node (node (lf 96216999387271) (lf 1753174) (lf 96216999387271) (lf 96216999387271)) (lf 7583703081) (lf 6376087635) (lf 1859795)) (node (lf 1253401) (lf 8254906427) (lf 12913288357382577635406) (lf 141304224686305)) (node (lf 18143888220177) (lf 647245) (lf 1062975421309026468) (lf 3244349))) (node (node (node (lf 4764803079) (lf 138548129792016) (lf 4764803079) (lf 4764803079)) (lf 163831125229612) (lf 1744981) (lf 69826438291503)) (node (node (lf 7674638247921714299016) (lf 123159664394326) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 3959840787) (lf 53332555816989) (lf 8523833435)) (node (lf 972865490711134344) (lf 4228341815) (lf 17114587343) (lf 3326211)) (node (lf 123705863938201) (lf 14832771277) (lf 131407143526599) (lf 3260743))) (node (node (node (lf 22541666164743) (lf 100066027552796) (lf 22541666164743) (lf 22541666164743)) (lf 15906218125) (lf 51682885648406) (lf 1974385)) (node (node (lf 46730922074117) (lf 138553766936676) (lf 46730922074117) (lf 46730922074117)) (lf 30239992635415) (lf 123709890978005) (lf 139105067180253)) (node (lf 2214830101) (lf 516145) (lf 123709622460577) (lf 3326229)) (node (lf 15369281669) (lf 7449862223) (lf 62129454227497) (lf 3277139))) (node (node (node (lf 756688309946753156) (lf 125355600674856) (lf 756688309946753156) (lf 756688309946753156)) (lf 16040452263) (lf 136904298930391) (lf 9445818464107210014928)) (node (lf 10268893331) (lf 12416639129) (lf 9298167940976811344076) (lf 141304358887647)) (node (lf 12819112091) (lf 116561924366468) (lf 59930162520101) (lf 3227943)) (node (lf 127005338443943) (lf 53331750412305) (lf 1117024664621465768) (lf 3228003))))) (node (node (node (node (node (lf 155655) (lf 3195245) (lf 155655) (lf 155655)) (lf 127005875364007) (lf 12396644407632502292496) (lf 62129722662957)) (node (node (lf 95117487743109) (lf 1490998) (lf 95117487743109) (lf 95117487743109)) (lf 1450033) (lf 136903762026649) (lf 9445818463007429755056)) (node (lf 14429659287) (lf 12416524441) (lf 9298167940976408625308) (lf 1153061709118423230)) (node (lf 10403111055) (lf 56630687883271) (lf 486445941139456036) (lf 3195179))) (node (node (node (lf 2508919334607006007301) (lf 85771570872336) (lf 2508919334607006007301) (lf 2508919334607006007301)) (lf 101716705222823) (lf 6107603027) (lf 130307497500845)) (node (node (lf 13892968591) (lf 2031736) (lf 13892968591) (lf 13892968591)) (lf 132503030849681) (lf 14832853203) (lf 141303956185273)) (node (lf 17593863946260) (lf 16845856923) (lf 140202833862871) (lf 1157564758855909600)) (node (lf 2214797329) (lf 1794253) (lf 61029808365639) (lf 3277119))) (node (node (node (lf 10134560903) (lf 1245208) (lf 10134560903) (lf 10134560903)) (lf 3288703013) (lf 50583239688212) (lf 132507192058063)) (node (node (lf 3422724115) (lf 138552827412566) (lf 3422724115) (lf 3422724115)) (lf 12550856883) (lf 68725987057749) (lf 16980598971)) (node (lf 1270046982634954770) (lf 69823216705591) (lf 53332689952801) (lf 3293449)) (node (lf 55528088969221) (lf 13758931085) (lf 1044962122311188646) (lf 3244363))) (node (node (node (lf 9740061023700435124228) (lf 125354795368476) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 7449485359) (lf 119311441649815) (lf 508967238281003056)) (node (node (lf 1237015) (lf 139653412798566) (lf 1237015) (lf 1237015)) (lf 34088551759894) (lf 139103053766813) (lf 139105000063196)) (node (lf 121506840682651) (lf 1613893) (lf 9445746397716005126304) (lf 3326231)) (node (lf 56628003282983) (lf 14966989007) (lf 136904835916005) (lf 3293533)))) (node (node (node (node (lf 1204359) (lf 3211631) (lf 1204359) (lf 1204359)) (lf 1035923583082487942) (lf 123709085573265) (lf 68726792429613)) (node (node (lf 112710479093893) (lf 125356540198966) (lf 112710479093893) (lf 112710479093893)) (lf 7583703087) (lf 1117012018962530456) (lf 811091)) (node (lf 12282159251) (lf 1116994424628641944) (lf 53332690001999) (lf 141304359002353)) (node (lf 855771900466610318) (lf 127008023109831) (lf 130307766132933) (lf 3326251))) (node (node (node (lf 11074117765) (lf 116557896908816) (lf 11074117765) (lf 11074117765)) (lf 8560118009301034123428) (lf 12470404365078758055954) (lf 1957999)) (node (node (lf 1771031555610981269512) (lf 123159530176596) (lf 1771031555610981269512) (lf 1771031555610981269512)) (lf 132503030800529) (lf 14967070875) (lf 140754200232120)) (node (lf 88520954929289) (lf 8389091357) (lf 17114603743) (lf 3195139)) (node (lf 10805813401) (lf 5436448837) (lf 495453140528414790) (lf 3195205))) (node (node (node (lf 13355835527) (lf 125354526933016) (lf 13355835527) (lf 13355835527)) (lf 7315234853) (lf 120960776315090) (lf 132507191861423)) (node (node (lf 14161240211) (lf 131956428636256) (lf 14161240211) (lf 14161240211)) (lf 12349489316) (lf 68725987057693) (lf 1144052860663316666)) (node (lf 12550643867) (lf 140200551866551) (lf 53332622835744) (lf 3293455)) (node (lf 125905692598437) (lf 1695823) (lf 62129454243941) (lf 3178833))) (node (node (node (lf 84122371432581) (lf 138548935098396) (lf 84122371432581) (lf 84122371432581)) (lf 4058562945784431820814) (lf 999917878962176150) (lf 132507192107217)) (node (node (lf 47830433718279) (lf 138555109113976) (lf 47830433718279) (lf 47830433718279)) (lf 101717107859607) (lf 139103322218701) (lf 69827243532351)) (node (lf 990879889489084556) (lf 1459221260487196741) (lf 6913040483) (lf 3195173)) (node (lf 56628540203047) (lf 16040714439) (lf 136904835915945) (lf 3244383)))) (node (node (node (node (lf 1409359877) (lf 3309935) (lf 1409359877) (lf 1409359877)) (lf 22542605918217) (lf 132505178579089) (lf 139104396091621)) (node (node (lf 1215997189231337478) (lf 138550679928886) (lf 1215997189231337478) (lf 1215997189231337478)) (lf 3288702993) (lf 6376104027) (lf 2056419)) (node (lf 14429642887) (lf 1007675) (lf 69825364418639) (lf 141304358904033)) (node (lf 999903581619536014) (lf 126458200178887) (lf 1062977070778040516) (lf 3309875))) (node (node (node (lf 1105927) (lf 126453501706256) (lf 1105927) (lf 1105927)) (lf 8560118009301034107016) (lf 14698602707) (lf 69826572574799)) (node (node (lf 97316511015053) (lf 136353669906516) (lf 97316511015053) (lf 97316511015053)) (lf 1466419) (lf 1810525) (lf 8523849851)) (node (lf 119309428072601) (lf 8388976669) (lf 140202699579599) (lf 3260675)) (node (lf 15100813465) (lf 7315497029) (lf 131407277777095) (lf 3162439))) (node (node (node (lf 7305658333200028598407) (lf 138548666662936) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 15906250925) (lf 1761367) (lf 140203773255855)) (node (node (lf 46731190509587) (lf 126459138850916) (lf 46731190509587) (lf 46731190509587)) (lf 1507492) (lf 68725718491165) (lf 8389501021)) (node (lf 981886983818403986) (lf 17114325175) (lf 141302345474265) (lf 3227925)) (node (lf 11611185285) (lf 6375989319) (lf 62129454243881) (lf 3293521))) (node (node (node (lf 756683911430455428) (lf 116559507521576) (lf 756683911430455428) (lf 756683911430455428)) (lf 16040468655) (lf 123709622509781) (lf 141303419347153)) (node (lf 10256632912558071889926) (lf 855785096552431766) (lf 121510330736797) (lf 69827176415294)) (node (lf 120957017759884) (lf 117111747289221) (lf 1876069) (lf 3326245)) (node (lf 10847144912193109417990) (lf 8781650092566125265038) (lf 136905372803241) (lf 3342687)))) (node (node (node (node (lf 4630618117) (lf 3195259) (lf 4630618117) (lf 4630618117)) (lf 468400752277372964) (lf 1080987069898670224) (lf 139104396091565)) (node (node (lf 113809185431687) (lf 1835104) (lf 113809185431687) (lf 113809185431687)) (lf 7583703057) (lf 8255168603) (lf 1859763)) (node (lf 18143619768341) (lf 12819325107) (lf 123710025195735) (lf 141303956250849)) (node (lf 2214830105) (lf 745549) (lf 1062977070777794724) (lf 3277117))) (node (node (node (lf 4764852231) (lf 139647641436176) (lf 4764852231) (lf 4764852231)) (lf 1433773) (lf 51132995510293) (lf 13503521126143398363182)) (node (node (lf 7674638256168252850316) (lf 125358687682646) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 1378133375436873746) (lf 68725718605909) (lf 8523833403)) (node (lf 972878685320454294) (lf 8523341883) (lf 9371954918371161194702) (lf 3350935)) (node (lf 123705863938193) (lf 15906513101) (lf 127008828350631) (lf 3293511))) (node (node (node (lf 13745036271621) (lf 1277980) (lf 13745036271621) (lf 13745036271621)) (lf 1062946280693858444) (lf 47834259308566) (lf 62129856946257)) (node (node (lf 46731190509573) (lf 139653278580836) (lf 46731190509573) (lf 46731190509573)) (lf 34638307581975) (lf 139103322218715) (lf 141304224653533)) (node (lf 6241394717) (lf 516129) (lf 141302345441441) (lf 3211543)) (node (lf 1026915284316102788) (lf 6375989263) (lf 66527500738601) (lf 3342675))) (node (node (node (lf 1155085) (lf 126455112319016) (lf 1155085) (lf 1155085)) (lf 12819226767) (lf 123709622509721) (lf 9445818464107210014896)) (node (lf 100615582834835) (lf 16711622839) (lf 8265136760400524181660) (lf 140204578824415)) (node (lf 14966595739) (lf 125358017388676) (lf 55531981545509) (lf 3260711)) (node (lf 100616656707719) (lf 62128917192781) (lf 1117024664621449384) (lf 3309923))))) (node (node (node (node (node (lf 141838207991812) (lf 3260781) (lf 141838207991812) (lf 141838207991812)) (lf 127005338427527) (lf 12396716465226540220432) (lf 68727060930637)) (node (node (lf 95118293082253) (lf 116560447045686) (lf 95118293082253) (lf 95118293082253)) (lf 3288719401) (lf 136904298930329) (lf 1007715)) (node (lf 100615582834823) (lf 16711622825) (lf 1826911) (lf 1153061708313116862)) (node (lf 14966546583) (lf 1468220762757849094) (lf 468429893160960036) (lf 3244331))) (node (node (node (lf 9463472261) (lf 92368640737296) (lf 9463472261) (lf 9463472261)) (lf 128105521160357) (lf 5704933395) (lf 1080994217999302828)) (node (node (lf 927837190414786694) (lf 2064508) (lf 927837190414786694) (lf 927837190414786694)) (lf 97318390276241) (lf 16846135515) (lf 141303956054201)) (node (lf 13745371906056) (lf 1126004372998078618) (lf 15101321431) (lf 1157563659344281824)) (node (lf 53328528744465) (lf 1794255) (lf 61029808365607) (lf 3326271))) (node (node (node (lf 11208302727) (lf 116558433779736) (lf 11208302727) (lf 11208302727)) (lf 401453) (lf 121510330785989) (lf 132507192058031)) (node (node (lf 3422740499) (lf 139652339056726) (lf 3422740499) (lf 3422740499)) (lf 12282388627) (lf 53332555767837) (lf 17114816731)) (node (lf 1270064576834273307) (lf 69823216672815) (lf 53332555735073) (lf 3326217)) (node (lf 1315075283132653572) (lf 15906611405) (lf 1071984270166769830) (lf 3260747))) (node (node (node (lf 84122371432583) (lf 126454307012636) (lf 84122371432583) (lf 84122371432583)) (lf 4228243495) (lf 118211661586583) (lf 508967238012370992)) (node (node (lf 30238247673875) (lf 136355548954736) (lf 30238247673875) (lf 30238247673875)) (lf 101717107957927) (lf 123709890928845) (lf 140754468831452)) (node (lf 121506572230797) (lf 55531042086981) (lf 9445746397715736690848) (lf 3293467)) (node (lf 30239321546759) (lf 16040730831) (lf 128108608659625) (lf 3342685)))) (node (node (node (node (lf 9798992004) (lf 3244399) (lf 9798992004) (lf 9798992004)) (lf 1035927981531652230) (lf 132505178595473) (lf 13429734148748914294828)) (node (node (lf 112711552966797) (lf 126456051843126) (lf 112711552966797) (lf 112711552966797)) (lf 3288703017) (lf 1117015867454570648) (lf 811059)) (node (lf 14429642899) (lf 1531963) (lf 69825498701911) (lf 141304359002337)) (node (lf 999887088542466190) (lf 118211393151111) (lf 130307766132901) (lf 3178801))) (node (node (node (lf 13221601413) (lf 117657408552976) (lf 13221601413) (lf 13221601413)) (lf 8560081976655523119240) (lf 14430150867) (lf 69826572574823)) (node (node (lf 2951623176328392572936) (lf 125358553464916) (lf 2951623176328392572936) (lf 2951623176328392572936)) (lf 1080961229026328744) (lf 14698569883) (lf 136904768684216)) (node (lf 101715094462601) (lf 368669) (lf 140202699612375) (lf 3219847)) (node (lf 10805813393) (lf 6241787981) (lf 495453140528414758) (lf 3227973))) (node (node (node (lf 11208417415) (lf 126454038577176) (lf 11208417415) (lf 11208417415)) (lf 368653) (lf 118761551708356) (lf 140203773452495)) (node (node (lf 945853788618670227) (lf 136354475212896) (lf 945853788618670227) (lf 945853788618670227)) (lf 1507506) (lf 68725718556749) (lf 2072701)) (node (lf 14698127515) (lf 17114325179) (lf 53332488618016) (lf 3326223)) (node (lf 11342749829) (lf 5436465223) (lf 66527500755045) (lf 3211601))) (node (node (node (lf 92918464454789) (lf 139648446742556) (lf 92918464454789) (lf 92918464454789)) (lf 11879702695) (lf 972895731106496662) (lf 132507192074417)) (node (node (lf 47832447000599) (lf 139654620758136) (lf 47832447000599) (lf 47832447000599)) (lf 855785096552530086) (lf 123709890863261) (lf 69826438225983)) (node (lf 120957017759898) (lf 1459212463857246212) (lf 194620404039779) (lf 3227941)) (node (lf 56628540137479) (lf 13893165199) (lf 136905372803301) (lf 3277151)))) (node (node (node (node (lf 2483101701) (lf 3342703) (lf 2483101701) (lf 2483101701)) (lf 26940786663433) (lf 132506252353681) (lf 132507057823949)) (node (node (lf 1216014783430647814) (lf 139650191573046) (lf 1216014783430647814) (lf 1216014783430647814)) (lf 7583703085) (lf 6241869907) (lf 2056403)) (node (lf 14429905047) (lf 4228341811) (lf 12913153249393756520526) (lf 141304224751857)) (node (lf 999903581216882830) (lf 117661570228358) (lf 1062977070778040484) (lf 3178813))) (node (node (node (lf 1543577607) (lf 131951059927056) (lf 1543577607) (lf 1543577607)) (lf 385069) (lf 14430134419) (lf 69826572574767)) (node (node (lf 6493974569610265067656) (lf 138552693194836) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 3959873587) (lf 53332555817045) (lf 8389615707)) (node (lf 119309428007049) (lf 1423205655862673436) (lf 14967038159) (lf 3293443)) (node (lf 15100813457) (lf 7315628109) (lf 131407277777063) (lf 3211591))) (node (node (node (lf 1122313) (lf 139648178307096) (lf 1122313) (lf 1122313)) (lf 11611185293) (lf 52232641372183) (lf 1080995317645164718)) (node (node (lf 15944596496389) (lf 131956697071716) (lf 15944596496389) (lf 15944596496389)) (lf 1499191) (lf 105181121531399715726917660) (lf 68727664902236)) (node (lf 1286173) (lf 17114325167) (lf 123709890961569) (lf 3277077)) (node (lf 15369347237) (lf 7449731143) (lf 66527500754985) (lf 3342673))) (node (node (node (lf 756688309476966532) (lf 117659019165736) (lf 756688309476966532) (lf 756688309476966532)) (lf 12819226791) (lf 136903762043093) (lf 141303419347121)) (node (lf 10256777027746147745798) (lf 855784546461073558) (lf 139103053717661) (lf 69826371108926)) (node (lf 10805797015) (lf 125907840311429) (lf 57731139264581) (lf 3162407)) (node (lf 100617059377319) (lf 1712209) (lf 1117024664621465828) (lf 3162467)))) (node (node (node (node (lf 2483200005) (lf 3219847) (lf 2483200005) (lf 2483200005)) (lf 468396903785332744) (lf 1080987069898653840) (lf 132507057627309)) (node (node (lf 11745239183) (lf 1867876) (lf 11745239183) (lf 11745239183)) (lf 91882494582086001678942224) (lf 6376087579) (lf 1728691)) (node (lf 13745439023113) (lf 12819325083) (lf 140202833862875) (lf 1157564759124410608)) (node (lf 53328528777241) (lf 745551) (lf 1892455) (lf 3309885))) (node (node (node (lf 2617434119) (lf 85772107743256) (lf 2617434119) (lf 2617434119)) (lf 1532079) (lf 50583239802948) (lf 13503584177088541343790)) (node (node (lf 7674638256168252850312) (lf 126458199326806) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 1499315) (lf 51133398294557) (lf 13946306041455445753914)) (node (lf 972878684850667656) (lf 4228309039) (lf 1843297) (lf 3178761)) (node (lf 1008894837687255184) (lf 14027432077) (lf 131407143297191) (lf 3342663))) (node (node (node (lf 22541666164741) (lf 116558702215196) (lf 22541666164741) (lf 22541666164741)) (lf 1433647) (lf 51682885550102) (lf 62129856716849)) (node (node (lf 10182728842672787832836) (lf 131956831289446) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 34088551858214) (lf 123709890977949) (lf 1153060609606910172)) (node (lf 6241361941) (lf 4228259873) (lf 9445746397716005191888) (lf 3227927)) (node (lf 1368103) (lf 7449731087) (lf 66528037642281) (lf 3178845))) (node (node (node (lf 9887797121270329483268) (lf 131952670539816) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 16040583343) (lf 136903762043033) (lf 8892402629997261095088)) (node (lf 118207768879251) (lf 101717107875993) (lf 9298167940976811344028) (lf 140203773386943)) (node (lf 10805764239) (lf 125358554259588) (lf 59930430971973) (lf 3309863)) (node (lf 127005875314855) (lf 53331750395921) (lf 1941613) (lf 3342691))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x23ce1c1850d08b1 0x19c47ac06d001d 0x23e60ea82d491ef 0xb5247dc2bf05e1) (w 0x1ad437a48fd839e 0x2406211845a91ff 0x1b5c481c689087d 0x241e34486f4920b)) (q (w 0xb8a484c53508d5 0x5ca485c5b10d1e 0x1a486c3c50782 0x170a487c05b00be) (w 0x3bc09249118d3a 0x245631786f29227 0xb4c0e881cb0c4d 0x2ea48bc69f0786))) (q (q (w 0x24661d48093013a 0x113248dc6970e01 0x1a2c170491d8862 0x14ac29083a8923f) (w 0x248e348845a9243 0x1b7c492c6970899 0x24a636086de924f 0x11b2495c4230881)) (q (w 0x52c0b5492d820a 0x24c6080800e925f 0x24d6041893381f6 0x24de13b82e9041d) (w 0x24a23bec8130ef9 0x15b42d649398e16 0x24f624288989277 0x2506422893f914a)))) (q (q (q (w 0x250e45284871139 0x207c3e14945908a 0x201e4098806928f 0x1c3c4a4c6c10dc5) (w 0x25361ab82409297 0x253e44e84831131 0x199a4a8c70b0d51 0x11f444d49538ba6)) (q (w 0xd541784955913a 0x2566293846c92af 0x11644adc6890de1 0x257e36086e092bb) (w 0x9024b0c2bf12ad 0xd0437a49638396 0x259e100805492cb 0x3d24b4c5cf1191))) (q (q (w 0x1d7407b496b8eba 0x25be0d6813892db 0x12d44b8c5ff0dc9 0x25d638588a892e7) (w 0x18543734977914e 0x1ce639c876292f3 0xb7a3b1c6990dc1 0x1fcc3e4497b83be)) (q (w 0x25f611d83a10f16 0xb3a4bfc64b0481 0xf7c4ae49818586 0x12d437143d987b2) (w 0x1e324aec16307bf 0x11323c6c23b0e7a 0x1b141204983885e 0x261e19c8362930b))))) (q (q (q (q (w 0x1d7a496c5391259 0x13d41d4475f9032 0xbec438498989c6 0x1cf43b2498b860a) (w 0x263612982408ecb 0x263e27c861b0dcd 0x22944c8c47f1135 0x26560fb82f49327)) (q (w 0x11421a6c34d0481 0x1aaa4cbc2d30d3e 0xc1c35549998e16 0x26762ff86e69337) (w 0x11c24cfc4230885 0x1aec37a49a18a4e 0x269634f82f29347 0x157a4d3c6c30965))) (q (q (w 0x13941d449a989da 0x1e2e3c5823a9357 0x26b60da852d0acd 0x63a4d7c4f10dc5) (w 0x241c22d49b1829e 0x26d615f82ce9367 0x3f608380fd001d 0xb8a4dbc38d1135)) (q (w 0xea425386a1056a 0x77c226844f0782 0x11b4176888501ca 0x22a2253c6af085e) (w 0xf0422749b98a72 0x128c4dec3a91377 0x10bc253844d085e 0x16e402983971132)))) (q (q (q (w 0x19fc39144a78b7a 0xa6c1b149bf8c56 0x2da4e1c3411383 0xbf442149c58106) (w 0xd041b149c78612 0x272e1a082de9393 0x14f24e6c3c30c51 0x6341f584ad895a)) (q (w 0x1b2c35049cf832a 0x272c345896493a3 0x1b0438049d38a1e 0x275e40c873093ab) (w 0x18a24ecc0070f0e 0x276e2ca859904b2 0x18a412a82590469 0x5460a8817293bb))) (q (q (w 0xe8400389d70f89 0x1bc41a1863c93af 0x2786011821e93bf 0x1c396872f12d5) (w 0xbc419086cc8e5f 0x3a4f1c2c70d42 0x20643e249e5821a 0x27a6343858493cf)) (q (w 0x11624f5c2bf05a1 0x139425949ed8a1e 0xb0412049ef829e 0x27ce310859693e3) (w 0x26aa4fac68f05bd 0xc7c1ac49ab89f2 0x1cea1acc195031e 0xb0c067473b8e7a)))))) (q (q (q (q (q (w 0x95433b89cc8e7b 0x7442cb82350b32 0x1a342c149cd860e 0xb1435049f7887e) (w 0x27ee31e86f293f3 0x27f621f83650b29 0x23f44ffc981001d 0x280e16282409403)) (q (w 0x1a82502c6b50dad 0x122c3544a078d86 0x282e0d4854a9413 0x283644686011121) (w 0x19f41f1861f0751 0xc1c1054a0f8d06 0x1a0c12a867a9423 0x285623187009427))) (q (q (w 0x118e38384630d51 0x284250bc4770d51 0x118c508c27705d2 0x1c1a231c0530d56) (w 0x1aac1cb83eb1422 0x16e42df805308c6 0x19ec509862a88c7 0x28661f583969423)) (q (w 0x286e13782250415 0x117a50ec6c90481 0x221250fc50f01de 0x288e0ef8a2193a6) (w 0x2896454889b05fa 0x2262513ca211151 0x16e45128a29942e 0x28ae298846c944b)))) (q (q (q (w 0x1532512c4631449 0x16e43554a2d8802 0x17fc36b4a25944a 0x28c62dc899a945f) (w 0x28ce3998731000d 0x3c36684b1019d 0x8fc16581db0d42 0x28d635586cf0416)) (q (w 0x19f434183bd0c55 0x165c17e8a34946f 0x28d635a86d70bfe 0x122a51cc14d0321) (w 0x228a51dc43b0a7e 0x28dc51ec89f0c02 0xbf4105823d04de 0x1b3c0298a310d56))) (q (q (w 0x270a51bc5b90b7e 0x29064518a3f8352 0x29164398a43910a 0x274c1a089c110ed) (w 0x28dc36b4a478352 0x22a451284c50d6a 0x1840944a3788c6 0x11942308a349493)) (q (w 0x1aac51b88a91476 0x28942628a310d52 0x16f42dc805308c6 0x28c61dc837a944b) (w 0x205a4e8c43513a1 0x272c4424a358f1a 0x207c3964a378d22 0x144431e8007101a))))) (q (q (q (q (w 0xb944b286f301d6 0x36c44283411477 0x97c51b844101a6 0x77c2cf82fd0416) (w 0x211426286b500a6 0x1ba436787230cb6 0x28de1838a250a7e 0xd8a525c3b50dad)) (q (w 0x36c51d86f304ca 0x6a426286b50882 0x1a4417280e70cb6 0x1b3c39181df05be) (w 0x21ca51dc53f0dd2 0x26d44424a4d83fe 0x28ee2cf8a3b149f 0x1aba501ca0305e1))) (q (q (w 0xd0444288fb08ca 0x28ee2dc8a3b0672 0x3c1bd83a513c5 0x278e2ca85970062) (w 0x3a528c03106fd 0x7ec1204a538586 0x211451b8a3a94ab 0x11844f14a37944a)) (q (w 0x902232c6af08ca 0xdac44f49e3829a 0x27664ec823a9477 0xdea52bc1d713d5) (w 0x296e0158a598786 0x7444e685970b32 0x82c17e846494bb 0xe9435086cd047e)))) (q (q (q (w 0x3c1bd84370586 0x14c2ca85970062 0x297e17e89ea88cb 0x20ac14d80610435) (w 0x2ec439821b9146 0x904530c27904de 0x1a8423286c90e22 0x10dc16183b9078a)) (q (w 0x75c007837b00ee 0x165c01881c103a2 0x119602981df0b2a 0x9041e483bd14c1) (w 0x77c38886c90c52 0x10dc16186a11152 0x75c0ed800f00ee 0x298636780530382))) (q (q (w 0x18a4531c7111151 0xf0c52f820b047a 0x119452e8a610b32 0x16e451b86cf00a6) (w 0x289421d88450b7a 0x29763c3823a88cb 0x298622086890dad 0x2982532c68b0dad)) (q (w 0x227c3008a61898a 0x1a1c2c14a679146 0x298e5318a6694d3 0x298a533c7c50741) (w 0x298e2328a25146e 0x14c535c3071401 0x29be35b86d694db 0x1f141fc83fd0742))))))) (q (q (q (q (q (q (w 0x8823e2c7310e66 0xa6c2a787c5121e 0x21cc51e81a90bb6 0x77c388889f1146) (w 0x34c53688a9098a 0x28942328a63146e 0x28543544465908a 0x1f1645488a70d82)) (q (w 0x90410586c513f1 0x1a0c509826f044a 0x289634c82d2942b 0x1b1c299814f0965) (w 0x16fc2dc87c4946f 0x131c22247c592ee 0x298e018837a92ef 0x302538c1a90a99))) (q (q (w 0x270c4424a73835e 0x29de43988a314eb 0xbc253cc0d910b9 0xa403b4a7b930e) (w 0x1cac39f806494fb 0x20aa53fc0070e52 0x14c41d44a818802 0x2a1604181749507)) (q (w 0x243a543c14d064d 0x2912544c7330e62 0xbf447d4a8b8cb6 0x2a3e3118596951b) (w 0x1f145368a8d1515 0x29da545c84508ca 0x261c5454a77822e 0xa6c0d4865b14ee)))) (q (q (q (w 0x21cc42284650f8a 0xad44e54a7794da 0x186c1d486c30d42 0x82c442826f0cfa) (w 0x1b9a545c71703be 0x1b0c1d4861b0776 0x285454582e70d42 0x1c5c35486ab08c2)) (q (w 0x16fc2dc80531146 0x1bd2173c38d0b7a 0x28564e584618d16 0x1f145368a7705cd) (w 0x1ca400342e788ca 0xb9c45347298e56 0x6a409442e788ca 0x1cae263844088cb))) (q (q (w 0x1f1615f82fd059d 0x152a53bc48b0d5d 0x3bc22e4a8b898e 0x2a4e072845e9523) (w 0x2a4254ac3550e11 0xe044428a978846 0xc1c53b4a998f8a 0xb9c21d85b90a7e)) (q (w 0x4ac073890e94ef 0x1e1c3998731024a 0x6a4198832b0476 0x29dc105887704be) (w 0x229c54c80531112 0x218253bc84505ce 0x1f1453b4a9b8666 0x2a76535820a94ef))))) (q (q (q (q (w 0x4a254fc365087d 0x243c0038aa181d6 0x8ec3c387330e62 0x21dc0d483310656) (w 0x222454e825f03f6 0x29dc06980db0f8a 0xb9c42280531532 0x53c1d44731914e)) (q (w 0x22a41c089ec8e67 0x1e1e21187310e16 0x1f144448a6b148d 0x1c5c3c388c71182) (w 0x1cc402981df0e16 0x1c0a398c84505ce 0xce417247878d82 0x16e43988a08921f))) (q (q (w 0xb9e29f843b05ce 0x14c4db8a29072d 0x22a2398c5b905ce 0x1e1c3988a239446) (w 0x1cc62df8277040a 0x9ac31e833d1469 0x82a514c6f10dea 0x16e4355805305fa)) (q (w 0x275451347318e62 0x7fc22a839707d6 0x16fc02981df0e62 0x291e23b889a8e63) (w 0xb9c3988a779132 0x2262398c5b90d52 0x13841d44a9985ce 0x113c22683c1153b)))) (q (q (q (w 0x2a962798a9c9547 0x1532553c42f08d9 0x10bc5514aa98cbe 0x290a551c39708ee) (w 0x82a521c6af05fa 0x8145104aab936a 0x226c52186a71556 0x16e40ef8aa3071a)) (q (w 0x2a644ba80530e2e 0x1cc610888450e62 0x14c3988a6b10e5 0x2886219800e8e63) (w 0xb8a521ca6d10e5 0x166254cc45d0d22 0x3c4df8aad86f2 0x26fa557c2c30e12))) (q (q (w 0x11724dfc00f03b6 0x3bc54c4ab18d22 0xe3423b84a69567 0x288c4db44a785ce) (w 0xfac2df86a70e0e 0x3a511c053072e 0x2ade1698ab58062 0x1134229869f0866)) (q (w 0xb0c55a84509573 0x288c16782d50d3e 0x81413b80531572 0x1c244df4abb894e) (w 0xb3c16a86990586 0xb2c55749bf8d56 0x1c243914aaf8d32 0x113c31586970cfe)))))) (q (q (q (q (q (w 0x2ea55ec03103b6 0x19fc10d80bf02d2 0x774219844f0b26 0x70453e8abd001e) (w 0x288c3548aaf05a6 0x77c55d8501137e 0x21142de85bf0b72 0x290c29f873114da)) (q (w 0x9bc13b8279047a 0xf8c1d383a3040a 0x14c253839707d6 0x5a43e2820a82d3) (w 0xb9c44c805314da 0x86e374872282d3 0x5ba173c50708d9 0x21c05e44a78296))) (q (q (w 0x1cc611a88728b7b 0x114a511c2ab0179 0x143c4414a4386f2 0x143c4544a6d90ee) (w 0x10cc16386a094fb 0x2aee0a580ce955f 0x1c2255ec433058e 0x22420c4abf869e)) (q (w 0x2b060dc80b7017e 0x264a561c30902d1 0x81438586a3144e 0x1abc0ef8a6b1556) (w 0x229c0b480530b72 0xc2435549939586 0x264e0b485b91326 0x1aba513c06d0171)))) (q (q (q (w 0xefc20c4ac5890a 0x5ba1dfc0bf016e 0x180436b4ac7829e 0x2b2e51a863c9593) (w 0x1a82566c30b1589 0x2862191c3250646 0x251c3f5432588d2 0x251e28d84698742)) (q (w 0x2afa50cc083144d 0x1c40074abf8d92 0x9e40534acf8296 0x2b4e200854e95a3) (w 0x11fc56ac3090d5d 0x5a60b485b915af 0x7541378277137d 0xb0c15f800f0416))) (q (q (w 0xf8c50082d5059e 0x2b0c1cb83a307d6 0x16fc2dc805302d2 0x5a64c986cf0a7e) (w 0xbc24c9c6370de1 0x1ad44b249bf8206 0x1aa2561c50f1403 0x118c4544ad9890a)) (q (w 0x2b6e17e86aa88c7 0x6540c883ef0e65 0xf0c2cb4add9242 0x2b862ff866495bf) (w 0x118c45487131139 0x10bc227446382d2 0x26fe18189be95c7 0x2b9634183bd0cf9))))) (q (q (q (q (w 0x216a573c4770d5d 0x134c4954ae981b2 0x2fa576c0d915d7 0x18bc3784aef813e) (w 0x2bce269844095e3 0x1aaa57ac4810d59 0x2be62f48af78e3a 0x2bee2f285710b89)) (q (w 0x11aa57ec08702e9 0x14742354aff8a46 0x10dc2374b01886a 0x1844154b038222) (w 0x2c1e2968704960b 0x1eb2584c56d0b5d 0x2c2e3e787ad903e 0x2c36028805305e5))) (q (q (w 0x157a587c1c105a9 0xfb432c4b118a06 0x18e431d897c9627 0x2c5e34685b0962b) (w 0x2c2258cc5710b85 0xa41684b1b8c5e 0x1a1c2d64b1d8286 0x2c862ff86e0963f)) (q (w 0x159a591c6b50de1 0x148c2b34b258a4e 0x13bc2b44b278816 0x147426f85629653) (w 0x2cb62f286ae9657 0x162a597c699059d 0xb3c0e086991642 0x2c5c22e4b2185aa)))) (q (q (q (w 0x2cc623a8aa6962f 0x5ba599c02905a9 0x175c4504b35829a 0x2ce630a86e0966f) (w 0x17124c6c2711319 0x28c0ca4b3b8092 0x2cfe34a8702967b 0x1a741664b418b92)) (q (w 0x2d161de85689687 0x235a39dc73b000d 0x6525a3c5df0bba 0xd4c1a64b49813e) (w 0x2d2e0ed82d0869b 0x1c0c5a6c27b05dd 0xbca1a9c6c106a6 0x2d3e15f88fb04ee))) (q (q (w 0xbd25a8c52508d9 0x19925a9c1df0672 0x18b43844b558c5e 0xa6c14c883696af) (w 0x2d6e1a688fa96b3 0x16c25aec02d02e9 0x1acc3724b5f8ada 0x2d8e12982ae96c3)) (q (w 0x11325b2c04f05dd 0xd940194b6789d2 0x2dae2b885c096d3 0x1bca5b6c02b089d) (w 0xccc42d4b6f8d6a 0x28725b9c89516e3 0x2dd638387050c96 0x1c045bbc6c70751)))))))) (q (q (q (q (q (q (q (w 0x238c199886696f3 0x2df6199885c96f7 0x279c3d74b7f914e 0x181c4f3c3710742) (w 0x177c4514b818c02 0xafc08189569707 0x2afc4a68b74970b 0x1a542cd4b878c86)) (q (w 0x9041a787049713 0x26143714b8b943a 0xb412b81dc930b 0x2b460258ad0971b) (w 0x2b8a5c2c2fb1709 0x6e450c4b8f88f2 0x2b760d88adc9433 0xf6258dc5cd1635))) (q (q (w 0x1cdc00343d98a2a 0x1cb639680068e6f 0x8ea003c735000d 0x1e1411d47358f06) (w 0x8ee3c4823a8f07 0xaf23c2c7930579 0x1f041d042bd8f2a 0x1e4e3e183a08f13)) (q (w 0xe823cac7c70741 0x1f2c1d047c18f92 0x1f0e3ed842c8743 0x10b23e3c7dd0859) (w 0x1fec2b7442d8fb2 0x1f2e3ff856e8f93 0x15ba3ecc7f90add 0x1fdc2b747db8ffa)))) (q (q (q (w 0x1f7640e86be8adf 0x1dda35fc8210d7d 0x206c3da47779036 0x1fa640d87e88f6b) (w 0x1e2239ac81b0e69 0x206c21647899036 0x15be40d856e885b 0x1db23a9c81f0ea5)) (q (w 0x207c3cc476d903e 0x1fde40f88048f33 0x1e0a396c81f0e59 0x207c3c94783903e) (w 0x1f6640f87d88f27 0x1d0a3eec81f0fb9 0x20643aa47439032 0x1dbe40c876e8eab))) (q (q (w 0x1eba3bdc8190ef5 0x20643dc47af9032 0x1fe640c88008f73 0x1f223c2c8190f09) (w 0x204c3b847c99032 0x1fee40988108ee3 0x1f4a3ddc8130f75 0x204c00347d39026)) (q (w 0x8ee409823a800f 0x1d123cac8130f29 0x1fcc3a447458fe6 0x1d363f9874c8e93) (w 0x1d9a3acc7f30eb1 0x1fcc3d847678fe6 0x1ef63f987bc8f63 0x1f923eac7f30fa9))))) (q (q (q (q (w 0x1fcc3f847e58fe6 0x1cde3f987368fe3 0x1e9a3e0c7f30f81 0x1ea43a747a78f52) (w 0x1dd63d487748e9f 0x1e023b4c7a90ed1 0x1ea43a347818f52 0x1d6e3d4875a8e8f)) (q (w 0x1d2a3d0c7a90f41 0x17cc4e6474b8f52 0x1fce00489188f53 0x17123fec5dd113d) (w 0x104433d47ff83fe 0x1a5c37148018c2e 0x2046274844d100b 0x161c12483b512f9))) (q (q (w 0x190c33e48138b0a 0xa741b148198bd6 0x20760e782d09037 0x207e44685d91121) (w 0x237a410c5d9113d 0x157a48cc5cf0bb2 0x288422649cd8816 0x2e4e31686f29723)) (q (w 0x2e5634a86b30b92 0x27525cbc6bd12c9 0x1eac1b74b998a72 0x160c3c481c51737) (w 0x2e340ba4b9d8b0a 0x1b5a5d0c2d5173f 0x275a5d1c5850d0e 0x4aa5d2c427084a)))) (q (q (q (w 0x39c4ec4ba781b2 0x3945468885067e 0x16c1b181250672 0x2ea614d81a900be) (w 0x189a5d5c3fd0a9d 0x2ebe27c8bad84b2 0x2e3434c81750dc2 0x2e925d8c2d5059e)) (q (w 0x1b043824bb380b6 0x2ede3168664976b 0x2cbc3714bb98bfe 0x2ef60ef821c9777) (w 0x3025dfc2c1059d 0x7045c6822300ae 0x39c5194bc18422 0x268e28589a29787))) (q (q (w 0x2f161fc83fd0741 0x189c5e3c6990dc9 0x2e34043808905a6 0x35c0954bc982ea) (w 0x2f360f48b089797 0x2f3e003876101f1 0x25ce2a789730cd1 0x2f463c187a30691)) (q (w 0x8825e9c2c1150d 0x27625eac12905ba 0x10d44f74bd7856e 0x33a4f7c6c30a62) (w 0xb0c5ecc437021e 0x2f760078bdb8296 0xfc5e74bdf8106 0x4a411080db01a6)))))) (q (q (q (q (q (w 0x17c5d94be18256 0x131c06c812b0882 0x2f8e40a86409767 0xb0c120809b001d) (w 0x2741d44be58582 0x21c5f282d2813b 0x2f0406080bf0106 0x1f0440486129783)) (q (w 0x79c5d2843e97cb 0x88c11081c50b02 0x34c075873a97cf 0x2fa6095812901b6) (w 0x2fae07380d30249 0x2fb602f805b0e75 0xe825f7cbeb17d2 0x153c2a684c30a22))) (q (q (w 0x39c1704bf1978a 0x7843c6873b056e 0x8840e281c303ce 0xae41704bf38446) (w 0x2fca5fbc0e717eb 0x23625f6cbf717da 0x10fa46cc5df0bb6 0x142c2a54bf3896e)) (q (w 0x8725fdc4b717f3 0x2ffe2be8bfd83ea 0x19944c986930c5e 0x1b9c37185ff0d66) (w 0x31c25a854106e2 0x34c09284410886 0x17c02d8ba51466 0x299c3c08be10f5e)))) (q (q (q (w 0x2fec1fe83f917e2 0x2fc629c8bb49327 0x153c33484b51339 0x30062be8692933b) (w 0x4a4111822105b6 0x30161e386269807 0xb82603c52f0751 0x15e43494c098d22)) (q (w 0x18b415a86651817 0x12741b88709059e 0x12dc2a5843f0a0e 0x2fbc5d287b3178a) (w 0xb8419c83fd07f2 0xb3c02d811f056a 0x127406d83711806 0x10942a58441087e))) (q (q (w 0x2fbc3d98bc5096e 0x84408d82d7061a 0x16b2601c3fd11b2 0x1edc13381f5070e) (w 0x1cdc396821d0efe 0x10fc06985810af2 0x17fc37284b50882 0x14e43844c0d8cca)) (q (w 0x16c5d28c0d0c5a 0xff41fc8be100be 0x303e19c86c112e6 0x904608c1d505a5) (w 0x53404c809f001e 0x6bc5ed8191032a 0x219429c82bf022e 0x2ecc6078833111a))))) (q (q (q (q (w 0x25cc1fe83f90802 0xd8c19c86c10352 0x12dc2a54c0f8352 0x1c243d185070f26) (w 0xc44316826b0692 0x22241b18355181a 0x16c5d28c0f117a 0xff46018be100be)) (q (w 0x1b040d4897307f2 0x300e46c88990dd2 0x20f443781af1761 0x2ecc5f78bc517f6) (w 0x84408d82d7061a 0x100432d853f0e4a 0x26725d8c3fd07f2 0x2d8c16949939326))) (q (q (w 0x45c13782f6981b 0xce45e08c0d118e 0x225c1b181af057e 0x15c4c9883d10de) (w 0xff45d88bb317c2 0x26741fb840107f2 0x14fc60187250352 0x226446c865b0422)) (q (w 0x2ec605080bc9327 0x2f0619b823b0f39 0x2eaa601c0990329 0x13dc5e44bab8986) (w 0x303600387569793 0x24a5fcc4bb17f1 0x7141b74c0f878a 0x1a1c609c5830b0a)))) (q (q (q (w 0xc441a1878c982b 0xd8c5fc8bc5065e 0x3066018837c982f 0x114434c83c305a6) (w 0x10bc27b86e30dce 0x307628386f49837 0x306c42e8c171151 0x196c29f8725133a)) (q (w 0x26764c988d90352 0x305e07380d10249 0xcfc5ea8a8914b9 0xcbc1b1833b1513) (w 0x16ec2b94c17982e 0xafc08b86a108e6 0x9445e045bb910a 0x307e1e18c189837))) (q (q (w 0x1b94610c4f710b9 0x1c2431686650bfe 0x1b0429c83630672 0x7a42d84c2391b2) (w 0xce42dd8708984b 0x308c29c8c1706c6 0x23640d4899d0d82 0x16ee44d8993085e)) (q (w 0x1b8a4c9c4f70899 0x14dc541499d878e 0x308e06887369507 0x309e2b6862f0b59) (w 0x131c5d983f90a9d 0x1a2c16f4c299756 0x30b60f382e29857 0x300a617c5ff0cc5))))))) (q (q (q (q (q (q (w 0x21c05b4c03822a 0x2f0e0758bc29863 0x153a2ddc29b0b75 0x1e345e24c33898a) (w 0x1b5c2a786b7062a 0x18042628ba2986b 0x30e60698a32986f 0x5d40ea83c704b9)) (q (w 0x3c5ef82410752 0x28404f814f029a 0x2f6c0ca81910132 0x78415b878a97bf) (w 0x16042bc821d0d26 0x17c02d843f0e6e 0x2f145f38425093a 0x2eac2a5854f07f2))) (q (q (w 0xf6c2a64be78c0a 0x30ee5e283a10cce 0x2e7634386b71739 0xd9404181d50065) (w 0x53421f800f0482 0x6445d28099013e 0x15c02f805b032a 0x2f845ed8117035e)) (q (w 0x141c20083f91076 0x30f644a854b0a9e 0x30fe2c2856d03e9 0x8dc30281c3043a) (w 0x1e845f0833700b6 0x30f425b8c3b0f02 0x1e86614886d1756 0x12dc3838be7176d)))) (q (q (q (w 0x2fbc4788c3b0a72 0xc443d0834117d6 0x6a41b18bab0672 0x9ac61a47a191b6) (w 0x18040e1866506c6 0x3a5dbc4c5186e 0x26421f8b6316d2 0x6545d280b504e6)) (q (w 0x15c02f805b17be 0x2f845ed8117035e 0x141c32d8211111a 0x219420088330a96) (w 0x153c1fe83f91766 0x2a2205ac3630672 0xcac19880b517d6 0x13140d48bb706c6))) (q (q (w 0x12e461d40b58f42 0xff4135878d186a 0x19a4332832b0662 0x22bc30081a906c6) (w 0xa6c39380b5116e 0x23642dd865b0a7e 0xf14017837c816b 0xdba139c17508a2)) (q (w 0x1e86111858b00be 0x19043c6831111fd 0x2a2413583629513 0x304c2b687a10386) (w 0x1e243c987ab101a 0x12e42a385411876 0xfe41fe8b9d0dae 0x2a2630086690cca))))) (q (q (q (q (w 0x227a5b1c53708e1 0x10ec14d88a71512 0x2d646c85bb016a 0xa6c54481a9176d) (w 0x236405a88bd118a 0x45400740b58b76 0x99437945bb821e 0x99437b4a8984c6)) (q (w 0xfc3944b6984c6 0x34c2c08129043e 0x110421f806101b6 0x1e243ea8425080e) (w 0xf4430888031012 0x2e762a7854b0762 0xc325dbc7930f9d 0x2f7e16a82d3057e))) (q (q (w 0x16c094803f043d 0x2f9e5db840697c3 0x1c34614c3551769 0x1e244018610986b) (w 0x30f612483b11877 0x22a25cec2491739 0x2fbc5fd8885186a 0xa6420387d7176e)) (q (w 0xf441b388a30a0e 0x2e744fb854f0a96 0x2e7605a81a9114e 0x30ea5dbc05f043d) (w 0x30ac5444c3b8492 0x162a615c26304c2 0x84c16f4c418042 0x310e2c1858b0d1e)))) (q (q (q (w 0x1eca622c2490c21 0x84623c36f0e76 0x312e38689d49893 0x224444788970c86) (w 0x4a410b82e2989b 0x3146010812a989f 0x1cb40e2805f0b16 0x1a3c62780e701d6)) (q (w 0x1eb43fb8c451826 0xea2609c4070f9e 0x1a8445086c3071a 0x160c239856b0ada) (w 0x45c1d583ad057e 0x2f9c4428c3d085e 0xf4428380b51132 0xeb46214c538a16))) (q (q (w 0x314c5f38c3d0682 0x314e28583d1016a 0xafc35086430ae5 0x10bc360870d13aa) (w 0x228c44c88a9110a 0x315e3868bb498ab 0xc5e18b878514b9 0x314c28380b518a9)) (q (w 0xce46214c558532 0x1b041d683b10e0a 0x228c4548c130e1a 0x2d414c8c5318aa) (w 0x152c1e88507173a 0x16c25cec1a90a9e 0x2e744534c438d1e 0x98c13082e4973b)))))) (q (q (q (q (q (w 0x31562b6869298a7 0x3166305836713ed 0x316e3c587d5080d 0x182c1d68a690dad) (w 0x31741e88c5a98bb 0x101a62dc32b0a9e 0xa1c62d4b0b9616 0x38a62dc1a9048e)) (q (w 0xa6462d4c0d981a 0x2f7a5cecb9d016a 0x2e745054c5b8382 0x31366268894973b) (w 0x2c2262fc0410b61 0x4aa630c26504c2 0x1612631c05f01b6 0xd9c5d24c658ada))) (q (q (w 0x16b2633c441088a 0x31ae1ea8c6987b6 0x1cea628c05f18a1 0x71409581290186) (w 0xfc62f4c6d8432 0x31be1d6836e98bf 0xb7a638c53911e1 0x190c3414c738672)) (q (w 0x31de2b6858298eb 0x2eda620c1c51881 0x200c405872918da 0xe7c1ce8406976f) (w 0xecc1db858a98f3 0x34c06884d898f7 0x1e5451987e318fb 0x1a643714c7f94ce)))) (q (q (q (w 0xedc61d4c8185a6 0x84408d8c5a9907 0xcf440689fa990b 0x3194343897d0f26) (w 0x320c6428c7b0b0a 0x2e7405a84950a22 0x202a4fdc28f050e 0x38a643cc450f1a)) (q (w 0x268a644c4b70976 0x322e6438c83067a 0x161463286871451 0x321c2c24c8b9916) (w 0x1bdc378833d0d0e 0x32141d78c8b07a6 0x2e7405a89fb0a9a 0x27ee14782870352))) (q (q (w 0x322e19e86bd0de9 0x3122646c495128d 0xe2c1f04c49887a 0x323e1db85828717) (w 0x238c63886430e0d 0x1362648c8e911e2 0xdbc06887af0fc2 0x161a649c43d1892)) (q (w 0x49434782b91892 0x312663d8be1189e 0x3242627c56d18bd 0x1e4a648c8f106aa) (w 0x101c3e787531912 0x322621784508ea7 0x325644b85391899 0x162a646cc7b1919))))) (q (q (q (q (w 0x1eb43fb836f188a 0x1d4c20380d30f9e 0x49463d8c8d0a9a 0x31f23a9c12900be) (w 0x31144048bb70fca 0x1d4c1cf8c930b16 0x4a4092805f042e 0x1e4a3a9cc7b17c2)) (q (w 0x31142c58c6f096e 0x101c3e787ad0fee 0x311461f47f798f6 0x1cec396880b0ef2) (w 0x2ede10f812b0186 0x1fde64687f70a99 0x22a463ec70d1145 0x25244544c8d914e))) (q (q (w 0x32366468c91192f 0x141c1ea8b5f189a 0x323464a4c4d896a 0x31342a683cf16be) (w 0x12d45db82170fee 0xa1c3a98c7b17c2 0x7d23fbc1a90532 0x31142b688030eee)) (q (w 0x314410f858b0b0e 0x2f8463d87f700be 0x27ec5ce80b5190a 0x2fc23fbc2870352) (w 0x10f40954bb78e1a 0xcec16f8217188e 0x162c2c2868f0f16 0x1cec39b880b188a)))) (q (q (q (w 0x313663d828f050e 0xe7c24a8c130a99 0x311440487e509b2 0x3144095858b01ae) (w 0x39c626805f18c6 0x2c3c5f08c7b0ea6 0x46c3fb82d7061a 0x27ec5ce80b50422)) (q (w 0x1bc23a9c2990352 0x1fde288854d07a6 0x15ee368857b0d25 0x1cd24fdc539112d) (w 0x30c07187510656 0x6a414381290256 0x13341228219038a 0x30c60640e3898a))) (q (q (w 0x313636a858a9827 0xcac39a87ab06de 0x3e2642c4c50992 0x15b40fa877f0e72) (w 0x17c628821f0b0e 0x6a45f08c850006 0x4a402f8c84991b 0xb7a642c1a9191a)) (q (w 0x1e2c10b868f0676 0x311c39b812b0b0e 0x39c14782871826 0x85c6288c4c842f) (w 0xa3c5f08c851892 0x133426481a9050e 0x2e743a980e3098a 0x6bc13940e3913e))))))))) (q (q (q (q (q (q (q (q (w 0x16c5504217885e 0x2a8600f821e8ea7 0x85a5cec05f0e6d 0x324220421789ee) (w 0x1fdc1a440c981a6 0x25f43c187a3188f 0x1c9a624c3630622 0x313638287090c86)) (q (w 0x31461338c5b0439 0xd8c108811b1892 0x132425c86d30662 0x8745f08c3e9893) (w 0x1e0c3be81c304a2 0x1fda3d2c7a30f4a 0x132c3e08611182a 0x1eac40183370976))) (q (q (w 0xd2439a878b0f2e 0x30561b183110f4a 0x1e840fa87810f65 0x87463d8be118ca) (w 0x305660a81c304a2 0x30fe0e2805f0445 0x321624a8c790a99 0xe6c1d7851b0a99)) (q (w 0x1f4c3f28c8509b2 0x1e5c3ce879f0fd2 0x1c344ae4c8d866e 0x56445388a90d82) (w 0x32340b088a302be 0xd0c133822100c2 0x30541b18311046e 0x85417141599892)))) (q (q (q (w 0x1cdc3d082b901ce 0x30fc39a878b0f56 0x58626486d50662 0x4943e78c851925) (w 0x31ec3d082dd0f5a 0x70c128821d0b16 0x32323d0c753187e 0x1840b087a1182e)) (q (w 0x1d4c5ea833f0682 0x5661b1831102b2 0x7d43bc8c470f25 0x31942c2868717c2) (w 0x2f040e18251043a 0x130c26283110f4a 0x46c62884b7098e 0x38c0ac83630422))) (q (q (w 0x10f40924161816a 0x94410e858b05ba 0x1c3ce83370386 0x131c0b08beb0ea6) (w 0xc4461f8159098a 0x1e07180b506c6 0x1a0accc5b0445 0x2e7c5ef40078352)) (q (w 0x1e8619c86f482c3 0x11c23d2c11705ed 0x46c0ac495d8a0e 0x7042c541598422) (w 0x2f8634f846c973f 0x101c0698a330fa1 0x1f4602d806118ce 0x27de1d683b113ed))))) (q (q (q (q (w 0x1b5a4aec38112b9 0x299c21f849d0b02 0x32401f8a33174a 0x1f4409482230442) (w 0x2f025f5c3d118c6 0x88418882670386 0x1f445d983630446 0x152c4fb83d117d6)) (q (w 0x2b23e8cc630a9e 0x144437a40ad812e 0xcc462887829767 0x84408d83630656) (w 0x317420387cf01c6 0x1c2a7854b07a2 0x3e25f5c061016a 0x2f541338a5d0ebe))) (q (q (w 0x88401f83630656 0x70c094812b0186 0x2fae0718beb0446 0x2c2e63783ad1615) (w 0x8742c582671835 0xd0c5e04c158622 0x1fa43e98c790a36 0x70c19b87970f3a)) (q (w 0x1f4e18883d1182a 0x15b43bd8c1703e9 0x8742c3826714ba 0x1f4c1978c5b06c6) (w 0x56402d80611616 0x84408d83630622 0x153c2a583d1187e 0x2fac00380e3016a)))) (q (q (q (w 0x1f4e35e86f282b3 0x1fa622783c10a01 0x1f42585c64913a9 0x18744af40b5816a) (w 0x1c07180b48fa3 0x103c05e400782b2 0xe341fa40b58142 0x14dc050840f0c8a)) (q (w 0x209427b883a81c7 0x1e0d4800682b3 0x227a5f5c70d1291 0xec44824007800e) (w 0x20243074c15875a 0xcc44ec4c1b8f82 0x226c3fe8006988f 0x31260e28586800f))) (q (q (w 0x3146143828f0f15 0x170a62ec34306c5 0x1f42642c647040a 0x1c4524c8d8e1a) (w 0x11cc34d85c0800f 0x324e19f83629923 0xa3c4be860b0dad 0x14442858363050e)) (q (w 0x325619583410d6a 0x11ca64cc6950e11 0x322c4be4c9b885e 0x327e212843e993b) (w 0x319a650c6c50dc9 0x328e06c805f00b6 0x18f2652c56d0b0d 0x1b0c1d44ca7902a)))))) (q (q (q (q (q (w 0x2f341eb85b09953 0x32ae0f4856d0ba2 0xe1a656c62d0de1 0x27dc5f34caf8f7e) (w 0x31e65f787d718f2 0x5fe060817f0175 0x394658c38108e1 0x113c1e0837c9967)) (q (w 0x2e0058cb5889a 0x103c28081af0171 0x2dfa280c3a70142 0x1b3c28083a909c6) (w 0x1b1437045018a7e 0xa943398241196f 0x28420780bb0556 0x229c38b8aa3142e))) (q (q (w 0x113c1e0802f0a02 0x144005800f089a 0x10bc23b846d08d6 0xd0464a88fe8a03) (w 0x283c2e04673898a 0xaac38086950d8e 0x1c442f48b870c86 0x31e62e88c789547)) (q (w 0x153c63c83d10a95 0x19cc4548aa31142 0x2c14030865b098a 0x275413f8b8a9547) (w 0xe823e8c7d1176a 0x27bc1d44bef97de 0x228463c854e9973 0x217465dccb901c6)))) (q (q (q (w 0x2fbc1d584c31946 0x18432d85110a16 0x186c65c4ca3960a 0x21745f783cd0dce) (w 0x152c25a84c70986 0xd046518cbd9346 0x229c38b87d11152 0x1c28088991546)) (q (w 0x221444f8b0500ae 0x12ec2658be68a03 0x2f3453886390a96 0x21742e585e91142) (w 0x10bc23b8993142e 0x229c38b80610cb6 0x32f444c4a179402 0x28044538717142e))) (q (q (w 0x141c29c88a90682 0x1c3e288850a02 0x1f144424501913e 0x90430e86e0942f) (w 0x328e0e1858a9547 0x1a4dec9bd0899 0x3940944cbd942e 0x32fe217847708da)) (q (w 0x190c38086950b85 0x1702660c5e90e22 0x5a4661c7010d2a 0x1c442f48cc10c86) (w 0x33161ab8b749983 0x331e288850b0f81 0x2fb43a98c6d043d 0x31b61438c9297db))))) (q (q (q (q (w 0x324e288850b14cd 0x142c2888bed0741 0x1c65f889897db 0x18b45844cbf8a02) (w 0x7a42e883390e0e 0xd8c14c8c789993 0x13142a5854f07a2 0x228466487d1114e)) (q (w 0x31e632d87111982 0x32ea64ac4c51929 0x229c5f683ab0986 0x217432d8511192a) (w 0xd8c14c882b174e 0x1a2c4e54bed8682 0xd045f68a14992b 0x1b5c3058bee97db))) (q (q (w 0x32ee4d184c50d6a 0x324632289b71921 0x217465c83ab17dd 0x32ec5d388a717df) (w 0xf4c37b4cbb9346 0x324465d851114e2 0x2fb42e585d11142 0x22a41a082e501ca)) (q (w 0x26dc2e34a7198f2 0x2e9c5f74bed8c8a 0x263c65c4ba78a22 0x2e9c545885d17df) (w 0x2e9e1a089a30e2e 0x2fb45d38673114d 0x77c0f488a10bd2 0x19ce63c88a914e2)))) (q (q (q (w 0x2fca28dc4950a35 0x19cc44f4a71884a 0x32f42808cbf000e 0x10bc23b844c8a03) (w 0x14c429b89bc8ce7 0x22640038477085e 0x1c5c5f74ba78a02 0x2fb6453885d0a6e)) (q (w 0x2fb45f7c4c50a95 0x2fb600385071516 0x2e9a5f9c717131d 0x257a280c50117da) (w 0x261c5464ba78e16 0x228c442829b022e 0x2ed25f6c501000e 0x61405c4c798e16))) (q (q (w 0x2dfc1fb81af02d6 0x305c42e4c918a9e 0xbc25a8c91042e 0x144007844f0ce6) (w 0x2c1402b846b08da 0x2c44f85db0536 0x26e210bc477085e 0x85c16b8211148a)) (q (w 0x2ea210bc8a31132 0x229c1988a5d1872 0xce419d833f18f2 0x22a41b1805b00be) (w 0x85c52089b90536 0xa6c5ea42179146 0x227c14d83630bb6 0x19a210bc2171146))))))) (q (q (q (q (q (q (w 0x2f541b146738c02 0x1c10b8bec9483 0xffc2a740078a02 0x140634c82d0842f) (w 0x2916072838108e5 0x2ea6239869b0b89 0x1a5f6c4c51129 0x2e340b540078352)) (q (w 0x9ec1054c1785a6 0x195a61cc5c50b82 0x2ed44ea8c9184fe 0x32ee4ce8ba69973) (w 0x284265ec437001d 0x2240ba4a118c92 0x186c2798928997f 0x192c1ab87029253))) (q (q (w 0x1e003889a9993 0x2e34665c69f05a5 0x21ec17c888c999b 0x33462bf843e999f) (w 0x902669cc6106c5 0x2afc66ac2a90546 0xf0c1be4cd78cfe 0x31ae635854c99b3)) (q (w 0xe1a66bc64319ad 0x1ec44044cdb8086 0x337e3078cdd86e2 0x338622082510042) (w 0x338e30583671209 0x2f0c672c1ef05c5 0x339e3c58a5d0e6e 0x31ac1e983cf0b59)))) (q (q (q (w 0x335e2f58cd698d7 0x33a605f80270179 0x1112675c52f08d5 0x170a676c36b01b6) (w 0x118e37485c108c6 0x16d62da83ed0731 0x139c677c4db0751 0xc96028832499e3)) (q (w 0x13fa679c47f0d59 0x183a27fc505074a 0x24a282c7351006 0x33d605e80bf004e) (w 0x29a67bc1a31515 0x29e0c8818f04fa 0x2c8a13ec3a70a42 0x1c643564cf98c5e))) (q (q (w 0x33f638986ac99f7 0x257a67fc6010cc9 0x121c67d4d0184b2 0x341627484529a07) (w 0x3a683c6150dbd 0x4144ac4d098296 0x11c59d495988fa 0x342e30b859c9677)) (q (w 0x4fa686c48719f9 0x21fa687c2f3008e 0x50a688c87b0bb2 0x19c0074d1380da) (w 0x345e38b86ac9a2b 0x11bc23683eb0731 0x18bc37b4d19886e 0xc42c881dc9a37))))) (q (q (q (q (w 0x4f402281429a3b 0xc961928b409a3f 0x16625a0c1050279 0x1eac1b84d219686) (w 0x21c0604d238e52 0x349e1eb83889a4b 0x165a694c6230dc9 0x2812695c61903ae)) (q (w 0x17a43554d2d8c02 0x17040b485c29a5f 0x34c62b8859682d3 0x1c44699c5ef0d55) (w 0x34de03681389a6b 0x34e62f285710b29 0x9fc5a64d3b8bfe 0x34f6089800e969b))) (q (q (w 0x10bc2374d3f821a 0xafc5b28a8c9a83 0x34ce38b8d3296cb 0x5a26a1c04f0419) (w 0x1aaa6a2c5e50ae2 0x18d43784d478bca 0xf661ec83e09a93 0x260a1f0c3a309f9)) (q (w 0x13a43734d4b88ea 0x15b42e685849a9b 0x60c0c3816c9a9f 0x12e4284854a8307) (w 0x2fdc0f68bd6830f 0x11025ebc2e505c2 0x1a826a8c4950936 0x1c40a14d538ae2)))) (q (q (q (w 0xb3c1618ab49aab 0x6a40924ab585aa 0x356655a84509aaf 0x33da4bbc0d912ed) (w 0x192c3834d5b8a1e 0x1c1c14081949abb 0x3586241844c9abf 0x1c6c6b1c4170ac9)) (q (w 0x359e0ed82d29acb 0x58a6b4c0a50329 0x74416a40e181c2 0x1c026b6c3051ad7) (w 0x11e44964d6f8c86 0x14a43834d71885e 0x164c2284d738c92 0x35a62958d689aeb))) (q (q (w 0x1c1a6bbc52d0e0d 0x1b926bcc6490a76 0x1b044d74d7b89ee 0x5d4013813a9afb) (w 0x35fe3608cc8804f 0x11ba6c0c719135d 0xb3a6c1c46d07d6 0x14ec3824d858612)) (q (w 0x362606c89129b0f 0x362e0d980730271 0x11324ddc9bb0899 0xa641b147e98fd2) (w 0x363e2f486a89b1b 0x1aa26c8c3410de5 0x139c2294d938bca 0x365e0db85669b2b)))))) (q (q (q (q (q (w 0x3666235805108d9 0x11c26cdc3c30c4d 0x11ca6cec115071e 0x1c743544d9f822a) (w 0x18542cb4da188f6 0x36960d885629b47 0x1c126d3c1010329 0x274a648c7011922)) (q (w 0xe3c23949d383d2 0xb3c11382d29b53 0x36b60d083629b57 0x1b9a6d7c6971b31) (w 0x10cc2264b45968a 0x32de30a8cb69b63 0x16626d9c25b0c51 0x6740924db58ae2))) (q (q (w 0x269e28e89a69b6f 0x36e607280570275 0x36626cbc52d1b2d 0x17b43574dbb886a) (w 0x36fe14d86669b7b 0x3026e0c3071ad5 0x2ce26e1c4150112 0x1c346bf4dc58d82)) (q (w 0x371e38687d09aff 0x1a0a326c64d0cf9 0xe642354dc98c92 0x3736262843e9b97) (w 0x4fa4c1c4791305 0x10d45154dcf820a 0x374621a846c9457 0x4f2083c1071a1d)))) (q (q (q (w 0x17fc3344d0f8376 0xd5417b4dd38dca 0x375e38d89789bab 0x1b0430a870d0dbd) (w 0x376e134863e9bb3 0x1aaa6eec70b0d59 0x13a42254ddf8e2e 0x378e0ff82f29bc3)) (q (w 0xb426f2c5e91bbd 0x14a45854de783a2 0x37a63bd81f49617 0x27aa6f5c2f9059d) (w 0x28426f6c2f903a2 0x284638a83a30816 0x2f4a6f7c92305c5 0x2f4e1208a1d069e))) (q (q (w 0x32f26f8c2ab054a 0x32f6238846d0726 0x259e1c9809912cd 0x7446f9c2c10599) (w 0x7ec15182329beb 0x37e6211845c9bef 0x37ee1db84950741 0x37f61a2834712f9)) (q (w 0x1ffa6ffc4810d51 0x32841204e018ae2 0x95412d80bc9943 0x3816219873c9c07) (w 0x269e26e8435134d 0x1e1a703c70f160d 0x248c1704e09869a 0x10d4675492381de))))) (q (q (q (q (w 0x382e244813c99d7 0x3802706c6250b35 0xfcc32b4e018bce 0x10c22e4e0f8502) (w 0xe22708c0f305c6 0x143c4d94e13879e 0x6cc09c49b38682 0x385e3e086be9c2b)) (q (w 0x1a4a4b5c79312d5 0xd4417a4e198d6e 0x81458c41f783ee 0x386e3dc880e9633) (w 0x205270ec95b08b5 0x1fdc31e84070faa 0x15342a583af0de2 0x4aa70fc50f0352))) (q (q (w 0x1a7c1684e2180c2 0x38960ed837a9c47 0xc32713c1d7151d 0x190c3c34e298422) (w 0x38b63a380629c57 0xa7420081ab12e5 0x259e03489669c5f 0x33ca718c00906f9)) (q (w 0x141c3834cf38612 0x1c443554e338c5a 0x11ca71bc5f51c6b 0x33f271cc7090d2e) (w 0x1c4c3554e3b88f6 0x1ad428786f09c7b 0x3906262892a9c7f 0xe5a721c3051b15)))) (q (q (q (w 0x391e2e18e4587da 0x190c2314e498ffe 0x393624386b09c97 0x189a727c3010d5d) (w 0x2f12728c3c904b6 0x393a729c0650e8e 0x1a5c2284e4f8916 0x395e1508aee9cab)) (q (w 0xf942b44e5980e6 0x39761d784d89cb7 0x27b272fc50f1415 0x39863fb83cf0d12) (w 0x34ba543c2c5150d 0x17a47254d2f8e22 0x398e30e86e69c97 0x399630d84110d09))) (q (q (w 0x2d9a5a2c4ed1689 0x36ca733c42f08ea 0xbf45b24db38792 0x38ae3868e2a96cb) (w 0x2c225afc5cf16bd 0x173c6274e698b9e 0x37163868dc4989f 0x37da4b3c11512cd)) (q (w 0xc146f34df78bd6 0x39ae1848ac49bcf 0x309a736c4e11239 0x173c6324c278b9a) (w 0x30f63308c3c9cdf 0x3462671c4cf19c5 0x1b0465d4d19801a 0x39c60d28d8c9977)))))))) (q (q (q (q (q (q (q (w 0x1ea739c5d11949 0xaca03cc0790012 0x107203dc2b1047a 0x379a158c41f0746) (w 0x17445e642b38586 0x2e219800a883b 0x316220fc70b1975 0xebc4fb4bcd899e)) (q (w 0x30562678c1493ef 0x31662eb85dd11a9 0x32ee25b84c30741 0x25e2611c0d71845) (w 0x1a5c6ba4de789e2 0x13dc37186e71902 0x1a5c60f84509aeb 0x13dc3718c810dce))) (q (q (w 0x39d659b8872983f 0x5d273bcb051089 0x39e63738e519ca2 0x203c52e86050c7d) (w 0x7ac02d821e9cf7 0x39fe38789d49cfb 0x1aaa6b1c7151ac5 0x6c40ba43018602)) (q (w 0x1b8a741cb8d1d03 0x377a272c6c309ca 0x1f544044e858bea 0x3a261e186e69d0f) (w 0x1ab2745c2fd0d59 0x3a3e2428e8d8612 0x1172748c3c114c5 0x158a749c42b01d2)))) (q (q (q (w 0xc4c16f4e95891a 0x16ba74cc3111d2f 0x99413189f593ea 0xc42c8837c9d37) (w 0x3a7607781268b23 0xea274fc6c10d41 0x3a8e26e8ea189da 0x215444a8b8511e1)) (q (w 0x3a9e18282ce9d4b 0x275a754c0e908b5 0x11640748eab8706 0x1fac28c4ead9202) (w 0x10d42394eaf8f26 0x65c0d681549d63 0x12f421f4eb3832a 0x3ad639d8d230742))) (q (q (w 0x3ade07882b905c5 0x3ae62678a4b087d 0x110421f8021188d 0x3af613486409d77) (w 0x3afe394875101bd 0x722760c3051c15 0x1dac0e44ec3848a 0x3b1e0778dee9d8b)) (q (w 0x1a82410c8211145 0x19443844ec98df2 0x3b3607d800e9d97 0x1842767c4011145) (w 0x1a342c38583049a 0x396e72d85628c23 0x3bc07880f31d7d 0x3b4e27886e49da3))))) (q (q (q (q (w 0x159276ac52508e5 0x352276bc41109de 0x126c3e14d498d12 0x37ae15f8dea8f87) (w 0xb8416f803f01ed 0x13c02984709db3 0x11402484709db7 0x1aec28986f0808b)) (q (w 0x3b7e48f86f29dbb 0x110a770c7bf0711 0x14544be436986d2 0x10341d44ee38a26) (w 0x30a2773c4131dcb 0xebc2a54ee98e1e 0x1c5c3544eeb8a9a 0x1cdc3bf81f29ddb))) (q (q (w 0x22342e7888e9ddf 0x3bce3ca87e29de3 0xa544be4e5d9cba 0x179c2e1429597ce) (w 0x1cfa77ac57103fe 0x1dec0f84ef78e52 0x145437b4ef994ba 0x33ee23d8cfa9df7)) (q (w 0x1a4c63384991c2d 0xb8c34785ae9c2f 0x5cc0be81749dfb 0x3a261e08e8882fb) (w 0x3bfe11980290459 0x171a780c25b02e9 0xbec5a74f0394aa 0x424022813a9e0b)))) (q (q (q (w 0x3c1e0858aa6808b 0x18d437883d10cc5 0x3c2e1c985c49e13 0x30c75f4f0d8402) (w 0x14342848a669e1f 0x3c4e132863c9e23 0x207278ac2fb1695 0x1241cb4f1785f2)) (q (w 0x3c6e2f185c29e33 0x3c762e180530b81 0x3c7e53387b90711 0x275a6cfc3931b3d) (w 0x1ad448a4f2181e6 0x32c665885b29e47 0x3b1a792c60912f9 0x7a41104f2783d2))) (q (q (w 0xbbc6a182f09e53 0x3cae37782e49a87 0x3b82796c3810b8d 0xe045494ee18e76) (w 0x3cbe2e48a9385ee 0x3cc617186911521 0x3aca799c0f108b5 0x3cd60068051009a)) (q (w 0xd6279bc19906b1 0xb4279cc051009a 0x6a44e44f3b85f6 0xafc17d82ce9e7b) (w 0x3d061e889d69e7f 0x3d0e0778c091521 0x11b27a2c47b072d 0xafc17749a5934a)))))) (q (q (q (q (q (w 0x3d2622b82e49e8f 0x9442c24f4b96be 0x41409c4f4d8496 0x3d46135897c9e9f) (w 0x310e0f48c431395 0x3d4e195833112f9 0xae44b6c72d12d9 0x3bde77b80629eab)) (q (w 0x2c5e1c280f3162d 0x29727abc1a906c5 0x12f436b4f598ede 0xd545834f5b8d6e) (w 0x7a47a58f269ebb 0x3d7e0cc83629e4f 0x28527b0c5071429 0x7a41a08c431e92))) (q (q (w 0x3d8e1a086f69e93 0xd047914f658a1e 0x3da625c8b149ecf 0x25f27b5c423087d) (w 0x2d027b6c6050c06 0x1341cc4b41836a 0x144431c86f09edf 0x149c23a85609ee3)) (q (w 0x12f464f4f7389d6 0x3dde2d5821e9eeb 0x3de60e1828f0445 0x10cc163810d1575) (w 0x3df606981269ef7 0xdac2c34f7f81d2 0xe145af4587838a 0x1f4a7c1c1eb1f03)))) (q (q (q (w 0x1e143494f85867a 0x3e262c0821c9f0f 0x11627c5c2690f19 0x4aa6a4c3cf1a92) (w 0x79c5194b9d973a 0xa6c3344f8d94ba 0x1adc24a86d69f1f 0x240408e892a9f23)) (q (w 0x153425c8bc49f27 0x3b439d4f958a96 0xce43834f9781d2 0x3e6e1d886129f33) (w 0x25f27cec2f911f5 0x1441cb4f9f848e 0x199c12486629f43 0x3e961b2899e9f47))) (q (q (w 0x1e2a7d3c0ef1201 0xe47984fa9851a 0x51a798c0ef0076 0x1e0c3bc41478632) (w 0x3eae1d786688633 0x181c36b83af0cc5 0x3ebe30086629f5b 0x2cc218cc31903e5)) (q (w 0xcf43c54fb1822e 0x3eb46638fb38686 0x18bc58f89149f6b 0x2c7e2118eb8922b) (w 0xb927dbc3d70741 0x1a1c2d74fb983be 0x3ef63178af11f77 0x25f27dfc1e91d6d))))) (q (q (q (q (w 0x132410b4fc18a12 0x3f0e0798a32842f 0x2c5a0a0c4890281 0x9ac2d74fc583de) (w 0x9443344fc784ce 0x3f2e0d58d8c9f93 0xe247e6c3d70ccd 0x3b439687b71c26)) (q (w 0x108c480845901d2 0x3f4602182209f9f 0x1e4a7e9c3890076 0x3f4c41f87b7097e) (w 0x3f5621184591f9e 0x215c41f86ef1b59 0x10147e98df91f2e 0x1e4c1d087cd0f6e))) (q (q (w 0xf4c7ea8d510f12 0xecc14d86650cd2 0x1bbe21184410886 0x1edc7cb8fd308b9) (w 0x199a7eac7930742 0x3f547ebc3db07a2 0x69440d4fd99aa2 0x3f761978fb29fb7)) (q (w 0x11647efc0411e1d 0x37e27f0c4231202 0x1ee406f8fd30186 0x3f8e1d08a670eb6) (w 0x3f9600a81c50445 0x110c1d98fd91f9d 0x2ffa7e7c4230882 0x1aec76e86930c6e)))) (q (q (q (w 0x1cb43c98781018e 0x1047e987b70f7e 0x2ffc6a48fcc97ff 0x14b47744bff88b2) (w 0x3f6678f845c9f9b 0xd8a7f3c0230445 0x3cc39d415b82b6 0x3fae3878bb49fd3)) (q (w 0x99c188824b0f15 0xd8c11082230e6e 0x3fb608e811f01da 0x8747f7c24b0391) (w 0x37ec691843e9fe3 0x16ac4a986650762 0x1cdc39d87731fe2 0x240422e8fd7070a))) (q (q (w 0x34c06d84231fda 0xe1422e4ff38536 0x327a7facf970e76 0xe841b88ff7892a) (w 0xdc6fc4ff98f66 0x7ae0f583850442 0x65402582790419 0x3fee0d88dd506aa)) (q (w 0x160a7fec3130579 0x299c1b3843f1bf6 0x240422e83d5093a 0x34c06d84231fda) (w 0x1cdc5198ffd0d26 0x34c06d84231fea 0x26ba6fdc56d03d6 0x323c21f4fff8e36))))))) (q (q (q (q (q (q (w 0x37544374c8f86ce 0x30d4468500190b6 0xf5c31f500391a6 0x39bc1098b0916be) (w 0x31844058817188a 0xe842898c8aa00b 0x84c58486390f16 0x202c8028c451cde)) (q (w 0xa1c1478ff50e6e 0x13c464050059f06 0xcac3c550078e36 0x402606980db0e6e) (w 0x3ff426b84990d25 0x402e7fa87370fce 0xe84756838318d1 0x39ba634c4231fea))) (q (q (w 0x79410a897d0c1a 0x8740e18b149d5b 0xaec756900d9612 0x3abc2b686b50d26) (w 0x3dfc480845d07aa 0x108c25e8c6901d2 0x3fea756cf830ada 0xf5c5914ffb8a5a)) (q (w 0x404628a8459201f 0x39ba809c1a500c9 0x8646a883d51876 0x3a47bf890108ba) (w 0xdac22083b3200a 0x1a4a80ac4230886 0x39bc40986d10576 0x240422e821907aa)))) (q (q (q (w 0x12f463480e91efe 0xecc2b68f83202a 0x108c221836b0882 0x12fc8055015850e) (w 0x135a634c42318d2 0x6743f1c7950fc6 0x24040928fd71aa2 0x135a805cc6901d2)) (q (w 0x11647cb8d510fce 0x110422183b308ba 0x190c4ea50178846 0x406e3698692a033) (w 0x3b42be87371ffa 0x108c7bf81270446 0x400c445501d86d6 0x135c1cf8388a007))) (q (q (w 0x40861b0812aa03f 0x1efc3f3901f202d 0x4ac0768f97033a 0x110422183b3024e) (w 0x3dfc63447e78846 0x108c22084430766 0x105c0db856898d3 0x1c6c6348f7f960a)) (q (w 0x196c80a8ead114e 0xdac22083b3096a 0x46c3518455091a 0x108c221889d0876) (w 0x402a634cf830ada 0x31a4451829b1d5a 0x11041d9856d1f06 0x31a6211844306d6))))) (q (q (q (q (w 0x229c3f3871b1efd 0x22742118441096a 0x116480788a88fcf 0x105c2b085070a5a) (w 0x108c7ea901d160a 0x12f41b583b3096a 0x14ac04483a89d5b 0x105c2b080c10a42)) (q (w 0xa64810882b00ae 0x21740d88ead050a 0x110425a87e715d6 0x1a8c22a848d06d6) (w 0x110c44e843b0236 0xa6c7e745618846 0xdac63485611146 0x387a2b0c4230886))) (q (q (w 0x3d341a486870ada 0x3d5c1888337046e 0x153470984588fcf 0xecc3f390151e22) (w 0x18422084c7098a 0x3e5c3df8a330256 0x1cdc3cf872d0f46 0x6a409280ed01d2)) (q (w 0x1f9e211844306d6 0xa6c7e788f31975 0x6a40928f970fce 0x108c221836b0882) (w 0x14b46b145618ac2 0x15862b088728fcf 0xa3c14390092009 0x3e0c6478dfb0536)))) (q (q (q (w 0x34c06d84230ada 0x3f426fdc56118d3 0x3e5c39d845d00b6 0x3ab611c83369c3f) (w 0x47c7bc822103ea 0x11741ea83889eff 0x11741ea8fd29f9f 0x1efc7f684231202)) (q (w 0x34c06d84231c3e 0x219c80388e29fa3 0xd5438a87069fab 0x23c4321852d200b) (w 0xd54715500b912a 0x401c42d886f202b 0x232a7eacfd52016 0x222c46888d3202a))) (q (q (w 0x70452e8c8b1faa 0x364480811f043e 0x402e78987d2a00f 0x400a80acfb30a2a) (w 0x405452e4fd59faa 0x87c0e08fd4a007 0x141c8018fcf023e 0x205c3bc81f5200e)) (q (w 0x28cc39687370f7e 0x36c06c84230e76 0xa1c147865b01a6 0x203c8058a5c9f9f) (w 0x16c1b081289fab 0x3f447e780ed200f 0x402e1958a5c9f9f 0xa1c14780ed2011)))))) (q (q (q (q (q (w 0xf548038ee0a02f 0x3f3c80b890108ba 0x3f4406980db0846 0x3ba480b88e89f9f) (w 0x233444888eb0a5a 0x3fb4628829b1916 0x36c48080ed0e6e 0x3ba4475501d81a6)) (q (w 0x4054466889111d2 0x1de47bf8c510536 0x1cb439b88170f36 0x3b47cb8f791466) (w 0x87a3cdc507023e 0x3b8402d804318b6 0x1a8c3cd845d07aa 0x34c06d811b0846))) (q (q (w 0x37ec7e780d9203a 0x405c7f6479b8ac2 0x28ca774c0d301b6 0xa3c143900b200e) (w 0x36c3cd8ee91fa2 0x1e6e2b08dfb01a6 0x152c1e784b714cd 0x108c2a684591dd6)) (q (w 0x32ec4fb854e9bf7 0x28cc6fd850d1e22 0x3ba60d480ed1f2e 0x4a4286805b1dc1) (w 0x108c774890108ba 0x36c3cd8c690352 0x5d22b0c56101a6 0x1584439479b89de)))) (q (q (q (w 0x7a475b89d68ac3 0xdac7988f1f18d3 0x110c74e8d510766 0x108c54883d50882) (w 0x39ba774c0ef1202 0xd0473d8a5d0386 0x1074519833b067e 0x3b8273dcf831e4e)) (q (w 0x3c9e06980db07aa 0x16c172835f0441 0x39ec793875303ce 0xf5477480db01a6) (w 0x3bc48084231522 0x3ba619f8bd69cf7 0x15862b08e7b10e5 0x87c111826103e9))) (q (q (w 0x3c9e03082229cf7 0x4947bfcf971975 0x108c22085430a1a 0x3f46021821e9f9f) (w 0x401e076805b08ba 0xae40cd81470195 0x1d1c39d806517ee 0xdac79883a10ed2)) (q (w 0x244c74e8d510766 0x2a441ea84410886 0x32e07789010846 0x348a0a3c7df09ad) (w 0xecc0cdc0ed01d2 0x407635986f0a02f 0x1c6c6f3501f8dca 0x379e46e88d311d6))))) (q (q (q (q (w 0x408615f90011baa 0x22344488dc5112d 0x3752810d0212047 0x22544789025857e) (w 0x318c1b08222a04f 0x110c80b80190046 0x24042118441202f 0x88411b81f4a053)) (q (w 0x40ae73d8ec30392 0x1cdc6458c511fd9 0x409a816c0e901da 0x79414790212012) (w 0x3fbc10f822303be 0x40ac6fd8ff3205a 0x1cdc51987790ee6 0x36c08e811f0e5a))) (q (q (w 0x3942b0902901b2 0x240407680e901de 0x40263c08e7a9fe7 0xc4c3e985a70d25) (w 0x11042b09016a043 0x17c4f350178846 0x405c22e812707aa 0x11042218d510766)) (q (w 0x405e7f985610846 0x135c7f6832b18a1 0x1f7c51980d91e22 0x36c06987370e52) (w 0x4082813c49501da 0x314410f833d0d7a 0x3fb628c8fed1d86 0x1254813839b0986)))) (q (q (q (w 0x40ac21187eb1fe6 0x1cb43bc87370ee6 0x405c06d811f01a6 0x40862b080ef01da) (w 0x1dcc81587eb1fd9 0x47c39687790e6e 0xeb42a780ef01da 0x10fc0cd839b073a)) (q (w 0x3fcc2b084232042 0x405c08e80d301b6 0x1cec76190068337 0x1bca70fc7751c3e) (w 0xd7c10f86bd0b56 0x3fb63b98ec318a2 0x1dcc7f68fef0445 0x3fb61ea87371dc2))) (q (q (w 0xd7c14d876f1fa9 0x3f4c12282871d86 0x4a47f68385200e 0x387c3df845d07aa) (w 0x16941898692848b 0x31447d986bd0fa6 0x16a43494313851e 0xd8c7f88ffd0dda)) (q (w 0x1cdc77087730626 0x916122805b0246 0x34c70f87f50a32 0x11741ea856101b6) (w 0x3fcc24a84230336 0x11741ea8cbb202e 0x34c0cd8e1f1fe6 0x108c2b0901701b6)))))))))) (q (q (q (q (w 0xb940f38ee08627 0xc4c7f6c3411e92 0x11741ea84950a32 0x66c70f87f51fe6) (w 0x158480b80db01a6 0x34c70f8cbb0846 0xf542b0901701b6 0x3fcc211819b08ba)) (q (w 0x14641ce8ff88627 0x11741ea82449fdf 0x3fbc21180db01a6 0x387c3fa845d07aa) (w 0x91621180db01a6 0x108c22e83d51fd9 0xf541228fef1fdb 0x387c3fa8ff308ba))) (q (q (w 0x405c06d80d30336 0x87a0cdc4230ac2 0x1dcc0f48f291d86 0xdc2122c7371dc2) (w 0x66c0d4854f075a 0x36c0698e1f0f66 0xc4c21f8561202e 0x379c437419b8846)) (q (w 0x3b0c110431391e2 0xecc6914561843e 0x66e0cd88729c3f 0x348a7f7cd67001d) (w 0x644f34ff18032 0x3fce22e812707aa 0x150c803c0190255 0x108c22184411f9e)))) (q (q (q (w 0x24046a88ff29f9f 0x108c22084430766 0x3b7c2d582e49fe7 0x3f767ee8362a02f) (w 0x409e645902198a2 0x40a659183d712f9 0xaf2816c38312f9 0x2c7c1d042bd8e6e)) (q (w 0x40be28985150d6a 0x3eda818c1a90a9d 0x3ecc37a86f70932 0x23fc13590289f6f) (w 0xec80950299646 0x31445ff863ca027 0x15b41c487bd102a 0xd0c39780c70d26))) (q (q (w 0x322c37a8edd12ca 0x12641cf84590082 0xecc480819b0846 0x1acc7ff503386d6) (w 0xe0c5ff86f110a2 0x1e2462880f107ae 0x135c3ef87e50e52 0x116402083b3107e)) (w 0x3f2c8551096 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,1026874047126118425),(5,125358822826131),(19,66498889792906709446082693),(34,8191327264454791602311),(60,92369178460297),(61,131953274978448),(78,981896878684758151),(83,67102983767830900373586054),(86,5476443726140886613743508215889926),(90,8892262985418631422092),(100,414377896640176147),(101,30528587061574419704127508),(112,45860232044246732645389413004053938180),(113,1085494518219399313),(126,100615582834820),(131,7969822202791223042183),(160,5030592243528567713122289458528392),(163,117270379727546007473979420),(168,990894732896002188),(172,8154420226473410658320),(173,34088081924117),(176,74961813522288908124266648),(180,9187550532977523703905),(190,122610311733388),(191,7674638251220450508936),(193,1004423673720004748),(195,563003285842878496),(205,6198651001501764984857),(245,31435871731119442756968455),(251,828762948495548566),(267,563003284902903825),(269,1157563658807279743),(285,220455974060076),(290,17281992379304378105935874649801932804),(313,8412706206641659576477),(318,68010157747887788702957702),(330,277325772619590373231051546670),(344,131956429430928),(345,125905424031891),(350,2140065534968940511236),(371,972895731106103391),(384,1153058409375260841),(393,76771438683543460557619228),(395,2324532975707915386898),(396,30829748429675369062522886),(401,124258908332187),(402,633902377916805766566206816407),(422,140200551833772),(425,77380661434325732129390767),(428,76774980719648480066453646),(436,382851053470777349),(453,6612337908430164117279736797970438),(464,224306412503116),(479,594278926303732231058777817224),(492,38387453479846891496267846),(495,140754468946013),(496,8265136760400524206236),(526,495452590638030889),(527,140204713124045),(534,14351972260597132320786),(560,69825297104947),(561,9408961004756541432034),(562,53327991848968),(564,192970331111500),(595,120957017759891),(598,9371954918370892693659),(626,140754468692125),(639,1135030266232471708),(640,16845832356),(642,33853944789819433645621292),(653,12913288357382778961998),(688,88255422205017766615908356),(695,213861857525859),(701,37782953708079925550268453),(707,3837377684775725506565),(712,128106796458149),(730,131407277514886),(733,14429642884),(734,62870636653085369849487502),(776,901257829432703996034072281156),(806,77380144848956864486310063),(825,4612194982366664065072),(863,14905536733288342437946),(887,23203078157664025839217343781535118881054850711556),(916,213856219611140),(917,436895898602283028),(918,216055242866692),(919,1992356458997280194564),(920,8560118009300698333224),(921,113263389155483),(922,213858904293420),(923,222652312633348),(924,3318039),(925,224851335888900),(926,115459056910483),(929,3252489),(930,3318025),(931,3350793),(932,3318029),(933,3350797),(934,3318031),(935,3350799),(937,247720521641435143),(938,3252501),(940,3318037),(941,3350805),(943,3252503),(945,140754468831411),(946,3350807),(947,3318043),(948,3350811),(950,3219749),(951,3252517),(952,3285285),(954,3350821),(955,3186983),(957,3252519),(958,3285287),(960,3350823),(961,216057927548972),(962,1787960941527588882),(963,1153061709319880894),(964,213861052039244),(965,222105241501740),(966,224854020571180),(969,216060075294796),(970,220458121805900),(972,3219773),(973,1013422626838913164),(976,105011884277854),(978,968378385771675814),(979,3350847),(980,77682782190775290553507976),(982,3219781),(983,3252549),(984,3318085),(986,3187015),(988,3252551),(989,3285319),(990,3318087),(992,222657145061452),(993,14757823148216879308818),(994,2039991),(995,15052948535398095282194),(996,218259904036963),(997,224307217989731),(1000,1153061709319905502),(1001,69826370846779),(1002,3318097),(1004,216060880781411),(1005,222108194734179),(1006,14499708363666732302394),(1009,37480242601799905253621788),(1010,512291237673079619625041962156360809534712757137604811093713881325572),(1011,9408924968811890999441),(1012,76170591758970140204089500),(1016,3318111),(1017,4422080338314117699579800034803847),(1019,572024229395554336),(1020,3252585),(1021,3285359),(1022,125352446599209),(1023,8560329705973257527465),(1024,77380144857964065217847501),(1026,140754468700371),(1027,3285357),(1032,1153060607929024725),(1033,2109620692289712716710386317246500),(1036,77380661380311127124476073),(1037,62126567981073),(1038,101167016517765),(1039,8855464076159304409142),(1040,131956697145449),(1132,1117018059497611305),(1145,463924093772251215),(1146,689131017068421254),(1147,84122438606985),(1148,12349448325),(1149,104465954168982),(1150,12349415557),(1151,69827377741886),(1152,51682885672982),(1153,67626139820100),(1154,563009333223923780),(1155,69825297276990),(1156,9408812373322977894598),(1157,3837386676579804168214),(1158,112713163579546),(1159,105007051751446),(1160,1071984270166614182),(1161,391843406298685460),(1162,4685981958661636407358),(1163,1080994216858394793),(1164,1080990362527146085),(1165,1153061708313116883),(1166,120960977666261),(1167,67624126308374),(1168,15101321420),(1169,423386197889835033),(1170,138003475005653),(1171,9445872506202152960213),(1172,9445881522748665798861),(1173,50583374045204),(1174,1148536666665402521),(1175,87971467518092),(1176,84122774159492),(1177,10268893316),(1178,707149264271319181),(1179,1035932930072174726),(1180,1148557009912430812),(1181,495453140528439366),(1182,136903761535060),(1183,119307280253012),(1184,119305065365528),(1185,119307280253024),(1186,119305065463832),(1187,4649007398023202455628),(1188,140754603188444),(1189,140204712927452),(1190,140200551858348),(1191,119307280056404),(1192,1148557009912398040),(1193,4464621033075656753200),(1194,119307280056406),(1195,1148519072331612310),(1196,123709488251033),(1197,69826371108947),(1198,972895727079120967),(1199,140754603188460),(1200,140200082071702),(1201,102266259710117),(1202,69827176415287),(1203,1040449722765156487),(1204,8412724170455587283040),(1205,222852783928999241530162167814),(1206,3172948079714691497988),(1207,828748653367836808),(1208,139104999932013),(1209,626473221911560921773664239648),(1210,141304224751742),(1211,436895897662758937),(1212,1153060609002873052),(1213,91813382119474),(1214,3320765255823988736044),(1215,1148550412171165868),(1216,1507475),(1217,120960709206169),(1218,1153060607593136300),(1219,12818186272),(1220,121510330744989),(1221,101715093667880),(1222,105015844151461),(1223,1153060609002676381),(1224,136903761535062),(1225,1139529467276443805),(1226,7010591510958125162646),(1227,120960574849188),(1228,1148557009912398008),(1229,140754200363177),(1230,1153060609606918349),(1231,47834460618772),(1232,1013428677844189334),(1233,69825498669118),(1234,67103352950426848959185046),(1235,1139534415481462938),(1236,77380587521269540660576461),(1237,139103053660317),(1238,9445881507353825247385),(1239,1153060609606819997),(1240,8191340745016902598798),(1241,572010484828921878),(1242,1507511),(1243,127007486173270),(1244,14967038078),(1245,118761551708365),(1246,981903480318476494),(1247,1121500773102272665),(1248,62126568054816),(1249,572019278774345760),(1250,53198639728292136364343429),(1251,136901613240344),(1252,69822679744544),(1253,69822679760934),(1254,77380144799411771899838671),(1255,628941247698974383220416757902),(1256,1017933926738911410),(1257,4685936918815998140457),(1258,1153061709319880926),(1259,3320765255821304053764),(1260,2140029502323630850052),(1261,76171182117838041390874820),(1262,623994324093810174514053849224),(1263,906210496653181138927253831743),(1264,3837233538248413872133),(1265,95669055627419),(1266,100615448477828),(1267,3689754181594427990020),(1268,554002134774620196),(1269,12349530276),(1270,572010484829143110),(1271,139102919516317),(1272,12013912236),(1273,9335097462319832735908),(1274,4058752127206357917734),(1275,468429892288651341),(1276,1126024165750956215),(1277,1004420926618452022),(1278,71335183677961888196108370),(1279,12349128836),(1280,69827377741879),(1281,7010591510958058078358),(1282,69827377856604),(1283,1139534965237235890),(1284,77380439978843247753199768),(1285,53332622934041),(1286,8855464076159572877366),(1287,633898146676441616215547707565),(1288,77078319244940828349309135),(1289,9445818464106941382829),(1290,572008833883758630),(1291,2039862),(1292,7674552683927042113669),(1293,833265998501306502),(1294,140204578291884),(1295,4685909891719534927897),(1296,117112149426308),(1297,72845455256526777146785932),(1298,2056356),(1299,62870046267194771252543621),(1300,38387896282777701094899756),(1301,120411020517526),(1302,508960090515308561),(1303,130300517498972),(1304,116562259910788),(1305,218254266122244),(1306,201764276387884),(1307,1148538865957093533),(1308,8191210155471317213334),(1309,125350030385157),(1310,131956697178221),(1311,4685981954810124247065),(1312,31434100668023790842880008),(1313,1031445275444158597),(1314,999917328869679127),(1315,136903762026582),(1316,184665178586136593),(1317,563017029805252677),(1318,127005875298344),(1319,1507382),(1320,125358554259621),(1321,12013584516),(1322,1040433780048076967),(1323,125906430910637),(1324,130306356584580),(1325,130306356584585),(1326,217707194990636),(1327,16711606436),(1328,563009333559468052),(1329,116561924366501),(1330,68726725247027),(1331,217709342736460),(1332,554002134774620228),(1333,16711491718),(1334,9371909852130196578344),(1335,68726725247067),(1336,53332421550148),(1337,7674638254518985392264),(1338,819724958753431584),(1339,136903760986196),(1340,85767611424789),(1341,6789226075723525390368),(1342,139644487065687),(1343,1475820599486753849348),(1344,79172421296209),(1345,14967038156),(1346,990879889489010821),(1347,1126004372998119581),(1348,69827176046639),(1349,436900846605959197),(1350,136901949841558),(1351,9335097462319832473764),(1352,391858252256043033),(1353,60151070112832410555760727),(1354,1148555359906676919),(1355,391859901523484697),(1356,391851654179504150),(1357,117658214178902),(1358,1139532216055480524),(1359,108308070047826),(1360,3837107435808439205893),(1361,9445872513900143394990),(1362,139103053717710),(1363,999917878962200726),(1364,4169464113549619372064),(1365,828758000223445126),(1366,8560320698775009263749),(1367,1126024165952250003),(1368,47833453846550),(1369,391851654179504153),(1370,13221953670),(1371,108313841909894),(1372,120960776315014),(1373,945853788819996819),(1374,959367336481177747),(1375,140203706269883),(1376,4868332964280174423327107244474504),(1377,572025878663061559),(1378,1121523864859771033),(1379,120960977207453),(1380,563017031214735452),(1381,33854018585804027250196524),(1382,1121523864859648153),(1383,6235706647277745545350),(1384,113260906021007),(1385,508960090381090833),(1386,136904768684185),(1387,136904768675993),(1388,1153058409375506585),(1389,140754200363191),(1390,8301953676907440742550),(1391,8560320698774472663204),(1392,1067415241476603952),(1393,118761685950660),(1394,9445818464106941358256),(1395,1121523864994226360),(1396,6715317451105014849557),(1397,562997787881611284),(1398,562997787881611289),(1399,7674638264415596716168),(1400,572024230469492830),(1401,562996688168656916),(1402,1153058408905744568),(1403,1121528813937500344),(1404,1121528813870391480),(1405,1121523316177813670),(1406,990887036516016273),(1407,8302007728900404797638),(1408,1013430327178879174),(1409,972895730301067411),(1410,79167588868105),(1411,1153061709118447806),(1412,495453140528439334),(1413,9445881522748665897167),(1414,896317493198864519),(1415,1507365),(1416,42540407589477549259031706479166587036),(1417,1144046262788087982),(1418,38387490413869084560539692),(1419,3837386685925653004295),(1420,8781695141208258961583),(1421,572019281996062758),(1422,7969822200041236013189),(1423,563017029469773901),(1424,9445872477607065067588),(1425,69827377872990),(1426,9445746394417134698656),(1427,77380144799408473029337248),(1428,77379554463061318959366301),(1429,77379554476576516559077533),(1430,1121523316177961144),(1431,2056376),(1432,1013431976379195542),(1433,12349153413),(1434,120958829723805),(1435,126451958226985),(1436,1153060609606951141),(1437,1044962122310688903),(1438,8191210148874247389319),(1439,1153061708313157822),(1440,1013428677844074649),(1441,15235219620),(1442,9445872500154570481824),(1443,1080989263015518249),(1444,8191210148874247389329),(1445,125906430869637),(1446,1076461478293684399),(1447,101167352111254),(1448,9408852906269715611798),(1449,828762946816958503),(1450,4685981960860727042096),(1451,1148555358832672879),(1452,131951059410985),(1453,1148519072331563158),(1454,990882638469505157),(1455,544992186539229222),(1456,139104060407931),(1457,972895730905170070),(1458,136901949841543),(1459,1139534415280120018),(1460,69825296998447),(1461,1071984270167023814),(1462,972894631594369157),(1463,69827377872958),(1464,100066028134454),(1465,138550680191030),(1466,9445881516150320775340),(1467,140204578554060),(1468,9445881514501053464780),(1469,138553901416550),(1470,1278077),(1471,2064540),(1472,37783101318059662709923844),(1473,131949516365865),(1474,17114259609),(1475,9445881516150925017260),(1476,1130533264211607716),(1477,1153061707238981804),(1478,125355601207437),(1479,118211795779737),(1480,990910679572594820),(1481,131400163344446),(1482,9261305965378909757502),(1483,69825297080375),(1484,1153061709319880919),(1485,1747442840008957956),(1486,122405252013124181435760646),(1487,743153319124181060),(1488,8412706190695922401437),(1489,4612172464368527310884),(1490,3136320334185749331972),(1491,140204713124076),(1492,70126220933327874010955926),(1493,508960089911697440),(1494,1080994217999302821),(1495,76473413595259146729726109),(1496,7674777876553801015436),(1497,572024229395554366),(1498,1153061709319749822),(1499,1148557009375387838),(1500,1076490610653593648),(1501,140754468700344),(1502,752158315597078564),(1503,1532088),(1504,558478242718515228),(1505,1787959290313760772),(1506,1837530776884428881),(1507,139104060407987),(1508,626470203840253953551340118161),(1509,144131132672245765),(1510,563007134804648013),(1511,3173083187703512612868),(1512,4648863265240792809516),(1513,140199410892957),(1514,257510570782376071020819980296),(1515,255034388472332383618454306820),(1516,118209446625427),(1517,14429692051),(1518,118208037175428),(1519,136350717477016),(1520,999917878961922198),(1521,14905536726140107472942),(1522,37480722248671019093557292),(1523,4132476041012858945552),(1524,15089819488501457166344),(1525,140204713058524),(1526,9297978721614351212598),(1527,563003286044188704),(1528,1153061709319692478),(1529,1139547611097309341),(1530,34088551628819),(1531,34088551653395),(1532,572010485097168925),(1533,572010485097603104),(1534,5963285945831363328468749115490310),(1536,4501460462632102674469),(1537,8191322747111268819079),(1538,1080994217999442092),(1539,1148540514956067020),(1540,45633893752854),(1541,4501496501875354673202),(1542,3099179116718851145732),(1543,887303695062114436),(1544,11946795141),(1545,3099179117818564100100),(1546,68725181653069),(1547,8412517030714942922906),(1548,125358017388709),(1549,33853944789827131569438764),(1550,122604070322238),(1551,1153060608130326685),(1552,139103053717532),(1553,1823973793681547270),(1554,3837386691973973729321),(1555,572019281996062790),(1556,1153061709319749815),(1557,69822679752751),(1558,247725470047715335),(1559,1067415241476603984),(1560,53199119357155448965939336),(1561,563003285440167968),(1562,1148557009375445175),(1563,37783101295547713162223652),(1564,70126220951332925597876358),(1565,37480832969667857997201457),(1566,4575283472122811891761),(1567,3837377657284981891077),(1568,3984965149810598518789),(1569,4685941425713019543593),(1570,13429788193594314162225),(1571,4611947252495750840324),(1572,3837377684774584655877),(1573,1148557009375576286),(1574,631425591586668718407550746814),(1575,544992186538844167),(1576,222105241526313),(1577,30239858483222),(1578,549495786166698034),(1579,1148557009375445182),(1580,1035953266741813289),(1581,136350717378597),(1582,69822209974304),(1583,468430992672219143),(1584,468430992873758767),(1585,382828510462550021),(1586,486445941273698340),(1587,30528771529027799841030148),(1588,2089311044680208033113542966165508),(1589,3837386691975785865248),(1590,30239724216352),(1591,1459212464192790532),(1592,1135029716073300092),(1593,105007051849766),(1594,77380661380308928101482672),(1595,486445941273698372),(1596,1148557009912316094),(1597,468429892825489444),(1598,141304359002224),(1599,2515249074903823188992562502352900),(1600,140754468700324),(1601,37480832969669508069965873),(1602,8892375605650314944687),(1603,307042983687456031321362907180),(1604,120960709206212),(1605,8523595835),(1606,140204713058477),(1607,3837377684775725842509),(1608,77380661420845722727334094),(1609,1783495277937418316),(1610,69827243204646),(1611,140754468700286),(1612,1148548762098712766),(1613,999917329072046230),(1614,38386863166017186210103340),(1615,50583642480708),(1616,1139540462862188716),(1617,3984965149812410654761),(1618,468430992873914404),(1619,14905473675745324285998),(1620,139105066926284),(1621,463926292258414633),(1622,131400163344478),(1623,1837515932202229766),(1624,549710667369743584149977751590),(1625,999917878961037335),(1626,1026939476592181380),(1627,1153060609002873019),(1628,77380661434356521609445582),(1629,1837521980522930254),(1630,8523395679932774531204),(1631,990904628702060689),(1632,9408961006405741690977),(1633,77380661366798129219485894),(1634,9445881516150320652460),(1635,1824027674583752780),(1636,1153061709118578863),(1637,1728676),(1638,125358486913165),(1639,1026922426577371176),(1640,4021863141561068068946),(1641,3837386693622704234528),(1642,132503634845865),(1643,77077913394052658443714729),(1644,130307430326404),(1645,1468220762757849127),(1646,1643868844672458756),(1647,33853944789819434383802372),(1648,277331515718272872864790708293),(1649,68726255427661),(1650,463901001544548359),(1651,2089231806845254059076751080964100),(1652,7674638256168252850309),(1653,1148538315999994054),(1654,454914145603756037),(1655,1013431426489106636),(1656,123709890928846),(1657,140754200223897),(1658,515044718053547161499015979150),(1659,53332622876701),(1660,572025879736934494),(1661,1139547610023649464),(1662,1148554809278398648),(1663,4612194985665400447024),(1664,1153061709319348389),(1665,1139547610023395481),(1666,1139534415280120004),(1667,9445872513900143747292),(1668,86322065752196),(1669,8892375604549394137252),(1670,1148554809278136473),(1671,8302007711854417354902),(1672,8855464068462723014696),(1673,7969822190145161535621),(1674,689131017068421252),(1675,1139547611097399480),(1676,1035946675980648595),(1677,572019281996005438),(1678,1049447026616762533),(1679,972878685320454279),(1680,1044961020786180260),(1681,3689691126247949647876),(1682,62870636653085369849487496),(1683,1468234508263809030),(1684,1139548160047939757),(1685,1085495068914892973),(1686,572025879736918108),(1687,1148554810352263352),(1688,1062977070912282788),(1689,1139547611097505976),(1690,1148554810352246968),(1691,6789122479188201316485),(1692,1121526065091354820),(1693,1121523316177797229),(1694,100615448576132),(1695,12282159236),(1696,972895731307823254),(1697,69520245219352135872135336),(1698,1121527164602982497),(1699,1153058409308528824),(1700,4685981953163004616783),(1701,123709823836373),(1702,1153060608667295957),(1703,508966138433806372),(1704,52232909922324),(1705,1126026915805282482),(1706,7969822195093433688197),(1707,53327991848980),(1708,990909030104236166),(1709,572010484829167645),(1710,9445881516150320775343),(1711,77380661294717441678770326),(1712,1013430876733325465),(1713,77077913344508114605703313),(1714,76473450434700800018350225),(1715,15369388165),(1716,8301967182757513920662),(1717,15369437353),(1718,15369314457),(1719,9445881521099398504670),(1720,140202162692249),(1721,9445881516150522241214),(1722,1153060608197435549),(1723,1153061708313141438),(1724,1153061708514320574),(1725,1139548160517644445),(1726,1153061709319774365),(1727,140204713058479),(1728,1139548161390157981),(1729,972895731106570390),(1730,16711565465),(1731,1153061709118300350),(1732,3210116305032505958425),(1733,828755250437603473),(1734,34087612186641),(1735,1153058409979633880),(1736,69827176546359),(1737,1153058409308528856),(1738,1013428677710028996),(1739,9445881507353825247377),(1740,999917878962176135),(1741,1080994217999245484),(1742,999917878962151559),(1743,1040453574143393927),(1744,1121528813937500375),(1745,9335137996365948010660),(1746,9445746397716005191837),(1747,8191210140627440353415),(1748,8191322758109539254407),(1749,15637823657),(1750,34088081924113),(1751,1130525566757953671),(1752,120960776315027),(1753,138554573168781),(1754,1044962122512498852),(1755,15944596504596),(1756,972865490710093833),(1757,999919528296767623),(1758,1121523315305283753),(1759,508967238012370985),(1760,16711983273),(1761,72845344589573134576918664),(1762,140204713058533),(1763,140204713058526),(1764,77380661380308926557970608),(1765,69521425955105635693084806),(1766,563003285440184388),(1767,972895729361297544),(1768,999919528296767638),(1769,76473782453516197484429360),(1770,1148518522240155798),(1771,1139543212245655772),(1772,1148557009375502556),(1773,13503584177088541343783),(1774,1148557009912266936),(1775,1139547611097530552),(1776,9335065929974743187652),(1777,8523224525002509721750),(1778,1139547611097522360),(1779,76776124305164667873689696),(1780,14647174191377277050886),(1781,1499305),(1782,15369429161),(1783,423386197419933718),(1784,1148550408010178705),(1785,12550865060),(1786,125906632245417),(1787,8892371076208741654664),(1788,47834460635158),(1789,14610258207224705490976),(1790,38386715538020300621275180),(1791,1153058409375604949),(1792,1040457421293019305),(1793,8744693534779314937998),(1794,117108324352147),(1795,1148557009979449534),(1796,9445881522748464226476),(1797,614085967227608363418248224918),(1798,8449626711987856973988),(1799,131957436235919),(1800,391858251249369095),(1801,1468229559052197894),(1802,828746454143213704),(1803,11510708177673530382704159784512483238466725920772),(1804,563003835598651442),(1805,3006791),(1806,572017632124526614),(1807,3689767687441614946308),(1808,184665178586120209),(1809,14161477796),(1810,1031440876592210085),(1811,1139538264443338925),(1812,1116994424628510761),(1813,1148557009375518910),(1814,15089544747482167164932),(1815,9335178463333262827537),(1816,125358017388679),(1817,1153061705090981983),(1818,1148554810352271544),(1819,1148554810351878313),(1820,77077802650529023699435670),(1821,1148554809278390456),(1822,1148554809748234424),(1823,572025879535558743),(1824,563003285574426644),(1825,92919001432209),(1826,131406002446470),(1827,70126220951341722831732870),(1828,574474002033391384641664237702),(1829,1148554810352263394),(1830,9445854489604955504793),(1831,616564265526762257294548082840),(1832,8855504633851362410653),(1833,2292152472784079615701248995540996),(1834,138003474981060),(1835,7674633757517434462344),(1836,7674633757517434527889),(1837,9445746396616225054880),(1838,307037240588872628475169177628),(1839,572010485164728345),(1840,4685909891720273322016),(1841,1153060609002799277),(1842,77380587593332632860598448),(1843,139103322169557),(1844,544996034964398118),(1845,136904768659609),(1846,139102919524565),(1847,544994935452770340),(1848,34087612129297),(1849,463926291520102436),(1850,126455112474729),(1851,83572547723273),(1852,77380587588826833874059421),(1853,727940178934492589958258294790),(1854,3837386660635610390535),(1855,1148557009174143198),(1856,123709823361164),(1857,8412728728485268594845),(1858,1139547611097137321),(1859,2990417),(1860,140754468577477),(1861,140754200232119),(1862,140754200232089),(1863,140754200207513),(1864,121510263562405),(1865,47833453633555),(1866,5192910944804581875748044407046296),(1867,34088820334630),(1868,3959873574),(1869,3837386668333064380454),(1870,391843405828882440),(1871,1148557008368713906),(1872,1139534415615705294),(1873,139103322218702),(1874,1134976383651856408),(1875,11946762393),(1876,423386199231766547),(1877,255042852133805447216663412740),(1878,1423205655124475932),(1879,4649011904371877331020),(1880,999919528229519510),(1881,549711270910478341008260219022),(1882,2535548814157015163209898149330948),(1883,47832447107091),(1884,563017029335531597),(1885,309512818251512024784791814150),(1886,13503584176538181550119),(1887,1033125766064871882756),(1888,614085967227608355171911016598),(1889,1315106070062211076),(1890,1747451633954234372),(1891,423386197419933721),(1892,9482775003198496850098),(1893,9408965504507206680751),(1894,84122774061188),(1895,131947905556497),(1896,3209981182199673823236),(1897,1139548160517742749),(1898,9408852905719624155286),(1899,77380144799411770892746909),(1900,84023517582450822507331602),(1901,999917878961823879),(1902,69826371084375),(1903,572017629976780822),(1904,3763487110841554223108),(1905,38386900045993434027507756),(1906,1013429776953213073),(1907,123709689569425),(1908,255032272557000152838045745156),(1909,53332622811168),(1910,1139547611097530584),(1911,30829305680793252013326340),(1912,8486529194685113376822),(1913,191870819483724),(1914,1071983720276615337),(1915,885524789128048197636),(1916,17531416839961858464342022),(1917,572017631654699070),(1918,4058752127205888016406),(1919,8560118009301034123397),(1920,1067474069577007261),(1921,71939646596761015184359593),(1922,100617059246230),(1923,8191327264458348617881),(1924,4686022496006420889679),(1925,8560329705974398238855),(1926,8560329705974398263431),(1927,1033125767164584837124),(1928,1783478785128718412),(1929,13503521126143398363185),(1930,1031424931928416389),(1931,100617260703877),(1932,117661570228361),(1933,8892402627248280846502),(1934,1071984270166999175),(1935,3763541157889266212870),(1936,222855504085979446974875844612),(1937,572025879736934462),(1938,309519165997544756920166334510),(1939,3837138962656105013265),(1940,3837386668332997222408),(1941,4685972946511357853718),(1942,1071984270166507591),(1943,4827785482278566801817606686490711),(1944,391843405828792327),(1945,423386199232012307),(1946,67103426665348848495566983),(1947,76774980719648479395299361),(1948,76774980796214072717869191),(1949,100617260662937),(1950,572010482681380889),(1951,1499289),(1952,28715308994614063085436932),(1953,391851654649405465),(1954,9187491977934352736390),(1955,104465954168998),(1956,4685941425714160394281),(1957,299612623073587295913683378214),(1958,57181383442477),(1959,968375085693083784),(1960,33551012259561783922475052),(1961,562999436679675950),(1962,25993934493259411985842180),(1963,53330475089945),(1964,161082346160172),(1965,68726725238869),(1966,1153061709118447799),(1967,10805035056),(1968,1004372540053184550),(1969,69826371108919),(1970,572017632325853239),(1971,572025879736934455),(1972,2576175538225075449395465706487852),(1973,50583374045252),(1974,34156176249234388490338350),(1975,126457663250575),(1976,572024229798355023),(1977,8302003224201131196573),(1978,68725584339012),(1979,33551528880983088218537992),(1980,468429889603969032),(1981,117110270566547),(1982,382819713698390024),(1983,240188478356786131135161884676),(1984,4464575992130506637319),(1985,4464575992130506661895),(1986,8523726907),(1987,119990389043703778071986194),(1988,32947065962167475334619174),(1989,1842033274382549031),(1990,143617668984422448746939432964),(1991,508966138500743209),(1992,68726725271643),(1993,3468402264857574121497),(1994,15053106176229332729888),(1995,1842020078028251140),(1996,1153061708313116735),(1997,13429788191944442781740),(1998,104465886945430),(1999,3320765255823988760622),(2000,117661570228375),(2001,508967238012370989),(2002,108307734503444),(2003,423386199433338905),(2004,1819516375757365292),(2005,4169450606598961078320),(2006,4612235519711716900941),(2007,4612194985665400447056),(2008,1013431976379195575),(2009,222109872152620),(2010,21104030036377521739939954747970674732),(2011,1010281178250547766083921174572),(2012,91813382119446),(2013,554003234286264358),(2014,4685981958661636603942),(2015,463918594066292755),(2016,240189082819664412155060797484),(2017,14647106637931078631428),(2018,468430991934283783),(2019,468430992672546863),(2020,508963937866612781),(2021,53330475032593),(2022,140204712927415),(2023,3579096240098713477140),(2024,3837242545447534395399),(2025,98531291680769657035685929),(2026,8032148673669726410788448611188780),(2027,508963938873499696),(2028,252566972055261712116812529670),(2029,62126567923729),(2030,1819524071667531805),(2031,2619563772452005912580),(2032,28412966877233974167642116),(2033,9500898103172103200294135469102582401828026228740),(2034,3837377657284981858309),(2035,3837233542096905895941),(2036,15089828495700107870212),(2037,1148557008301703358),(2038,21103604038919223993065111063061741572),(2039,125906027954310),(2040,3689691126247949672454),(2041,3689740674640413638676),(2042,123616465476733266517180420),(2043,52232909922372),(2044,123314123377395616809844740),(2045,631418941572030871145016434838),(2046,222104973107218),(2047,1139548160853287069),(2048,53803323994527483543601180),(2049,549962109153704295852698478704189940023340),(2050,9408924975959052632247),(2051,310765968152494085),(2052,1012666387970130053185056866310),(2053,217711691284524),(2054,21103604058730496046561872340423352358),(2055,572025878461669447),(2056,572025877991931983),(2057,79791723712386121001410564),(2058,67133437463523811758016901513461768236),(2059,4685936904520669257750),(2060,9445881522748665946334),(2061,563003835732869170),(2062,137997233012830),(2063,9335115471763895337054),(2064,14905541200598582689821),(2065,9334872225705964109878),(2066,140200014823574),(2067,14905541220389791989789),(2068,314474552378742798596153229356),(2069,48855051566222284086330003947964645380),(2070,255042852133805447219348095020),(2071,15053115190025522962517),(2072,53332488618009),(2073,1873435480225651237566373204509242431384363049)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2753221,get4 s2753221 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2753221 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5763e0815d204d 0x17fc38d86ef10a1 0x110425a901f0dc6 0x1ba4211844306d6) (w 0xe0c37886b31096 0x1f940ab815d07ae 0x116422083b310aa 0x108c221836b1202)) (q (w 0xcc481446ef9916 0xecc22c8c8b0dde 0x1bbe21184410886 0x51e3c4815d028d) (w 0x8720aec2fb11f5 0x31440fa87e58386 0x2ffe645877f1f6e 0xce41a0815d1109))) (q (q (w 0x3940a383d71df6 0x240421184590766 0x31c62a8388828f 0xe84533873b0f72) (w 0x10459186b507ae 0x66c81986ef028e 0x240422c84410766 0x51e211844306d6)) (q (w 0x20fc42a870f1af9 0x22a2377c84b10ae 0x1cdc7fe4c559296 0x35f62b68693018e) (w 0x7d411c8237066d 0x39ec0318299043a 0x1e643c087470afa 0x31c3db87bf0d26)))) (q (q (q (w 0x1046be8ee10712 0xcda6bec4590f33 0xadc628821d0386 0x1e7c2b681e90d26) (w 0x35f407887371dc2 0x12fc25e84590082 0x66c211839f0932 0x1e1a3cfc36b1202)) (q (w 0x3a523c3c65106ae 0x66c4224d7d8e2a 0x22147e688a89f6f 0x222c5c288d29ffb) (w 0x15b41948e16a053 0x1f7c063838909ae 0x299c3c4873b0f72 0x10422083b30742))) (q (q (w 0x1f7e211844306d6 0x385e321852d13a9 0x40ce38788a11146 0x1b0436f85ff0cc6) (w 0x229c81ac8a90e1e 0xe0c1eb83cf096a 0x1104221879f0fbe 0x108c22c8901028e)) (q (w 0x40e65f588cca06f 0x40dc46988d11b7e 0x24043ef83cf07ae 0x51c3cf84b508b2) (w 0x1f7e21184410886 0x2e8281bcb851109 0x221442e82fb0376 0x2de281dc575096a))))) (q (q (q (q (w 0x6ec321852d1dae 0x228c38a885d1142 0xe0c7d78b799152 0xe841e683cf07ae) (w 0xecc81d80f10e76 0x240421184590082 0x2bac44e879f06d6 0x11040a38fb70fbe)) (q (w 0x1a4a0a3c4230886 0x126476e83890b4a 0x684031479f873e 0x135c1c190272056) (w 0x1d1c3f0879f13ce 0x1ebc3bb87b50eea 0x31c3d587b30f62 0x1041d98d2306e2))) (q (q (w 0x3c469144d788b2 0x116402083b309ae 0xea226bc9010846 0x3ddc78f47df8a3e) (w 0xf5c4f380190046 0x40b23f0c4bd1646 0x29743c281f50f3e 0x1bda3cfc7830ef2)) (q (w 0x1e7c1a08f491a4e 0x322c1478c510f7a 0x8c111821f04c2 0xecc26b80030032) (w 0x240421184590082 0x116402083b30fc2 0x3a9226bc9010846 0x10469180f11ffa)))) (q (q (q (w 0x2e14445479f8766 0x3c43cf90288fc3 0x1e7e02083b31a46 0x2252693c2fb05e5) (w 0x1a4c15a8d272046 0x40243e54f778932 0x3d27d7c21f0b52 0x39ec3bf90098e72)) (q (w 0x3ebc7bb896b0706 0x77c02080e50846 0x25ae111829b043e 0x22a4453829b2065) (w 0x87c4b581e9113a 0xc00c80230446 0x11641d989010f3e 0x8723cfc4d70846))) (q (q (w 0x15bc80d496b8392 0xdc41c180c70f56 0x1041d989e71a46 0x3dde195897c8adf) (w 0xcac3c14faf897a 0xe0c73d8779204f 0x87c130828f1f5e 0xecc00c80230446)) (q (w 0x104211856f2053 0x2784691456f897a 0x22724f0cff103d2 0xf3c1eb8dbf16f2) (w 0x3c44f08f1f079a 0x1e7c57584bd0ade 0x110422183b309ae 0x240421184590082)))))) (q (q (q (q (q (w 0x51e0cd8147108a 0x1ecc3bb87752055 0x3bea26bc3710f56 0xf3c1eb854d06be) (w 0x15be645828712fa 0x1dde1c181e512f9 0xd0c3cfcde914b9 0x1ddc78f83d71df6)) (q (w 0x322c7bc856f0442 0x1e2c0e1821e95d7 0x3bec1a3834505ba 0x1cec39b8cbb07ae) (w 0x11640208aeb01e2 0x2bae25b89010846 0x1dda2b7c28f0add 0x12dc2b6900d1e9a))) (q (q (w 0x1d1c3a28bfe96f3 0x3bec0d5834300c6 0x3c7c1e783d70a9a 0x104645856f16f2) (w 0x12dc480842308b2 0x1f9452e4b7995d6 0xd1c1a282dd0fcb 0xf5c2a68efb0152)) (q (w 0x1cec5198cbb079e 0x2bac5bc80f11dee 0x240421184590082 0x225a054c36b0766) (w 0x1c343714aeb9e7e 0x22425ffcaeb16f3 0x1b045ff4de9970a 0x2ffe7528aeb1bd2)))) (q (q (q (w 0x1e64806c3150d7d 0x36fc5ff47998f82 0x1e663cc83cf07ae 0x1e2c5ffc3150d25) (w 0x88c0f082db0afa 0x3bdc7bc83610442 0x28cc39b8dfb0356 0xecc25a879901e2)) (q (w 0x240421184590082 0xdac26384c5096e 0x2a60cd8fb70152 0x279c3b2800301e9) (w 0xb7477d47999976 0x3c7c01183d7043e 0x3c44f08ff11a46 0xecc3cc4dfb8082))) (q (q (w 0x38b43d94799896e 0x3f9a26bc37109ae 0x6ac26b8e2d8032 0x1e6447983cf0a9a) (w 0x12dc6fd80410ade 0x240421184590766 0x15be5c28aea89af 0xf5c6df8ea52046)) (q (w 0x13140208799079e 0x228c5f588a68f33 0xf5c6df88f39152 0x3c44f08f1f079e) (w 0x1041d984b50f32 0x211426b84c5096e 0x108c22c819b0152 0x110422181471202))))) (q (q (q (q (w 0x2d4c68d40a98846 0xf5c80f41479f7a 0x1e6610485c489af 0x1b9c64085ff173d) (w 0x12fc26889d693c3 0x5455049d781ba 0x5400f82229543 0xa3c51a8f1296a7)) (q (w 0x275c7f08b530536 0x1bdc50a83d704d2 0x1040618f490682 0x322c480842308b2) (w 0x215417d8894973f 0x2d4c8048c509bf7 0x3bee39780410186 0x30c0cd8c8b173e))) (q (q (w 0x108c22c80410152 0x1c3c4d74fbd9202 0x3f9e360888b10b6 0x1a02693c2bf1a4d) (w 0xbdc37f834d1e02 0x105c0de8d630e2a 0x20fc4118851057e 0x402642588571086)) (q (w 0x402444281df1a4d 0xa1414c829b03be 0x5400f8b53043e 0x240407284b51fc2) (w 0x349c06e872e9a4f 0x108c22c80410186 0x1c6c4f04d279202 0x234c43788eb1bce)))) (q (q (q (w 0x21a40da87e693c3 0x40e26f3c863104a 0x27864f090099296 0x208c42881bd0fcd) (w 0x408e4258857107e 0x6ec45187e71055 0x408c4548de7113a 0x3f845a982990536)) (q (w 0x3ef40af8de7896a 0x21427dec0a90336 0x29725bcc6c116f2 0x10477d42898512) (w 0x3b8277dcc8b0186 0x1bdc21f83d70042 0x3bec1a08f49173e 0x1040cd80a90186))) (q (q (w 0x2e7e480842308b2 0x166a77dc7b106e1 0x26402a50238c46 0x40b63bd8e7aa057) (w 0x2daa819c3d71dc1 0xdc281dc5e30c86 0x1f6a81eca5d0f5e 0x12f4533503f8f82)) (q (w 0xa441445041899e 0x2274278885c8513 0x98477b821e8523 0xa265198a5d0512) (w 0x104821c0c30e5d 0x4116480842308b2 0x41140108d27087d 0x108c0548b9f0336))))))) (q (q (q (q (q (q (w 0x8740f08a5c9a4f 0x110470f8442a08b 0x411e31f841c9c3f 0xc6e16f831b0d25) (w 0xcec10e824b14b9 0x28cc0ad82dd067e 0x24047f080f301e2 0x10fc1cd8d22a093)) (q (w 0xa6477b8fbd048a 0x2a482480f301e2 0x349c480842308b2 0xcec3f242458336) (w 0x28cc0ad82dd067e 0x3cc0548fe1048a 0x66c693890101e2 0x1cdc1948c50848b))) (q (q (w 0x3c407980a91fc2 0x9140cd8d271202 0x3740cd8de6848b 0x2a41228021087e) (w 0x23ca122c423173e 0x5400f82230536 0x12d45cf819b1fc2 0x2a412284c7098a)) (q (w 0x840d18fe08fcb 0x23ce211843f0a96 0x847ef4b9f8336 0x108c480843f08b2) (w 0x2a43f28b9e9a4f 0x1c3446640a9848a 0x12c10642458e1e 0x6541f987088fcb)))) (q (q (q (w 0x379e05083a8973f 0x87a7dec03b1fa1 0x3ef422e803f006e 0x1f8c1db8faa9f7b) (w 0x18b44b886649f57 0x3f5c24a8faa9fa3 0x3f7e28689e69f57 0x1a4a7f0c6430e05)) (q (w 0x190c78d5049893a 0x3d422e4f1b8ae2 0x7a42d9504b87aa 0x1df63be8e7aa09b) (w 0x15841b887b10ee5 0xf5422e8037007e 0x44f3904f8002 0x414e14d8972a0a3))) (q (q (w 0x2d6a82ac4d11f55 0x1f84425505781fa 0x416601089e68fc3 0x211282dc6950b29) (w 0x417e442905d9e7e 0x417a4ebc0d513ad 0x1bb434950618336 0x41962f18594a0c7)) (q (w 0x239447585710c2a 0x3f5a833d00911ba 0xf6c82690670536 0x2fd2833ceaf07aa) (w 0x40546284bf581e2 0x64111828f0536 0xe8440a873b0046 0x2fd428a90510f82))))) (q (q (q (q (w 0xd9483383411e92 0xae48318bf4a02b 0xe2416d845ca0c7 0x1cec0118019043e) (w 0x108c3ed90630d26 0x6410f50678a2a 0x41a675b873b0046 0xecc25a8d512029)) (q (w 0x229c21184410886 0x2d4c0ad8ebea02b 0xec2b0506b8536 0x1172837c1e720db) (w 0x1cb407981e720da 0x7a41c4476d8eda 0x41bc83487b520db 0x3fe41b887750f56))) (q (q (w 0x1c1a3d5c021073a 0x16c4316868f18e6 0x348a7fcc1e9209a 0x1eac22e80c301e6) (w 0x840548423073a 0x3adc836845c8f57 0x1db43dd800501e2 0x1eac28c87eb0fde)) (q (w 0x1eae01080a90846 0x413c22e80c31a45 0x843d5839b07aa 0x2a483090150846) (w 0xa6c82a8eae8f57 0x134418947bb892a 0xf543dd90091d5e 0x2782189c495096a)))) (q (q (q (w 0x1eec3f5876d01ba 0x30c24a84b50a32 0x108c21f831308ba 0x40244544313a02a) (w 0xc4c1e883db1b7e 0x108c3d5843f096a 0x3fb2189c0a920c2 0x400a3d5c34117ea)) (q (w 0x1cdc0ad8287051e 0x3cc768906b1466 0x843b6880d0f56 0x3d241a08bf50846) (w 0x2d4c14787828f77 0x275c31e8ebf101a 0xadc0f381e120d6 0xd0417082e51dbe))) (q (q (w 0x1a4c35e8bc093c3 0xa3c16d8fd50f92 0x7c5a9821f050e 0x41ac0af8ed1002a) (w 0x1eec21f89e101e6 0x14541a08bf51e92 0x229a7ead0150846 0x2a48308fd50626)) (q (w 0x193c1d443138336 0x41927f6ce7f1fab 0xadc34950038ae2 0x8443678312a013) (w 0xc6e15b831a8627 0x405675b8aa101bd 0x68c1d083ad0a9d 0x413e0108ebf0e76)))))) (q (q (q (q (q (w 0xeb42a7835f1fa5 0x79c828845d05ca 0x1db43db904f01e6 0x1434830819b0846) (w 0xc4c10880a90a12 0x1a4a3b6c021087a 0xe223ecc7d90fba 0x117419d87d90f6e)) (q (w 0x1407880c517ea 0x1b3c83084230eda 0xc4c284850f0a1a 0x2ffa3b6c2110152) (w 0xb6434947d9856e 0x1f6462886bf06c6 0x1d6c3ed90150fbb 0x150c2618cbb0f82))) (q (q (w 0x108c3b6843f098e 0x143c284850d0336 0x2a436790610626 0x1f74834476d8422) (w 0x32ec3e090510fb6 0x110422185430986 0x1b3c83084230eda 0x2a4284850f0a1a)) (q (w 0x348a3b6c3130422 0x68c21f854f075a 0x1f765508ebf098e 0x110c26190690741) (w 0x3adc58b87dd0882 0x1434284876d03d2 0x2a421190610626 0x2ff2189c2110336)))) (q (q (q (w 0x1dc40e4476d8496 0x9340e447dd8eae 0x2c5e1089060849b 0x117401f80370ac1) (w 0x2ffe1c4845c97fb 0x1e243b883d517f9 0x406f87510eae 0xf5478f4bfd800a)) (q (w 0x4186821845d20ab 0x1dfc3c987392095 0x5400f8e7b0ef2 0x1ce65fe90610006) (w 0x3c4a825cecd0279 0x2d4c77186f30526 0x1a4c75f82b705b2 0x79c0f0881520c6))) (q (q (w 0x1d6c80a87c10f92 0x1ad426984cf2082 0x12540cd8423205e 0x4022149c2110152) (w 0x1dc476142d98d72 0x3afc3ab8fbd03d6 0x8440cd842301be 0x1ee40f4906683d7)) (q (w 0x1f8446946b9a0d2 0x1dc608982f48eaf 0x41043e090510d71 0x14542898423205e) (w 0x133c35a82110152 0x216c5c2886e8d73 0x3b0e0f28fd28fc3 0x1d0439f87830f6a))))) (q (q (q (q (w 0x88c821806308ba 0x88239fcfbd043a 0x30c031845d1d86 0x1d143ac80df000a) (w 0x1dac3b987b50e6a 0xcc41b0873f0392 0xeb42a781a30356 0x1424286819b20b2)) (q (w 0x844262832b0152 0x1cfe2118dcd0042 0x413a3b9cfbf03d5 0x1ed65fa82e503ce) (w 0x153a761c5091fbd 0x1ed476183ad06ba 0x8439f83331da2 0x143428484c51b9a))) (q (q (w 0x8440cd80a90846 0x3ef43ee80de8e7f 0xf5475747b5800a 0x1d72761c45d0fbb) (w 0x14627dfc0f5204e 0x29743f787c92092 0x31475b81e10476 0x11741ea87b51d7e)) (q (w 0xcac39f83311da2 0xccc21f80210ee6 0x2a42118b170336 0x3b44761423b8422) (w 0xccc58b873f0846 0x133c10880a9092a 0x1f24349473f8476 0xb6c19586d314ba)))) (q (q (q (w 0x3ebc1ea845d05b7 0x2a84143828f03d2 0x8ec267873f16a6 0x2c5c10880a90846) (w 0x2dbc1988fb28477 0x31422e86930b4a 0x1f045fe81eb1e1e 0x1ad458f87390a2a)) (q (w 0x8ec21185130666 0x7ae10880a90336 0x2d4c143828f1f5d 0x108c82c843f03d6) (w 0x2c7c05485150a26 0x7ae108823b0d6a 0x1eec7a48293087d 0x108c11d851503d6))) (q (q (w 0x7ae10880a90336 0x1b4c3498efb0fb5 0x16cc0f2903c8477 0x117439780c70476) (w 0x414475783d507b6 0x110c0cd83310656 0x133c72080a91aa2 0x84421181eb0882)) (q (w 0xa1c1478fbe8477 0x64814822308ba 0x110c82880030046 0x7ac6a88441099e) (w 0x108c108819b0152 0x8ec28a89e68007 0x2a46a884430006 0x108c0f58441099e)))))))) (q (q (q (q (q (q (q (w 0xcfc3c540038422 0x3c48288e1e8477 0x1ae475783d508ba 0x133c7208d510886) (w 0x84405481eb0882 0xb6a149c0030846 0x88c10f8287051e 0x413414980230032)) (q (w 0x3abc1ea83db08ba 0x39046a884430d72 0xc2118441099e 0xe10880a903d6) (w 0x7ae2209059087d 0xe0018313114d 0x87e110803708b9 0x872149cb0f1745))) (q (q (w 0x3afa16dc77718c2 0x15e47de8693018a 0xc4e24e8f910b02 0x16ce01f80370441) (w 0x874134826716dd 0x39ea35cc6b51512 0x5400f85870ada 0x1e2a39cc0df0002)) (q (w 0x183434982bb05b6 0xb6e2b685850da2 0x8841358fcb00c5 0x1e3400281e51612) (w 0x314419880df1fc6 0xcac1b587430eaa 0x390478883a10f82 0x108c28685091b9a)))) (q (q (q (w 0xc5e6819b0152 0x30c761460d8422 0xf540f1821e8da3 0x1d643c4873518a2) (w 0x78e06f8ebf0ea2 0x1b4435a8c0b1409 0xcc418981e3018a 0x24ac21f832b06d6)) (q (w 0x2f34054819b0846 0x87e30682110006 0x210a189c4951d5d 0x221239fc857204a) (w 0x1cfc3f08ba105f6 0x99c1b1873f8332 0x31443c5821d03be 0x1cfc05947598422))) (q (q (w 0x87411181df00c6 0x18c81640b38422 0x2cc143829914ba 0x1d643a287490102) (w 0xdac2ba832b0662 0x2042be901a8103 0x117407280c71276 0xf541e883dd07b6)) (q (w 0x66c21180050626 0x18341088bcd0152 0x206001821f096a 0xcac3698f8714b9) (w 0x3de4110857d050e 0x1cbc01f80371f7a 0x20475783d508ba 0x2f340cd842306d6))))) (q (q (q (q (w 0x87c24a860d0006 0x160a040c2110152 0x2ce2b682db0af6 0x1ce216dc4950da1) (w 0x1d82189c7550ef6 0x3afc07a80150efa 0xcac0f140f59f7a 0x24ec07a801f0386)) (q (w 0x41041ea83db08ba 0x20422182db0626 0xc5e6819b0846 0x2a410f84950c1a) (w 0x1ae47a940818422 0x31c58a8fd881eb 0x3ecc34986f30576 0x108c07a81c30afa))) (q (q (w 0x2f3428a87c10d6a 0x84405484950006 0x2cc78f40f5800a 0x110c06180c508ba) (w 0x1f04211800501ea 0x12540018bcd0a2a 0x8440548081043e 0x1a4c19587848167)) (q (w 0xdac5198fbd0afa 0x299c05983130886 0x125404085150d6a 0x66c0548423043e) (w 0xccc1088003179a 0x11740f490548103 0x108c00280f11d6e 0x12540018081179a)))) (q (q (q (w 0x4112059c2110152 0x87a07aca330512 0xcc407a421f8666 0x9b2144cfbd0656) (w 0xf741ed81e1067e 0x1cdc8208a5d18a2 0x1eac761426d9466 0x15f416c826d01e6)) (q (w 0x108c1b582890386 0xc0408bcd0336 0x8440548495098a 0x87a040c21f0166) (w 0xcc40f1426d8daa 0x110c1368c410656 0x125426980b30102 0x2a40cd8423043e))) (q (q (w 0x2060018bcd0422 0x2ffa059c2bf1e75 0x78e00280f118d2 0x70c7e982630f15) (w 0x3e0c22e82b705ca 0x3cc70881e71f7a 0x1f043dc81e31466 0x78e28685091e22)) (q (w 0x3e0c647858718d1 0xc211856d1956 0x1c2414d8fd0843f 0x30d4360835510a2) (w 0x98e28388571086 0x1b941e48f010c4d 0x9b6360817517d6 0x1a4a144caeb0fc2)))))) (q (q (q (q (q (w 0x31478f856d201a 0x1f04821904f08ba 0xb6e19486be8577 0xb6c34983290f09) (w 0x147de80df0afa 0x3c443e087550576 0x110421f836b06ce 0x204001819b0846)) (q (w 0x2a4284850f0a1a 0x6b414442bb8422 0x12d426382630fc2 0x15d40cd8ea50576) (w 0x2a428780810006 0xd9c0f142638422 0x2a4211843f06d6 0xa2613182110006))) (q (q (w 0x2a4211836b03c5 0x130c13180030422 0x311462042bb8512 0x3af46df81e31fca) (w 0x205415d8443202a 0x32ec3e0875b1012 0xa2426385410986 0x143c2848263043e)) (q (w 0x66c05484230a1a 0x78e10880810006 0x229a131cf3f1109 0x34045ef42898102) (w 0x2ed41ab834f0482 0x1a8c42588570e1e 0x78c05485070336 0x406215dc2110512)))) (q (q (q (w 0xf6c6df88cd048a 0x232c16dceaf07a2 0x2c5c0548507043e 0x108c21f83670512) (w 0x78c46982110006 0x3e0c75b8ebe8627 0x79c17243dd83d2 0xce45fa824520d6)) (q (w 0x232c32789d50e12 0x9b427c83a907ba 0x15d44318ed1035a 0x3e0c32043dd8d82) (w 0x17fc39b88170cca 0xcbc372878b0f1a 0x56c19f833b0536 0x40e446986c10536))) (q (q (w 0x3ef407a457b91a6 0x18b433285810c0a 0x56c19c833b0e12 0x9144af40f58536) (w 0x15ec27e83c701ea 0x124c1ee815701aa 0x234c3608313073e 0x2a4283819b0876)) (q (w 0x11041448b1703c6 0x108c108843f06d6 0x217207ac2bb0006 0x87c81a4313935e) (w 0x3abc1e883db162e 0xc211843f06ce 0xa2410880a903c6 0x3d41448ea301ea))))) (q (q (q (q (w 0x10fc1b38eaf079a 0x2a40f180030846 0x3e647a543dd8422 0x141c20e81e90c5a) (w 0x15f67f688a08af7 0x1c3c36f8565077a 0x13b42be460d8d82 0x1c3c2bd81b50c1a)) (q (w 0xf7424988a90a0e 0xc1448b170152 0x3d610880f50576 0xb6a15dc1ad04d9) (w 0x141c15d886309a2 0x232c4698495096a 0x66c0f18c551096 0x3d425a8495043e))) (q (q (w 0xc2ba8b170512 0x1eaa07ac2110152 0xc1b583671e42 0x2fd405485150a26) (w 0x2c5c10880f50682 0x3b4400f8c7a843f 0x110c4f0815f0fc6 0x3d245fa821f087e)) (q (w 0x3d428985150682 0x2a421181e3162e 0x20400182110336 0xd9c7fa83a08007) (w 0x33b4220843f01a6 0x8e40f8401f8846 0xe1439b82bd0efe 0x2062b6893b0b5e)))) (q (q (q (w 0x8e41348f810579 0x3fd440b80810c7e 0x1a4c6768441018a 0x2062b680030846) (w 0x37406a83851465 0x2f342208a6708ba 0x180414940a98846 0x78e5d589e681eb)) (q (w 0x7c60e885f11a41 0x17c40e686190b39 0x255c34c8704843f 0x2e2a11cc10306aa) (w 0xd5c6ae42899992 0xb6e2d387d88527 0xf1c3138d7f1715 0xb544af86e30396))) (q (q (w 0x223a1eec6c11ada 0x2e8c00f85ff19ae 0x3edc44a8843111a 0xb044bf8708803f) (w 0x3cc4519457b8d32 0x15f60698bc30252 0xd8c51980f318a5 0x1e2a306c33f17ea)) (q (w 0x15ec16746b98662 0x1e32368c6a30e4e 0x28cc1238e11056e 0x1b4419c8bf506c6) (w 0x151478883a10c1a 0x143429f8507075a 0x1b46211843f0a12 0x7a369d0311089))))))) (q (q (q (q (q (q (w 0x1b4c1fb86d11bd6 0xb540f881c10396 0xd94284850d0a0e 0x24ac211843f0042) (w 0x14fc3518fb70e4e 0x1ae619586b8803f 0x183435c857d10a9 0x151478887c1110a)) (q (w 0x84284850d075a 0xbe43698423087e 0x7e00f8fb71256 0x21c42bec60d0d71) (w 0x1ae445346d19102 0x8444286b98c1a 0x3c443e08b850da7 0x142428683ad0a8a))) (q (q (w 0x7c211843f1256 0x3c2448d128e73 0x209c70580fb0202 0x37c1ae8bf48913) (w 0x68c0108f110eaa 0x1d161b3889e8e7f 0x1d260e780830065 0x7c43a2873f206d)) (q (w 0x153c0cc81ab0912 0xc22a843b0e72 0x24ac211843f06ca 0x46c29f86a30e4e) (w 0xd7448f4489803e 0x1d667688739963e 0x3c443e0873f0da1 0x1b4601085090a1a)))) (q (q (q (w 0x68c1ae8ed1123d 0x1b441d68b1f0a9e 0xbec4c588810da3 0x108c21f8021060a) (w 0x7c24487618236 0x21c200fc92b0006 0x22047db82390da2 0x8428380030336)) (q (w 0x7c4958423087e 0x1cec01d845c803f 0x6a40698f970252 0x1cfc2be419b8846) (w 0x66c42a88430473 0x143478883a10f82 0x108c21f80210a12 0x40c46b5884c8913))) (q (q (w 0x1222368c367075a 0x108c21f86d1136a 0x10fa368c01f1256 0x1b4e49584230da6) (w 0x4040398749001d 0x3b043f0882901f6 0x1b4c0cc81a30356 0x14fc35184550876)) (q (w 0x1b4e211843f06ca 0x108c21f80210d71 0x1f04369873f1256 0x10fc284850d1e22) (w 0x46c00f892b0846 0x35ac44646b98da2 0x1b4c39c88a68da7 0x153c0cc8ec101ca))))) (q (q (q (q (w 0x10ec35c8367075a 0x10fc29f86a308aa 0x2e14368801f0846 0x68c3ac401f8da2) (w 0x40c42a788551086 0xc3b08489075a 0x24ac211843f0042 0xbe47db4489803e)) (q (w 0xeb41d046b985f6 0x10fc01090310336 0x8e2368c92b0846 0x14242868f110f82) (w 0x35ac46e42398042 0x10fc3b0823906ce 0x23c442b88830846 0x24ac0018489112e))) (q (q (w 0x8e628685090da2 0x3540548c4f209d 0x378c0d688e510de 0x37b408188dd1d82) (w 0x3a9400f888310ae 0x115421d82bf0d72 0x24ac29f80030d46 0x14243688423087e)) (q (w 0x7e11c82d70a1a 0x2214054ca911089 0x108c00f8eaf07aa 0x1c545c3888e8473) (w 0x1b4c50680f50102 0x72c0e8888b1086 0x3b82040cfb705aa 0xcac7988ebb1dd2)))) (q (q (q (w 0x1226211845d0662 0xb940218bd71dc1 0x1226244812906ba 0x3b4422e884501a6) (w 0x3e4419883330102 0x10fc010801f0a0e 0x12741cf892b0846 0x21ca040c8a70472)) (q (w 0xccc76842398006 0x10fc01083d508ba 0xb923a4c92b0846 0x1d440218735067e) (w 0x1f2a3acc0df1d7e 0xcfc2bc85a90f1a 0x3145fa8eb70d26 0x3b4422e87590ec3))) (q (q (w 0x12747c883310666 0xcac44287491d5e 0x108c21f8021003e 0x229c3a4c11b1256) (w 0x1fc42be40818102 0x3b4428c87390fda 0xe741cd80210666 0x229c2bec423087e)) (q (w 0x108c21f83670da6 0x22042be88708da7 0xcc424446d38da6 0x34c54880ef07aa) (w 0x23c444b874910ae 0x7c00186d30102 0x24ac211843f0042 0x108c1ea80a88103)))))) (q (q (q (q (q (w 0x1d8424487588da7 0xcc41998ed108ba 0x1b4c757849d1f22 0x10fc010801f110a) (w 0x1226195892b0846 0x20424483050471 0x2042be88848103 0x36d200fc92b003e)) (q (w 0x7c45340818bce 0xcfc2d481f2803f 0x122622b82e105c6 0x7c24ec6b91369) (w 0x15f647e800e803f 0xafc4ab8113021a 0x143428486d08da7 0x10c4878b068da3))) (q (q (w 0x1c3c18947399dc2 0x36400f86c1113a 0x211436884230882 0x69441243139152) (w 0x17c430a859c8da3 0x1ce67fa87388e93 0x122419d86bf0d25 0x140628bf508ba)) (q (w 0x25f2062c0df1da2 0x384434782b71e9a 0x68c06a860d209e 0x1b3c0018871018a) (w 0x1f044958021003e 0x1dec3aa85090a1a 0x108c21f83671e22 0xb3a244c3130236)))) (q (q (q (w 0x18368278e11056a 0x1b3c00180c501aa 0x1f044958021003e 0x1dec3aa85090a1a) (w 0x108c21f83671e22 0x225a35fc3130236 0x122418286bf206e 0x10c82744898626)) (q (w 0x19a41af8bf505ca 0x78c2a2873f076a 0x3b446e2845d10fe 0x1434189811b003e) (w 0x108c21f80210a12 0xc43d88831256 0x153c1d689e683c7 0xc43881e30346))) (q (q (w 0x10fc01085090a1a 0x78e244892b0846 0x235a2a2cd6d1119 0x7c43a246bf9ada) (w 0x153c1af86690d7e 0x2fd44f383ad076a 0x10fc010830506ca 0x46c30684231256)) (q (w 0xc144958423087e 0x142424481e30a8a 0x23320f1c3130a1a 0x1c3c1ee435f8fa2) (w 0x141c4548305113a 0xc4c11c81e3003e 0x78e1ab8d5e803f 0x7a189c6230dc1))))) (q (q (q (q (w 0x6c42b2401f893a 0x21c04486268913 0x3b2a24ec1750dca 0xa34320454586ae) (w 0x78c5c5460d8cc6 0x6b40da88628d7f 0x6b40d988248e7f 0x1d56567816e8e8b)) (q (w 0x21140cdc0db0335 0x1d6600f850d1976 0x40400780110189 0x6b43b0cec101f6) (w 0x1154440886d112a 0x21623b9c11b0d46 0x371c434477d835a 0x1b040d687451c5e))) (q (q (w 0x3c1ab8da68f57 0x209c0088241013e 0x38bc062814d0296 0x35b4311887f10e2) (w 0x9b45f586e502de 0x141c3d586c10236 0x1ed6008800e818b 0x31442d876110b1)) (q (w 0x1d6408d87730f56 0x1a8c21184550876 0x14fc25a85070006 0x12543e084c7098a) (w 0x32ec3ad87810986 0x2152062c50d003e 0xb6c16f47599f9e 0x198c15b833b0c82)))) (q (q (q (w 0xa3414b85ff0f1a 0x210c5bc89730dca 0x108c3ac86c11f9e 0x150c2a084c5096a) (w 0x14343e088151976 0xb6e00f84c3092a 0x3b0407d81010af9 0x21b418281ad0eb3)) (q (w 0x25ec14147619102 0xd5c04f82b70676 0xa34413878d0c5a 0xa5c3318241050a) (w 0x21fc0a689731c5e 0x17fc7808d6d10e2 0x2fac372816f04da 0x1d623b9c6c1035a))) (q (q (w 0x1dcc42c83050f56 0x141c29f84c50ec2 0x32ec21d84550d46 0x12d42a085430a1a) (w 0xb6c001801f098e 0x37ac7db40c5818a 0x31606282d70ade 0xb6e42d8a91107d)) (q (w 0x15be007808d0751 0x23c12083571679 0x52c0a7856f0752 0x6c40b78175029a) (w 0x2a41e685071116 0xf546fc80e505b6 0x125425a84231d5e 0x3eaa054c01f099e))))))))) (q (q (q (q (q (q (q (q (w 0x1fec7fa88e90c1a 0x6c43f787f51afa 0x141c35184550a32 0x21b44688855096a) (w 0x12543f183af076e 0xecc22180db01a6 0x215454b83d50fc6 0x108c21d80a9112a)) (q (w 0x2a5a054c01f092a 0x134444a88550fba 0x7c24a80a909a6 0xf441ed8c2e8153) (w 0x2fac75786df1122 0x3f9c44584d10e1e 0x12d405486c1092a 0x3fd432042db803e))) (q (q (w 0x1fec13280db01a6 0x1fd43318fab0886 0x14641d783b30fde 0x2a5c2ff83d50fc6) (w 0x1b8c37786e5048a 0x125425a842302ae 0x1b0436780c5003e 0x36c0698738875f)) (q (w 0x14641d987f50886 0x3bc38783d50fc6 0x108c3778863152e 0x1b04367801f092a) (w 0x214461786de8adf 0x2a5c4258beb0e1e 0x3abc1ea83d107b6 0xb6c1d7856f09a2)))) (q (q (q (w 0x1b0400f8495096a 0x9b2054c0c50152 0x229c439885d1ada 0x12d40018eaf099e) (w 0x31439f801f092a 0x3b0443c42db8152 0x3c0a580a6875f 0x4e4038807300d6)) (q (w 0xf3439f8239060a 0x141c1ea8df901ca 0x2a406282db10ba 0x23344b88662814f) (w 0xf444688beb0d82 0x252c45340a987b6 0x134475780a905b7 0x125425a80a709a6))) (q (q (w 0x162a053c0c5003e 0x74404040a98c02 0x15be35c86d28103 0x3140018879014e) (w 0x72c0e790568c1b 0x3abc1ea8df88ddf 0x133c24a895701ca 0x31415f86b9003e)) (q (w 0x252c44040c5814e 0x1834062856f0006 0x7e053801f096a 0x3fca053c09f016d) (w 0x278a062c0cb01de 0x32e0ba816f010e 0x15be1a8834b0481 0x110a00fc01f1151))))) (q (q (q (q (w 0x3e4c397460d8766 0x11642a580210082 0x240449580c3087e 0x1b4c421472f8846) (w 0x3e5c80384428da7 0x1b4a0cdc4230336 0x1b4e7db88430d72 0x66c2a683cf1975)) (q (w 0x240422c86d30352 0x66e00f84230e5e 0x1b4e21188f30881 0x66c397cfa71089) (w 0x186c370419b803e 0x6b476047398d82 0x1154440886d0eb3 0x14ec1d4476181ca))) (q (q (w 0x209c04f8eb30ee7 0x53c1208e2f06ae 0x3c0443f814d0296 0x1b94386816f0c42) (w 0x21643be86e30576 0x1a8c3ac42bb8d82 0x14fc3b082bb0a7e 0xc26284c70d46)) (q (w 0x39408d86d3096a 0x11540cd801f1202 0x14cc3b9477d8876 0x209403981408ee7) (w 0x2fac4348e2f0e8a 0x1b0415d877d060a 0x1a8c22a843b0ec2 0x2404072853f0006)))) (q (q (q (w 0x1b4c26384c5096a 0x50600f819b0236 0x210a0cdc1ab1459 0x258444242bb95d2) (w 0x1b4e00f890101ca 0x1cbc36986b91109 0xccc69346b9803e 0x1b4e211811b0882)) (q (w 0x10ec43c875910c5 0x3a3b0c6a308aa 0x1ac3aa477d894e 0x12d442e80e50272) (w 0x134c39f823909a6 0x1eae14289868eab 0x1d543ddc30510e5 0x1b4e36989010006))) (q (q (w 0xc1415f86ef0599 0xd7c39c87728ddf 0x2972122c245119a 0x206c19f833b065e) (w 0x28cc0cc8831048a 0x1d8401083af1c86 0x3c40798441087e 0x240407286ef1116)) (q (w 0x115421d887911a2 0x91600186a30846 0xc14387852d07b9 0xc1228873114e) (w 0x7c0a086b90da6 0xd7e25a8bea848b 0x1ae436982db1139 0x91425a801f0282)))))) (q (q (q (q (q (w 0x5067e688a6803f 0x17ac32182a90cf9 0x7e00f88a8848b 0xd8a16dc2bf1bc5) (w 0x9021d7c33f051a 0x1a743ff46b9966a 0x99c0f946d39bc6 0x1d5675b8bf50ddf)) (q (w 0x3bac7cb83cf0741 0x47406d854d17f6 0x7f43b847618a1e 0x1f4619382408ee3) (w 0x1f7603581010271 0x1dfc3f0c7bd0711 0x9a402187e383e6 0x117476f82e50b56))) (q (q (w 0x7c1a085150846 0x9a43f147ed8006 0x1bdc50a83d70b56 0x116402080030682) (w 0xe00f89010846 0x1f8e06980db0e75 0x1dc63b889e51329 0x8e43f7cdeb1109)) (q (w 0x1fb407788448ff7 0x18dc37947ff8ff6 0x1ac3be885c9013 0x10fc39f84b50272) (w 0xc14211802101ba 0x35b444f477d8022 0x275c21f8367104b 0x1df439d8ed10742)))) (q (q (q (w 0x1df607980e50846 0x2092440c7dd001d 0xecc1d0873b06d6 0x108c3be892b0886) (w 0xd045fa82390a1e 0x1ffc3fd87ed01e6 0x7e00f85130a2a 0x36d211ccded1109)) (q (w 0xc3fd477d83a2 0x1a1c37a4003803e 0x1fb67d98b6e803f 0x1c6c3fdc40b0ac9) (w 0x15bc51c82408fff 0x258631b866491e7 0x416a369c5eb0da5 0x25c668385f10c2a))) (q (q (w 0x17124bdc06b001d 0x170a4bfc5ed1c8e 0x17cc71e49d79626 0x16746d9803293c3) (w 0x28b600188a493c7 0x2b3e43180d91095 0x108c480876108b1 0x2ba670781928ec3)) (q (w 0x8ca575c70b1291 0x90c4be4b0f9e32 0x2cd62f686aa962f 0x240259ec1cd151d) (w 0x191c2e14b798a1e 0xea429587fe9743 0x2ff6361861b17af 0x165a5ffc71b1a0d))))) (q (q (q (q (w 0x902605c6150be2 0x9c40ca4c458c46 0x323e547824098d3 0x323a66bc3c106f5) (w 0x8d41378df51686 0x347c5294c8f8462 0x121c0dd8d5505a2 0x17d438e86b094a7)) (q (w 0x1ad426986d69a03 0x15d4454885d147a 0x229c2438d011a1a 0x1f748254a5394a6) (w 0x121c52981cf036a 0x29a45644a53945a 0x20ac0d5854a94d3 0x143c5bc80e51b16))) (q (q (w 0x3406529889d098a 0x28f44f484c51591 0x22a444e8e371146 0x28b468082d50382) (w 0x30da4f4ca530aea 0x25ea529c2d50382 0xb047534d0180e2 0x27a44534d218482)) (q (w 0x29642cb4825904a 0x2966262844093d3 0x228c45083411a35 0x221444e8d278a1e) (w 0x9d403582329aab 0x7ec34e85c312fe 0x2e9a4bfcd211d4e 0x22a45d3c41f0c4e)))) (q (q (q (w 0x340c16a81cb1aaa 0x37ac51688251d0a 0x17b40e5897e9a43 0xb5422a8d2112ff) (w 0x7446474d21945a 0xacc680cd01191f 0x28b469085f31aab 0x18bc6c84825904a)) (q (w 0x229c7b388a29a43 0xa841164d5d9142 0x694415422d83f6 0x2bde2fa8af69abf) (w 0x22a26b5c33905c1 0x3bc5bc4d6d9c7a 0x22146ae88a89afb 0x369e54489609abb))) (q (q (w 0x3b826dac7e30741 0xb945488dcd8086 0x2a421e8ba29beb 0x49c8098a90887b) (w 0x110c1b580ef024a 0x10f436b90410e86 0x108c35a8a010a2a 0x353c450443d8422)) (q (w 0x10f44548e3d0bda 0x211445388a3147a 0x20945168deb110a 0x2bdc44f82d50382) (w 0xd045c9443d945a 0x38dc61b88a29727 0x22740778b791152 0x37ac4428845114e))))))) (q (q (q (q (q (q (w 0x10f416a81c1145a 0x360221ec89f104a 0x2e8e06c885d165e 0x353a61bc19d1225) (w 0xb342ff8e0b8382 0xa446c086990dce 0x30dc38c853f10ba 0x2e8c38c8b351142)) (q (w 0x30de4428e851146 0x377471bcb791151 0x3bc61b848b113a 0x115421d8885108a) (w 0x10f44128a2d1bd6 0x296c2cb443d913e 0x15c43be8b350f52 0x35723bec1d10be6))) (q (q (w 0x10ec3be89e115ee 0x1abc4cd848b0e32 0x115421d843d0be6 0x10f64128a2d1bd6) (w 0x266a3bec25f0481 0xd0c47f47a98e16 0xb541608962904b 0x3cc40944963859e)) (q (w 0x14341c1845e93c3 0x2bde1c08a9094b7 0x2cd631981ed0b5d 0xea261bc6071e49) (w 0x28b26aec4df09de 0x24221ec43d060e 0x6746c44091881a 0x19a41e98664945b)))) (q (q (q (w 0x390e32a87089b13 0x276a723c7130d51 0x33145c54e7b86f6 0xacc2f88d00998b) (w 0x3a9e3278e7e9d4b 0x13f21eec30507b9 0x2c3a757c3c70946 0xb1448883ed19aa)) (q (w 0x1b4e0ff8de30da6 0x171a4b0c28d12c1 0xce47914b0f8c5a 0x65470787089bc7) (w 0x3afe7b388a09d77 0x240417183d51b99 0x2b4a6e6c42308ba 0x2c340074ad38356))) (q (q (w 0x3b0e137820e9d83 0x22a2765c2350462 0x10e46a94ee99586 0x133c25e897c9df7) (w 0x3c862f986ae9e03 0x28e269dc3651a75 0xd4417b4a39869e 0x3cee2058f189e4b)) (q (w 0x20fa7a5c4110ad1 0x14b46d24f4d8362 0x3e060a7816c9b4b 0x3aaa4dfc355137d) (w 0xe045874eab870a 0x206e0d5881a961f 0x110c220836b1efd 0xfe42a64f7f8846))))) (q (q (q (q (w 0x3e661cb85c89f27 0x257a11dc33b0475 0x10441d44fab8c46 0x22127dbc40b1f5f) (w 0xa5c77c43018602 0x3efe19e83431f7b 0x15927e7c00906f5 0xd621f5c3eb07c6)) (q (w 0x3f4632983f107e6 0x3f6622d80e5028d 0x1b0438183f11769 0x36142c787629fbf) (w 0x391461c476385aa 0x29260d38a489fc7 0xe82710c1a71c41 0x3eac5c54fe58a26))) (q (q (w 0x28925c5cbb506ae 0x13c2e24bb5971a 0x21e42ee88c89f57 0x34465a38d109fdb) (w 0x170a7facb8310e5 0x177442650078ca2 0x3abe757895ea013 0x403643e85df11bd)) (q (w 0x2ce425a869513f9 0x17124fec61512f2 0x174c46a49d793ae 0x187412248d591ae) (w 0x90452a9006848b 0x401e323824094ab 0x1b9c809c61d0481 0x1b8c34a86c5190a)))) (q (q (q (w 0x40661a78240a02b 0x90280dc2a515dd 0x192c7044a87950e 0x31962e88c64a04b) (w 0x218a813c1ab00c5 0x77c5875029833a 0x25361a7894ca05b 0x1a543628c850481)) (q (w 0x165c7448a62a05f 0x1c5c59c86950b2a 0x652531c5ef0c2a 0x178c69850318ade) (w 0x407680e86e29a63 0x4aa81ac3fb0a99 0x217281cc061034a 0x1b14622503d9ab6))) (q (q (w 0x1b041ef892a988b 0x15bc543492b9152 0x24aa543c6e50c46 0x13e436f492b92ea) (w 0x1f7c2b149758c42 0x410e02089ec8fbf 0x4a2822c5070ded 0x143c3b0504980b6)) (q (w 0x413e0048fe2a097 0x31163718c450dcd 0x2a52828c2051e49 0x193c48d50578c9e) (w 0x3342578438a0b3 0xb144fc8327019b 0xc9e1c885c4858b 0x29405182811f31)))))) (q (q (q (q (q (w 0x27e60178c0e895f 0x3c5a607c52f1d61 0x11e47834eb1857e 0x3c5615f8f149e0f) (w 0x2c2a16dc2f905b5 0x1c6c7324b0b8e1e 0x1f9e0db87e69ccb 0x371a78bc1b11ee5)) (q (w 0x9246434f738a72 0x3e662e98b54990f 0x1ce2794c5d71e51 0xc1475247398e1a) (w 0x3f463278fd09d4b 0x5ba257c279095d 0x7b474d505b835a 0x1d5600287549d37))) (q (q (w 0x1b4a830c3450fa5 0xf446a446d38bd6 0x418e18382d49a93 0x336275acba51d69) (w 0x11442c98d590012 0xb3c34c86e50d3e 0x2bd26acc2d509ee 0x35d460f4af58e32)) (q (w 0x35d601d8ff0983f 0x3d25a0c47d1681 0x266445440f58bb2 0xd4c1aa8d429fe3) (w 0xd4e15f82fd0e16 0x2e2a144c7730511 0xd3c55150658a0e 0x2e2e2968b8aa0cf)))) (q (q (q (w 0x41ae17e848b0d59 0x3b92837c56f1519 0x20ac2838565077a 0x6c43738e711202) (w 0xd0442e829109ca 0x3bc5bc889d0e32 0x2282516c885145a 0x274e1848de513a6)) (q (w 0x345a738c2990441 0xc2444289d3128a 0x24ac3e28a2d108a 0x20ac47b813893a7) (w 0x206c0728981035a 0x340c44e8b79207a 0x28b442283090682 0x1f1444289d31146))) (q (q (w 0xbba495c8731256 0x172c21e49d38ade 0x1b9c3629012945b 0x393c4424d178dc6) (w 0x393e51684550876 0x1c641804ee58236 0x1672180ca2d1dca 0x1ea44544ee586f6)) (q (w 0xc0482f5013945a 0x404c49543019256 0x227438c899aa027 0x41c651680ef16f2) (w 0x3a1445085cd1145 0x115444f82d512fe 0x21146aa843d060e 0x404c8388307145a))))) (q (q (q (q (w 0x3932180c92b0602 0x1a6417b492b8616 0xc0618088a49aab 0x23ca726c2510cc9) (w 0x18f25a4c56f1692 0x419c715463d9c36 0x386e38686c10f0e 0x8724cec99d12bd)) (q (w 0x28d432050138baa 0x41ce0a78190a0e3 0x41d60d181a9107d 0x4a283bd04b112d) (w 0x2f142a7507981de 0x16c83c507b9976 0x142483d50798fc6 0x41e483dc9010a1a))) (q (q (w 0x4a283cc0ef0352 0x38da83ec061034a 0x1f14422907701de 0x26d271bc301113a) (w 0x2c8283bce370606 0x377c44f836b0b96 0x1c5c08d81571e1e 0x40f407983091a66)) (q (w 0x3452590cb79110a 0x4e40088d339302 0x356c41587451e1e 0xc2408d88a31036) (w 0xd0448080f301ca 0x22a459088850a1e 0xc0471b9077113a 0x35fc5e94b21914a)))) (q (q (q (w 0x29e44224e37991a 0x2ec281ece3714f3 0x2b4c1fb8829035e 0x22441d481a90a9e) (w 0x95412d87c51086 0x257c20f8ba7096a 0x1c2c36084e50dc6 0x2ec43e282ba9763)) (q (w 0x141c7ea89d49763 0x211438581a90a96 0x12d424586a90bf2 0x115427286e3083e) (w 0x40f438586c10876 0x153c2498bc49fab 0x1b0420f86e309fa 0x3740d1873b0e16))) (q (q (w 0x3cc1ef883f10a2 0x1b0421d80c301de 0x41e443450778e16 0x79c487507981b2) (w 0x41ec283873b18f2 0x37406a81a30a96 0x1b041ef883f10a2 0x3f5483b90790e16)) (q (w 0x282206ed03d1762 0xf7e385843b0bde 0xea414d89871fbd 0x1b044ba84e51122) (w 0x1f1442181a90e16 0x261e385906a92eb 0x25d618089750575 0x1cbc504c70b20c9)))))))) (q (q (q (q (q (q (w 0x3741ef898712ea 0x2c84180843b08aa 0xf7e6bf8aa281bb 0xc245df870b0d82) (w 0x257c12c82d48e5f 0x1e1e2fc87870482 0x1c2c3558bbf0e5e 0xc2435587630612)) (q (w 0x21cc590870b01ba 0x1b8c5d7895e81bb 0x374452472f8d82 0x14ec1ab8e4281bb) (w 0x25d6036813a8ec7 0xf7a4c3ce37159d 0x1b044c38309177e 0xad46b543df8e16))) (q (q (w 0x107c1d482d31fbe 0x2b3c07784e50e5e 0x1f14445870b1096 0x1aac5df87868e5f) (w 0xc041ef872f0612 0x2c8406e88cf0e16 0xd4c2f28ada87bf 0x193c23143538e16)) (q (w 0x116a397c5710bca 0x108c42580ef1412 0x250c6ee47879116 0xf7c1a987870612) (w 0x37659080dd119e 0xd4e2788e831901 0xc2468143df8e32 0x261e15b8a5c8f0f)))) (q (q (q (w 0xc041ef878714f1 0x10342b243df81ba 0x5d404885649413 0x18841d481b10a56) (w 0x320437381d703b6 0x29e438c84f109ca 0x1e1c1ef80dd0602 0x2ed4769409181ba)) (q (w 0x1c6c2788e5102ea 0x24445240dd86a6 0xd4e63483588123 0x37d2138c2710e0d) (w 0x2fd421180db01de 0x1e1e38b8d8e87bf 0x242551ca2d1fe1 0x35f45514acf9c9e))) (q (q (w 0xc1c5678845113a 0x25fc8314aa38122 0x377c45185cd1142 0x28b46e0843d113e) (w 0x2a8c048830708aa 0x2e8c495884492ff 0x1c641838301145a 0x219a048c09112fe)) (q (w 0x2292180c84f01b2 0x1ff443940918122 0x21e42eb88ca9257 0x28b6804884092ff) (w 0x2a8e2e985d710fd 0x2b3e048892b0005 0x27b450a902d0ded 0x12d421f4b218a1e))))) (q (q (q (q (w 0x36b25d1c6150dca 0x2c825d7c83716b2 0x1c344544bb18682 0x172c21189fd176b) (w 0x2efe56780910006 0x116c02084d71e3d 0x143c4f68a710986 0x108c21f84b50b3e)) (q (w 0x18542b8859506ca 0x24400185cb159e 0xc73a8bbf113a 0x1c6c4fe44d78122) (w 0x172c2118acf09ae 0xf7a26bc0910006 0x3bc7f983df8a2a 0x135c7fa49fd9f4e))) (q (q (w 0xd3226bc0910006 0x9163868e2b048a 0x3354120861d1031 0x1c347158d7f069e) (w 0x239240cc4d71152 0x2282567c8dd0b9e 0x25a44654bbf8b9e 0xbdc19c86f692d3)) (q (w 0x17142e3869d0c5a 0x27b422d838101ca 0xbfc3694c698a1e 0x2e8e1b28ba28da7) (w 0xea22d0c5a108b1 0x340e26e84ed1616 0xea26b5c2451151 0x1ce470483f10956)))) (q (q (q (w 0x3a7c646870d186a 0xafc6b58573159e 0x14347988ee08e73 0x3e9c0778a910252) (w 0x108c06980db0352 0xeb42e78d229ad7 0x4a42a7803b1ad6 0x34c0d480ef1522)) (q (w 0x110421f80210006 0x173c4274d6b8846 0x141c1ee4d7f909a 0x192c34183f70a92) (w 0x35fc18289630546 0x25a4778835f1ad6 0x1ce440c8acf0e1a 0x135c04880030b96))) (q (q (w 0x172c2118c6886bf 0x135c0ff80910006 0x22121eec35f113a 0xc2e584231762) (w 0xf7c7d347398122 0xf7439c889c87bf 0xf3c7bf43dd86be 0x4ac4f6854d1aea)) (q (w 0x4942a580e90986 0x143c21181a9133e 0x20666f584d68e73 0x356c2d1875910cd) (w 0x28546bf80e513da 0x3bc41a08d7d16f2 0xf744b4850f1032 0x108c21d845506be)))))) (q (q (q (q (q (w 0x135c04880030d46 0x1d2434a8ba286bf 0x108c1af81d11816 0x2efc44f435f89ae) (w 0x3c0c57b888487bb 0x26142e5823f0c8e 0x206426b80030e93 0x108c22084b51cc6)) (q (w 0x21141af871b0122 0x1c6c70b88a88eb3 0xaec1a083de92d3 0x398c3a443df89e2) (w 0x167c38d842307be 0x206400184d712d2 0x21141af87590122 0xf7e048800307ba))) (q (q (w 0x37dc7818f3b0d05 0x8f411f82a30c8e 0xf7c18283dd12c6 0x24400185cb08aa) (w 0xf7e1af871b09ae 0x302c3a4c6951671 0xd7c38d83df03a2 0x246446a435f89ae)) (q (w 0x1d6634a86e287bf 0xd7c04888210005 0xd7e1af88a29033 0xd7c46ac5d31141) (w 0x235646a88a286bf 0x135c40c8fa50101 0x25a615a82d29233 0x34c07780db1b9a)))) (q (q (q (w 0x206411c81d10b3e 0x2466422891909ae 0x246415983051a01 0x135c04880030b96) (w 0x244001835f1032 0xd7e07481248123 0x116226bc4331575 0x1ef43e08e13092e)) (q (w 0x125c076845a9033 0x37fa24bc7c11032 0xe40fa49198e32 0x88c3c1877903eb) (w 0x241c1eb8f509577 0x116c22f8e1d0852 0x2b3e2878c8b1dd6 0x407a57bc2050481))) (q (q (w 0x31725bcc5ff0cba 0x1c344694ba3850e 0x13a462a4bb18e36 0x315604888989817) (w 0x2e2680c209001d 0x356e0a781851dce 0x14ac6bac0a10329 0x6541f280be9b5b)) (q (w 0xdcc2cd43e58142 0x7fc7244df58c42 0x15c40e98aac9bef 0x171c4888a929c13) (w 0x241c37883390c5a 0x2a4e2878c690d12 0x1b92634c4e92029 0x6c46ad4cd999b2))))) (q (q (q (w 0x3ea41b14d5b8106 0x1e2a709c329065e 0x128270bc329065e 0x128628984290d76) (w 0x40aa721c3b906f9 0xd846e94e4980d2 0x18b47968f429ba7 0x3bc7dc80ef1dbe)) (q (w 0x37bc8168e1c9c9f 0x287e28780ef143e 0x2c8628789071641 0x3992741c1fb1a2d) (w 0x170c32283a919aa 0x17ac34a86c50d86 0x32b47974e658dc6 0x1e8434a86990d66))) (w 0x13a473247a18d66 0xdcc1d44cad9d06 0x2a4e0ff8a929ccb 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,66527433515093),(3,1026874047126118425),(5,125358822826131),(15,69825632911422),(19,66498889792906709446082693),(34,8191327264454791602311),(60,92369178460297),(61,131953274978448),(64,127008962543785),(72,16979255381),(78,981896878684758151),(83,6494042131851214160008),(84,4612194982366663966756),(86,5476443726140886613743508215889926),(89,12282265753),(90,8892262985418631422092),(98,3210116305033042796564),(100,414377896640176147),(101,990887586271830161),(102,117661972979867),(110,9335079445718407315613),(112,45860232044246732645389413004053938180),(113,1085494518219399313),(122,6788964835606573916252),(126,100615582834820),(131,7969822202791223042183),(160,140202833535100),(163,455617248347862551842549194846),(168,990894732896002188),(172,8154420226473410658320),(173,34088081924117),(174,104465886814358),(176,74961813522288908124266648),(180,9187550532977523703905),(190,122610311733388),(191,7674638251220450508936),(193,1004423673720004748),(195,563003285842878496),(205,62128917299217),(241,9445881505701805949078),(245,30226540096645993136242764),(248,1085493417432514729),(250,10847144912193109417993),(251,828762948495548566),(267,563003284902903825),(269,1157563658807279743),(271,1085493417432424617),(278,70126220762169095992148113),(284,15369314358),(285,222105577119788),(290,9408979020804250853545),(294,1315111021287088132),(305,1253430),(310,9408979013656686887069),(312,9445881514501053227183),(313,8412706206641659576477),(318,68010157747887788702957702),(324,9445881521099398283436),(328,139103052759068),(329,1153061708514443439),(330,277325772619590373231051546670),(344,131956429430928),(345,125905424031891),(349,6715317487940734992405),(350,2140065534968940511236),(354,75566202618122521378513079),(364,563003834994483255),(365,127005875314838),(371,972895731106103391),(384,8486204919017993052181),(393,1153060609606852781),(395,2324532975707915386898),(396,30829748429675369062522886),(397,441397847418920998),(401,124258908332187),(402,633902377916805766566206816407),(403,8560329705973861367943),(422,140200551833772),(425,76774980719650129333895310),(428,76774980719648480066453646),(431,391830761445163027),(436,382851053470777349),(453,6612337908430164117279736797970438),(464,224306412503116),(471,62126098341920),(479,594278926303732231058777817224),(492,38387453479846891496267846),(494,126459139006569),(495,1080990369707925609),(496,8265136760400524206236),(498,62568921720526574835605640),(501,9445746396615621009568),(526,495452590638030889),(527,140204713124045),(534,14351972260597132320786),(542,92915712581717),(560,69825297104947),(561,9408961004756541432034),(562,53327991848968),(564,192970331111500),(580,9445746397716005126301),(587,8214628457660128986473914811645977),(590,626473226597592430475019002001),(592,572007736318550042),(595,120957017759891),(598,9371954918370892693659),(599,1040455773099253903),(619,959364587702108307),(626,140754468692125),(639,1135030266232471708),(640,16845832356),(642,33853944789819433645621292),(653,12913288357382778961998),(674,1148555359436914863),(688,88255422205017766615908356),(695,12819292332),(701,9408924967160610447532),(702,101166412349574),(707,3837377684775725506565),(712,128106796458149),(720,4095650118955552137298),(729,468400752277250055),(730,131407277514886),(733,14429642884),(734,62870636653085369849487502),(774,418881500093194260),(776,901257829432703996034072281156),(798,12064675088394053337134),(806,77380144848956864486310063),(825,4612194982366664065072),(860,990887587077161117),(863,9445881505701604622486),(872,702640708921819161),(873,72846303991414398502772886),(887,10847144917140509089798),(916,213856219611140),(917,436895898602283028),(918,216055242866692),(919,1148554809681158351),(920,8560118009300698333224),(921,113263389155483),(922,213858904293420),(923,222652312633348),(924,4685909891720541315092),(925,224851335888900),(926,115459056910483),(927,88520954478620),(929,3252489),(930,88520953921552),(931,3350793),(932,1153060609002873059),(933,3350797),(934,3318031),(935,3350799),(937,247720521641435143),(938,10847144930335655264275),(939,1008875592206434328),(940,140754468757724),(941,3350805),(943,3252503),(944,38386973864500975383027733),(945,140204511453359),(946,3350807),(947,3318043),(948,3350811),(950,5963285945831363328468749383966726),(951,3252517),(952,7010591510958125162628),(953,17114587340),(954,3350821),(955,2089311044680134223620899460161575),(957,3252519),(958,12483657775),(960,3350823),(961,216057927548972),(962,1787960941527588882),(963,1139547611097522392),(964,213861052039244),(965,222105241501740),(966,224854020571180),(969,216060075294796),(970,220458121805900),(972,8560329705973257527431),(973,1013422626838913164),(975,30829748465705265861550086),(976,75868618400830034323161175),(978,968378385771675814),(979,3350847),(980,1148557009912397993),(981,12819243040),(982,3219781),(983,3252549),(984,3318085),(986,9798991877),(988,3252551),(989,12416393256),(990,3318087),(992,222657145061452),(993,14757823148216879308818),(994,2039991),(995,15052948535398095282194),(996,218259904036963),(997,224307217989731),(1000,9224227818652189425818),(1001,69826370846779),(1002,3318097),(1004,53881573171255),(1005,222108194734179),(1006,828755250907390087),(1007,633902377437140877206640754848),(1008,1824013929413140486),(1009,1842018978516606982),(1010,1035923583082487951),(1011,1148550411231920273),(1012,76170591758970140204089500),(1014,1819524076835553324),(1015,1384502),(1016,3318111),(1017,4422080338314117699579800034803847),(1019,572024229395554336),(1020,3252585),(1021,77380144799411771899764896),(1022,125352446599209),(1023,76473450434700800018735264),(1024,77380144857964065217847501),(1026,140754468700371),(1027,3285357),(1028,572024230469156911),(1032,1153060607929024725),(1033,2109620692289712716710386317246500),(1036,8214628457660128986473914811645958),(1037,62128917037073),(1038,101167016517765),(1039,8855464076159304409142),(1040,131956697145449),(1042,69827377741871),(1088,6789163015433339682948),(1130,131956831363177),(1132,1117018059497611305),(1145,67102135280663800793243798),(1146,689131017068421254),(1147,84122438606985),(1148,12349448325),(1149,104465954168982),(1150,12349415557),(1151,69827377741886),(1152,51682885672982),(1153,67626139820100),(1154,563009333223923780),(1155,69825297276990),(1156,9408812373322977894598),(1157,3837386676579804168214),(1158,112713163579546),(1159,105007051751446),(1160,1071984270166614182),(1161,391843406298685460),(1162,4685981958661636407358),(1163,1080994216858394793),(1164,1139547610493493461),(1165,1153061708313116883),(1166,120960977666261),(1167,67624126308374),(1168,15101321420),(1169,423386197889835033),(1170,138003475005653),(1171,9445872506202152960213),(1172,9445881522748665798861),(1173,125355600846953),(1174,1148536666665402521),(1175,87971467518092),(1176,84122774159492),(1177,10268893316),(1178,707149264271319181),(1179,1035932930072174726),(1180,1148557009912430812),(1181,495453140528439366),(1182,136903761535060),(1183,119307280253012),(1184,119305065365528),(1185,119307280253024),(1186,119305065463832),(1187,4649007398023202455628),(1188,140754603188444),(1189,140204712927452),(1190,17114325164),(1191,119307280056404),(1192,1148557009912398040),(1193,4464621033075656753200),(1194,119307280056406),(1195,1148519072331612310),(1196,123709488251033),(1197,69826371108947),(1198,972895727079120967),(1199,140754603188460),(1200,572019282331631663),(1201,12349456553),(1202,69827176415287),(1203,1040449722765156487),(1204,1343539),(1205,722988418703537072615662600196),(1206,3172948079714691497988),(1207,828748653367836808),(1208,77380587593330983257538729),(1209,626473221911560921773664239648),(1210,7969714099905612619909),(1211,436895897662758937),(1212,1153060609002873052),(1213,761192459464155268),(1214,3320765255823988736044),(1215,8486511172590022500448),(1216,1507475),(1217,120960709206169),(1218,1153060607593136300),(1219,1783455692431409196),(1220,121510330744989),(1221,101715093667880),(1222,105015844151461),(1223,1153060609002676381),(1224,136903761535062),(1225,1139529467276443805),(1226,7010591510958125162646),(1227,120960574849188),(1228,1148557009912398008),(1229,140754200363177),(1230,1153061709319979213),(1231,47834460618772),(1232,1013428677844189334),(1233,69825498669118),(1234,67103352950426848959185046),(1235,1139534415481462938),(1236,77380587521269540660576461),(1237,139103053660317),(1238,9445881507353825247385),(1239,1153060609606819997),(1240,8191340745016902598798),(1241,572010484828921878),(1242,1507511),(1243,127007486173270),(1244,14967038078),(1245,118761551708365),(1246,981903480318476494),(1247,1148554806459515033),(1248,62126568054816),(1249,572019278774345760),(1250,53198639728292136364343429),(1251,136901613240344),(1252,69822679744544),(1253,69822679760934),(1254,77380144799411771899838671),(1255,628941247698974383220416757902),(1256,1017933926738911410),(1257,828762948696899750),(1258,1153061709319880926),(1259,76775645027646455489609894),(1260,2140029502323630850052),(1261,76171182117838041390874820),(1262,623994324093810174514053849224),(1263,906210496653181138927253831743),(1264,3209981184398831304711),(1265,623994323909329218578687262853),(1266,100615448477828),(1267,3689754181594427990020),(1268,70126147164364328347664516),(1269,12349530276),(1270,572010484829143110),(1271,139102919516317),(1272,12013912236),(1273,9335097462319832735908),(1274,4058752127206357917734),(1275,468429892288651341),(1276,108313439338637),(1277,1004420926618452022),(1278,314467601276627437511229497369),(1279,12349128836),(1280,69827377741879),(1281,7010591510958058078358),(1282,69827377856604),(1283,1139534965237235890),(1284,77379554490089513927573649),(1285,53332622934041),(1286,8855464076159572877366),(1287,633898146676441616215547707565),(1288,77078319244940828349309135),(1289,9445818464106941382829),(1290,572008833883758630),(1291,2039862),(1292,7674552683927042113669),(1293,833265998501306502),(1294,140204578291884),(1295,70126220505421030774726681),(1296,117112149426308),(1297,72845455256526777146785932),(1298,2056356),(1299,62870046267194771252543621),(1300,38387896282777701094899756),(1301,120411020517526),(1302,8412471985919958523928),(1303,130300517498972),(1304,116562259910788),(1305,218254266122244),(1306,201764276387884),(1307,1148538865957093533),(1308,9408839379524223475862),(1309,125350030385157),(1310,131956697178221),(1311,4685981954810124247065),(1312,31434100668023790842880008),(1313,1031445275444158597),(1314,999917328869679127),(1315,136903762026582),(1316,436871705521209361),(1317,563017029805252677),(1318,127005875298344),(1319,1507382),(1320,125358554259621),(1321,55615199897255308700688469),(1322,77077581330138582339649705),(1323,125906430910637),(1324,563003285440184340),(1325,463924093772226582),(1326,217707194990636),(1327,16711606436),(1328,563009333559468052),(1329,1139547611097506004),(1330,68726725247027),(1331,217709342736460),(1332,37783101313563761207640132),(1333,16711491718),(1334,9371909852130196578344),(1335,68726725247067),(1336,53332421550148),(1337,7674638254518985392264),(1338,819724958753431584),(1339,136903760986196),(1340,85772108210197),(1341,6789226075723525390368),(1342,139644487065687),(1343,1475820599486753849348),(1344,79172421296209),(1345,14967038156),(1346,990879889489010821),(1347,76473782494107423305220253),(1348,69827176046639),(1349,436900846605959197),(1350,136901949841558),(1351,9335097462319832473764),(1352,391858252256043033),(1353,70126220757662195010773079),(1354,1148555359906676919),(1355,391859901523484697),(1356,391851654179504150),(1357,117658214178902),(1358,1139532216055480524),(1359,108308070047826),(1360,468396903785209861),(1361,1080956277666685031),(1362,139103053717710),(1363,999917878962200726),(1364,4169464113549619372064),(1365,828758000223445126),(1366,8560320698775009263749),(1367,1126024165952250003),(1368,47833453846550),(1369,391851654179504153),(1370,13221953670),(1371,108313841909894),(1372,120960776315014),(1373,17282032894600845644896264636416188452),(1374,959367336481177747),(1375,140203706269883),(1376,4868332964280174423327107244474504),(1377,572025878663061559),(1378,1121523864859771033),(1379,120960977207453),(1380,563017031214735452),(1381,33854018585804027250196524),(1382,1121523864859648153),(1383,4685909891717789909014),(1384,113260906021007),(1385,62128917282833),(1386,136904768684185),(1387,136904768675993),(1388,1153058409375506585),(1389,140754200363191),(1390,8301953676907440742550),(1391,8560320698774472663204),(1392,1067415241476603952),(1393,118761685950660),(1394,9445818464106941358256),(1395,1121523864994226360),(1396,72544367756494956485935258),(1397,140204713124060),(1398,562997787881611289),(1399,7674638264415596716168),(1400,572024230469492830),(1401,562996688168656916),(1402,1139547610023633080),(1403,1040433780786299047),(1404,1121528813870391480),(1405,1121523316177813670),(1406,990887036516016273),(1407,8302007728900404797638),(1408,1013430327178879174),(1409,972895730301067411),(1410,79167588868105),(1411,1153061709118447806),(1412,495453140528439334),(1413,1148557009375469775),(1414,896317493198864519),(1415,1044962118283944007),(1416,42540407589477549259031706479166587036),(1417,1144046262788087982),(1418,38387490413869084560539692),(1419,6382978816356022435886),(1420,8781695141208258961583),(1421,572019281996062758),(1422,7969822200041236013189),(1423,563017029469773901),(1424,70126220505421030774784055),(1425,69827377872990),(1426,9445746394417134698656),(1427,77380144799408473029337248),(1428,77379554463061318959366301),(1429,77379554476576516559077533),(1430,1121523316177961144),(1431,2056376),(1432,1013431976379195542),(1433,12349153413),(1434,4169432591651031146543),(1435,126451958226985),(1436,1153060609606951141),(1437,1044962122310688903),(1438,9335097462319832473769),(1439,1153061708313157822),(1440,123709488038041),(1441,15235219620),(1442,9445872500154570481824),(1443,1080989263015518249),(1444,67102135271650004267352209),(1445,125906430869637),(1446,1076461478293684399),(1447,101167352111254),(1448,9408852906269715611798),(1449,468400752277233669),(1450,4685981960860727042096),(1451,1148555358832672879),(1452,131951059410985),(1453,1148519072331563158),(1454,990882638469505157),(1455,544992186539229222),(1456,139104060407931),(1457,972895730905170070),(1458,136901949841543),(1459,1139534415280120018),(1460,69825296998447),(1461,1071984270167023814),(1462,972894631594369157),(1463,69827377872958),(1464,100066028134454),(1465,138550680191030),(1466,9445881516150320775340),(1467,140204578554060),(1468,76472675230037009901535313),(1469,138553901416550),(1470,1278077),(1471,2064540),(1472,37783101318059662709923844),(1473,131949516365865),(1474,17114259609),(1475,9445881516150925017260),(1476,1130533264211607716),(1477,1153061709319807201),(1478,125355601207437),(1479,118211795779737),(1480,990910679572594820),(1481,131400163344439),(1482,9261305965378909757502),(1483,69825297080375),(1484,1153061709319880919),(1485,1747442840008957956),(1486,122405252013124181435760646),(1487,77078245372382394145046678),(1488,8892375605650314879142),(1489,69822142816288),(1490,3136320334185749331972),(1491,9408979025202901713068),(1492,70126220933327874010955926),(1493,508960089911697440),(1494,1080994217999302821),(1495,8855085735303738368029),(1496,1157564208629399648),(1497,572024229395554366),(1498,141304224686206),(1499,1148557009375387838),(1500,1076490610653593648),(1501,140754468700344),(1502,752158315597078564),(1503,126451958227045),(1504,558478242718515228),(1505,1787959290313760772),(1506,1837530776884428881),(1507,139104060407987),(1508,626470203840253953551340118161),(1509,144131132672245765),(1510,563007134804648013),(1511,3173083187703512612868),(1512,4648863265240792809516),(1513,140199410892957),(1514,257510570782376071020819980296),(1515,76473450434699700372865184),(1516,118209446625427),(1517,14429692051),(1518,118208037175428),(1519,136350717477016),(1520,999917878961922198),(1521,14905536726140107472942),(1522,37480722248671019093557292),(1523,4132476041012858945552),(1524,15089819488501457166344),(1525,140204713058524),(1526,9297978721614351212598),(1527,563003286044188704),(1528,1153061709319692478),(1529,1139547611097309341),(1530,47832917008403),(1531,34088551653395),(1532,572010485097168925),(1533,572010485097603104),(1534,76473819441648114920554656),(1535,9335178533710396661980),(1536,4501460462632102674469),(1537,8191322747111268819079),(1538,1080994217999442092),(1539,1148540514956067020),(1540,45633893752854),(1541,139103322153086),(1542,3099179116718851145732),(1543,1148538315932745878),(1544,11946795141),(1545,3099179117818564100100),(1546,68725181653069),(1547,8412517030714942922906),(1548,125358017388709),(1549,33853944789827131569438764),(1550,122604070322238),(1551,140754468642973),(1552,139103053717532),(1553,1823973793681547270),(1554,3837386691973973729321),(1555,572019281996062790),(1556,1153061709319749815),(1557,69822679752751),(1558,247725470047715335),(1559,1067415241476603984),(1560,53199119357155448965939336),(1561,563003285440167968),(1562,1148557009375445175),(1563,37783101318059662709833774),(1564,70126220951332925597876358),(1565,37480832969667857997201457),(1566,4575283472122811891761),(1567,3837377657284981891077),(1568,3984965149810598518789),(1569,4685941425713019543593),(1570,1153060608197492910),(1571,4611947252495750840324),(1572,3837377684774584655877),(1573,1148557009375576286),(1574,631425591586668718407550746814),(1575,544992186538844167),(1576,222105241526313),(1577,30239858483222),(1578,16980279383),(1579,1148557009375445182),(1580,1035953266741813289),(1581,136350717378597),(1582,69822209974304),(1583,468430992672219143),(1584,468430992873758767),(1585,382828510462550021),(1586,486445391383175204),(1587,30528771529027799841030148),(1588,633901773564580931693899849911),(1589,3837386691975785865248),(1590,30239724216352),(1591,1459212464192790532),(1592,1135029716073300092),(1593,105007051849766),(1594,77380661380308928101482672),(1595,486445941273698372),(1596,1148557009912316094),(1597,468429892825489444),(1598,141304359002224),(1599,2515249074903823188992562502352900),(1600,140754468700324),(1601,37480832969669508069965873),(1602,8892375605650314944687),(1603,37480832969660160073408558),(1604,120960709206212),(1605,8523595835),(1606,140204713058477),(1607,9335097462317013868680),(1608,77380661420845722727334094),(1609,1783495277937418316),(1610,69827243204646),(1611,140754468700286),(1612,1148548762098712766),(1613,999917329072046230),(1614,38386863166017186210103340),(1615,50583642480708),(1616,1139540462862188716),(1617,3984965149812410654761),(1618,468430992873914404),(1619,14905473675745324285998),(1620,139105066926284),(1621,463926292258414633),(1622,633901773564576424795402051753),(1623,1837515932202229766),(1624,549710667369743584149977751590),(1625,999917878961037335),(1626,1026939476592181380),(1627,1153060609002873019),(1628,77380661434356521609445582),(1629,1837521980522930254),(1630,8523395679932774531204),(1631,990904628702060689),(1632,9408961006405741690977),(1633,77380661366798129219485894),(1634,1153061708514443436),(1635,1824027674583752780),(1636,1153061709118578863),(1637,1728676),(1638,125358486913165),(1639,1026922426577371176),(1640,4021863141561068068946),(1641,3837386693622704234528),(1642,132503634845865),(1643,121510263562372),(1644,9335178526562966872196),(1645,1468220762757849127),(1646,1643868844672458756),(1647,33853944789819434383802372),(1648,277331515718272872864790708293),(1649,68726255427661),(1650,463901001544548359),(1651,2089231806845254059076751080964100),(1652,7674638256168252850309),(1653,1148538315999994054),(1654,454914145603756037),(1655,1013431426489106636),(1656,123709890928846),(1657,140754200223897),(1658,515044718053547161499015979150),(1659,53332622876701),(1660,572025879736934494),(1661,1139547610023649464),(1662,1148554809278398648),(1663,4612194985665400447024),(1664,1040432130444902532),(1665,1148557009375469789),(1666,1139534415280120004),(1667,9445872513900143747292),(1668,86322065752196),(1669,8892375604549394137252),(1670,1148554809278136473),(1671,8302007711854417354902),(1672,1080989266169765993),(1673,7969822190145161535621),(1674,689131017068421252),(1675,1153060609002799278),(1676,1035946675980648595),(1677,572019281996005438),(1678,1049447026616762533),(1679,972878685320454279),(1680,572024230469492791),(1681,3689691126247949647876),(1682,62870636653085369849487496),(1683,8855473053120378626103),(1684,1139548160047939757),(1685,1085495068914892973),(1686,572025879736918108),(1687,1148554810352263352),(1688,1085497268072390820),(1689,828746453807603844),(1690,1148554810352246968),(1691,6789122479188201316485),(1692,1121526065091354820),(1693,1121523316177084485),(1694,100615448576132),(1695,12282159236),(1696,972895731307823254),(1697,69520245219352135872135336),(1698,1121527164602982497),(1699,1153058409308528824),(1700,572019280922157135),(1701,123709823836373),(1702,1153060608667295957),(1703,508966138433806372),(1704,52232909922324),(1705,1126026915805282482),(1706,1130507972356915350),(1707,53327991848980),(1708,139102516609181),(1709,68007870329103000978653317),(1710,123709890871453),(1711,9663946777),(1712,1013430876733325465),(1713,77077913344508114605703313),(1714,76473450434700800018350225),(1715,15369388165),(1716,8301967182757513920662),(1717,36573585126071832366473241),(1718,1121523865665077374),(1719,9445881521099398504670),(1720,140202162692249),(1721,9445881516150522241214),(1722,8191286718314249896081),(1723,1153061708313141438),(1724,1153061708514320574),(1725,1139548160517644445),(1726,4685909891720541560857),(1727,8486529178192438960152),(1728,1139548161390157981),(1729,972895731106570390),(1730,16711565465),(1731,1153061709118300350),(1732,508966138500735024),(1733,828755250437603473),(1734,34087612186641),(1735,1153058409979633880),(1736,69827176546359),(1737,1153058409308528856),(1738,1013428677710028996),(1739,9445881507353825247377),(1740,999917878962176135),(1741,1080994217999245484),(1742,999917878962151559),(1743,1040453574143393927),(1744,1121528813937500375),(1745,9335137996365948010660),(1746,9445881507354093748381),(1747,4686022496006420889647),(1748,8191322758109539254407),(1749,15637823657),(1750,8301967182756507205777),(1751,1130525566757953671),(1752,120960776315027),(1753,138554573168781),(1754,27203967239144241109311494),(1755,15944596504596),(1756,972865490710093833),(1757,999919528296767623),(1758,1121523315305283753),(1759,508967238012370985),(1760,16711983273),(1761,72845344589573134576918664),(1762,140204713058533),(1763,140204713058526),(1764,77380661380308926557970608),(1765,69521425955105635693084806),(1766,252566065286988412263367589892),(1767,972895729361297544),(1768,999919528296767638),(1769,76473782453516197484429345),(1770,1148518522240155798),(1771,1139543212245655772),(1772,1148557009375502556),(1773,13503584177088541343783),(1774,1148557009912266936),(1775,1139547611097530552),(1776,9335065929974743187652),(1777,860257356205662311),(1778,1139547611097522360),(1779,119860458823823),(1780,1148549856643383350),(1781,1499305),(1782,15369429161),(1783,423386197419933718),(1784,1148550408010178705),(1785,12550865060),(1786,9335083949870810767524),(1787,70126220951341721758015622),(1788,47834460635158),(1789,1135008819244875800),(1790,38386715538020300621275180),(1791,1153058409375604949),(1792,1040457421293019305),(1793,8744693534779314937998),(1794,117108324352147),(1795,1148557009979449534),(1796,8560329707623531487365),(1797,743156068171702373),(1798,8449626711987856973988),(1799,131957436235919),(1800,391858251249369095),(1801,1819516376025661469),(1802,828746454143213704),(1803,27112357917),(1804,563003835598651442),(1805,140204713058535),(1806,572017632124526614),(1807,30226281806164425760096260),(1808,436871705521192977),(1809,14161477796),(1810,1031440876592210085),(1811,1139538264443338925),(1812,1116994424628510761),(1813,1148557009375518910),(1814,468412297619251205),(1815,9335178463333262827537),(1816,125358017388679),(1817,1153061705090981983),(1818,1148554810352271544),(1819,140204713058461),(1820,77077802650529023699435670),(1821,1148554809278390456),(1822,1148554809748234424),(1823,572025879535558743),(1824,563003285574426644),(1825,125358352932996),(1826,131406002446470),(1827,1148554809748234456),(1828,7305671852795540676743),(1829,1148554810352263394),(1830,508967238012108845),(1831,70126220505415531538866201),(1832,8855504633851362410653),(1833,2292152472784079615701248995540996),(1834,138003474981060),(1835,7674633757517434462344),(1836,7674633757517434527889),(1837,9445746396616225054880),(1838,307037240588872628475169177628),(1839,572010485164728345),(1840,4685909891720273322016),(1841,1153060609002799277),(1842,1031444175731146949),(1843,139103322169557),(1844,544996034964398118),(1845,136904768659609),(1846,139102919524565),(1847,544994935452770340),(1848,468396903785177096),(1849,463926291520102436),(1850,126455112474729),(1851,83572547723273),(1852,77380587588826833874059421),(1853,623994323909329235074583462020),(1854,3837386660635610390535),(1855,1148557009174143198),(1856,123709823361164),(1858,1139547611097137321),(1859,2990417),(1860,140754468577477),(1861,140754200232119),(1862,140754200232089),(1863,140754200207513),(1864,121510263562405),(1865,47833453633555),(1866,5192910944804581875748044407046296),(1867,34088820334630),(1868,3959873574),(1869,468430989786751023),(1870,391843405828882440),(1871,1148557008368713906),(1872,1139534415615705294),(1873,139103322218702),(1874,1139543212245196953),(1875,9408979015306290381007),(1876,423386199231766547),(1877,31133160660864922755940356),(1878,1423205655124475932),(1879,633902378470176563582182523036),(1880,12282306693),(1881,549711270910478341008260219022),(1882,309515236103133249538357248004),(1883,47832447107091),(1884,563017029335531597),(1885,631424986754742959875395158166),(1886,13503584176538181550119),(1887,1035897741673111607),(1888,7342632904285098229892),(1889,1035927981732978822),(1890,1747451633954234372),(1891,423386197419933721),(1892,9482775003198496850098),(1893,574473698252265855907775185030),(1894,84122774061188),(1895,131947905556497),(1896,3209981182199673823236),(1898,9408852905719624155286),(1899,77380144799411770892746909),(1900,84023517582450822507331602),(1901,999917878961823879),(1902,69826371084375),(1903,572017629976780822),(1905,38386900045993434027507756),(1906,71335183677954199131553924),(1907,123709689569425),(1908,1143983031339114551),(1909,53332622811168),(1910,1139547611097530584),(1911,30829305680793252013326340),(1913,191870819483724),(1914,1071983720276615337),(1915,885524789128048197636),(1916,17531416839961858464342022),(1917,619039843558363570424115511442),(1918,4058752127205888016406),(1919,8560118009301034123397),(1920,37782363340203724858834988),(1922,100617059246230),(1923,999917329071923353),(1924,4686022496006420889679),(1925,8560329705974398238855),(1926,8560329705974398263431),(1927,1033125767164584837124),(1928,1783478785128718412),(1929,13503521126143398363185),(1930,125906363555973),(1931,1013428127954239645),(1932,117661570228361),(1933,1148550411634647206),(1934,1071984270166999175),(1935,3763541157889266212870),(1936,1121522215793655977),(1937,572025879736934462),(1938,824256600089084054),(1939,3837138962656105013265),(1940,4464575966839121977352),(1941,4685972946511357853718),(1943,4827785482278566801817606686490711),(1944,391843405828792327),(1945,423386199232012307),(1946,67103426665348848495566983),(1947,76774980719648479395299361),(1948,76774980796214072717869191),(1950,572010482681380889),(1951,1499289),(1952,28715308994614063085436932),(1953,391851654649405465),(1954,9187491977934352736390),(1955,104465954168998),(1956,4685941425714160394281),(1957,77380144799410672119685280),(1958,1013398437045174296),(1959,968375085693083784),(1961,562999436679675950),(1962,25993934493259411985842180),(1963,53330475089945),(1964,161082346160172),(1965,68726725238869),(1966,1153061709118447799),(1967,10805035056),(1968,1004372540053184550),(1969,69826371108919),(1970,572017632325853239),(1971,572025879736934455),(1972,2576175538225075449395465706487852),(1973,50583374045252),(1974,34156176249234388490338350),(1975,126457663250575),(1976,572024229798355023),(1977,140204713058519),(1978,68725584339012),(1979,4612091385279905382444),(1980,468429889603969032),(1981,117110270566547),(1982,382819713698390024),(1984,990912325283455116),(1985,4464575992130506661895),(1986,8523726907),(1987,119990389043703778071986194),(1988,32947065962167475334619174),(1989,1842033274382549031),(1990,143617668984422448746939432964),(1991,508966138500743209),(1992,68726725271643),(1993,508960090515693600),(1994,15053106176229332729888),(1995,1842020078028251140),(1996,4686017992406793510960),(1997,13429788191944442781740),(1998,104465886945430),(1999,3320765255823988760622),(2000,117661570228375),(2001,508967238012370989),(2003,423386199433338905),(2005,8560329705973257265287),(2006,4612235519711716900941),(2007,1085491219885859022),(2008,1013431976379195575),(2009,222109872152620),(2010,21104030036377521739939954747970674732),(2011,132506252427473),(2012,91813382119446),(2013,554003234286264358),(2014,279791980295349415884060155910),(2015,314470924457423677706564067334),(2016,240189082819664412155060797484),(2017,14647106637931078631428),(2018,468430991934283783),(2019,468430992672546863),(2020,508963937866612781),(2021,53330475032593),(2022,140204712927415),(2023,116561924366471),(2024,8818584112558756855958),(2025,98531291680769657035685929),(2027,508963938873499696),(2028,3732416491513850012543034375987282),(2029,62126567923729),(2030,1819524071667531805),(2031,1153061709319626942),(2032,9445881521099398504638),(2033,591805464999363113123472277638),(2034,15053115173532311601228),(2035,9408978988359597080604),(2036,15089828495700107870212),(2037,1148557008301703358),(2038,8412724196295184293984),(2039,125906027954310),(2040,1139547610493157502),(2042,131952670613609),(2043,52232909922372),(2044,633902377325937933076073472041),(2045,631418941572030871145016434838),(2046,139103321440310),(2047,1139548160853287069),(2048,53803323994527483543601180),(2049,1085497268072390852),(2050,9408924975959052632247),(2051,1085498917339480236),(2053,217711691284524),(2054,8855473075661977755750),(2055,572025878461669447),(2056,572025877991931983),(2057,4169428057811008667684),(2059,4685936904520669257750),(2060,140200551760044),(2061,8892267488468502978696),(2062,9445872497399817945182),(2063,9335115471763895337054),(2064,14905541200598582689821),(2065,9335083949869669654692),(2066,77380661434357068210757804),(2067,79792682911547807630409732),(2068,1008892084880678937),(2069,7305658333200229924999),(2071,76473819441645366543835308),(2072,8191178622027588354190),(2073,4095636590559383044100),(2074,436900846203306001),(2075,17114013750),(2076,22541666254865),(2077,1148550411634647238),(2079,3763586205431351590988),(2080,1783494178157273166),(2081,4685909891720339972103),(2082,122604070223934),(2083,7423673909680134724389216618659881),(2084,184665178586136583),(2085,4685909891720541315093),(2086,4058752127206894788649),(2087,591805464999363113123472277637),(2088,1040432131183337622),(2089,626473221911560921773664182304),(2090,3763563682484472832006),(2091,9408965504507206820023),(2092,9445881510652762808527),(2093,120956816408729),(2094,1499160),(2095,442392),(2096,69826370822199),(2099,77380661434362019905527982),(2100,1012666387416795292665098059782),(2102,98530332310453589293457414),(2103,136901479989398),(2104,38085258954455229361668140),(2105,8191340761509778399382),(2106,85772108308513),(2110,22541666271249)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2753221 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3952622c2051889 0x16c8194e5586fa 0x3876094845f1c3a 0x308c741c0ed2091) (w 0x3b8607789b29da7 0x1c64408c4811021 0x3c0e240889c9de3 0x228c796c5db113d)) (q (w 0x3d4614d8fdc9e77 0x2a1424e80891ca9 0x252a24ec4f702ea 0x9ac5704e5589d2) (w 0x21c47988a7e9eff 0x3ea6214845a9f4b 0x32a799c42b1e65 0xd045904fd5835e))) (q (q (w 0xa6c14e88269643 0x17241f980549fbb 0x26405c4ff38722 0xee41f383a8a013) (w 0x30b60798c2ca02b 0x15a472d8e6d1f5d 0x6d438d848309d2 0x39b61858dbc9cb7)) (q (w 0x1e82816c4f71cf1 0x217427b86e3188a 0x192433e47a18a1e 0x376430a85f1154a) (w 0x63425681948cfb 0x39ba0c6c09f07ca 0x3bc52443e58382 0x311621886a0895b)))) (q (q (q (w 0x341c4b886c31cc9 0x39943618d0692e3 0x351469c86450892 0xa22683c7870c2a) (w 0xa264948c8d0d82 0x243e0f4890f18f1 0xb5434c8bad0dc1 0x40f61f88680a067)) (q (w 0xa4a824c51f1add 0x40944c250638a76 0x22a42748beaa04b 0x13a47319024a0cb) (w 0x186c60c82d0a04b 0x2d9c4938d050d3e 0x1934120506b89d2 0x1a543628b3d19aa))) (q (q (w 0x203a326c5f10c2a 0x20741be4cd58ef6 0x35841828d050d3e 0x25c240ec4e90906) (w 0xe442e4464d8c9a 0x37824b8c653040e 0x39dc1114de18d2e 0x16346f0507796b2)) (q (w 0x24642748d4d0dc6 0x1754450458d8902 0x14a475349199146 0x35e483190189bc3) (w 0xea42708bea9d4f 0x41e6265854ea033 0x408283dcc6d1c2d 0x3984810cbf90f82))))) (q (q (q (q (w 0x68c775907f8a9a 0x307c2878c8b10ba 0x227414488731152 0x21bc614885aa103) (w 0x13dc552886f0a76 0x35e48319066a107 0x32ac31f50638d82 0x2a92833c80d083a)) (q (w 0x84c7345063a0c6 0x18f41c4421398ca 0x27b42d5826907ae 0x241c37b846105be) (w 0x143c4d9834101e6 0x26ce197897c8c7b 0x17c7bc50859cc2 0x421215ec317057a))) (q (q (w 0x322c2a68eeb17f2 0xd7c5ce43178a1e 0x3b470e435f9846 0xd7c00280011f06) (w 0x8545af435f9c2e 0x4940958e6f08ae 0x385c3738c230bfe 0x21ba10ac35f1f06)) (q (w 0xd7e27b81a320c6 0xbda5cec2a50481 0x7d410e4e1d9a7e 0x3e64317821283eb) (w 0x418e81688588427 0x21a2842c19f1225 0xa3470b5087983e 0x1f0411d8e12a113)))) (q (q (q (w 0x30a428483fd10e2 0x68c29d854b0a9e 0x189c42c83cd0486 0xf1c25a84f7154a) (w 0x21fc360895f0dc6 0x206421490429c27 0x90c5678fb312fa 0x21c479782050482)) (q (w 0x259419c862d10fa 0x1b1437a86f115e2 0x1d644b086990d66 0x12d45bc8e610dc6) (w 0x322c2a5854d1dd6 0x6640d190628eb3 0x384c4418a6d0eb2 0x1d66688845510fe))) (q (q (w 0x28405e81b317bd 0xfdc3828339175e 0x95412c825b0a0e 0xea42a5854f10d2) (w 0x12d427b84e10c4e 0x1b044af86e3078e 0x9663ac86a311d6 0x12ec4b0c7c11c2d)) (q (w 0x19941358c1f10de 0x1b9c37185ff0d82 0x153477584b507f2 0x2b3e14d83630a96) (w 0x1f0470b8c1f10dd 0x3e3c33283fd04d6 0x1b9c37185ff0d82 0x28943704baf8536)))))) (q (q (q (q (q (w 0x87433281c10bfe 0xa6c4be826704d6 0x384e286850907fa 0x25f4797c26b0cc9) (w 0xcbc709504397ca 0x2ee43834e138622 0x153c709886f12be 0x14245d784b509ee)) (q (w 0xce456785070a1a 0x344412c829b06c6 0x40b443442598eb2 0x2ebe816886e959f) (w 0x189c05083f71c05 0xf1c0ac8aa51f1e 0x1b044af86e30bfe 0x68c0d58acf175e))) (q (q (w 0x344436782590332 0x408484342598eb2 0x3d445fc87c08c4f 0x1dfc3b64acf9dd6) (w 0x116c02088191782 0x39743b6c42913da 0xd6c3138af1159e 0x1b8c35986f512ca)) (q (w 0x153477584b51cc2 0x2443678ba30a96 0x9642878c8b0eb2 0xd7437a46279a22) (w 0x143c37186b30eb3 0x96431381a31842 0x1a247ec4259a102 0x4204451462795e2)))) (q (q (q (w 0x3adc00b8ef695e3 0xabc13a8270975f 0x35c0688fa484e3 0x210407790850252) (w 0x21c41388cf50366 0x2842a78c2907ee 0x209c42c81a30a76 0x188425a84f7154a)) (q (w 0x257c3718e2f0c46 0x152a413c8830d82 0x17fc25a86651c66 0x22a4360895f0dc6) (w 0x2f425dcc29b0672 0x2ee41b14c2984d6 0xfdc67a4bb98536 0x17fc31182711f1e))) (q (q (w 0x21bc050895f0a76 0x13dc2798aa502b2 0x68c0d58c970d9e 0x42044138bb90332) (w 0x42047fa8af104b2 0x39747cc876c84e3 0x12d41fc8b79159e 0x152c775854d0682)) (q (w 0x2443678ba306c6 0x143c2ef8c8b0536 0x22143d088a08edb 0x4074359862f12ca) (w 0x1db40d1850f0dc6 0x21cc3b681a31842 0x227412c8af104e2 0xd0c5b48f5684b3))))) (q (q (q (q (w 0x1c344418a6d062e 0x1b92138c1a308aa 0x3d5c18bce171efe 0x1e861fe90788edb) (w 0x9b20c6c8f70319 0x714739482789ee 0x9cc666817492cb 0x136677984d8959f)) (q (w 0x31247554af198f6 0x7a42d890691d6e 0x4e25b4c56d1f06 0x39446bd4b7980ce) (w 0x17c7cb4bb989ee 0x325e7998fe89893 0x494094805b18fd 0x17c5e54ccd9f2e))) (q (q (w 0x18c41c1893a9797 0x15240d38be699eb 0x15320d3c4d90a96 0x322c83f4d119cc2) (w 0x384e0d18eeb1c07 0x38ce29f8bb504b1 0x39ce45188731c26 0x1b043728f7f12f9)) (q (w 0x1c94197832906c6 0x39cc32d829b07f2 0x152c2a684b50976 0x96435181a31dd6) (w 0x39ce43985dd0a7e 0x2f9a779cf3f10b5 0x13642a585490356 0x39cc77bc0910d9e)))) (q (q (q (w 0x103c1d44f518cb6 0x21740d68ace9eff 0x268c1ae854b096a 0x14fc12c8f51176a) (w 0x15b45144f519ce6 0x160c514c1c30d0e 0x3e0e1db8c7b0766 0xeb42c18a290b15)) (q (w 0x2ed47c185490762 0x196c43985dd1ea2 0x2172514c53f04b2 0x6642a484b5159e) (w 0x96438688a91a22 0x2b3e5148e730a7e 0xf3c1e9895b13d9 0x1c3451488a9159e))) (q (q (w 0x21724adc53f04b2 0x374c451426d84da 0x12d42a686c10bba 0x20645f149ed8a92) (w 0x9ac5e081c31cde 0x1b9402085ff0cca 0x10a4188845908b6 0x12d42a38e5d06c6)) (q (w 0xa6c2ee80910d9e 0x1d14610826c8a8f 0x27b4136c8a30802 0x14fc12c86a30e4a) (w 0x20664398e7312b6 0x256e40c850f1c65 0x1f0483d90531bd1 0x68c2ee854f0996))))))) (q (q (q (q (q (q (w 0x52407049ed8d82 0x714031807f000a 0x385c133821d0442 0x1d6c3a5832f0652) (w 0xd8c3e087690e8e 0xa6c20083fd178a 0x1c944f685411146 0x1a8c04881a312b6)) (q (w 0x21cc2ee853f04b2 0x2064284850d0236 0x1fe2878bb480c7 0x17745b48ead0c81) (w 0x20343c487970742 0x209c77940e18f26 0x36fc7c7860501c2 0x13642a781991146))) (q (q (w 0x143428780910d9e 0x1fc35187250a12 0x9642ee881900c6 0x3e3a070c8730a7e) (w 0x38445181498c06 0x21cc2ee881900fe 0x1c92070c53f04b2 0x1a8c031807f04da)) (q (w 0x2064070853f04b2 0x38666683a080c7 0x1ecc4058c6f0c21 0xf3c22c845f1f2e) (w 0x12ec5e580e104db 0x3bac2a5854d10ae 0x18460d185dd1c26 0x3e5c2a78a49080d)))) (q (q (q (w 0x1e241d080e10f9a 0x1c3453e861081c3 0x96404886cf0cb6 0x184603188730a7e) (w 0x21445e5826d01c1 0xc5a136ceeb0bba 0xa6c1fc83630f82 0x153425a84bb04da)) (q (w 0x2443678eeb0a96 0x382136c1a30bba 0xea218bc8511796 0x1d2e421884f20ae) (w 0x3e5c39d842b08b9 0x1384279874b00b6 0x7147e985ff0dca 0x8741108e690cca))) (q (q (w 0x1ee483d826704d6 0x3c443e083a112fa 0xd8c284850d0a0e 0xa6c2ee8329065e) (w 0x1b3c18b86c10346 0x9b4284850d0346 0x1e84451426d8d82 0x68c308872504da)) (q (w 0x21cc29f82590d46 0x196c77b826d80c6 0x12643ac8856862f 0x18462a685490352) (w 0x3c9a3a5c0631089 0x5d40d7883d0532 0x21bc5ef81c1171a 0x15b424b8ca68eb3))))) (q (q (q (q (w 0x3b745d182bd0d26 0x3a43ac8c8b1346 0x12d424c874b01de 0x9b42ee86a30a96) (w 0x10a422c845b0082 0x96438683170c22 0x21cc031865b0a7e 0x215c1ae89a2857b)) (q (w 0x18c18b82bd0352 0xaf629f82590e1a 0x398425a875910ad 0x1774351854b0a9a) (w 0x1c34136806310e6 0xaf615e853f04b2 0x6a441f84f702c1 0x1a8c15e81618332))) (q (q (w 0x3baa15ec26d00c6 0x18c35182bd02c2 0x30ec620416184da 0x38402f8c3f0256) (w 0xeb42c540e18bba 0x2bc415ec54f0762 0x215c0d480e118b6 0x584287850d0a12)) (q (w 0x244367865b0e1a 0x177429f82590d46 0x586136806310e6 0xbdc0e08b591779) (w 0x209c15f8bdf035e 0x394077889106aa 0x21440d3842908b6 0x177404886cf10d2)))) (q (q (q (w 0x1c94439826d00c6 0x14fc12c86a302c2 0x152c2a3854c834f 0x6a4413883e862f) (w 0x69c18b84978332 0x1ba4439826d00c6 0x1a8c0b087250d82 0x2f220d3c53f04b2)) (q (w 0xfec41b8317835e 0x21a442881a90a9a 0xfe424b854c8933 0x96435187250932) (w 0xff40a444998a7e 0x3bac0d488510293 0x21cc2ee8499034e 0x69e0b0826d00c6))) (q (q (w 0x38642881a901c1 0xc5e41f83171045 0x31bc19b86051945 0x3c443c487af0f2e) (w 0x30fc18885090a1a 0xa6c1b1854f062e 0x18c0708e2f09b2 0x96435187250d82)) (q (w 0x58428685dd0a7e 0x69c284826d10e6 0x18c24b86cf0122 0x1a8c0b0872504da) (w 0xaf2070c53f04b2 0x21440d48c5b18f6 0x18c0b080e10292 0x18e43986a30bba)))))) (q (q (q (q (q (w 0x3860d1850f1c05 0x26ca031c063113d 0xa641b1833d0686 0x143c5fc854d17ce) (w 0x143c68841498352 0x68c77541498292 0x12ec2a541618a1e 0x2f9479741a78a12)) (q (w 0xcbc194878d04db 0xa6c5e283f906c6 0x2ed215eceeb0a9a 0x3bac15e88a301c2) (w 0x40da070c1a70d9e 0x228c3d087c120f6 0x143c28688a90e1a 0x14fc12c887301c2))) (q (q (w 0xc5e0d380630aea 0x9b6197826d1c2d 0x125e29f8c7d04b1 0x98e454863d04c5) (w 0x2847594497892e 0xea4253814d0ee6 0x5bc22d862101ca 0x124c21483391af6)) (q (w 0xa6c72e81b906c6 0xfe4439885d1056 0x152c2a68eeb096a 0xc5c03180910d9e) (w 0x196c39286c11c5e 0x125c29f82590d46 0x151e49881948933 0x3f541ab809f150a)))) (q (q (q (w 0x217441584f7094e 0x38bc24c85070e8a 0x125c32d87250d82 0xc5c29f82590d46) (w 0x3841388840862f 0x15d429f82591146 0x228a070c31700c6 0x964070807f80fe)) (q (w 0x42243b640e18a7e 0x1e840d388410f82 0x15341fc854b096a 0xaf60d386cf057a) (w 0x125e3d087c12111 0x1f0424b826d1ead 0x9b63d086cf1082 0xd8c19783292085))) (q (q (w 0xaf4286826d0536 0x196c3d087250d82 0x1a8c36781a701c2 0x18c2ba853f04b2) (w 0x1a5c6bd40e1862e 0x123c42e826d9326 0x185429f86a308aa 0x38418b80631146)) (q (w 0x17c5a98024857b 0x1cb41b6824f0496 0xd243d187ad0f06 0x9ac42280e901de) (w 0x11642ff80410cca 0xc4421486e508b6 0x21cc14d83631cba 0xfe439286e90d82))))) (q (q (q (q (w 0x3bac25a82bd0cb6 0x244367854b0a9a 0x15d429f82590d46 0x96070831700c6) (w 0x87433281e91d79 0x9443d388150692 0x2f143e082370496 0x25cc1fe83112086)) (q (w 0xa6c39283630d82 0x1424439807f0cb6 0x1b3c012850f0a1a 0x15d429f82590d46) (w 0x15bc0c6402580c6 0x8f41528103157a 0x18f427b8fd5110a 0x1154454885d1056))) (q (q (w 0x940d581a30332 0x228c29f82590e1a 0x129c3b9854680ff 0xfdc50c86e50c42) (w 0x3f5404f83571ba6 0x1b040d581991056 0x1a8c29f865b0e4a 0x14fc12c81a310ba)) (q (w 0x3084031802500fe 0x211203fc0250346 0x1fc42240e18352 0x98a012c0250352) (w 0x14fc12c870d0cb6 0x216203fc0251fea 0x96403f884104e2 0x5840a4418d8a7e)))) (q (q (q (w 0x41d4422885d1152 0x1c3432d807f031a 0x9b20a4c53f04b2 0x5243518455091e) (w 0x1fc031853f0c2a 0x22a2012c0251fea 0x18e2a584b517d6 0x2faa03fc30512c5)) (q (w 0x18c5da88a906be 0x32e72c80ca8293 0x52632d863d0291 0x22a438690831291) (w 0x18e0a480630346 0x1f044b1825f1c2d 0x262c7758d1117f2 0x18c01281490422))) (q (q (w 0x216c072899482c3 0x35644b1845b0672 0x58426c84291346 0x34442a58eeb1316) (w 0x9410880910d9e 0x20aa031c0630292 0x221417f81031b16 0x52403181ab02c3)) (q (w 0x32c42e4063804a 0x395c03f40cb9056 0x385a03fc82b00e6 0x6363e08149875e) (w 0x69c451823787f2 0x1fa127ceeb0a9a 0x93c45184010e8a 0x15341fb8063004a)))))))) (q (q (q (q (q (q (q (w 0x228c200816080ff 0x18c012854d00fe 0x20ac24e885c80ff 0x66403181a30356) (w 0x18f4454406380fe 0x93c03fc65b1bb2 0x68c031854b096a 0x20ac0dc80ca82c3)) (q (w 0x12d442e807f1d9e 0x942a6854b07ee 0x564156867c80ff 0x18f44548bb51bb2) (w 0x94367865b0356 0x566031816100fe 0x3c08081f91c91 0x2dc1f18083094e))) (q (q (w 0x3f5404f82a11582 0x2174065882b00e6 0x6640ac8c210356 0x9429f816100fe) (w 0x94031823900c6 0x1fe0788fc280c7 0xea2065c3051ab1 0x1e844b041599af2)) (q (w 0x35644b1885d04be 0x6320b0c8a3060a 0x371c0b0424f8f42 0x14242868507004a) (w 0x32c42e416180c6 0x22a401281610346 0x1362031c0630a1e 0x31fa065c663076e)))) (q (q (q (w 0x3bac22f83cf0976 0x41e20b0c54d0a96 0x1940b08f1107fe 0x344519872d0e82) (w 0x245c2294161802a 0x96624784f71326 0x35ea131c0631089 0x57c606425984b2)) (q (w 0x57e00a8f330a96 0x9410886cf02c1 0x2a945f5426d8252 0x21a2138c70d1af2) (w 0x2fdc19c827104b2 0x1a8c22a826d181a 0x3cc400a86c10a7e 0x98c0778d570252))) (q (q (w 0x9b6048802500c6 0x2d5c72980cb0a9d 0x5846068bf70672 0x1434284826d1c5e) (w 0x3cc400a815f0a0e 0x98c0778d570252 0x9410880910d9e 0x376412c40cb8d82)) (q (w 0x68c41f882709ee 0x1b0406581990352 0x9429f86a308aa 0x1ef43bf406380c6) (w 0x57e77088a88197 0x37ac442806304c6 0xd944cb4063804a 0x17fc73785830382))))) (q (q (q (q (w 0x162a0b0c56d0dca 0x18a12cc0170032 0x2084031426391aa 0xef41dc859484db) (w 0x18f447242718832 0x3a9442242a5911e 0x18c2cf802507ba 0xc5e3868288857b)) (q (w 0x221418b815f0579 0xa9632d82a482bf 0x18c2e58b211151 0x22140af8317054a) (w 0xacc4bd8c8e82bf 0xa962e58845060a 0x295416089170d41 0x287c45482b38d82))) (q (q (w 0x38247138597054a 0x74413180810ae2 0x18c2e5802504da 0x18a0afc15f110a) (w 0x57c0128ded07ba 0x172c54988a884c7 0x57c131824500c6 0xb6a031c26d004a)) (q (w 0x38041f6839700a2 0x57c13180631dea 0x2274012c455004a 0x57e1868bba80c7) (w 0x1c6c27486a31cb6 0x164c493424580c6 0x120c1688d0520d6 0xafc38d84e905f6)))) (q (q (q (w 0x9160318245108a 0x345c0ce825f0429 0x4194450889f10ba 0x307c2748873048a) (w 0x13a46eb80630e36 0x6dc2b2421580c6 0x17fc7cc88a8848b 0x228c14d8d4d1296)) (q (w 0x18c274821510e6 0x3b747c2877684c7 0x18143018c270b5e 0x22a42b6862f0426) (w 0x3fd443988a3113e 0x18c131870f042a 0x35241288be48427 0x3b747cc8dbf0762))) (q (q (w 0x228c454862f0536 0x1c3c109857510e6 0x8547fa86cf04c6 0x308c70b421380c6) (w 0x84e10988a0842b 0x3ecc3e78fdb0809 0x181430187c10f26 0x28da131c6650cce)) (q (w 0x44c17b426d8862 0xaf622b8ede854b 0x346a16dc3411151 0x228c3178c27057a) (w 0x396c72a82db1152 0x115c2d642bd80c6 0x3b7c37986f70d0e 0x235c46e862f0682)))))) (q (q (q (q (q (w 0x18c15e8e5b1caa 0xbfc09e42bd908a 0x120c44281b50206 0x3db414b8f9885b7) (w 0x2c2476e83851df2 0xcf43178c2719ea 0xb6c42243498686 0xaf60318213057a)) (q (w 0xaf41ef8e5b1afd 0x405c7a142bd80c6 0xd7e077834105b7 0x26121b6cc0b00c5) (w 0x221417c8eb10ee2 0x1c6c73188850ade 0x18c1b6835f09d2 0x3aa21e7c213057a))) (q (q (w 0x8546db44578856 0x58627b816088bf 0x125e0778fc508bd 0x2cd424b816110c5) (w 0x222a0b0c0250ada 0x234c36081611bd6 0xf7c6058025119a 0x58615e8213079e)) (q (w 0x5844648e5511b9 0xd244514161804a 0x22421a4c35f0422 0x31847de44979bd6) (w 0x2c243e9838504c6 0x18bc67a8c271dba 0x8440128349092e 0xf7c0b0889f06be)))) (q (q (q (w 0x9610982bd079e 0x1c6c274864d17fd 0x35841828e2282c3 0x9403184e903a2) (w 0x8e2131c8450426 0x84c012836d06be 0x84e450802584c6 0x98e5dc869704e5)) (q (w 0x278422f42bd8362 0xd7e1a08e4e8693 0x358434f803105a5 0x1a5c2418d0519b2) (w 0xdb603184e91ac2 0xf3e3728bad05a5 0x57a1efc19d10b9 0xdb427486a305ae))) (q (q (w 0x21120afc0630e36 0x1c6c634449786da 0x127638d86e28933 0x1a5c2288d1d17bd) (w 0x398c3518499093a 0x1c6c0af88850426 0x57e03184e906da 0x84c24b835f1815)) (q (w 0x1a8c0af85fd00c6 0x12760318ffd0933 0xca45d18abb0439 0x228c0ce829b065e) (w 0x6f406e44d990ba 0x2f7c0e0907709b2 0x126424b849d10e6 0xdb4109859f0d46))))) (q (q (q (q (w 0xa920afc15f00c6 0x13a4656436d8412 0x125e03182130e36 0x6d468f449982be) (w 0x2c6828375001e 0x21142418305103a 0x228a24ec15f00c6 0x6741a444d98932)) (q (w 0x381a1a4c0ef10de 0xce419f83490d82 0xaf627482bc8a8f 0x151c6db828d02b5) (w 0x252c15e886f0692 0x126403184e909b2 0x36aa0adc49d01de 0xd7c1a082e1056a))) (q (q (w 0x57c10980ef02b6 0xbe47a3415b893a 0x57c0ad87ee857b 0x57e0ff82bc82b7) (w 0x56c49584971041 0x1b942c982d282b7 0x341434b81ff8d3e 0xaf627484831ac2)) (q (w 0x228c1a4c9c31151 0x21740ce8dd71296 0x1a8c16b830d1ab2 0xaf4422887309d2) (w 0x15bc0ef8e1c861b 0x7040eb81db043a 0x228c14d8bdf057e 0xc344428dd71fea)))) (q (q (q (w 0x56c35182bd10e6 0xc9a186c06309d2 0x10c40078e650402 0x15c45b38d050866) (w 0xc9e24185e71c12 0x37b424bc35f1109 0xc9c42282b31152 0x2cf40e880810b2e)) (q (w 0x18c18685e702c2 0x18e109815b0ae2 0x1cd43c7415b914a 0x20c0074161853e) (w 0x22a47708a168427 0x229474788450512 0x37ba159c89d00c6 0x3b84454890f0a0e))) (q (q (w 0x2b6c44281e901de 0x3a3c42282b30bf2 0x228444e8063114a 0xbf431342b390e6) (w 0xa6c4228f3d110a 0x17e4451850f1cd6 0xacc38587171152 0x227444f88730ba2)) (q (w 0xace03188a51142 0xc36159881102b5 0xacc18687191149 0x287c44242b380c6) (w 0x17a456c8adb108a 0x56c44e87170566 0xc3414488a8861b 0x3d5a144c15b0e2e))))))) (q (q (q (q (q (q (w 0x13cc1d48fdf0672 0x228c14d894909c2 0xa2443988451152 0xc360ad8e8f113a) (w 0xa6c4228f3d1109 0x126643983279146 0x2eec16784f32065 0x127417e8498893b)) (q (w 0x56c144830d1d1e 0x26ec60c430d913a 0x361434f8499889e 0x2aaa24ec48505aa) (w 0xafc5b282ef040a 0xd0443844d985fa 0xf0c1e745479106 0x114c34b869f1af6))) (q (q (w 0x13dc6ac86a71326 0x151c19388a8879f 0xace159833909b2 0x41d443989c11145) (w 0xace38583cf0566 0x3b32193c3090939 0xc9c159449d80da 0x56c144830d113a)) (q (w 0x195a144c15b1de2 0x11cc13d85bf07da 0x1c1438386971aaa 0xc3625484fa8567) (w 0x11aa193c47b1c8d 0x3772254c42f08ea 0xce482244d988fe 0x2daa17ac2f5134a)))) (q (q (q (w 0x1c5c68345478c8a 0x164e00b821c8b17 0x1992302c1e11f19 0x2c22308c6010bb6) (w 0x14c105463d83da 0x32e2326c5c30b82 0x19c4776467d8e1e 0x1b7c1d283a70836)) (q (w 0x157c45286c309ba 0x19c626e8563036e 0x24436fc0631131 0x5dc6e8889a8e83) (w 0x13742b186710e82 0x5dc4d3889a82ef 0xbda0bbc6710e82 0x3eec379467180a6))) (q (q (w 0x1d2e1f686808e83 0x17223acc5270ac9 0x17223b4c57115ee 0xf8c1d4476d8d36) (w 0x5de28e81768ee3 0x1dde28886350ded 0x1702136c4e304d9 0x11623bfc64f071a)) (q (w 0x4923cbcb23161e 0x2aca00ac129002a 0x3b8a3d1c1ef070a 0xe823d3c3310656) (w 0x1e34491850d042e 0xd8c198832b0516 0xcc480547ad830e 0x1fbe2928fea8f9b))))) (q (q (q (q (w 0x494095803718cd 0x1b04392481199da 0x170240cc6e70dca 0x20aa40ec5710bca) (w 0x50c09e8d1f093a 0x40ec0298f1a893b 0x1acc60e846c904f 0x12e41d0483d8d2e)) (q (w 0xdc00c8ba49083 0x49409584450882 0xe401d85b090b3 0x2f9a437cc4f0252) (w 0x33a438c28b051a 0x33e21b82c70222 0x2762163cc5306c5 0x5409482b70072))) (q (q (w 0x2fdc16382e105ca 0x222404888869107 0x1e344058612922f 0x24c6081815c924f) (w 0x27724adc5e50b31 0x18c45649618056 0x1c43b497b8122 0x264e29a8c069317)) (q (w 0x29724cac71d1b1d 0x1e0a4cbc3870f72 0x2e943db831b8636 0x92410e49a5870e) (w 0x1e0a124c1c318ca 0x317c40682e3056e 0x269600189a50c7e 0x145a4d3c6151a61)))) (q (q (q (w 0x149473f446988d2 0x27761a08ede9367 0x39422cdc6210b35 0x13e45f586e50c42) (w 0x27b61ea897c93c3 0x6541f783f31c71 0x28a621384409433 0x16b251bc3e30731)) (q (w 0x29ba53ec5af19b6 0x13ac2294a6f8972 0x2aae2928b309527 0x2d5255dc3bb0ac5) (w 0x2b063008abd8b9a 0x2b3e28e84db0ac5 0x352a56cc1171ba9 0xfac1cb4af189d6))) (q (q (w 0x2bde08b8b4887d7 0x2682587c47b08d5 0x11ca4d0c47d020a 0xcc411d4b218a72) (w 0x2cd630386d69663 0x1cda59ec2bf1d3d 0x19625abc0d301b6 0x2d9e2e285c104f6)) (q (w 0x5aa587c525161d 0x1c4c6d24b69810e 0x2e362408cfc96d7 0xcb419a8da712f9) (w 0x1162196c4d50982 0x2a4a19ac4291f22 0x14746cc44c18906 0x2a4e344845c89ab)))))) (q (q (q (q (q (w 0x2e966f681db17bd 0x2eb670284330645 0x2c8a5dac6c71889 0xcb25dccfd70c6a) (w 0x180435a8a051e12 0x2eee5fa8c0c865b 0x2ef62b68fc719a5 0x16464dd8591089d)) (q (w 0x13144784bc985aa 0x34e25f3c09117c7 0x13242a74bf98cd6 0x301e1c6854697ff) (w 0x2da605c03108a5 0x16521f4c0c107d2 0x30762f78c198c2e 0xea2610c29b2025))) (q (q (w 0xfc42384c3b8a6e 0x3eac61c4c4187da 0x2bfe1c68afe988b 0x41ea627c4e71e95) (w 0xf442034c539846 0x129a62dc54f0a96 0x17bc3584c61835a 0x14746e846b18e3a)) (q (w 0x102c38e855e98cf 0x256e2b8895a98d3 0x1132637c02b1d95 0xac5104c7d89c6) (w 0x130468f8143089a 0xb3a260c1bb09d6 0x1c5463a4c7f8d3e 0x323e1438f5698eb)))) (q (q (q (w 0x328e2628c150a9d 0x3652653c0ff08dd 0xe5c61c4cad86e6 0x334e3899058999b) (w 0x18d419583311e01 0x33662ed829b19fe 0x32f266dc47f1cd9 0x16d458745bb8b76)) (q (w 0x25822dac6971b5e 0x74c2cb85990786 0x18042e68c7692c3 0x2cfe59f8168961f) (w 0x181267ec0cd0645 0x10541d44d05856e 0x170c02983ea9a0f 0xfae2f28571103a))) (q (q (w 0x17042e180531435 0x3446589864c9437 0x345e73286172005 0x33ae6758dbb0731) (w 0xe5a6a4c11708e5 0x37426a5d03b104e 0x2ba43844d4d820a 0x35fe48d890895d3)) (q (w 0x1eb26c5c3e707c6 0x6c09547ad8352 0x353200dc05d015e 0x10bc2354d4d88fe) (w 0x317c6724d9588ee 0x1b9433586e299cb 0x19f6292867c9b4b 0x36ae32485351895))))) (q (q (q (q (w 0x1bd2603c5e3180d 0x19c80446f593be 0x2bde0d78af693bf 0x2a0a6ddc39308dd) (w 0x4546dd4a8386e6 0x54c5ec4dc7885e 0x2f662718f8082a7 0x220c6e9c24706c5)) (q (w 0x37a60d483411bb3 0x32426f7c0990179 0x1c344944e038d8e 0x36a608a8da89253) (w 0x1d02703c3411f95 0x384e1a08e098c5e 0x2ec05f81b90125 0x387613f86588127))) (q (q (w 0x38ce01783c506f5 0x1cf271cc01906dd 0x1cf615f82cf05da 0x2c64727c27f05ed) (w 0x39142e24b19840a 0x391621b800d0ae2 0xba615f82e9059d 0x10cc34b85710589)) (q (w 0x39142e142c5886e 0xb162b882c505d2 0xbdc1f68111072d 0xc8400685c50b86) (w 0x15c415f82c50d42 0x15c416283230e7a 0xba60eb82d2858b 0xba4120810d1631)))) (q (q (q (w 0x1712162c2bf058a 0x1cf65a58ec11a02 0x340616282bf0ae2 0x40bc6d28cd70b29) (w 0xe4458c86590c2a 0x8242e285c300a2 0x3c2b88e27057e 0x38fc44e4cd7858a)) (q (w 0xcc4651897c9b4b 0xcf41a1850b0a22 0x22ec0d48b6f17de 0xbec6d288491156) (w 0x335a680cd011152 0x1ce266bc2bf1ace 0x1cf42878dfb0ec2 0x23c445b88c511a2))) (q (q (w 0x15c416b8d0119ae 0x3fba39ec2c5057e 0x15c42e187618412 0x1f4245bc2c5057e) (w 0x1b04328834d019a 0x15c47138cd71d3e 0x165a066c8b7057e 0x1f4631489db1c4a)) (q (w 0x28743508439074a 0x33416282bf0ae2 0xba2066c8b70c86 0x19b42af4cd7857e) (w 0xe941bd85950cd6 0x1a8421c84ab094a 0xbdc246873d0642 0x14458982fd05f6))))))))) (q (q (q (q (q (q (q (q (w 0x15c410485c5161a 0x22dc31682c5057e 0x33412082c5001e 0x33615f8d6719ae) (w 0x194c58c8fa10b89 0xafc2b880cd040a 0x30641d440cd916e 0xc8435084311cca)) (q (w 0x16fc1cb805105ee 0x32146958241057e 0xc8632280cd0ae2 0x3a255caad001d) (w 0x12ae255866d83b6 0xc842e2873d8412 0xc860668571058a 0xb142b8873d0b85))) (q (q (w 0xba41a6473d819a 0x2c6417b8b13116f 0x12ac10485c500a2 0x33416282bf0ae2) (w 0x33639e83210e7a 0x1662190c3930f31 0xb1415f8ab70cda 0x3362b880cd0642)) (q (w 0xb1606685e31145 0x166a190c435140d 0x166e0ed83a906ee 0x226a336c56f0f49) (w 0x1794452473d8006 0x1444f24799819a 0x76c0eb856f05ee 0x16e415f82d3057e)))) (q (q (q (w 0xf1c1d445b9819a 0x13cc29c86cc93cb 0x12c4217837308a2 0x2eb423984b11876) (w 0x1a842dc81111c0a 0x281e2b882bf085e 0xbdc1f886fd1c39 0x46410484730b92)) (q (w 0x359c503800e8dfb 0x15c421786a10dfa 0x16e406685e3057e 0x1da41028e4e8dfb) (w 0x8162dc82bf0482 0x15c415f8bad05d2 0x76c69e4769821a 0x2c3627986e4940f))) (q (q (w 0xafc1028a0705a5 0x75c7064a078ed2 0x19641a6836c9633 0x178c15f82090b92) (w 0x8fc1d185b9019a 0x15c41b98b19140e 0x281e3b482bf1fde 0x38725d6c34d1c39)) (q (w 0x229a60cc3a9176a 0x226a61dc8a916de 0x1e6461d8c8580c6 0xafc19c8c190c9e) (w 0x17243168a070bc6 0x1bf42dc85710412 0x1bf615f836d019a 0x1e663278bb50751))))) (q (q (q (q (w 0x1bf40078f151749 0x1bf63b480cd0bca 0xc8c2588ed50d99 0x2c0c06786a10922) (w 0x2eb417b40cf886e 0x15c0ef8ff30b92 0x75c111821d001e 0xafc2b881c103b6)) (q (w 0x16e406685e30b96 0xa6c08b82bf05a6 0x3342e580031136 0x44479f80ce8647) (w 0xafc2b8889b0646 0xb1437e85b90bca 0x21cc06685cb0006 0x1bf444c80cd0bce))) (q (q (w 0x44608b889a819f 0x3342f280cf1149 0x44662a8110819f 0x2264162c0911135) (w 0x21d404888768647 0x33c37e81108963 0xea47448b188223 0x1b142a88523040a)) (q (w 0x2c0c35084730922 0x3cfc1918321086e 0x17942dc86fd0222 0x15c415f80cf019a) (w 0x172470e82f6840b 0xc842cd800f0412 0x16e437e81110646 0xafc06780cd0bc6)))) (q (q (q (w 0x408a362c2050ae2 0x1554372476983ae 0x188c2b745558dc2 0xafc2db82f70aaa) (w 0x148c23884730d2e 0x33c08883230d8a 0x155606685b90dfa 0x16de73b8b590441)) (q (w 0x15543b0c7610b91 0x8142b882bf0b72 0x124462087608aab 0x3cfc19186c50aaa) (w 0x17942dc86fd0222 0x15c415f80cf019a 0x1bfc17b4555840a 0x166c00782090b92))) (q (q (w 0x44419183210a6a 0xafc06785b90dfa 0x8162aa82050ae2 0x11c424888b70fdd) (w 0x3cfc1918555040a 0x16e437e80cf0222 0x33615f80cd0bca 0x2292067ce650b29)) (q (w 0x24446141119fea 0x8fc3664205916a 0xe454c42099626 0x32c37740398076) (w 0x3a444d340cb8712 0x2de22aac6152006 0x76c4ff45b98202 0x376c49d46c585aa)))))) (q (q (q (q (q (w 0x6f46b146cd96be 0x540218bba8ddf 0x3bc7a1891305ca 0x3d0c2d182e48dfb) (w 0x30ac51a46ff81de 0x5340c947619e26 0x22de551900c90eb 0x3ec2012c59f0049)) (q (w 0x14c46a648c38a4e 0x54e1648152934f 0x36b2164c1b91509 0x1c642c64a07836e) (w 0x151e2f185468b1b 0x329a26ac43509a9 0x14a46694a35886e 0x2a8e29a8d8a9533))) (q (q (w 0x2862581c70d2049 0x14d46bf4a198a76 0x32e02180ca96f3 0x27825a4c1af1691) (w 0x174412449e18d82 0xb1e19f82c68493 0xa52196c5d90659 0x173c437429590e2)) (q (w 0x93e0d1824e90df 0x12f47ad8ce1193d 0x1932438c423073a 0x2e9633f85c304de) (w 0x2eb638a86c72091 0x122626f85210911 0x2ed658f901103d5 0xc1a086ff13f9)))) (q (q (q (w 0x27f63458eb88dff 0x1f043f6863b0f4d 0x16862d08b228fdb 0x34c17189fd1d55) (w 0x37e406285a301b6 0x3bc211800310e2 0x21c42bf8c9e93fb 0x2eee00184bd1eb6)) (q (w 0x30660f58cd11409 0x3e5c3f1836b133d 0x9bc2e14c3b81da 0x284a64fc695143a) (w 0x172c3218bad1f6e 0x24dc3824ca78e2a 0x1b1c28f822f046a 0xdec00483a90056))) (q (q (w 0x734342840b0822 0xf741548619043e 0x1c542e58ca71cea 0xc21d894d043f) (w 0x87c296871516ea 0x235210fc0030876 0x1a8c08888210102 0x217211ac003043e)) (q (w 0x108c21f84d31d02 0x38cc1e08091114e 0x8d621d823506ca 0x1a8c0888a9f0101) (w 0x24de26988d51042 0x2a7e700838108b1 0x21140a784df20b5 0xe042e0864f0752))))) (q (q (q (q (w 0x3e9c49b885d08b2 0x221411a88a70ae2 0x44441088d5153e 0x24435184230b96) (w 0x39ea22cc003043e 0x15c46fb8a9f8012 0xea402689b0994f 0x25a416f49b1872e)) (q (w 0x193c2e181df12d3 0xce44a681cd1362 0x37e407281b115ba 0x329c44285710702) (w 0x108c453893710ba 0x235411a84590a0e 0x2442e581111042 0x87c35184550876))) (q (q (w 0xce44b449b18006 0x29540e687330322 0x1a8c08885cb1472 0x25a646a88210ae2) (w 0x44415a81d105a5 0x25a251cc8210d46 0x28e417181b101ca 0x17142e081df0c9e)) (q (w 0x217465388851362 0x8d422c8507126e 0x208446a8571114e 0x10ec22a821f0222) (w 0x172c21186a30122 0x514250421f8006 0x1f243b387c12082 0xb7c34983450fb6)))) (q (q (q (w 0x108c0ef8eb71472 0x221435a859f0aea 0x1a8c08884551bee 0x235441085710b96) (w 0x5160018091114e 0x28e411ad03f0d25 0x172c0a287970a26 0x23542cf88210aea)) (q (w 0x404435a8b1f126e 0x108c0018091114e 0x2040e889e8828b 0x51400480818ae2) (w 0x44441088d51152 0xc2e586a30876 0x116604888a6828b 0x97c1b181991e71))) (q (q (w 0x18b456587610b8e 0x167c1a08d910662 0x8d415b86b505ae 0x404458f85070a26) (w 0x172c21186b50f2e 0x51432d859f0006 0x15d410f8091114e 0x1d8479b83628943)) (q (w 0xcc44e58507056e 0x81c1a08a011b22 0x12840ef804f0096 0x167c10f81450cb6) (w 0xb5c21190110d6a 0x2212027c091114e 0x3f9437a44a1819a 0x13c25046f5902e))))))) (q (q (q (q (q (q (w 0x1f72027c21f1152 0x21140d8892b060a 0x37e42698c3b10ba 0x227c78f8c190742) (w 0x2c7c3cb90110a26 0x229c45482010d6a 0x24401a804f1256 0x87c00185cb0846)) (q (w 0x31c6fc404f8b3e 0x1d9e5338f1f1466 0x3cc42286d31109 0x24ac22a80e501da) (w 0x2c41b080ae81db 0xb240ba882b00fa 0x49c4228c61001e 0x3b46fc803d0076))) (q (q (w 0x28ec2bb86930ece 0x12d444f859f133e 0x100c60c84d310ba 0x2c7c5dd87930f9e) (w 0x229c808865b0d6a 0xee21180910006 0xf6000800501bd 0x172c01e8deb092d)) (q (w 0xec3c487511256 0x3064269885d0362 0x196c5dd86b5163e 0x108c04888a72022) (w 0x51402780031152 0x1ed201ec53f043e 0x2114787807d98c2 0xf478f87e31bf2)))) (q (q (q (w 0x134c42e81b10076 0x2eec60c83a1096a 0x167c0a2865b0a7e 0x404435a8b1f009e) (w 0xc453821f1152 0x23ca01dc4230122 0x37c4cf403d8486 0x7ac4f3875b09a6)) (q (w 0x1ad48088b1f0dea 0x196c21188a910e2 0x15d42cf821f028a 0x1600080050076) (w 0x1445486ff0941 0x1601d8575043e 0x2c7c78f8a910941 0x22a443886b52022))) (q (q (w 0x87c0a2865b0846 0x1401d85750b3e 0x1d9c03e885c815f 0x306411a84b509a6) (w 0x211435a9011163e 0x1405788a910e2 0x51432d84230006 0x15d4027859f043e)) (q (w 0x1604888a70076 0x2cdc73a89fd0471 0x196c5df88a107ba 0x244453821f028a) (w 0x1fb201dc003000a 0xbfc08181f7007a 0x16840d885071cea 0x3064269885d1142))))) (q (q (q (q (w 0x21c480886b5163e 0x22a40a2865b177e 0x2444538423043e 0xec4228003000a) (w 0x1f74637800e807b 0xf418281d103e2 0x6c401d884518c2 0x306425a84d310ba)) (q (w 0x1ad458f901110e2 0xf744548bbf114e 0x51432d80051cea 0x24421185cb043e) (w 0x24445740058006 0x187c1e5403b917a 0x13c40ba403d811e 0x1f6084800e809f))) (q (q (w 0x30741d483910a8d 0x12045b540af8ae2 0xa400740b189d6 0x6ec16a8d1f0286) (w 0xc242438b7f1302 0x1ad46c840ed8e32 0xc2407686ac81e7 0x14946cc40ed890e)) (q (w 0x7445188ba4828b 0x400c698857103b6 0x17bc6d041f18bc6 0x6860d08d8c83ef) (w 0x3bc548905508b5 0x108c10fc4cf097a 0x110211ac091114e 0x2874121823b16ae)))) (q (q (q (w 0x1c4c3838b070ca2 0x108c1a088a90a5a 0xb8461682350672 0x3bc17181e91142) (w 0xcc43024235914a 0xcec52c80db01a6 0x229c2118235113a 0x3bc17082e30122)) (q (w 0x3c6c50f88a8846b 0x22742e581111256 0x8d435180050006 0x77c10881e91142) (w 0x3732088c0ef05c6 0x36c06982358b46 0xb8c00180c51bf2 0x32a062c11101de))) (q (q (w 0x3bc548845b0a1a 0xb261838dbc8473 0x8e644e84230471 0x108c54885a30879) (w 0xb8c088823910e6 0x266a11cc0ef05c2 0x10f445485cb0e26 0x31445282390682)) (q (w 0x3bc170811110e6 0x4462d18a90818b 0x3c7c30384cf14c9 0x2be44518a910086) (w 0x145428981111142 0x22a41a08a0105ca 0x10f418385cb1c7a 0x3bc04888a70846)))))) (q (q (q (q (q (w 0x10e0628005114a 0x2d5c6288b3106c5 0x49a062ce831226 0xb92088c05f01b6) (w 0x8e619c812783d2 0x21cc6b78b071142 0x35e217fc7150a5a 0x392c1d488a10472)) (q (w 0x3b5c17f86950d8e 0x22a438a852d0362 0x14452887301de 0x1b1c0ac4239910a) (w 0x6c47ae83551dae 0x1c5411c852d02b3 0x29e457942399152 0x46c11c82ff90ba))) (q (q (w 0x8e604888a70846 0xc162938abb1649 0x22c2201ccd91a59 0x11a221ec09100c6) (w 0x6c45a244979aa2 0xe8c6d78dca89a7 0xf5480745478d2e 0xf4c1e88b228aef)) (q (w 0x217c012886c8b43 0x187e0d49026804b 0x1b4e29981ad20e5 0x159a37acaa30acd) (w 0x27222b1c5630776 0x287237fc1a5053a 0x1dc4592475b8ca2 0x7a47094305860a)))) (q (q (q (w 0x10723cbc5d50ecf 0x18411047b58c5e 0x1f3e2ea8b548f93 0x1f6e0a784df0965) (w 0x2fd46fc85a30195 0x3c600180f11d6e 0x9fc1cb8051139d 0x9fe58983ed095e)) (q (w 0x2d9c61c83a3153d 0x344c49944af8ae2 0x53c57445a3827a 0xe142d847dd8d8e) (w 0x1c443218b3e8fdb 0x1b1c299870490e3 0x24de17e86ae9257 0x25a65b6869f1639))) (q (q (w 0x358201cc0370071 0x16e226dc43109b6 0x10dc5a845b98366 0x4924cfc47d01fe) (w 0x41ec39b8c2301ce 0x93a4d8c19d1796 0x4ac02e829f0eee 0x1cd439b8c230f1e)) (q (w 0x27244d18c2b1c2e 0xca419780eb01ce 0x93e1a081a91bd2 0x3bbc407829b1e25) (w 0x11ca3bbc0eb1786 0x4400783930eda 0x77c283862d0eee 0x3a645cb8f851766))))) (q (q (q (q (w 0x21b45e08bdb062a 0x238c123834117ee 0x26c4127476d81ca 0x37a4075876d049f) (w 0x6a44e48c2b118a 0x3ac127476d9dc2 0x26dc1d4424f9bd2 0x12d437186c3172a)) (q (w 0x196c5e287250a9e 0x1e4c40b83ab1e26 0x77c0f987790f02 0xc5474c8f851766) (w 0x1a8c29f876d1782 0x91c4d18ee10dd2 0x27246158de901d6 0x167c12781a90682))) (q (q (w 0x30dc26486d68d87 0xcac5d9876112fa 0x1b0c3b0c6b516de 0xd044d18c2b0b3e) (w 0x1b0e0d489c9048e 0xd044d18c2b0ec1 0x392441a4761848e 0x3c4c1d4829d071e)) (q (w 0x3c3c988170756 0x7cc00887790f02 0x3e145d981df1dde 0x2f044f783151d32) (w 0x21f45ed87610eda 0x268c77088bf10ce 0x37a407580e5048e 0xd045fb89c91856)))) (q (q (q (w 0x1b0e361824f0352 0x31da3b0c4f71911 0x382c168476d8b9e 0x1d9476c47778c02) (w 0x109421383a11bfa 0x312409547798d22 0x2f145ff4781824a 0x3e5428685090742)) (q (w 0x96c1e4862a901f 0xf26287882484b7 0x2e6a412cf8b102d 0x6a461947898f12) (w 0x18cc0f285ae90fb 0x18045378bc4918b 0xa361468f569363 0x114a4e7cab105c1))) (q (q (w 0x3c0459a49e986ea 0x23fc19587a70c6a 0x1ad419888090de6 0x287e5a68d4293fb) (w 0x2ca2518c2ab1739 0x2d5c3c54a398362 0xe8c1d384fa94ab 0x3c6459d8c3894cf)) (q (w 0x2ac62628f6a953f 0x202c1d0860f1eb5 0x288e0438a229577 0x16fe23985bf0e11) (w 0x1b5a56ec6c10e4d 0x2ba626485490762 0x16c2579c78d1575 0x108434682e3148a)))))))) (q (q (q (q (q (q (w 0xcfc39a468d8d22 0x2c760108370948b 0x142c61b4b259aa2 0x2cc648186f29653) (w 0x175c6218cb305c9 0x380a59ac34103d2 0x3cac7634b3f874e 0xfbc7b74b4581de)) (q (w 0x3c5407e88fa87df 0x20460ce881081fb 0x22fa3fdc5290ff5 0xf542d648fb9c56) (w 0x292e1d98a4a969b 0xd040f48c950de5 0x96612c861e96ab 0x34aa30fcaa11819))) (q (q (w 0x2b3a5b6c5710bc6 0x190c8024acf88ea 0x26a638d89a8972b 0x32d2563c4e3158d) (w 0x10346ae4a219442 0x105430d83ca9737 0x105627389e88797 0x25a2273c1091b75)) (q (w 0x3412096c131025a 0x14bc59f461b8572 0x2e762878bee92d3 0x22ca3edc5210fb5) (w 0x337a5fac0630122 0x30662c08bff876a 0x3d02616c52f1ba1 0x109400c83ad01d6)))) (q (q (q (w 0x4942a7812b084e 0x36439589771516 0x153a06cc19f098e 0x2ad4571472b87a2) (w 0x22de45b8002956b 0x352261dcbf511d1 0xf1c3154c498a6e 0x231c00288b88c57)) (q (w 0x2184002885e98c3 0x101c743860e90bf 0x10f445f44078762 0x31be4bd88ba887b) (w 0x39bc65283b51c71 0x32962648f68992b 0x36cc31483c702e9 0x32ce0698d22994f))) (q (q (w 0x1a0a4bcc55512f1 0x156e2ad8a1b9436 0x81c1cb83a30fa1 0x19342e185c1047a) (w 0x1440ca42078ae2 0x2c4c70e8f450502 0x1794040428187da 0xe5e2c589788103)) (q (w 0x41ca3e8c3e70831 0x11ec44e4b138a66 0x1c6423d817699a3 0x335e1bb83a899a7) (w 0x129636584a51aa5 0x2de2365c9951139 0x15a25bcc64f071a 0x3b44224cd98826))))) (q (q (q (q (w 0x3406198878c99c3 0x203a682ce671135 0x2b6c44247818f02 0x350e4c4844c9a7b) (w 0x38926a6c00710e5 0x16542cb8cfd121a 0x34ac323866b0482 0xa6c30845958ae2)) (q (w 0x305660a897c8c23 0x33f60488e41114d 0x1aa20b5c30d02d5 0xb0c169430d8e32) (w 0x4ec4ba8d149ac7 0x14262848fa89a2b 0x35fe1c685371b29 0x112a534c60114d1))) (q (q (w 0x27a26c5c42f08ee 0x5ca4f4c3a91312 0x13d4047817502f6 0x5ce0508c30811f) (w 0x203c3c6833f0519 0x285c195828d8352 0xc1c69788a30662 0x22a42f687a9114e)) (q (w 0x15c44b080809863 0x14e42dd40818bda 0x33be4dd8cee92c3 0x17b44228acd1131) (w 0x1a8c4a282c8959b 0x23f44c08880928b 0x1b3c1858b7f035a 0x2444c88e6c9103)))) (q (q (q (w 0x22065668881114e 0x10ec29f848b0591 0x22064408945159a 0xe4c08a82011751) (w 0x2b3656b8844928b 0x14bc190831d18f1 0x220466d8844863b 0x286c2a983ea8643)) (q (w 0x17942b88a1705ae 0x39ea1f5cd931a8e 0x165c71981db0f36 0x154e2f285711a72) (w 0x154c653823d1a21 0x15c450b82d7095e 0xccc7a645538bca 0x33fc31b84028f37))) (q (q (w 0xb92201c5db0536 0xd8a30dc2e10c36 0x3a844a448819fba 0x1f603e8cbc9437) (w 0x329e42280ed1139 0x1f603e80ff1979 0x31f25b1c10516c5 0x193c6a14c7d8862)) (q (w 0x336e34e869f08c6 0x39ea4efc1b313bd 0x351c562837b17f2 0x17942b886cf0612) (w 0x3b225fccca71a8a 0x361267fc65113e2 0x1c8c32382410582 0x351c562843919fe)))))) (q (q (q (q (q (w 0x17942b8853f0612 0x75c1d28ca71a8a 0x2b7c4ad4d11801a 0x3f8c5fc8d1115bf) (w 0x1b3c1908a1705ae 0x35142f28571108a 0x17946a2904f194e 0xc8450b82d70ae2)) (q (w 0x21725fcc89f194e 0x3a688c333035a 0x4f468f80fb1666 0x2cce4228d110286) (w 0x329a2d1c1b30b45 0x211449e8bf914a6 0x15d479d8b331146 0xc24190887317f2))) (q (q (w 0x34bc774493d908a 0x226c4228a170612 0x2ea249ec93d194e 0x31fc4964b33822a) (w 0x14fc1848cf30e46 0x24f423f86cf194e 0x17a4566492d908a 0x229a496c93d125a)) (q (w 0x11fc44f85e512a2 0xc244cc493d925a 0x2fe649685e5114e 0x34460488289115d) (w 0x2fe446d8d85917a 0x24f64968321127a 0x107c16084a50751 0x194471386e30482)))) (q (q (q (w 0x351439786c10e16 0x213442a85710bca 0x24f64968ca7127a 0x31145fccf5f1fa1) (w 0xa6c44f85710bca 0x285c1a0832105ae 0x36361f6893d1152 0x3f440cc81b31101)) (q (w 0x211449e88a90682 0x285c16b8571188a 0xc8443d85e507da 0x95c547487b9b1a) (w 0xa145ac80bb0126 0x11c0048bf90127 0x179457d8c451872 0x23a443f88d70ae2))) (q (q (w 0xfcc1f683e710f6 0x24b419082d70c8a 0x24f44548a170682 0xea1f9c3a3108a) (w 0x2d8a01dc47f090a 0x344445e887b871a 0xfcc6a288db0076 0x2114653892d0642)) (q (w 0xfce2f28ad48077 0x38745b3823f1e69 0x229c1848de50cb2 0x14fc16b853d199a) (w 0x285c49e892d0642 0x17942b8803b108a 0xee653889f1a8a 0x21141f9c47f07e5))))) (q (q (q (q (w 0x269c01dc89f0076 0xc8446d8d85108a 0x2b54422453d925a 0x9fa32cc53d0bca) (w 0x13404983630332 0x34e430a8b670fa2 0x121445384b106f6 0x333454f80090cb2)) (q (w 0x24b4190853f05ae 0x285c49e88a90682 0xec1d283a7108a 0x14f46a285e50ae2) (w 0x14f442283f3194e 0x13649688a68077 0xa434f8dbb00e9 0x4f409f82cf0372))) (q (q (w 0x228a03ac30905aa 0x1d2049c04d0f0e 0x22a203ac321020a 0x285c746870b1392) (w 0xc84439829b009a 0x1d442e81a30126 0x31540264075994e 0x226a049c0751136)) (q (w 0x13403a80930512 0xee01d85750642 0x12144538c551322 0x229a01dc92d0076) (w 0xec422404d98aa 0x1d66bf83a88077 0x24e04f83570325 0x24e0498b6917a5)))) (q (q (q (w 0xcc4146427f8296 0x18b4079428d8656 0x10c480a85c08643 0xfce22684530d36) (w 0x1c077850f08b5 0x11346058cca8963 0x3bc22d453d801e 0x2274258887714da)) (q (w 0xb2401d8421085e 0x32d450b88a90bca 0x12c62f28ab90012 0x179455c80091969) (w 0x23c0be87048cb3 0xdf41e282d31a3a 0x262a0bec00908a6 0x5f443bcb7f0512))) (q (q (w 0x1a5c34f842f113a 0xb2401d84b10cb2 0xea0bec5e51572 0x32d2258c2c910ee) (w 0x5f4352865998fe 0x5f62f28ab90012 0x4a243bcac3114d 0x2ec4398881960a)) (q (w 0xb4c0cc81dd04a6 0x171459d804b02ea 0x1a7c34d837d078a 0x12c465a845307e6) (w 0x285c44e898b01de 0x2ae400482c90076 0xfce55c8dc702fa 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,66527433515093),(2,123703179010133),(3,1026874047126118425),(5,125358822826131),(10,17593863946245),(13,2951623180726640427013),(15,69825632911422),(18,47152682302493003382161436),(19,66498889792906709446082693),(28,47832446869511),(29,16711999512),(30,72845898136035275568423069),(33,8301795989340784353305),(34,8191327264454791602311),(38,14228095063),(39,1139534411521564812),(49,139102516093015),(58,9187519000082476867788),(60,92369178460297),(61,131953274978448),(62,8523395679932774555780),(63,1787976884513071108),(64,623997044287580282018101395625),(71,959379433390973085),(72,16979255381),(73,9408839364680615149713),(78,981896878684758151),(83,6494042131851214160008),(84,4612194982366663966756),(86,5476443726140886613743508215889926),(87,75264524642111616764641415),(88,1148554809278374045),(89,12282265753),(90,8892262985418631422092),(98,309511307094129418457663668249),(100,414377896640176147),(101,3763487110844574400551),(102,15504023735),(103,71335183677961896652873934),(108,436895896790343705),(110,9335079445718407315613),(112,10201341985),(113,1085494518219399313),(118,16711950489),(120,36573216159660210968133651),(121,69827377872951),(122,6788964835606573916252),(126,1031428780622012569),(131,7969822202791223042183),(136,382828509992763397),(147,463904850170945558),(150,7859141721854479245445),(160,140202833535100),(162,9408852906269715611783),(163,455617248347862551842549194846),(164,1819516375555899421),(168,990894732896002188),(169,14429937811),(172,77380661380305079206600861),(173,139104865656919),(174,104465886814358),(175,127006345191593),(176,33852062992223840661471248),(180,9187550532977523703905),(181,623989487800145833644491251852),(185,62568405198181712555810952),(187,9445872500154771898583),(190,75264229494203688767127765),(191,7674638251220450508936),(193,1004423673720004748),(195,563003285842878496),(198,34155475169369097972744221),(205,62128917299217),(208,34087612162065),(211,436899197472735261),(241,9445881505701805949078),(245,30226540096645993136242764),(248,72846562344937014544728246),(250,5963285945831363328468749115490313),(251,1121528813736173783),(255,9335178527112722800837),(258,1139547059529613432),(259,41875550234859311318177533113709019304),(260,76776087835077566113988807),(265,707145415577936006),(266,207181527455539206),(267,563003284902903825),(269,1157563658807279743),(271,2535553768335208442929491600416774),(278,70126220762169095992148113),(282,17447882224783805668369207009116045316),(283,279803768650400363507358105629),(284,72846082423288589544235033),(285,222105577119788),(290,9445746397716005126289),(292,463926289976598566),(294,1315111021287088132),(295,572010482681225241),(300,653664985577188064356934426630),(301,138554371768461),(305,76473413554722351499968669),(310,140202431127709),(312,72544109497576526230200526),(313,8412706206641659576477),(318,68010157747887788702957702),(319,9408839364680615092369),(320,5152348606011456141036461751853216),(324,1139536064345866327),(326,4612194978517433638937),(328,139103052759068),(329,1153061708514443439),(330,33853243727977340482306097),(338,855784546461073543),(344,131956429430928),(345,633902377990552206066352316566),(349,6715317487940734992405),(350,1139536614907355289),(354,16980295765),(355,30239724142614),(356,136904701575337),(364,563003834994483255),(365,38387195193890916597440534),(371,972895731106103391),(372,15369388205),(378,534855083523314634201018392686),(383,702645113142812754),(384,8486204919017993052181),(386,77379554472072916932026528),(390,1139547610493493464),(393,1153060609606852781),(395,140204713058517),(396,30829748429675369062522886),(397,118780577708301172588511270),(398,77078356174454473648431291),(400,131400163369015),(401,16980295892),(402,633902377916805766566206816407),(403,1148554809748234455),(406,4686036011203685031965),(410,563009333156831302),(420,1143976431450398752),(422,140200551833772),(425,76774980719650129333895310),(428,76774980719648480066453646),(431,8560329651539981819929),(436,382851053470777349),(438,1040435979809603719),(453,6612337908430164117279736797970438),(459,77380587629366378084737121),(464,224306412503116),(471,62126098341920),(479,594278926303732231058777817224),(484,572025878663061551),(485,76473450412173454421926028),(487,77682819084269485421142173),(492,38387453479846891496267846),(494,126459139006569),(495,10469253145),(496,8265136760400524206236),(498,743160466218213477),(500,7637744768020833730696),(501,5192913425520954070325312720912544),(503,15436669071),(505,616563963442926346623465988294),(513,4686036006804833083433),(515,33853944789822183766851600),(522,1013428677710028933),(526,495452590638030889),(527,140204713124045),(534,14351972260597132320786),(542,1139537163924217958),(555,51682885181459),(556,8322211925),(559,207181527455547398),(560,69825297104947),(561,9408961004756541432034),(562,53327991848968),(564,3542202753600629358668),(580,1153045214363517085),(587,29017724939481407440912404),(588,1026939476592181413),(590,972878685320454160),(592,15504023606),(594,8523427207879213932722),(595,120957017759891),(596,1013431976379195590),(597,8560320698775009116294),(598,3579060193706555678737),(599,42208100627672544263590092244939882664),(608,8302007727799147929753),(617,9445872500154570481821),(618,1013430327178879111),(619,959364587702108307),(620,9408979025201223631001),(621,123709756711065),(626,140754468692125),(627,8523368657784918974599),(639,1135030266232471708),(640,16845832356),(642,33853944789819433645621292),(644,53332421566486),(653,12913288357382778961998),(670,990910679572693126),(674,1148555359436914863),(675,9261301474976778084557),(681,345768760524454976080823694124961963966621),(682,9335137995816192155860),(685,348489191548201966848297827040197736841377),(688,88255422205017766615908356),(689,9445746397715736666272),(695,12819292332),(699,69827377619015),(701,9408924967160610447532),(702,101166412349574),(707,3837377684775725506565),(709,76473745654668521815842913),(710,1139547610292166869),(712,1049457474729033893),(713,3837138962656239099909),(714,5213176027479292903928661746024605),(717,9335083949871146320005),(720,69827377635407),(721,118759605084305),(729,468400752277250055),(730,5172635970095348083144870864814295),(731,8855121781695761948710),(732,101165338599559),(733,1040453574210543748),(734,62870636653085369849487502),(735,5172633488774476053746941877870742),(770,17531453724441157293981700),(774,418881500093194260),(776,563012083211083817),(781,2287643987311497232388),(783,257516917126375170616282202118),(787,455617247499249269109257125975),(789,1135037413527888044),(798,4058752127208975163439),(806,71939646596776408078729384),(812,1026939476591968388),(822,968374537145385126),(824,7342659925882862485639),(825,4612194982366664065072),(830,77078356133924276428005582),(838,67103315556994605969236006),(856,9187564042126735638712),(860,990887587077161117),(863,9445881505701604622486),(865,38387859344250806005465113),(866,15369437318),(869,1121528813870317664),(870,7423673912400549873440004898406470),(872,702640708921819161),(873,9408825870374407446678),(879,139096341798996),(887,77077913344508114605678737),(890,633902377437149884406499500192),(894,26297235908875983368978457),(895,572019278774214673),(916,213856219611140),(917,436901396831920160),(918,216055242866692),(919,1148554809681158351),(920,8560118009300698333224),(921,113263389155483),(922,213858904293420),(923,222652312633348),(924,4685909891720541315092),(925,224851335888900),(926,117655865196629),(927,88520954478620),(928,4685968447862754230310),(929,3252489),(930,88520953921552),(931,3350793),(932,1153060609002873059),(933,77380144848943670346965168),(934,3318031),(935,3350799),(937,247720521641435143),(938,10847144930335655264275),(939,1008875592206434328),(940,9445746396616157954208),(941,1148555909729673388),(943,3252503),(944,1139528917520515229),(945,140204511453359),(946,3350807),(947,4685981958661636284457),(948,1139536614974324909),(950,544994935452770372),(951,3252517),(952,119860794851527),(953,17114587340),(954,3350821),(955,6789203528585847824485),(956,2576078971043255406898245378867224),(957,3252519),(958,12483657775),(959,9408884439714182652111),(960,309519165554809368008336810004),(961,216057927548972),(962,1787960941527588882),(963,1139547611097522392),(964,3320792278522472734724),(965,222105241501740),(966,224854020571180),(969,216060075294796),(970,220458121805900),(971,572019281995685929),(972,77077839584555616085573810),(973,1013398437045968920),(975,30829748465705265861550086),(976,508960089374457885),(977,463918594066161671),(978,968378385771675814),(979,4686035996908288835630),(980,1148557009912397993),(981,12819243040),(982,37782510923154717495468049),(983,3252549),(984,3318085),(986,4685981958111746252841),(988,3252551),(989,12416393256),(990,3318087),(992,222657145061452),(993,14757823148216879308818),(994,2039991),(995,15052948535398095282194),(996,3837138962656239230993),(997,224307217989731),(998,26576134190),(999,4685981960860659482665),(1000,1080995317242536140),(1001,69826370846779),(1002,3318097),(1004,53881573171255),(1005,1126023616599310493),(1006,631421964071223011381980954781),(1007,633902377437140877206640754848),(1008,1824013929413140486),(1009,1842018978516606982),(1010,1035923583082487951),(1011,1148550411231920273),(1012,76170591758970140204089500),(1014,3837386691975114440711),(1015,1148557008301646014),(1016,3318111),(1017,4422080338314117699579800034803847),(1019,572024229395554336),(1020,3252585),(1021,77380661380305079072579744),(1022,125352446599209),(1023,76473450434700800018735264),(1024,77380144857964065217847501),(1026,140754468700371),(1027,3285357),(1028,572024230469156911),(1031,15053106176229332672544),(1032,30528771529027800445165588),(1033,2109620692289712716710386317246500),(1036,9335169525961855860956),(1037,62128917037073),(1038,1121527164602982598),(1039,8855464076159304409142),(1040,131956697145449),(1042,1652882090032988199),(1043,1148550411634647175),(1054,9261238420729274294334),(1056,15053106167432971141196),(1068,27808430148951556166459412),(1071,8301998720048258031644),(1079,36573806527539157284364295),(1080,77078208564476386293039201),(1082,8191210155471317213326),(1083,1134976931596001335),(1085,1040450275608486041),(1086,563003285440167961),(1088,648540888477409302),(1089,2287643987310893277206),(1115,8855473075661977608277),(1121,123709488275639),(1122,4169432591651031081001),(1130,131956831363177),(1132,1117018059497611305),(1145,67102135280663800793243798),(1146,689131017068421254),(1147,84122438606985),(1148,12349448325),(1149,77078356138419077612617814),(1150,12349415557),(1151,69827377741886),(1152,51682885672982),(1153,67626139820100),(1154,563009333223923780),(1155,69825297276990),(1156,9408812373322977894598),(1157,3837386676579804168214),(1158,112713163579546),(1159,631425893781112969947026628630),(1160,1071984270166614182),(1161,391843406298685460),(1162,4685981958661636407358),(1163,1139528367697477686),(1164,131956831232041),(1165,1153061708313116883),(1166,120960977666261),(1167,67624126308374),(1168,15101321420),(1169,423386197889835033),(1170,138003475005653),(1171,37480722248663321169739820),(1172,1148557009375371469),(1173,140754602909886),(1175,87971467518092),(1176,12752183449),(1177,10268893316),(1178,707149264271319181),(1179,136904768684215),(1180,1148557009912430812),(1181,495453140528439366),(1183,119307280253012),(1184,119305065365528),(1185,119307280253024),(1186,8560329703775375007879),(1187,4649007398023202455628),(1188,140754603188444),(1189,140204712927452),(1190,17114325164),(1191,119307280056404),(1192,1148557009912398040),(1193,4464621033075656753200),(1194,119307280056406),(1195,1148519072331612310),(1196,123709488251033),(1197,1121523316177797284),(1198,972895727079120967),(1199,140754603188460),(1200,1148544913069760644),(1201,12349456553),(1202,463926291520102405),(1203,1040449722765156487),(1204,9445881515601102069975),(1205,722988418703537072615662600196),(1206,3172948079714691497988),(1207,828748653367836808),(1208,1040455772629491847),(1209,626473221911560921773664239648),(1210,7969714099905612619909),(1211,436895897662758937),(1212,9445872508951670333652),(1213,1139533859148005463),(1214,3320765255823988736044),(1215,8486511172590022500448),(1216,1507475),(1217,120960709206169),(1218,1153060607593136300),(1219,1783455692431409196),(1220,121510330744989),(1221,8412679160297299820569),(1222,105015844151461),(1223,1153060609002676381),(1225,140202699579596),(1226,1121528813870391512),(1227,25994783133577488414113798),(1228,1148557009912398008),(1229,140754200363177),(1230,1153061709319979213),(1231,1148541614467260563),(1232,123709488152729),(1233,69825498669118),(1234,6328060360930043518645164202552585937837982801384810601562116),(1235,136903896260761),(1236,76473450434700799750308045),(1237,139103053660317),(1238,9445881507353825247385),(1239,1153060609606819997),(1240,15053106176229601189969),(1241,1148557009174143191),(1242,1507511),(1243,127007486173270),(1244,14967038078),(1245,118761551708365),(1246,981903480318476494),(1247,1148554806459515033),(1248,62126568054816),(1249,572019278774345760),(1250,53198639728292136364343429),(1251,136901613240344),(1252,69822679744544),(1253,69822679760934),(1254,77380144799411771899838671),(1255,391851654649405462),(1256,1017933926738911410),(1257,828762948696899750),(1258,1153061709319880926),(1259,76775645027646455489609894),(1260,2140029502323630850052),(1261,76171182117838041390874820),(1262,69826370789398),(1263,936832844864520327),(1264,1148557006959018141),(1265,623994323909329218578687262853),(1266,130306960736462),(1267,3689754181594427990020),(1268,8043753310768690602117),(1269,12349530276),(1270,28715308972093318854197292),(1271,139102919516317),(1272,12013912236),(1273,9335097462319832735908),(1274,4058752127206357917734),(1275,468429892288651341),(1276,108313439338637),(1277,1004420926618452022),(1278,4686036006803893559358),(1279,12349128836),(1280,69827377741879),(1281,7010591510958058078358),(1282,69827377856604),(1283,1013423728363749521),(1284,77379554490089513927573649),(1285,53332622934041),(1286,8855464076159572877366),(1287,633898146676441616215547707565),(1288,77078319244940828349309135),(1289,9445818464106941382829),(1290,572008833883758630),(1291,2039862),(1292,9408807865323961450646),(1293,9445881522747592097998),(1294,140204578291884),(1295,72241804080033096134967464),(1296,1026939476591558788),(1297,72845455256526777952116878),(1298,2056356),(1299,62870046267194771252543621),(1300,50583239294995),(1301,120411020517526),(1302,8412471985919958523928),(1303,130300517498972),(1304,132503634845841),(1305,218254266122244),(1306,972895730300821651),(1307,126457864577158),(1308,9445746394416664912029),(1309,125350030385157),(1310,131956697178221),(1311,4685981954810124247065),(1312,31434100668023790842880008),(1313,1031445275444158597),(1314,1751934893556162604),(1315,136903762026582),(1316,436871705521209361),(1317,68727664648261),(1318,127005875298344),(1319,1507382),(1320,125358554259621),(1321,55615199897255308700688469),(1322,25691813696313194063241222),(1323,125906430910637),(1324,563003285440184340),(1325,463924093772226582),(1326,217707194990636),(1327,16711606436),(1328,563009333559468052),(1329,1139547611097506004),(1330,68726725247027),(1331,1135030266232471759),(1332,4612194982366664163396),(1333,16711491718),(1335,68726725288027),(1336,53332421550148),(1337,7674638254518985392264),(1338,819724958753431584),(1339,136903760986196),(1340,85772108210197),(1341,6789226075723525390368),(1342,98531513050719486512644174),(1343,1475820599486753849348),(1344,79172421296209),(1345,1031446924644491461),(1346,990879889489010821),(1347,76473782494107423305220253),(1348,69827176046639),(1349,436900846605959197),(1350,136901949841558),(1351,9335097462319832473764),(1352,391858252256043033),(1353,67625804152854),(1354,1148555359906676919),(1355,391859901523484697),(1356,9408961000907780808911),(1357,117658214178902),(1358,1139532216055480524),(1360,468396903785209861),(1361,9445881502405955821775),(1362,139103053717710),(1363,999917878962200726),(1364,4169464113549619372064),(1365,1148541614467752086),(1366,8560320698775009263749),(1367,1126024165952250003),(1368,563003285574426692),(1369,391851654179504153),(1370,972895731307708550),(1371,108313841909894),(1372,120960776315014),(1373,1010196855121254340687550840876),(1374,4685981960860659916848),(1375,140203706269883),(1376,4686036006804967432240),(1377,572025878663061559),(1378,1121523864859771033),(1379,120410818740381),(1380,563017031214735452),(1381,33854018585804027250196524),(1382,136904768675864),(1383,9445746396066402181280),(1384,113260906021007),(1385,62128917282833),(1387,136904768675993),(1388,1148536114761842854),(1389,140754200363191),(1390,9482775009797043257568),(1391,75264192600718290529656996),(1392,1067415241476603952),(1393,118761685950660),(1394,9445818464106941358256),(1395,1121523864994226360),(1396,563017030140936269),(1397,140204713124060),(1398,562997787881611289),(1399,7674638264415596716168),(1400,123709488275613),(1401,2535578529251540516355800075452460),(1402,1139547610023633080),(1403,8191322743263783526545),(1404,1121528813870391480),(1405,1121523316177813670),(1406,990887036516016273),(1407,8523409190731657134287),(1408,1013430327178879174),(1409,9408979020803848446135),(1410,79167588868105),(1411,1153061709118447806),(1412,495453140528439334),(1413,1148557009375469775),(1414,1139548160517644493),(1415,563012082741321796),(1416,42540407589477549259031706479166587036),(1417,9408825870374608806038),(1418,38387490413869084560539692),(1419,6382978816356022435886),(1420,1031448573240705197),(1421,572019281996062758),(1422,1459221259950268437),(1423,563017029469773901),(1424,1148536116573946006),(1425,69827377872990),(1426,97926681165491703145660485),(1427,77380144799408473029337248),(1428,2576175538829759720132764454305838),(1429,77379554476576516559077533),(1430,1121523316177961144),(1431,2056376),(1432,4685968441264476553278),(1433,70126220933327874010955911),(1434,549710667369640007405794680873),(1435,126451958226985),(1436,1153060609606951141),(1438,1148557008368713911),(1439,9445881515601102094555),(1440,123709488038041),(1441,15235219620),(1442,4685972942113311342617),(1443,1080989263015518249),(1444,8191178622027387027601),(1445,125906430869637),(1446,4058752127208774164559),(1447,101167352111254),(1448,9408852906269715611798),(1449,468400752277233669),(1450,572017632728244265),(1451,1824004580007124998),(1452,131951059410985),(1453,1148519072331563158),(1454,990882638469505157),(1455,544992186539229222),(1456,139104060407931),(1457,972895730905170073),(1458,136901949841543),(1459,76775645027646455489872070),(1461,9408960997608910422173),(1462,132506655170733),(1463,69827377872958),(1464,100066028134454),(1465,138550680191030),(1466,9445881516150320775340),(1467,140204578554060),(1468,9445881510652360188111),(1469,138553901416550),(1470,1278077),(1471,2064540),(1472,37783101318059662709923844),(1473,131949516365865),(1474,17114259609),(1475,9445881516150925017260),(1476,1130533264211607716),(1477,1153061709319807201),(1478,1148554809278374072),(1479,118211795779737),(1480,990910679572594820),(1481,131400163344439),(1482,9408924972110761935031),(1483,69825297080375),(1484,1153061709319880919),(1485,1013431426220269713),(1486,4686035998007800537120),(1487,77078245372382394145046678),(1488,8892375605650314879142),(1489,69822142816288),(1490,4888650045273936100151234779332776),(1491,9408979025202901713068),(1492,70126220933327874010955926),(1493,508960089911697440),(1494,1148550411634614491),(1495,215418190967795064966951804934),(1496,1157564208629399648),(1497,572024229395554366),(1498,2576175541549510750351607013744722),(1499,1148557009375387838),(1500,4686036006805034360880),(1501,4612231015561058508885),(1502,468430992873742368),(1503,126451958227045),(1504,558478242718515228),(1505,1787959290313760772),(1506,1837530776884428881),(1507,139104060407987),(1508,1049457474729033912),(1509,184665178854596613),(1510,563007134804648013),(1511,3173083187703512612868),(1512,4648863265240792809516),(1513,140199410892957),(1514,257510570782376071020819980296),(1515,76473450434699700372865184),(1516,986405427121201292),(1517,14429692051),(1518,118208037175428),(1519,136350717477016),(1520,999917878961922198),(1521,9372080965826292457557),(1522,37480722248671019093557292),(1523,9371513496330056687701),(1524,15089819488501457166344),(1525,140204713058524),(1526,9297978721614351212598),(1527,563003286044188704),(1528,1153061709319692478),(1529,1139547611097309341),(1530,1139542655241158743),(1531,34088551653395),(1533,572010485097603104),(1534,76473819441648114920554656),(1535,4132561619850535206916),(1536,4501460462632102674469),(1537,8191322747111268819079),(1538,1080994217999442092),(1539,1085494519158989007),(1540,45633893752854),(1541,990910679572848773),(1542,3099179116718851145732),(1543,1148538315932745878),(1544,11946795141),(1545,3099179117818564100100),(1546,309512213788597724866498904108),(1547,8412517030714942922906),(1548,4132561602806427197444),(1549,33853944789827131569438764),(1550,9187564042126802657476),(1551,140754468642973),(1552,508963385493471268),(1553,1823973793681547270),(1554,3837386691973973729321),(1555,572019281996062790),(1556,4649079440771954163756),(1557,69822679752751),(1558,1148538315999994006),(1559,1067415241476603984),(1560,75264155427950332706742297),(1561,563003285440167968),(1562,1148557009375445175),(1563,37783101318059662709833774),(1564,70126220951332925597876358),(1565,1080932088410931287),(1566,4575283472122811891761),(1567,3837377657284981891077),(1568,1076479072627450006),(1569,4685941425713019543593),(1570,70126220951332925597876375),(1571,4611947252495750840324),(1572,968389382498730167),(1573,1148557009375576286),(1574,631425591586668718407550746814),(1575,77380144799408472895103136),(1576,222105241526313),(1577,16624242796846328007794694),(1579,1148557009375445182),(1580,1035953266741813289),(1581,101553901355201108105232400),(1582,69822209974304),(1583,468430992672219143),(1584,9371959417022582866041),(1585,382828510462550021),(1586,486445391383175204),(1587,1013430327178879126),(1588,75264524615086170844102863),(1589,3837386691975785865248),(1590,30239724216352),(1591,1139533865389334624),(1592,1135029716073300092),(1593,105007051849766),(1594,77077913376038260135559344),(1595,486445941273698372),(1596,1148557009912316094),(1597,468429892825489444),(1598,120411020501149),(1599,1728696),(1600,140754468700324),(1601,37480832969669508069965873),(1602,139102583955577),(1603,37480832969660160073408558),(1604,120960709206212),(1605,8523595835),(1606,140204713058477),(1607,436883251869851673),(1608,77380661420845722727334094),(1609,1783495277937418316),(1610,802221719300356454291347898377),(1611,15089860038491833032708),(1612,1148548762098712766),(1613,999917329072046230),(1614,38386863166017186210103340),(1615,77078282337941882249027756),(1616,1139540462862188716),(1617,563003285440143392),(1618,314474553005990655443782287404),(1620,139105066926284),(1621,463926292258414633),(1622,1031448024223228109),(1623,1837515932202229766),(1624,549710667369743584149977751590),(1625,247613700334958727173232443396),(1626,1026939476592181380),(1627,1153060609002873019),(1628,77380661434356521609445582),(1629,1837521980522930254),(1630,8523395679932774531204),(1631,990904628702060689),(1632,9408961006405741690977),(1633,77380661366798129219485894),(1634,1153061708514443436),(1635,1824027674583752780),(1636,1153061709118578863),(1637,1728676),(1639,1026922426577371176),(1640,136903762042976),(1641,1139547610023682263),(1642,3006759),(1643,1031444175261311109),(1644,77379554481080115515359377),(1645,631424684228144651341384802461),(1646,1643868844672458756),(1647,33853944789819434383802372),(1648,16711950360),(1649,68726255427661),(1650,3837386691972967055367),(1651,2089231806845254059076751080964100),(1652,7674638256168252850309),(1653,77077507502626044578029774),(1654,454914145603756037),(1655,8302030247448498815182),(1656,123709890928846),(1657,140754200223897),(1658,4169432591651232735311),(1659,53332622876701),(1660,572025879736934494),(1661,1139547610023649464),(1662,53332153114644),(1663,77682892826204836049076396),(1664,224858516963374),(1665,1148557009375469789),(1666,139103322153046),(1667,1085487370991157393),(1668,86322065752196),(1669,8892375604549394137252),(1670,1148554809278136473),(1671,8302007711854417354902),(1673,7969822190145161535621),(1674,7969714099905612628113),(1675,72846304058987637320040653),(1676,1035946675980648595),(1677,572019281996005438),(1679,972878685320454279),(1680,572024230469492791),(1681,3689691126247949647876),(1682,62870636653085369849487496),(1683,8855473053120378626103),(1684,1139548160047939757),(1685,1085495068914892973),(1686,572025879736918108),(1687,1148554810352263352),(1688,1085497268072390820),(1689,828746453807603844),(1690,1148554810352246968),(1691,6789122479188201316485),(1692,1121526065091354820),(1693,1121523316177084485),(1694,140754200363062),(1695,12282159236),(1696,972895731307823254),(1697,972894631594934429),(1698,1121527164602982497),(1699,1153058409308528824),(1700,999917328870719671),(1701,9408924972111030304974),(1702,1026913080527470617),(1703,508966138433806372),(1704,52232909922324),(1705,1126026915805282482),(1706,1130507972356915350),(1707,53327991848980),(1708,139102516609181),(1709,68007870329103000978653317),(1710,123709890871453),(1711,9663946777),(1712,1013430876733325465),(1713,1343635),(1714,76473450434700800018350225),(1715,15369388165),(1716,8301967182757513920662),(1717,36573585126071832366473241),(1718,1121523865665077374),(1719,9445881521099398504670),(1720,140202162692249),(1721,9445881516150522241214),(1722,8191286718314249896081),(1723,1153061708313141438),(1724,1153061708514320574),(1725,1139548160517644445),(1726,4685909891720541560857),(1727,1121523315238412495),(1728,1139548161390157981),(1729,972895731106570390),(1731,1153061709118300350),(1732,508966138500735024),(1733,1121517267924459716),(1735,1153058409979633880),(1736,69827176546359),(1737,1153058409308528856),(1739,9445881507353825247377),(1741,1080994217999245484),(1742,999917878962151559),(1743,1040453574143393927),(1745,9335137996365948010660),(1747,4686022496006420889647),(1748,999917328870793351),(1749,1148557009375387855),(1751,1130525566757953671),(1752,120960776315027),(1753,138554573168781),(1754,27203967239144241109311494),(1755,15944596504596),(1756,972865490710093833),(1759,508967238012370985),(1760,16711983273),(1761,72845344589573134576918664),(1762,140204713058533),(1764,77380661380308926557970608),(1765,69521425955105635693084806),(1767,972895729361297544),(1768,999919528296767638),(1769,4161118240),(1770,1148518522240155798),(1771,1139543212245655772),(1772,279253415614423062),(1774,1148557009912266936),(1775,1139547611097530552),(1776,1148557008704381135),(1777,860257356205662311),(1778,1139547611097522360),(1779,119860458823823),(1781,1499305),(1782,15369429161),(1783,7674638256168252833927),(1784,1148550408010178705),(1785,12550865060),(1786,9335083949870810767524),(1788,47834460635158),(1791,1153058409375604949),(1795,572010482681323537),(1796,4685981958661636341798),(1799,131957436235919),(1800,391858251249369095),(1802,828746454143213704),(1803,27112357917),(1804,563003835598651442),(1805,140204713058535),(1807,30226281806164425760096260),(1808,436871705521192977),(1809,14161477796),(1811,1139538264443338925),(1812,1116994424628510761),(1814,468412297619251205),(1815,9335178463333262827537),(1816,125358017388679),(1817,14228693133),(1818,1148554810352271544),(1819,140204713058461),(1820,1459212463857246217),(1821,1148554809278390456),(1822,1148554809748234424),(1823,572025879535558743),(1825,125358352932996),(1827,1148554809748234456),(1829,1148554810352263394),(1830,508967238012108845),(1839,572010485164728345),(1842,1031444175731146949),(1843,139103322169557),(1844,544996034964398118),(1848,468396903785177096),(1851,83572547723273),(1852,77380587588826833874059421),(1853,623994323909329235074583462020),(1854,3837386660635610390535),(1855,1148557009174143198),(1857,391835709717291015),(1858,1139547611097137321),(1861,140754200232119),(1862,140754200232089),(1863,140754200207513),(1865,47833453633555),(1866,5192910944804581875748044407046296),(1867,34088820334630),(1868,3959873574),(1869,468430989786751023),(1870,391843405828882440),(1873,139103322218702),(1875,1153061708514320556),(1879,633902378470176563582182523036),(1882,309515236103133249538357248004),(1883,47832447107091),(1884,563017029335531597),(1885,631424986754742959875395158166),(1886,13503584176538181550119),(1887,1035897741673111607),(1889,1035927981732978822),(1890,1747451633954234372),(1892,9482775003198496850098),(1895,131947905556497),(1896,3209981182199673823236),(1897,122406949154115208255578133),(1898,9408852905719624155286),(1899,77380144799411770892746909),(1901,999917878961823879),(1903,572017629976780822),(1904,572010484828921881),(1905,38386900045993434027507756),(1906,71335183677954199131553924),(1907,123709689569425),(1910,1139547611097530584),(1911,30829305680793252013326340),(1912,139104932864213),(1917,619039843558363570424115511442),(1918,4058752127205888016406),(1919,8560118009301034123397),(1920,37782363340203724858834988),(1921,136903762026592),(1922,100617059246230),(1923,999917329071923353),(1924,4686022496006420889679),(1925,8560329705974398238855),(1926,8560329705974398263431),(1927,1033125767164584837124),(1928,1783478785128718412),(1929,13503521126143398363185),(1930,125906363555973),(1931,1013428127954239645),(1932,117661570228361),(1933,1148550411634647206),(1934,1071984270166999175),(1936,1121522215793655977),(1937,572025879736934462),(1938,824256600089084054),(1940,4464575966839121977352),(1942,125351909728297),(1944,391843405828792327),(1945,51682885427219),(1950,572010482681380889),(1951,1499289),(1953,391851654649405465),(1956,4685941425714160394281),(1959,968375085693083784),(1961,562999436679675950),(1962,25993934493259411985842180),(1963,53330475089945),(1964,161082346160172),(1965,68726725238869),(1968,1004372540053184550),(1969,69826371108919),(1970,572017632325853239),(1971,572025879736934455),(1976,572024229798355023),(1977,140204713058519),(1978,68725584339012),(1979,4612091385279905382444),(1980,468429889603969032),(1981,117110270566547),(1982,382819713698390024),(1983,1085487370991141009),(1986,8523726907),(1987,119990389043703778071986194),(1988,32947065962167475334619174),(1991,508966138500743209),(1992,68726725271643),(1993,508960090515693600),(1997,13429788191944442781740),(1998,104465886945430),(1999,3320765255823988760622),(2001,508967238012370989),(2006,4612235519711716900941),(2007,1085491219885859022),(2009,222109872152620),(2010,21104030036377521739939954747970674732),(2012,91813382119446),(2015,314470924457423677706564067334),(2016,240189082819664412155060797484),(2018,468430991934283783),(2019,468430992672546863),(2020,508963937866612781),(2021,53330475032593),(2022,140204712927415),(2023,116561924366471),(2024,8818584112558756855958),(2026,120957957283985),(2027,508963938873499696),(2029,62126567923729),(2031,1153061709319626942),(2032,9445881521099398504638),(2033,591805464999363113123472277638),(2035,9408978988359597080604),(2038,8412724196295184293984),(2040,1139547610493157502),(2043,52232909922372),(2044,633902377325937933076073472041),(2045,631418941572030871145016434838),(2046,139103321440310),(2047,1139548160853287069),(2048,53803323994527483543601180),(2049,1085497268072390852),(2051,1085498917339480236),(2052,7674566190327542120583),(2060,9408979020803043082444),(2061,8892267488468502978696),(2063,9335115471763895337054),(2068,1008892084880678937),(2069,7305658333200229924999),(2072,8191178622027588354190),(2074,436900846203306001),(2075,17114013750),(2076,22541666254865),(2077,1148550411634647238),(2078,77380144848951916751347888),(2083,7423673909680134724389216618659881),(2085,4685909891720541315093),(2086,4058752127206894788649),(2087,591805464999363113123472277637),(2088,1040432131183337622),(2094,1499160),(2095,442392),(2096,69826370822199),(2099,970583076095590595141503926313),(2102,98530332310453589293457414),(2103,136901479989398),(2104,38085258954455229361668140),(2106,85772108308513),(2109,1819484488779169821),(2110,22541666271249)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2753221 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2be3228e65015d 0xdcc3cc81ff0e45 0x1a7c21880af08a6 0x15c440e844d0d2e) (w 0x2ae40be86a907e6 0x5f67328452815f 0x285c44e8a911315 0xe4c1c082c90076)) (q (w 0xe44218817d0842 0x2be2268ab9015e 0x12ac1c8891d1cc9 0x17942298db10ae2) (w 0x5f4190881c82fb 0xc3472388a71152 0x5f60578a170bca 0x2d9c0298b930b85))) (q (q (w 0x28e44548a170d4a 0x1a6c1be83a30772 0x5f44ca8cb508a6 0x3bc445388a90d6a) (w 0x171a029c009015e 0xccc45341ff8726 0x2bc029885d1de2 0x1132029cdb10a7a)) (q (w 0x114a1c8c0af1532 0x1c4c0be855f1c86 0xfce057852d015e 0x113421884150751) (w 0x2bc029839107e6 0x11346058e2280a7 0x14e0be80530cb2 0x2dfa057c4471791)))) (q (q (q (w 0x22a20bec4eb09d2 0x164451240f381e6 0xfce4c588ba8723 0x1c5be8289114d) (w 0xec596889d10e6 0x1056029817d0592 0x1384279807507e5 0xec0be8b7f0512)) (q (w 0xb2c6a940758592 0x1b7469c8597088e 0x2dfc2f285710db2 0x129203ac0751b26) (w 0x34c406782410596 0x15c42f486470cd6 0x1d420a40cf96da 0x18ac5d2407580a6))) (q (q (w 0x170432683e3047a 0x126416944158c8a 0x105434e84318d36 0x285c16b82c90752) (w 0x191406744158bd2 0x1abc20a889d1a8a 0x33e0be85e91b1e 0x276c391872f1cc9)) (q (w 0x10562b885e51b26 0x336c327843108c5 0x2ba218c6a90e46 0x10541d484310d4a) (w 0x13dc27184f5019e 0x31fc22740af82fa 0xea421886a5015e 0x138c27a80cf082a))))) (q (q (q (q (w 0xe42057c17d09ee 0x10c429d87011236 0x10541d480af0c9e 0x13dc27184f5019e) (w 0x397c44e40af82fa 0x22a46bf803b07e6 0x33c20a83a9015e 0x1d427b84e309ea)) (q (w 0xb2402984b502fa 0x227422a8d4c80a7 0xec16485e500eb 0x33e19580c4815f) (w 0x22640d48091114e 0xfcc439889d02fb 0xb2401d8a17015e 0x1812057c5e500a6))) (q (q (w 0x3de41108f7d0656 0x365a088c0ef0222 0xe463898b6b1736 0x22a420ac34113f9) (w 0x2df40888b050722 0x226414d8091114e 0xec029889f1146 0x2bc2f285cb142e)) (q (w 0x2cac77385668723 0x13bc5b54431837a 0x35742af44478836 0x2de42928431088e) (w 0x100c45444318e26 0x226444f8b7d0862 0x134c1d444039146 0x1c646c0869715fe)))) (q (q (q (w 0x6744e4443199a6 0x285c454843110ba 0x10c6451829b0076 0x334c2188de11435) (w 0x226c20188a70e32 0x10c60de8cd88807 0x14c1c885e50805 0x2be1648873015e)) (q (w 0x15c4103904f1cf5 0x22740be889a8723 0x14c4398a170076 0x105444c417d8592) (w 0x229c45488a31136 0x14c0be830d1c8e 0x22720bec0af142e 0x21cc01d80070806))) (q (q (w 0x311423844038592 0xac5398b7e882b 0x256c0078db304aa 0x3b240eb82c30b2e) (w 0x15c4231846719fe 0x335c4ad44478726 0x30b465e844f83b6 0xd8c0cc855288cf)) (q (w 0x285c45483410536 0x228c391833310ba 0x119a24cc8a710e6 0x111c44044678e5e) (w 0x6a420a846701ca 0x118c44e82710df6 0x15c424c87130e5e 0xb2401d88730806)))))) (q (q (q (q (q (w 0x11543548a1705ae 0x5b4041841a84e3 0x14c13844038e66 0x22720bec17d015e) (w 0xec43988a3147e 0x25444548271942e 0x2bc354817d0e32 0x2b0c44e40af8592)) (q (w 0x11a20bec8a707e6 0x1d40be43f387b6 0xb2401d8787132a 0x2bc6c787111152) (w 0x76c2dd4075942e 0x363c6a2866b1a62 0x41f4418417d8a0e 0x38cc01580e502fe))) (q (q (w 0x256c6e886750cee 0x16ec0ed844f0b2e 0x21e42838c070ae2 0x17a401d899502fa) (w 0x3d8a0becd8f0592 0x5f43658d450c5a 0x285c6c787111152 0x285c1908d4482fb)) (q (w 0x229c6c787111152 0x5fe057878700ea 0xe0443185951039 0x22ec4568a9715da) (w 0x1d40be88a702fe 0x17a44ca87871b1e 0xec50b8053015e 0x22a41908a1680a7)))) (q (q (q (w 0xfaa03ac5711c96 0x15c450b82d70ab6 0x229c03a871d0bca 0x122c57c871d12f2) (w 0x1d6029803b0236 0x2be2f2857115bd 0x354c3ad8209095d 0x10e405781d70596)) (q (w 0x3f8c0068391074a 0xb5c2f28571060e 0x13b437340af942e 0x194c654417d8c42) (w 0x3bea0bfc9850dc6 0xb2c0bf84dd0db6 0x5f41bd895b1a72 0x3400480af1c4e))) (q (q (w 0x15c450b82d71fc6 0x81a004c3070bca 0xc1c35380090646 0x122c2f28a1705ae) (w 0x26029803b0236 0x2042578281040d 0x38f438c855d0aa2 0x122c03a80091a8e)) (q (w 0xec08d8a1705ae 0x14c66885e500a6 0x361a08c088013 0x2fdc3a98c6313b1) (w 0x1d61a0832b1746 0x3c4b181cf0459 0x14a040cbdb12ce 0x48c06740af99a2))))) (q (q (q (q (w 0x5f410f844082fb 0x176c14d811100b6 0x3ee42e341118846 0x36441c083410c5a) (w 0x133c564417d952e 0xec08d848a82ff 0x21ca103c0af00a6 0xec45181110086)) (q (w 0x5f2021c59f142e 0x2be418382390d6a 0x285c07780430bd2 0x229a021c89b0076) (w 0x227c0218111858a 0x22640578009040e 0x193c29a89d48013 0x14c78180088087))) (q (q (w 0x2be76788368013 0x7fa0bec6911395 0x7fe2f6800f0402 0x8cc78c839313fd) (w 0x9d43298eff0b8a 0x226a103c96303f6 0x285c23b88a71586 0x22a444c800900a6)) (q (w 0x8261838d2f1d0a 0x248a10fc58b0511 0x21c466083390a0e 0x226c10f88771152) (w 0x2450b889908ee 0x228c10485e90076 0x353401d420980a6 0xc1c1cb821f8012)))) (q (q (q (w 0x2444518de50e2e 0x21fa116c2090012 0x30c42838cc1018a 0x35f41958a0b1152) (w 0xec0d48a17098a 0x24104822d114e 0x392c31680f2818b 0x285c10f85711a8a)) (q (w 0x228c004822d114e 0x251400740c5818a 0x152c28388fd1302 0x17a424580c5060e) (w 0xec08d81a91146 0x8b445384c50a7e 0x2410480530876 0x186c3048a64818b))) (q (q (w 0xa3406240f385c2 0x82650b803b0012 0x266a116c635186d 0x2429f85ed0436) (w 0x86e36780c50cb6 0x8041c986fb1665 0x23f44c0800f03fe 0x122c2f6899b060e)) (q (w 0x86c454853f0236 0x14c1048a470076 0x8ec7ab41ff8012 0xa6c1988bab0f82) (w 0xec06288730352 0x86e00481ff142e 0x8e6245839317b9 0x9d63c5833f191d))))))) (q (q (q (q (q (q (w 0x3d6a140c0e71aad 0x2410d8a711a76 0x86e10481ff043e 0xb5c01a82391871) (w 0x2bea164c53f0236 0xc3c120827b0472 0x11141648b5704ea 0x165c1b2803103ae)) (q (w 0x46c2ff86091a72 0x285c01d8a470a7e 0x2df46a285e50ae2 0x8240ff821f10e6) (w 0xc60298009018a 0x36cc1e38151001d 0x2c64120803503b6 0x348c4ad8d3913b6))) (q (q (w 0x34c06d83650ca2 0x1ad452c843f1152 0xec01886d70d12 0x15d406286cf0cb6) (w 0x87c6a285e50ae2 0x2df4004820903fe 0x29dc262821b0736 0xc600480530412)) (q (w 0xd62f685e5043d 0x90420f831d0751 0x9c4454872f0ca2 0x87c2b88d451c4e) (w 0x31432d80090a7e 0xc44538091006a 0xc1c103816882a3 0x229c04880350012)))) (q (q (q (w 0x29e422041698062 0x324c5e18081001a 0x7045a1400d8236 0x15ac30183670b12) (w 0x204006854a8103 0x33b440d882b02d2 0x22a444f81a90682 0x54418387a91b82)) (q (w 0x314004803b142e 0xc44538091006a 0xc445380911136 0x1b8c20f8a9c801b) (w 0x1b0424582890e5e 0x22a422a853f0236 0x3453b80091862 0x22a4385803b00a6))) (q (q (w 0x29dc72f8031114e 0x24029803b001a 0x285c51f8872801b 0xd600480c50076) (w 0x29ac786869d059d 0x14fc01d811b0916 0x17b41838a470012 0x285c7708053006a)) (q (w 0x22a2004c0090076 0x12d4453800915d6 0x272a004c031001a 0x16d4383400d8632) (w 0x149423d87130e0a 0xe8c1f38b108063 0xd659f8c910e02 0x11b201dc4eb1b61))))) (q (q (q (q (w 0x1b42029c437021e 0xe147df4081833a 0x5460f48c20818b 0x33a20b4c33b1489) (w 0x399422541ff9462 0x2428f8b3e840f 0x2a947328d8a8413 0x24241f689d48437)) (q (w 0x1acc517421f8a6a 0x7aa11cc7010d02 0x108c58f86d70afe 0x1a2c11a82e283d7) (w 0x3c46fc802103d6 0x13140018ab119fa 0x7ae29d8b9e81e3 0x33c211ac53b1ae9))) (q (q (w 0x9c62b385690a52 0x9c42058cf10fbd 0x7bc52a4271989e 0x12451b427583da) (w 0xfbc04385bd016e 0xdd45ec83a88513 0x6bc4c480831912 0xb2e3898e8c8593)) (q (w 0x9c2187c52318d1 0x10444d4431d836a 0xe1629c8cc48643 0xea21c8c1b312e9) (w 0xe6e6bc83979256 0xe961d3852f19d5 0x152a083c303020d 0x1c446bc43038972)))) (q (q (q (w 0xfae1aa892a878f 0x105631b8a890ccd 0x4d62af81350ac9 0x106e2b6862f14f9) (w 0x1ad437983f311fd 0x10de7168b8087e7 0x185c34283b90b39 0x111e05089c48873)) (q (w 0x3e441888a891f3d 0x2c8c5b78f090cca 0x1c1a225c6b51f5a 0x1a82227c70915ba) (w 0x29a2231c6c90582 0x3d6c780897d06ce 0x2bf45e944678c02 0x129616082d28933))) (q (q (w 0x81e23a842f040d 0x3402255c4830981 0x3d6412644af8656 0x1bba126c6010c12) (w 0x2772258c51f09be 0x6c476b44b98c5e 0x134e5a28efc8983 0x137616f868f1849)) (q (w 0x1bd2271c0cd000d 0x33944b644ed8a4a 0x13ce348842705c6 0x11ca26ec1e909b9) (w 0xed43bc451f820a 0x6a1dac441088a 0x6e14f809707fe 0x3f5204bc4f704c5)))))) (q (q (q (q (q (w 0x16c11142639356 0xe7466f8f5a8a6b 0x14f63888e8c873b 0x3da26bc2c309ad) (w 0x272c17280410572 0x1d7c0f485d709ba 0x1061a08a5d1596 0x19c22a8c1e91215)) (q (w 0x75c2ce405180a2 0x7a426945538c32 0x2812269c0ef0bae 0x85c788455b8bfe) (w 0xe6a2aeca330a9a 0x6c429687151dae 0x15a60ea8bde8737 0xea22bfcca51cbd))) (q (q (w 0x1c546b94589989e 0x16564ef800e8b17 0x16d66f880830169 0x32fa181c50b0605) (w 0x87c10d45c589ea 0x9040eb8a5e8437 0x393210fc2fd169e 0x105c12245c7852e)) (q (w 0x1b1c21a87da848b 0x1c5440083a88bcb 0x17a62f18643175a 0xe622f6c3d11575) (w 0x11ec26acb0109aa 0x157c2a387708c07 0x29f22a3c69708d6 0x1bcc3c186870f6e)))) (q (q (q (w 0xe9c30146098fa6 0xf040b546038012 0x279a0b5c4ff1c66 0x10fc22083ad01b6) (w 0x11141d688588783 0x1936561845889ff 0x3c2329c71b0dcd 0x33f476889010a1a)) (q (w 0x2bb422c40f188b2 0x32e41f08aea8cb3 0xf86004870b12d2 0x2522333c52b1411) (w 0x4cc23946719d46 0x3014371413388d6 0x1a4007446b8dc2 0x3b8a33ac87300de))) (q (q (w 0x33e47d68f850686 0x1ad4198862f1e46 0x18e428a83d88cef 0x80c79243d98b42) (w 0x37b443941198232 0x1a0625a82388b43 0x1a1607380eb0e51 0x2292350cbed110d)) (q (w 0x24446346a58012 0x5ac0ba46a79172 0x221c002888882d7 0x335c68546a99116) (w 0x17c09546cb8752 0xe8c1d384fc8da3 0x32625a80c889fb 0xe842578a8918b9))))) (q (q (q (q (w 0x1ad40d582170606 0x1b7675c8af28db7 0xb420e8c1d110e5 0x2a0405746e78586) (w 0x2264263885c815f 0x1bd60858f048ddf 0x4fc0248c7f08dd 0x2ac422c40498212)) (q (w 0x37c46928bd288df 0x3c8443946fba036 0x1cbe2ef80028e53 0xa399c5d70005) (w 0x1ac439475b8ba6 0x1d7e1c18f0080d7 0x11fc00480ff1a31 0x8c6118887281ff))) (q (q (w 0x2b923b8cdc30751 0x2d6a3bcc7030f56 0x29fa3c3c10b05f6 0x49409580e701d6) (w 0x64404c8d088f33 0xf6c56547a9832a 0x11843e9cd910f57 0xec449344618d16)) (q (w 0x7d60fa82228fb7 0x213a111c4a313c9 0x26410644a3970a 0x14e457b8195047a) (w 0x13d40ba47df86aa 0x207624789e89003 0x60e29d89890305 0x1f92438cb851089)))) (q (q (q (w 0x6547ce87e5813e 0x204800852d06aa 0x1ba40cc82bf05ae 0x3fea040c871033a) (w 0x255a040c081057e 0x20615f808105f2 0x22400188011159 0x233c1d488bb12fe)) (q (w 0x2a3411a8f9d0fbe 0x20c41aa8dd51626 0x66415f808110c6 0x21c40ce81a9034a) (w 0x1f7e6088bd28103 0x12322bec2f90af9 0x158c2b283b908a2 0x1f7a400c3a91aba))) (q (q (w 0x35dc34b88010caa 0x1ea3efc52d160e 0x305c05282831ab6 0x75401481db17a6) (w 0x229203dc6f905a6 0x13ac44c889b116e 0x1d8c5e9808b02ea 0xe6c3ee87df00f6)) (q (w 0x1ee0cc811b0a5a 0xea46ae808d02e9 0xafc17e82ed00f6 0x3c1cd87dd0afa) (w 0x14b408b8113021a 0x21c40d48081113a 0x2a5203dc3550332 0x15f403d8a1f165e)))))))) (q (q (q (q (q (q (q (w 0x14b41aa8113021a 0x6a4040889d057e 0x21c40ce885d10e2 0x206614861080f7) (w 0xccc41f408b8656 0x2367e683df114e 0x2afc12f85690481 0xcac6c4862d20e2)) (q (w 0xa6c37486010c22 0x5d2052c33110e6 0x22bc04182ed89d6 0x167c00280a51066) (w 0x14b40af8009019a 0xe6e00488a506aa 0x1404182ed1165 0xbb600488e7106e))) (q (q (w 0x23642968b950736 0x21cc066800905da 0x2e541aa815f114e 0x69444d8fcd0a5a) (w 0x434007808d108a 0x40c1aa836d022e 0xbb603d8199057e 0x6142da8d0703fd)) (q (w 0x313404988cd0d92 0x22b41368183014a 0x31bc7f688d10006 0x232445d8d3f0106) (w 0x6940d48831119e 0x3342cf80090332 0xbb41aa815f022e 0x16d440e418580f6)))) (q (q (q (w 0x60c45380a510a2 0x211c041806304da 0x28b40d580031046 0x2134424800f0eae) (w 0x4340af818510a6 0xafc16b835506da 0x167c00486e90332 0xbb408b807b019a)) (q (w 0xee401940a5970a 0x754513806d0752 0x41d4814884a8067 0xbb40528b85021b) (w 0x236046810c814b 0x52c0afcc11001d 0x4144296819111e6 0x60e15f835506da))) (q (q (w 0x23403d80a50332 0x21c497815e830b 0x212c0d5882302bf 0x20c20c8cbd30332) (w 0x6440d281a902be 0xd541b6905117a6 0x66415f808d030a 0x1ee5c2807b014a)) (q (w 0x20bc41c80051059 0x3c0239008811b 0x57e6af905c814b 0x616435819d10a5) (w 0x45c17b87e50329 0x7561ef905c8323 0xbb6278861d0ca5 0x22641cdc0051135))))) (q (q (q (q (w 0x20dc29381908773 0x6464738bf51182 0x75c34a85fb151d 0xbb406e8a87019a) (w 0xbf417c8199047a 0x3760ea84f1136a 0x14841d48621203d 0x281c5a4862f0a0e)) (q (w 0x15bc278808d0d4e 0x35543108b0c811b 0x1ae46b482030752 0x44c278808d158e) (w 0xafc2b7836d1142 0x25c1dc8204811b 0xafc1b68191011a 0xb4684408d8ade))) (q (q (w 0x13c40278bdf02de 0x149c08c88f2805b 0xafc0168113011a 0x3ffc5fe8652805b) (w 0x1ec0cc80dd005a 0x26d417e82f91e7e 0x754278905d034a 0x2bdc043816c805b)) (q (w 0x45c26f814f04fa 0x3574542404f8a4e 0x30405a809900ee 0x21c20b82ab1446) (w 0x3cfc415852715ee 0xbe40cc81d5034a 0x1ea2046d05d136a 0x2a140524097950a)))) (q (q (q (w 0x357404b89210112 0x105c15f82f7140e 0x6246ae8170812f 0x21c1558a23016a) (w 0x25a052c4170ade 0x25e0528a851a7e 0x28469f887503fd 0x13bc6ae8921140e)) (q (w 0x129c04b40b5882e 0x20e405280b5012f 0x44c50383a8814b 0x64c175818e816b) (w 0x2d40ff800e81bb 0x3742b7814b029a 0x141c1d480a11446 0x229c630835d11fe))) (q (q (w 0x25c26f84ef09d6 0x694052802d082e 0x26d417e81d520ba 0x57c03d808d0332) (w 0x122465f83a8811b 0x7540cc84eb0cce 0xbf403d802d0e3e 0x37204bc08d136a)) (q (w 0x3c0a785210132 0x25c20984030752 0x6642758f7b0cce 0xbf4046871f03aa) (w 0x25e03d802d136a 0x3a5406e8099009d 0x13e17e814f0a42 0x10c420987590919)))))) (q (q (q (q (q (w 0xbf46ae804f0752 0x29669688a2809f 0x2f457b825317bd 0x3742b38167091a) (w 0x14ac0508667081a 0xbe479f8199009e 0x23403d871f03aa 0x25c4da82fd005a)) (q (w 0xb682e81a51056 0xd74502865d16dd 0x6641fb8565096a 0x1ee1bf83ca809f) (w 0x41740d4802d1139 0x2366f58872805b 0x88a04bc45509c6 0x1c3461a895f1fbe))) (q (q (w 0x2d6646834d17d6 0x245a05ec6c11339 0x327206ec88900c6 0x2c8208cc7f70606) (w 0x1c4c104414b820a 0x59e29b8d9c82bf 0x920b6c5cd19e9 0x6e469b402588b2)) (q (w 0x64e38a87fa8323 0x4b20eacb9d08b1 0xe8c68b412d825e 0x7fe24382ca825f) (w 0x307a102c0091921 0x17544624209879e 0x3f617d80fc8447 0x2e2a13ec0091899)))) (q (q (q (w 0x18ec31e42cb8e1e 0xbb65dd845885d7 0x113a0f7c1ef0fd9 0x18dc11643038012) (w 0xdb62e786cc845b 0x1262049c1af0125 0xe0c1ec437f835e 0xf2e2e6841a8707)) (q (w 0x21ca1e7c56d10dd 0x17d4439430b8616 0xa9e153887287b3 0x21ca154c2a910e5) (w 0x17cc43941cb8396 0x100e2f8887287bf 0x21ca209c5e710e5 0xab4439441b8bd6))) (q (q (w 0xa8e1518872855b 0x21ca150c2a110e5 0x1cc4394225844a 0x1c6038887280e7) (w 0x21ca037c06f10e5 0x73c439406980d2 0xbe617c8872839f 0x21ca113c22710e5)) (q (w 0x7ec43941f983f2 0x806100887283f7 0x21ca0e6c1cd10e5 0x8a443941d383a6) (w 0x7f60fe88728453 0x21ca183c30710e5 0x8cc439422b8456 0x8be11788728467))))) (q (q (q (q (w 0x832105c2110415 0x8440ee420d8422 0x1e6108807883bb 0x17f2157c211055d) (w 0x8442fd44318422 0x122610885f8889f 0x10203bc21100ed 0x7041694211856e)) (q (w 0x12660e88598891b 0xc2e23f830b0d5d 0x33a26fc4030931 0x2a240b040cf8352) (w 0xadc134846082c3 0x251a230c2e105ca 0x1f32277ca6f140a 0x14861e78bbd1466))) (q (q (w 0xd046c8833108c1 0x73411744618d6a 0x1bc060452b8552 0x30422b3c085054e) (w 0x194418145698d32 0x1d8c5e9457d86ae 0x1cda2f3c8f90a02 0x25f22f5cb571452)) (q (w 0x13242888541082a 0xa8c12044158d6a 0xfbc28f45418552 0x14e475d81950d2e) (w 0x263a28fc1ad020a 0x180c1d445f18e1a 0x11ec38e8563164e 0xc3e23d830e8be7)))) (q (q (q (w 0x211a2fac0990419 0x3a2fcc85500c6 0x3b6c10645fb80d6 0xc2e1ef830a8bfb) (w 0x16bc0e1863108cd 0x7a42b6860118ca 0x187619d833f0baa 0x2f2231ec32b08cd)) (q (w 0x114a329c2cf0d3e 0x3a1b9c4f506e6 0x41e34f8433020e 0x9f210dc42f0435) (w 0x31cc38444338672 0x4134612862d0d1e 0x74c556465d83d2 0x2b8a0e9c4130ae2))) (q (q (w 0x77c658466786f2 0x18bc0a382f50a0e 0x346c4ae8914828f 0x1ae61bc8b8e85eb) (w 0x1642366c1cf05a9 0x2ce49b80b3020e 0x41e6a08381184d 0x172c17e8117028d)) (q (w 0xac5714147926e 0xb0c0e882d08df3 0x2ca005c7bb0016 0x3b0c11840b39e2a) (w 0xaa439842318e62 0x293420d82328eaf 0x11741ea845a8eb3 0x8a4373800e88b7))))))) (q (q (q (q (q (q (w 0x1c0a114c06b00e2 0x3a5a22ec66f0cf2 0x19be1478c510476 0x72c007834d16c9) (w 0xf646ef4679839e 0x1ea61ec8e348e07 0x1f761a1863b16dd 0x24ec5918fc713d9)) (q (w 0x1ad42b68b150de6 0xf8e1f1874a8fbf 0x11c23a5d03d08e5 0xe661cc8c9b0922) (w 0x1f9673284f51911 0x2e821f1c3e30e95 0x27d23a5c41b03f6 0x148c4e647ed83d2))) (q (q (w 0x10e02186708ff7 0x744338c7491b45 0x3340f847498806 0x7442ce48018c2a) (w 0x5146e5481d8806 0x185c40e41458a4a 0x20941b6482d9cca 0x327a1b6cb5f1276)) (q (w 0x20963218c751426 0x18940ec83771711 0x1c1c1f6814483b3 0x149421784750952) (w 0x1896677844c86ef 0x20c62c58b770e09 0x18b4072891b1da9 0x3fe43f682e50702)))) (q (q (q (w 0x17d241cc52503d2 0x2b3c2c445f5813e 0x165a2c4c475164e 0x3a431c623039a) (w 0x21c6035886f80e2 0x26d2439c1cb13d5 0x73c16848758f76 0x21d643a888485a3)) (q (w 0x21de29c83551d75 0x1a7c1f680510731 0xd542368a9508e2 0x1a8c24886c10a72) (w 0x22143518727022e 0x1a8c393832310ea 0x21d617c88728647 0x21e646a873d1131))) (q (q (w 0x11ae43a85a108d5 0x21fe44380031111 0x14e41aa81170565 0xace43c88850646) (w 0x3f22191c6c108d5 0x41470a446b848e 0x21e6717882b00e6 0x226c45187bb0d82)) (q (w 0x3852440c8d50006 0x1eec2a780af00e6 0x22b60e582d4815f 0x41405781990d7e) (w 0x1c9c45384c51372 0x1a8c001889b1102 0x22643dd88d50dd2 0xa244a640af913a))))) (q (q (q (q (w 0x14e42388ebb1103 0xad40e782d2915f 0x39408a82e1001e 0x1f4405c42e197b6) (w 0x3c02b89e10106 0x383c07281150252 0x2f6c36087091d76 0x22ba041c1af0a72)) (q (w 0xce44a682e1054e 0x38bc4158083035e 0x23540d488a30d82 0x36c1b88f748173) (w 0x1ebc42c89470c7a 0x21f43e6833107a2 0x2e445384c517de 0x6a442e8bab075e))) (q (q (w 0x228c422889b01b2 0x1a8c24886e90006 0x2be46a82b3015e 0x249c4be83d51275) (w 0x18b43318fa3076e 0xce419d833f0e12 0x226205cc4950a0e 0x226a057c89d015e)) (q (w 0x4e2159c0031ee6 0x6b45ed82e18bf6 0x1b3444d885d1266 0xacc3dd88a70666) (w 0xb52159c003015e 0x17ee3dd83b783a2 0xea2159c2b307ba 0x36ac1d280bd817a)))) (q (q (q (w 0x2bc44d863d8e1a 0xacc00186a30922 0x6a401688428fa3 0x36c2908bfe915f) (w 0x21647ba8f5b01a6 0xf444508845128e 0x328c198854f0a96 0x22ce26280030cb6)) (q (w 0xe144a6866b0e11 0x126440e85530d2a 0x5aa335c4030a72 0x384459416b9c66) (w 0x2bc3e886e9114e 0x16841ee47d18566 0x394665846c903b 0xf4455d878d058e))) (q (q (w 0x328c198854f0a0e 0x22ce262832b0a96 0x664086816b0cd5 0x229c40e88851166) (w 0x7445df865b0c7a 0x5ae1ee86a30922 0x98416f840714c9 0x1e3419f83630516)) (q (w 0xcc42a783d11576 0x1314195854b1946 0x229c40e888501c2 0x1f445df816b058a) (w 0x2264057865b0566 0x2a8c4d640af913a 0x38623e870f0cfa 0x26cc27883e70ac9)))))) (q (q (q (q (q (w 0x5ae292870f0cfa 0x198a070c0e1114d 0xaec2ff819d09fe 0x18b437084b51fce) (w 0x252c19189af079a 0x1c3c360867d1366 0x21bc0a142618a7e 0x1eec23e81bb008a)) (q (w 0x2fc044809c8517 0xace773809d9bde 0x65434b83ef1da9 0x902162c5251d76) (w 0x37bc05f80870136 0xe9c4b484d50ab2 0x356a04dc0690566 0x454007809300de))) (q (q (w 0xb14191cbdb0a4a 0x10342b343a78362 0x21c0ba800f1aba 0x101c153809a880f) (w 0x2f6c1d3894d069e 0x9d4172409b8362 0xa2c5be434f823a 0x386292899f01c2)) (q (w 0x28f444f83e505a9 0x98417c85a1114e 0x1444d88a3110a 0x98645088d5108a) (w 0xa4444f8a791021 0xb2c4d783cd096a 0x1c3c360867d1296 0x2d5a145c8450a7e)))) (q (q (q (w 0x4a4092882b00b2 0x8ec16280e50646 0x1444d833906ba 0x26c41540598362) (w 0x2dfc19880591fb6 0x2114130828b114e 0x14451889b01c2 0x252202cc899015e)) (q (w 0x3dcc44a409b9a06 0x1c542c5839681c3 0xa2e7b988a684c3 0x379c51142c580b2) (w 0xea42058dc88647 0x1c5420181d10872 0x19243408192872f 0x13042f283a90816))) (q (q (w 0xe9e29287150362 0x1c541c282a916fe 0xb1436780af00b2 0x16605780051136) (w 0x2f4a04dc7150135 0x2262057c7bb115a 0x1864772405980b2 0x8ae0ef822a858b)) (q (w 0x6cc36982350751 0x101e0e5875687cb 0x1ebc4be8b251ee9 0xcc42a787cd07a2) (w 0xcac1d78bab0a96 0x30bc40c440d898a 0x12d425b894707b6 0x362460a8668896f))))) (q (q (q (q (w 0x1a7416944d59eb6 0x18f62ff85598b2e 0x4ac3cc801302c5 0xb4c15a8ce68027) (w 0xca400980d101ae 0x4e0d183af065e 0xa8c0fc80a30505 0x2f4c4a6800f0c96)) (q (w 0xdb206bc1cb039e 0xcc419584af195e 0x153425b854e82c7 0x10620fcc6a31756) (w 0x3041f4825d077a 0x1a6c0a540c1810e 0xa0e22a877f136e 0x10a060c2a70181))) (q (q (w 0x1c345cc40438e1e 0xef632188a706db 0x1a54412877f1f5d 0x2eb438a85251ade) (w 0x50c07d8870896f 0x19f604688848c97 0x16642ff83651209 0x1a062b881d10b2e)) (q (w 0x7443a58df30481 0x228a34dc57116da 0xedc41086c110f2 0x1b4e453889d0f76) (w 0x73c03780c117a5 0x26e40d789610afa 0x211441580d910ba 0x172c36086e19c5e)))) (q (q (q (w 0x229c44e88a30dd2 0x118c2be82408eaf 0x27cc1d4852f086a 0x15c40e888630efe) (w 0x1b0437486e08a5f 0x14bc44e88211146 0x1b4c35184910eae 0x14be45380590cfa)) (q (w 0x131c67b872b0319 0x2ac1b146d39756 0xe843e08be90476 0x2ae1ff81a907f6) (w 0x3d3a1d0c4130d01 0x3d441980730372 0x2b4c3678b7f0f76 0x28f427740f5898a))) (q (q (w 0x21f45f78ca307f2 0x115407a88450352 0x1641d088a3098a 0x3d644e852f098a) (w 0xfee3a586950a89 0x2afc1fd88ad0481 0x14be32187bb0a72 0xa8c7ab8a1d0865)) (q (w 0x17fc33f82850552 0x141c1e889471eb6 0x21f42a58ca307ee 0x106c32186e90352) (w 0x14bc4224433898a 0x190c1b684550866 0x3d602c80f5077a 0x106c15181fb0465))))))))) (q (q (q (q (q (q (q (q (w 0x3d607a889c8467 0xd5417742a38222 0xafc17c836d949a 0x3b4428480f0877b) (w 0x1641de888481e3 0x28ec19980f0877b 0xe8444d846f19fa 0x16407a83bd098a)) (q (w 0x40aa078c89d0546 0xe4c1008069022a 0xa8e2a28bd281eb 0x229a1dec8f90a02) (w 0x16407884338086 0xce407285be8a5f 0x1a7c0ef82df05c6 0xb4c11782b50d32))) (q (q (w 0x18a412a837b0056 0x7442cb85990786 0x16fe02c85710826 0xb4a33fc7bb1681) (w 0x32642e18699044e 0x253432881fb0a8a 0xebc26a422797a6 0xcac14e8331034a)) (q (w 0xef42b38226853b 0x3b9c07a800f039e 0x17945ed829d1056 0x28f4199885d0362) (w 0x149433f88a3108a 0x14bc33e85bf1042 0x3c402c85250086 0x3d607880051136)))) (q (q (q (w 0x2f638a8b0b0179 0x3c6c1cb82250d35 0x5c454d4225975a 0x1c5400287790332) (w 0x18ac7f0825b063e 0x284c412867b0a82 0x28441d4841115ca 0x12dc05e88a7044a)) (q (w 0x190c20d8bad0e2a 0x166078805901ea 0x226205ec2a702e5 0x1d54519405980b2) (w 0x150450740f18ef6 0x14b455f8b871986 0x1c545d6841b0c86 0x29745e1845e81eb))) (q (q (w 0x297401c80f082e3 0xebc1958129002a 0x3c607781a50662 0x6546aa85f515a1) (w 0x5ce08b88771432 0x11c434b83810cb9 0x31041cc422588da 0x1a5c34f80510e12)) (q (w 0x5ca113c46d08e2 0x9ec106417386aa 0x96e028870905ee 0x199213cc2790419) (w 0x18b44018dbf1f36 0xc7e0dc8cbe853b 0xe5e02c872f1135 0xbec016810b14f5))))) (q (q (q (q (w 0x18cc5e04399857e 0x6cc41543bd9d32 0x117e36083391d76 0x22840f483bd0fd9) (w 0x68c75d894d0486 0x41422f83630332 0xa6c1cc88850a72 0x1b0402c85df1c5e)) (q (w 0x255411243bd914e 0xef44658539020a 0xa6c1cc8455110a 0x2212112c0590bbe) (w 0xe6602c829b0732 0xe34174869f0295 0x21747ea89ab17a6 0x35443d88b1c8297))) (q (q (w 0x1b4c83d87a114e2 0x15d40a581a319ee 0x98c42e414b80b2 0x18147c4866484c7) (w 0xca451d80d520e2 0x7e41e88a711aa2 0x33dc369832f075e 0x227c14182630346)) (q (w 0x15f4415814b0862 0x1ba43518e2f0a72 0x177c14d86c108aa 0x8941cc859f00b2) (w 0xa7438440d5914e 0xd8c197833902d2 0x35444e414b8536 0x7e6231824081ab)))) (q (q (q (w 0x6a47ab83390105 0xa6c422882b10ba 0x3542ef86c11c5e 0x544180408380b2) (w 0x29c46a88bd10b02 0x195c12f897d124e 0x19942ff86e509fa 0xca419c87090c5a)) (q (w 0x153c197836307a2 0x131c0d18cf70f42 0x354374808302ae 0x1b0402c85df0536) (w 0x1e7440386128107 0x9445e08337177a 0x18b44a986650762 0xd8c19c83110e12))) (q (q (w 0x2272112c29b0bbe 0x29c2041c5390106 0x9445f2861319ba 0x9464a9866507f2) (w 0x9443168c710e0d 0x318c2ba8bab0672 0x1c9c00381a91eae 0x20c468885511c6)) (q (w 0x115437486a30536 0x20e06a80590bbe 0x48c17182b91c3d 0x3ca402f805b0242) (w 0x29e46a8412183d2 0x12d44d5854b128e 0x193c33285ff0dca 0x25cc18183f90c5a)))))) (q (q (q (q (q (w 0x1ba45d583630672 0xa6c04180d508aa 0x48e36080590bbe 0x2f4c47c849112c1) (w 0xb40868e290afa 0x35402c86a30246 0x43644e85390106 0x2f0413e82431439)) (q (w 0xce41888c710afa 0xa6c0d48f57075e 0x138c44a80d90dd2 0x215446884550106) (w 0x20e02c80d5021a 0x99c06ac48d0439 0x1acc564840d17a2 0xce428387050d32))) (q (q (w 0x1ba419883630a96 0x13142ef832b0536 0x48e7878a58821b 0x13ec01983bb0b29) (w 0xdfc28f818914ce 0x20a45ed80870126 0x93426a403390b6 0x5447948633002e)) (q (w 0x177c198829b0fda 0x1afc01988a1010f 0x68c0d5810503c6 0xd7419589690332) (w 0x1a8c393810d005a 0xce02c80830d9e 0xcc4218087109d 0xb40d4832b06ba)))) (q (q (q (w 0x1b3c3518727021a 0xce29c80590106 0x16435187270219 0x10da086c0830d9e) (w 0x131453084450cc2 0xb444241e38bbe 0xb9401b8f0e849b 0x3544128caa10442)) (q (w 0x41c4303894703c2 0x36fc7c7854907b6 0x78a131c29b098a 0x78e1fc8a59084a) (w 0x2d4c07985b31e1d 0xd74198826303c6 0x1ba414d81a30656 0x3ce26285df08aa))) (q (q (w 0x20c02c811b049a 0x22bc08680330b3e 0x6a407941e3821a 0x78c02c80830b3e) (w 0x27ea019c033021a 0xcac0434083805a 0x3ce5ae82d2810f 0xa6c043861d0241)) (q (w 0xce019889c810f 0x8ec26a86d50bd5 0xebc1b183310656 0x177c63187530536) (w 0x1b1c57f83a8821b 0xa416941218d2e 0x2d44014c13b0d3e 0x149423e8045001e))))) (q (q (q (q (w 0x6d40198105133e 0x5cc44240458066 0x78e02c80330a4a 0x78c44281170305) (w 0x10c5bf41838066 0x60c01981e304c7 0x78e02288448307 0x22840f4868d010d)) (q (w 0x60c29288a7021a 0xcc0b580590bbe 0x20e4450408783c6 0x177c38787ef0672) (w 0xcc0c1816b96fe 0x10cc043c08700b2 0x94c2de42838066 0x1a7c4a682cd04a7))) (q (q (w 0xe4c04c8ed5032a 0x23e4151429d8a4a 0xa72151c00f165e 0x2f6c29282a3022a) (w 0x69441585e51dce 0x21c0198283021a 0x60c16b80451c52 0x4360f186a300b2)) (q (w 0x98a0c1c2c113a1 0x21e0198087021a 0xce43f7879b10a9 0x4360cc829b06c6) (w 0x1d74520845501f1 0x4ac061803f0e5a 0x16dc5ac8e770252 0x43401fcc63037a)))) (q (q (q (w 0x2dfa061c5df0332 0x1ba4061816b1ffa 0x1640198045010e 0x2dfc0cc803e8187) (w 0x21c08680c30086 0x16401985df008a 0xfe08283908067 0xe5c019c0331145)) (q (w 0xae421386928087 0x116c64b87b2808b 0xeac4f383710a1a 0xd9467e89db0042) (w 0x33444882ed087e 0x2d1c26288df0ae2 0x23342e585d70bba 0xc22c84230122))) (q (q (w 0xcc02188c1000a 0x1244113403380b2 0x21e34c82e88087 0x1a1408f876b0ac1) (w 0xcc44c40c39542 0x5445d78f288067 0x177c14d81e91f8a 0x6ac200855c81f3)) (q (w 0x3ca407c8eb7002e 0xa6c0f48fc502a2 0x53c04940f98bbe 0x18444b5410d8a66) (w 0x12bc5a9826b04ce 0x203c3c083310eea 0x177c14d8f570352 0x12e0258278823f))))))) (q (q (q (q (q (q (w 0x88402b894f0275 0x1fc2c9822082d7 0x1845ea41e385ba 0x2d4c74e4061834a) (w 0x3f5c1c4422780be 0x79c3028f331d26 0x1ef419d829b03d2 0x1cda0f3c3310476)) (q (w 0x79c75b82210072 0xa6c11383310476 0xcc4113861b0bbe 0x79e07785df0536) (w 0x110a113c02d06c5 0x23ec453426386e2 0xa0e62b803284f3 0xea214ecbb7114d))) (q (q (w 0x40c0d681eb07d6 0x2184360870d0be2 0xa7444488a71092 0xa0c7578bea83d7) (w 0x7ac45381570e1a 0x229a141c4590066 0x116401980071b8a 0x3dcc46842a380b2)) (q (w 0xcc14182a31176 0x3a141c4590672 0x3f462c41d983b2 0x1ff207ec5d7109e) (w 0x3f602c80fd019a 0x2aec133877512d5 0xcc465183d117a2 0x318c6198bef0aea)))) (q (q (q (w 0xa8e19580070352 0x29c47ad80171831 0x99c4a3821d0442 0x328c2a58bd107a2) (w 0x2214016854f0662 0xcc32d86e90656 0xa0c22a84c500b2 0xc061748bd285bb)) (q (w 0xcac5bd8bd104be 0x3f427180070662 0xb742eb8885057e 0x1b3c19c86e908aa) (w 0x212207ec28300b2 0x1ba400182a3170a 0x16444280330cb6 0x3345c2884c8547))) (q (q (w 0xd942a942dd8946 0x2f4412f8bd308de 0x1ba462c88bf16f6 0x1642eb85cb0066) (w 0x33f46518cb2866f 0x138c6318e8308de 0x175c2ee82dd066e 0xb4198832b0546)) (q (w 0xa0c36780fd110a 0x33446440fd80b2 0xa0e2eb85dd1196 0x57207ec0fd1139) (w 0xa74019415d8216 0x3b12151c339053b 0x17b42a742dd82d2 0x1e341ae8ca30a96))))) (q (q (q (q (w 0xcde262833f0676 0x4146f88dc307c9 0xe46427883510ce 0xa8c1c9c331066d) (w 0xe5e019865b01fa 0x2d7c12485871349 0x7a420e8cab0ada 0x38b402280de8733)) (q (w 0x29c435b8d510af2 0x153c1e8897d09de 0x1d44199835d0a96 0x131419f833b02d2) (w 0xe5c1988045979a 0x16407e82a308aa 0x1c2ba839281bf 0x3f4151845501be))) (q (q (w 0x37e02c80330cb6 0x37c0b4c5dd0725 0x164019865b0546 0x419c16e40df81fa) (w 0x92c19f833b0f06 0x3ca40f4821d002e 0x1ba422c82790bae 0x16419c80330cb6)) (q (w 0x11206fc0df01fa 0xc19b8575000e 0x196c07e80df0662 0x37c0b480590066) (w 0x3f402c80330cb6 0x38b45a98444808b 0x116022889c81bf 0x11419c87ef114d)))) (q (q (q (w 0x3f40a0888881fb 0x39da07ec045000a 0x1b5c25a81350fce 0x7243ba880b0c1e) (w 0x8840e08017059a 0xcac5e88267043a 0x3f402c865b0dd2 0x10441d586b30d32)) (q (w 0x149438286c70752 0x11419c858b0e2a 0x13045bd41358066 0x2f441338e690283) (w 0xea409a86cf0656 0x1c1c363862d0c86 0x1c5437485250e0a 0xce401980450b16))) (q (q (w 0x130454d413581fa 0x1419c852d04c2 0x4d402280330e2a 0xf443240fd81fa) (w 0x38a416681d714a2 0x1b5c25a855f08fa 0xeac32d86a30a0a 0x10740a0403d8822)) (q (w 0x229c16b8333007a 0x1a6435986c70752 0x1c1c382862d0c86 0x1c543f7852516ea) (w 0x226c02c80330b16 0x3f419c833b067e 0x2cda01ec045000a 0xcc02c80fd896e)))))) (q (q (q (q (q (w 0x2dd209ac89b0b96 0x90c44d87150a4a 0x1140028135007a 0x7aa01ec0330672) (w 0x22741b18f570346 0x26447a40458066 0x9fc0ca83e51b86 0x22bc41481051be2)) (q (w 0x216c4458fcb0106 0x6640228333005a 0xcc02c86e906c6 0x48a022c003007a) (w 0x3ca40f480370d1a 0x23da091c4c501be 0x213c41a839117b6 0x4dc6e1414196f6))) (q (q (w 0x2dfc4158b2f1be2 0x11cc248838d0752 0x9f434b86c708da 0x186c07281230282) (w 0x3d5c7e584c501be 0xd8c0cc80330d46 0x16414e83330d9e 0x14e444e8045007a)) (q (w 0x32341aa8894808b 0x48e0228033129a 0x13ec0c483bb1445 0x24c11e837f0283) (w 0x20c414894d021a 0xb442d888b1f96 0x1ba41b181990666 0x48c367803300b2)))) (q (q (q (w 0x2282041c045007a 0x312c6b7862d0fda 0xcc38686c100b2 0x4340a041238a72) (w 0x2dfc415809306fe 0x664019894d06ae 0x1641b181231f96 0x20c0228539007a)) (q (w 0xb44444045913a 0x38dc019408386c6 0x22449788f68127 0xd5c1bf41239b86) (w 0x39409184fb07ca 0x37c6f8861b021a 0x20c04988a7098a 0x68c424882f10c2))) (q (q (w 0xd8c7ab8fcb0332 0xcc02c80451176 0xe12022c003007a 0x2182041c0330e1a) (w 0xcbc45380830126 0x11412180030662 0xcc11380e0808b 0x20e001889b007a)) (q (w 0x24e29287151061 0x8e4714898d0599 0x12d423e86990d92 0x19240c98b270e02) (w 0x24c2f283a90816 0x6640168b731dae 0xcc38a86a306c6 0x20c29286cf00b2))))) (q (q (q (q (w 0x1aa2041c03d008a 0x14fc01e8083044e 0x158c0904083808a 0x38a416740938a4a) (w 0x1a64049847d01bf 0x228429287151ade 0xcc38a86a31072 0x20c1b1819905ae)) (q (w 0x1cf401e8059008a 0xf41138884808b 0x24e59b80588107 0x3865328eb90a09) (w 0xb7c12f868b0d22 0x3c6c41381df0416 0x162090c2d70cb6 0xcc409041238ffa))) (q (q (w 0x77c4538e99098a 0x24c0918f1b1b8a 0x22742ee803d0066 0xf60418059008a) (w 0xf402280050269 0xd846518c5a807b 0x1314195878b0faa 0x45c29c8042808b)) (q (w 0x20e14580328087 0xa3c14382990089 0x1a8c0ae80428127 0x20c049888b06aa) (w 0xf4019865b00b2 0xcc05a88a68087 0xa64143828f008a 0xc021887f1176)))) (q (q (q (w 0xf4019865b00b2 0xa02021c059166e 0xca022c73716ae 0x13cc18d40b59b8a) (w 0x1c31f8587101a 0x22f4655841d0ada 0x22fc45381e9016a 0xa1c147889d0106)) (q (w 0xf4019865b0dd2 0x20e00180590086 0xcc32d80930079 0xadc07040b580b2) (w 0xadc780868b0d22 0x1fb426e82df07ae 0xa3c74d81e906b6 0x384671839881c3))) (q (q (w 0x20c05a88cb1d36 0xf4019865b0dd2 0x238a021c0590086 0x316444e80931b8a) (w 0x196c02c80430bae 0x229a021c03d0066 0x24c02180331c36 0x16401e80330cb6)) (q (w 0x26c0194043913a 0x217202cc8a70086 0xcc01e8285074e 0x164199804300b2) (w 0xce44c80430736 0xf62da806d0ee1 0x14243e0850d2069 0xcfc11d8a5d03c6)))))))) (q (q (q (q (q (q (w 0xa647e582170656 0x2ad2021c1ab0662 0xca02cc4790092 0x19541d440839ae2) (w 0xdfc1368d7b0786 0x2d627b86c10ec2 0x2e62a680b90a9d 0x227c24f81d10025)) (q (w 0x29f425d856d0a96 0x1ef405c83f9031a 0x2d442e87a11c2e 0xce419f87090c5a) (w 0x20ac0d486cf08aa 0x228c01986c11c5e 0x34a43b6889e8027 0x1c244a3894d0766))) (q (q (w 0x17fc331862d0c62 0x153c25a84951032 0x115437486a30a9a 0x63205cc8a30d82) (w 0xfb442e83a90926 0x2d64518033016a 0x253469484490ed1 0x7446fa80b50e12)) (q (w 0x24ec2d6889f0ad6 0x2e41fc83fd0cbe 0x39423684730702 0x4c7ab8dd31106) (w 0x211471781a91056 0x1b0421788a31142 0x1a8c39388850066 0x227429c88d50106)))) (q (q (q (w 0x253415385bc816b 0x1c1438080a107ce 0x39444140b99922 0x4c1f68dd31936) (w 0x22840198cb913aa 0x235444289b90352 0x399464440138dd2 0x12d428d8a3d079a)) (q (w 0x1ba42a7854d0cc6 0x38645184550066 0x26c444f81d105a5 0x8ec3c687f101c2) (w 0x1c1c34c862d0662 0x26e419c833b0e0a 0x228c45383af0dd2 0x11cc14486be81c3))) (q (q (w 0xa1441580e5035e 0x3d5c40d8dd916fe 0x6a44dc801301c2 0x1ba44518885108a) (w 0x2d44b48033085e 0x4e44e88d50106 0x2d64a681cb0181 0x4062009c08d0025)) (q (w 0x2112060c9291b56 0x30401940e18106 0x48e1bc866a8243 0x4860098121114d) (w 0x4d60e88403045d 0x974169817b0af5 0xf0c2a08273121a 0x322423180d7078a))))) (q (q (q (q (w 0xea441684f50ae6 0x2f6c019826d085e 0x2ef41e7816281af 0x3c09183dd113e) (w 0x2f6c06b83cd1b52 0x10bc22a86e910ba 0x6a4199865b0066 0x38400981211142)) (q (w 0x1bc22340d7913a 0x48e5788b7e8243 0x51425483ed1cfe 0xcc217801308ea) (w 0x358c0e582408027 0x5e405d414182a6 0x38bc41541458ace 0x12cc0a288a3113a))) (q (q (w 0x366c1d4841904aa 0x11441ba802f0056 0x20640a0800f03a6 0x10bc351857d1b3e) (w 0xcc55286c10026 0x3c1ba83a8805f 0x2f6c13689891912 0x4c2178d9f16fe)) (q (w 0x2da017c02f0066 0xac40378085054e 0x253408783f5001e 0x193c6d481810316) (w 0x193c181838d08e6 0xcc2178013005e 0x11d457f8624805f 0x804785406f885e)))) (q (q (q (w 0x1b1c6a982c3001e 0x15c43bf85991cca 0x172c41081d303a2 0x10bc009806f005e) (w 0x23c1d440138066 0x15a434e827d0efe 0x2f6c136800f05a6 0xccc42e842f1b3e)) (q (w 0x190c55f82410396 0x4c060841b07f6 0x30406b88a70066 0xdda017c0330026) (w 0x106c25b40858302 0x1c545558589010a 0x4e0198013005e 0x52a017c2891a91))) (q (q (w 0x1c0d4885d0aea 0x35c471488451ab2 0x1b040608b831146 0x11543518885114e) (w 0x2f42042c0130066 0x88c1128311065e 0x15ac450829b1eae 0x2cf404b802d1146)) (q (w 0x229c42286c1186a 0x1ba404282d71e0e 0x2160098033085e 0x3d5c19c8b2f0e09) (w 0x46c71488a30536 0x1b3c351872701c2 0x7e2047c013010a 0x39941d485711632)))))) (q (q (q (q (q (w 0x65450c83ef013e 0xb2204bc42f08e6 0x3f2a04fc1af0b6a 0x25a030c29900c2) (w 0x367c08a84731102 0x37c40d7809f001e 0x25e1368bdb085e 0xce459b8b2f04f9)) (q (w 0x25c4158fcb00c2 0x1a8c714833310ba 0x1c04786cf0066 0x2140418455108a) (w 0x20aa030c013110a 0x2bdc0ef8e771ce2 0xccc42e82e915b2 0x138c59b8007057e))) (q (q (w 0x3c1c009884508aa 0x227404280610066 0x172c07e8b8280c3 0x2282041c0610026) (w 0x11346788aff0aa2 0x11d42178013110a 0x12a41c08aab01ca 0x230c041803300c2)) (q (w 0x4e29c80610066 0x26ea030c1b91b85 0x1ff2041c42f08f2 0x582042cb37025e) (w 0x2fa047c32b0db6 0x3dfc0d78dc31bce 0x22a204bc2ad1b86 0x9dc1ac409f8026)))) (q (q (q (w 0x40c205fc5c9016f 0x103c0508a230a6e 0x3e4a06bc1af022e 0x6bc04b40e18a22) (w 0x3f61328aca812f 0x1aaa087c3d91dd9 0x15bc501412f87be 0x16e40c8800e8283)) (q (w 0x52e00488a0828b 0xc320a9c5ef1dd9 0x180c7d741618912 0x2a8c2a3820482c7) (w 0x1c4c0af85250abe 0x14c40178af682d3 0x5ca017c1af086a 0x240b441738a72))) (q (q (w 0x31a40b1416988f6 0x1c4c29281690abe 0x1ffc1d4416388f6 0x1c6c29381b10982) (w 0xfa4159821282d3 0x13041d44179837a 0x5ee0d881930e2a 0xc840bb87fb0751)) (q (w 0xa8405341818e36 0x6265f188b8814f 0x62e28e8523040d 0xe342e083f10265) (w 0x6461fe897c8267 0xbda0c9c7e50751 0xfbc6a4869f0096 0x13a40c581808097))))) (q (q (w 0x12c0ca418b88ea 0x188c4a64195822e 0x3a0e9cbf112be 0x1c2c10d41e382ce) (w 0x6c427641eb874a 0x4246c141f99aba 0xc144d04109801e 0x11fc38c8201836a)) (w 0x298c45342078c06 0x417 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,66527433515093),(2,123703179010133),(3,1026874047126118425),(4,2040039),(5,972894627769245736),(6,2576118576963230112882884507664390),(9,17114521721),(10,17593863946245),(13,227504470936384110036926869848439179156593069816594437),(15,69825632911422),(18,5755942663878540451868),(19,66498889792906709446082693),(20,7969943787335100579973),(22,1499169),(23,69521315270119999340257425),(24,9408961002007292469438),(25,17114497145),(26,348491517981192893463843736415967293112476),(28,47832446869511),(29,1013428677709635731),(30,5172611201923062654972548550369413),(31,972895727280857221),(32,1416262035383727805107924890331453293351739416),(33,37782769222621489598373905),(34,122407318287167710166040580),(36,972895729361297543),(37,569519521387219274612482367529),(38,14228095063),(39,633893310382394418246206496801),(40,896320791733747847),(41,122060287959187),(44,118211795681433),(48,72845344589571485041041544),(49,139102516093015),(52,79723788034088),(53,84121834545192),(55,127008694264021),(56,84121834528808),(57,84122371432488),(58,314474552046543761688223809561),(59,684622468900487209),(60,83572548509737),(61,5132046385739697410853281790525572),(62,8523395679932774555780),(63,1787976884513071108),(64,2555893129225812748660907943755817),(65,118211795853465),(66,72845824371576973833347113),(67,16846201005),(69,311998673001197845295252471849),(70,1499176),(71,2576175541549953494720774559596584),(72,16979255381),(73,4612190474917672001577),(75,8892312514568165326888),(77,140204713058529),(78,539804727765020336780639010951),(79,14429438073),(82,1080933737946718300),(83,6457081081462711713832),(84,4612194982366663966756),(85,240187571588616416826824531985),(86,5476443726140886613743508215889926),(87,1148513573028438056),(88,1148554809278374045),(89,9187509991783576035481),(90,5172608727856926215956153263783976),(91,628940642387437774677141012622),(92,42540468498608802787249108673230938152),(94,62568294459168825069862952),(95,345766434010344314569989108779492597481614),(96,1148557009375387861),(97,257521753346175979493557198869),(98,21103786600412696970192212868498522151),(100,995342248570970131),(101,3763487110844574400551),(102,15504023735),(103,37782510923167361879318553),(106,801697911498154022),(107,8892299031259624218769),(108,436895896790343705),(110,1139528365683712054),(111,1116992775092633641),(112,572019281593229344),(113,1085494518219399313),(118,16711950489),(120,309519165739276816442550591505),(121,990889785295085701),(122,1148550411634614312),(124,2535600816101920735309386653966360),(126,33854018585804027250221100),(127,136903627317395),(131,534855084593077150245509193829),(132,65289927305011402011459716),(134,140202430668945),(135,1139547611097399336),(136,14362312789),(140,2576175541549400078886664677982240),(143,37783396483983089466679321),(144,62568405139633267327148072),(145,138553566355669),(147,463904850170945558),(150,959350843404001413),(151,1153058409173942312),(153,574474002033395903087248875673),(154,8892362064610836152360),(160,828762948428464278),(162,6789108968389319213201),(163,75263602232825042374107239),(164,1819516375555899421),(165,2039910),(168,508963386433019940),(169,1139547611097506008),(172,77380661380305079206600861),(173,139104865656919),(174,118210252169369),(175,1148554810285105371),(176,626472924366146538419389136937),(177,1148554809278431447),(179,118761685901447),(180,76473450434699700372955293),(181,3245564391574844184903351913488422),(182,508963389520404559),(184,143617668984422442148930043908),(185,77077876473534114549727273),(187,9445872500154771898583),(188,557138911773334887366260826248),(189,77077913344508114606178461),(190,69824558850086),(191,4612235519711112765517),(192,76473450434700800018809047),(193,124259512541371),(194,1116978479696379937),(195,563003285842878496),(196,9372081013107238641757),(197,9335137994716412043477),(198,34155475169369097972744221),(200,279803768650400364607071174700),(201,8449590688689537269917),(202,69521425950588290358050857),(205,62128917299217),(208,34087612162065),(211,436899197472735261),(229,11611185192),(230,125905692565544),(231,11074052136),(232,15369281576),(233,1153061709319807191),(234,572010484829167648),(236,9261296962028415631494),(238,1026915284114505769),(241,972895730904744068),(243,37783396483977589761056793),(245,631425893781149068024084095189),(247,3837386691975114579975),(248,72846562344937014544728246),(250,727940178934492593807220351012),(251,1121528813736173783),(252,77380661308245285743026333),(253,127005338427432),(254,100616522227752),(255,140204444491929),(256,9445746395516713492633),(258,77380661420850671200747726),(259,1139547610023649433),(260,9335174029560946270365),(261,1121528813736067196),(262,1035923583015108649),(264,1416262035383727805107924779632974452584947736),(266,207181527455539206),(267,563003284902903825),(271,1121522213780381846),(276,1049439878515859496),(277,6789194542828612812839),(278,38388006967750691788636218),(280,574473698252265853157117050920),(281,8892371076208741384232),(282,9408771827179080302737),(283,279803768650400363507358105629),(285,222105577119788),(290,9445818456959444811921),(292,463926289976598566),(294,442401),(295,572010482681225241),(296,2109524119969146203045306216677397),(297,62870525936592130573213838),(300,653664985577188064356934426630),(301,42374213537564627163338301114913308713),(305,97926681120450758465191940),(310,140202431127709),(312,77380661380305078804193440),(313,8412706206641659576477),(314,255041339906525182220868722709),(319,9408839364680615092369),(321,8264965570281188622377),(326,4612194978517433638937),(328,139103052759068),(329,1153061708514443439),(330,33853243727977340482306097),(336,97318524297256),(338,855784546461073543),(340,132503030833192),(342,132503030603816),(343,1080961229026328617),(349,6715317487940734992405),(350,1139536614907355289),(354,596757225082654602035285229700),(355,30239724142614),(356,7933059331675972051077),(357,140204712960225),(360,101167016222760),(364,563003834994483255),(365,38387195193890916597440534),(368,55616491349509745251745832),(371,972895731106103391),(372,15369388205),(373,4685941425715099918383),(374,544997133670604885),(378,534855082268683806469490794558),(380,12416639016),(383,702645113142812754),(384,1148543811007660189),(385,77077876509571710413684926),(387,16711622696),(389,1121522215726293032),(391,9187564039927376830671),(393,1153060609606852781),(395,140204713058517),(396,30829748429675369062522886),(398,77380661380305078804193433),(399,990904628500701329),(401,596752993067486653897050923153),(402,633902377916805766566206816407),(403,1148554809748234455),(406,4686036011203685031965),(410,563009333156831302),(420,1143976431450398752),(422,140200551833772),(423,2089298657723290842374773225496597),(425,76774980719650129333895310),(431,8560329651539981819929),(436,382851053470777349),(438,9408879910273146044456),(441,1031443076219510941),(447,1148538862936760465),(449,572025879065714767),(450,1153061708514386092),(453,6612337908430164117279736797970438),(462,309518863434052967383548919812),(464,8523427155094132138024),(466,1148544363515281623),(471,62126098341920),(474,21103705443539299784353635982117109780),(475,15369437224),(476,123709421158521),(479,594278926303732231058777817224),(480,247615816471723975772302065689),(483,1148554810352066750),(484,572025878663061551),(485,98532140280550389485060174),(487,4464575992126815543303),(492,136905372803112),(494,126459139006569),(495,136904835899432),(496,5172640921855542077620071496843420),(497,5192893616968319584908098972024982),(503,15436669071),(505,38388006891177951707627582),(513,132506789388328),(515,8892375579808234537000),(521,128108608659496),(522,21104030014091880470053096371689832492),(525,132506789404712),(526,495452590638030889),(527,140204713124045),(534,14351972260597132320786),(536,1117024664621449257),(540,77380144830940816575168676),(542,1139537163924217958),(549,4686036006805437251688),(551,1117024664621465641),(555,51682885181459),(556,8322211925),(557,47834259382294),(558,9408965510005503017137),(560,4686036006255144132630),(562,53327991848968),(563,2535581006341135234067634657280044),(564,3542202753600629358668),(565,62129386946605),(580,1080992019110461481),(582,1458213),(587,29017724939481407440912404),(588,1044961022799544360),(590,972878685320454160),(592,15504023606),(594,1532068),(595,120957017759891),(597,1013427026496037017),(598,3579060193706555678737),(599,27448549422),(600,9408924968811823866001),(604,572019281995685910),(608,9445818456959444689053),(617,38387859348748908074704921),(619,117108525678739),(620,9408979025201223631001),(621,123709756711065),(623,1085493419445878824),(626,140754468692125),(627,8523368657784918974599),(639,27808430162463454560198676),(640,16845832356),(642,33853944789819433645621292),(656,2535600813381837659160630937141252),(661,72846340952451042572828712),(666,3837138962656105013255),(670,1148554810352140441),(672,132503634845736),(682,9335137995816192155860),(684,129757943210148),(685,130300651741276),(688,88255422205017766615908356),(695,12819292332),(699,69827377619015),(702,9408920468511067455663),(703,2576175538225075449392165963530265),(707,3837377684775725506565),(710,1139547610292166869),(712,1049457474729033893),(717,9335083949871146320005),(720,15369429032),(721,118759605084305),(730,77077913263409232224592005),(732,101165338599559),(733,1040453574210543748),(738,959379431310467217),(739,62129789796397),(755,9408771823880813912197),(756,9408924972111030395086),(757,14942277077601376845828),(761,9187564039927511048352),(764,5608368711287790272536),(765,15369183272),(766,69521425955105633276846121),(769,136904298946775),(772,2576138397908276654113774499119148),(774,418881500093194260),(776,563012083211083817),(781,2287643987311497232388),(783,257516917126375170616282202118),(787,455617247499249269109257125975),(798,127558718095469),(805,7969822190145161584680),(806,572010484829167671),(809,128107601895608),(812,47834460299289),(819,1031443076353794181),(821,9408924971010579005480),(822,968374537145385126),(823,1819484489316114470),(824,9445872508951737442468),(825,4612194982366664065072),(826,80274080735272),(827,4686036006805034557527),(828,9408960974515474677800),(830,442408),(831,123709487783976),(848,9298113876332685008950),(850,1892472),(851,1144053407936053374),(852,7896161326732369723446),(856,9187564042126735638712),(860,1031442526463271045),(865,38387859344250806005465113),(866,15369437318),(869,72846340952475784269037701),(870,12349120552),(872,184665178586120197),(873,34155733477834273237237789),(877,572025878662987793),(878,20771662165439751099645084773223088172),(879,139096341798996),(883,12349374611),(887,116558702321757),(890,118209782341785),(892,972895731307323525),(893,77077913267912831851962504),(894,26297235908875983368978457),(895,572019278774214673),(897,1139547611097137192),(916,1121522215793655848),(918,216055242866692),(919,544997683157966889),(920,8560118009300698333224),(921,544992185599828009),(922,213858904293420),(923,222652312633348),(924,4685909891720541315092),(925,224851335888900),(927,88520954478620),(928,4685968447862754230310),(929,3252489),(930,88520953921552),(931,3350793),(932,1153060609002872872),(933,1085494518957334568),(934,3318031),(935,3350799),(937,247720521641435143),(940,72846303856306410151280680),(941,544997684231725141),(943,2535556244215287013683994286211116),(944,1139528917520515229),(945,140204511453359),(946,3350807),(947,4685981958661636284457),(951,3252517),(953,17114587340),(955,6789203528585847824485),(957,3252519),(958,12483657775),(962,1787960941527588882),(963,1148536114761793689),(964,3320792278522472734724),(965,222105241501740),(966,224854020571180),(969,216060075294796),(970,220458121805900),(971,572019281995685929),(975,30829748465705265861550086),(977,463918594066161671),(978,968378385771675814),(979,4686035996908288835630),(980,1148554810351878184),(981,33854018585813373099032620),(982,37782510923154717495468049),(983,3252549),(984,3318085),(986,4685981958111746252841),(988,3252551),(989,12416393256),(990,3318087),(992,222657145061452),(993,14757823148216879308818),(994,2039991),(995,15052948535398095282194),(996,3837138962656239230993),(997,224307217989731),(998,26576134190),(999,4685981960860659482665),(1001,2576168110887034289502884068704300),(1002,3318097),(1004,53881573171255),(1005,37480722248666069948809260),(1006,69827377815599),(1007,2576175536109455283082613892792364),(1008,1824013929413140486),(1009,1842018978516606982),(1012,76170591758970140204089500),(1015,1148557008301646014),(1016,3318111),(1017,4422080338314117699579800034803847),(1019,572024229395554336),(1020,3252585),(1022,125352446599209),(1024,9335137999664617136340),(1026,140754468700371),(1028,572024230469156911),(1033,2109620692289712716710386317246500),(1036,9335169525961855860956),(1037,62128917037073),(1039,8855464076159304409142),(1040,131956697145449),(1042,633902378396466153429483135184),(1054,9261238420729274294334),(1056,15053106167432971141196),(1068,27808430148951556166459412),(1071,8301998720048258031644),(1073,9335097462319832473640),(1080,84122438541352),(1081,101167352094760),(1082,12282339368),(1085,1040450275608486041),(1086,563003285440167961),(1089,2287643987310893277206),(1110,12349448232),(1121,123709488275639),(1130,131956831363177),(1132,1117018059497611305),(1151,69827377741886),(1153,67626139820100),(1155,69825297276990),(1159,631425893781112969947026628630),(1160,1071984270166614182),(1161,391843406298685460),(1164,131956831232041),(1165,1153061708313116883),(1167,67624126308374),(1170,138003475005653),(1171,37480722248663321169739820),(1173,140754602909886),(1176,12752183449),(1177,10268893316),(1178,707149264271319181),(1179,136904768684215),(1180,1148557009912430812),(1183,119307280253012),(1184,119305065365528),(1185,119307280253024),(1187,4649007398023202455628),(1190,17114325164),(1191,119307280056404),(1193,4464621033075656753200),(1194,119307280056406),(1196,123709488251033),(1202,463926291520102405),(1207,828748653367836808),(1208,1040455772629491847),(1211,436895897662758937),(1213,1139533859148005463),(1214,3320765255823988736044),(1216,1507475),(1217,120960709206169),(1219,1783455692431409196),(1220,121510330744989),(1223,1153060609002676381),(1225,140202699579596),(1227,25994783133577488414113798),(1228,1148557009912398008),(1233,69825498669118),(1235,136903896260761),(1237,139103053660317),(1240,15053106176229601189969),(1242,1507511),(1244,14967038078),(1246,981903480318476494),(1247,1148554806459515033),(1248,62126568054816),(1249,572019278774345760),(1251,136901613240344),(1252,69822679744544),(1253,69822679760934),(1255,391851654649405462),(1257,828762948696899750),(1259,76775645027646455489609894),(1262,69826370789398),(1265,623994323909329218578687262853),(1268,8043753310768690602117),(1269,12349530276),(1271,139102919516317),(1272,12013912236),(1275,468429892288651341),(1276,108313439338637),(1280,69827377741879),(1282,69827377856604),(1285,53332622934041),(1286,8855464076159572877366),(1290,572008833883758630),(1291,2039862),(1294,140204578291884),(1296,1026939476591558788),(1301,120411020517526),(1303,130300517498972),(1305,218254266122244),(1306,972895730300821651),(1307,126457864577158),(1310,131956697178221),(1313,1031445275444158597),(1316,436871705521209361),(1317,68727664648261),(1318,127005875298344),(1319,1507382),(1321,55615199897255308700688469),(1323,125906430910637),(1325,463924093772226582),(1326,217707194990636),(1327,16711606436),(1330,68726725247027),(1335,68726725288027),(1336,53332421550148),(1338,819724958753431584),(1339,136903760986196),(1340,85772108210197),(1343,1475820599486753849348),(1345,1031446924644491461),(1346,990879889489010821),(1347,76473782494107423305220253),(1349,436900846605959197),(1350,136901949841558),(1352,391858252256043033),(1353,67625804152854),(1354,1148555359906676919),(1362,139103053717710),(1363,999917878962200726),(1364,4169464113549619372064),(1367,1126024165952250003),(1369,391851654179504153),(1371,108313841909894),(1374,4685981960860659916848),(1376,4686036006804967432240),(1377,572025878663061559),(1378,1121523864859771033),(1379,120410818740381),(1381,33854018585804027250196524),(1382,136904768675864),(1385,62128917282833),(1387,136904768675993),(1388,1148536114761842854),(1389,140754200363191),(1392,1067415241476603952),(1395,1121523864994226360),(1396,563017030140936269),(1399,7674638264415596716168),(1400,123709488275613),(1402,1139547610023633080),(1409,9408979020803848446135),(1412,495453140528439334),(1415,563012082741321796),(1418,38387490413869084560539692),(1419,6382978816356022435886),(1421,572019281996062758),(1428,2576175538829759720132764454305838),(1431,2056376),(1432,4685968441264476553278),(1434,549710667369640007405794680873),(1435,126451958226985),(1436,1153060609606951141),(1441,15235219620),(1444,8191178622027387027601),(1445,125906430869637),(1446,4058752127208774164559),(1449,468400752277233669),(1450,572017632728244265),(1451,1824004580007124998),(1456,139104060407931),(1457,972895730905170073),(1462,132506655170733),(1463,69827377872958),(1464,100066028134454),(1466,9445881516150320775340),(1469,138553901416550),(1470,1278077),(1471,2064540),(1473,131949516365865),(1474,17114259609),(1478,1148554809278374072),(1479,118211795779737),(1480,990910679572594820),(1483,69825297080375),(1489,69822142816288),(1491,9408979025202901713068),(1492,70126220933327874010955926),(1493,508960089911697440),(1496,1157564208629399648),(1497,572024229395554366),(1498,2576175541549510750351607013744722),(1500,4686036006805034360880),(1502,468430992873742368),(1504,558478242718515228),(1505,1787959290313760772),(1506,1837530776884428881),(1507,139104060407987),(1509,184665178854596613),(1510,563007134804648013),(1511,3173083187703512612868),(1513,140199410892957),(1515,76473450434699700372865184),(1517,14429692051),(1520,999917878961922198),(1523,9371513496330056687701),(1524,15089819488501457166344),(1527,563003286044188704),(1529,1139547611097309341),(1531,34088551653395),(1533,572010485097603104),(1536,4501460462632102674469),(1537,8191322747111268819079),(1539,1085494519158989007),(1542,3099179116718851145732),(1543,1148538315932745878),(1545,3099179117818564100100),(1549,33853944789827131569438764),(1550,9187564042126802657476),(1551,140754468642973),(1553,1823973793681547270),(1555,572019281996062790),(1557,69822679752751),(1563,37783101318059662709833774),(1565,1080932088410931287),(1566,4575283472122811891761),(1567,3837377657284981891077),(1569,4685941425713019543593),(1571,4611947252495750840324),(1572,968389382498730167),(1576,222105241526313),(1577,16624242796846328007794694),(1583,468430992672219143),(1584,9371959417022582866041),(1585,382828510462550021),(1586,486445391383175204),(1587,1013430327178879126),(1589,3837386691975785865248),(1590,30239724216352),(1595,486445941273698372),(1596,1148557009912316094),(1597,468429892825489444),(1598,120411020501149),(1599,1728696),(1600,140754468700324),(1601,37480832969669508069965873),(1602,139102583955577),(1603,37480832969660160073408558),(1604,120960709206212),(1605,8523595835),(1609,1783495277937418316),(1610,802221719300356454291347898377),(1616,1139540462862188716),(1617,563003285440143392),(1622,1031448024223228109),(1626,1026939476592181380),(1627,1153060609002873019),(1629,1837521980522930254),(1635,1824027674583752780),(1636,1153061709118578863),(1639,1026922426577371176),(1642,3006759),(1648,16711950360),(1649,68726255427661),(1657,140754200223897),(1659,53332622876701),(1660,572025879736934494),(1661,1139547610023649464),(1662,53332153114644),(1666,139103322153046),(1670,1148554809278136473),(1671,8302007711854417354902),(1673,7969822190145161535621),(1674,7969714099905612628113),(1677,572019281996005438),(1679,972878685320454279),(1680,572024230469492791),(1683,8855473053120378626103),(1685,1085495068914892973),(1688,1085497268072390820),(1689,828746453807603844),(1690,1148554810352246968),(1694,140754200363062),(1695,12282159236),(1697,972894631594934429),(1700,999917328870719671),(1701,9408924972111030304974),(1703,508966138433806372),(1704,52232909922324),(1707,53327991848980),(1708,139102516609181),(1710,123709890871453),(1712,1013430876733325465),(1713,1343635),(1714,76473450434700800018350225),(1715,15369388165),(1716,8301967182757513920662),(1717,36573585126071832366473241),(1718,1121523865665077374),(1719,9445881521099398504670),(1722,8191286718314249896081),(1723,1153061708313141438),(1725,1139548160517644445),(1726,4685909891720541560857),(1729,972895731106570390),(1731,1153061709118300350),(1732,508966138500735024),(1736,69827176546359),(1743,1040453574143393927),(1745,9335137996365948010660),(1747,4686022496006420889647),(1748,999917328870793351),(1751,1130525566757953671),(1754,27203967239144241109311494),(1755,15944596504596),(1756,972865490710093833),(1759,508967238012370985),(1761,72845344589573134576918664),(1762,140204713058533),(1767,972895729361297544),(1769,4161118240),(1771,1139543212245655772),(1772,279253415614423062),(1774,1148557009912266936),(1777,860257356205662311),(1784,1148550408010178705),(1785,12550865060),(1791,1153058409375604949),(1795,572010482681323537),(1796,4685981958661636341798),(1799,131957436235919),(1800,391858251249369095),(1803,27112357917),(1804,563003835598651442),(1808,436871705521192977),(1809,14161477796),(1812,1116994424628510761),(1816,125358017388679),(1817,14228693133),(1820,1459212463857246217),(1821,1148554809278390456),(1823,572025879535558743),(1842,1031444175731146949),(1843,139103322169557),(1844,544996034964398118),(1852,77380587588826833874059421),(1854,3837386660635610390535),(1857,391835709717291015),(1861,140754200232119),(1862,140754200232089),(1863,140754200207513),(1865,47833453633555),(1868,3959873574),(1873,139103322218702),(1875,1153061708514320556),(1882,309515236103133249538357248004),(1883,47832447107091),(1884,563017029335531597),(1886,13503584176538181550119),(1887,1035897741673111607),(1896,3209981182199673823236),(1897,122406949154115208255578133),(1903,572017629976780822),(1904,572010484828921881),(1905,38386900045993434027507756),(1907,123709689569425),(1911,30829305680793252013326340),(1912,139104932864213),(1918,4058752127205888016406),(1924,4686022496006420889679),(1929,13503521126143398363185),(1931,1013428127954239645),(1934,1071984270166999175),(1937,572025879736934462),(1940,4464575966839121977352),(1942,125351909728297),(1944,391843405828792327),(1950,572010482681380889),(1951,1499289),(1953,391851654649405465),(1956,4685941425714160394281),(1961,562999436679675950),(1962,25993934493259411985842180),(1963,53330475089945),(1965,68726725238869),(1968,1004372540053184550),(1970,572017632325853239),(1971,572025879736934455),(1976,572024229798355023),(1979,4612091385279905382444),(1981,117110270566547),(1983,1085487370991141009),(1986,8523726907),(1987,119990389043703778071986194),(1991,508966138500743209),(1992,68726725271643),(2009,222109872152620),(2010,21104030036377521739939954747970674732),(2016,240189082819664412155060797484),(2021,53330475032593),(2023,116561924366471),(2024,8818584112558756855958),(2026,120957957283985),(2029,62126567923729),(2031,1153061709319626942),(2040,1139547610493157502),(2043,52232909922372),(2047,1139548160853287069),(2049,1085497268072390852),(2051,1085498917339480236),(2061,8892267488468502978696),(2063,9335115471763895337054),(2069,7305658333200229924999),(2075,17114013750),(2076,22541666254865),(2077,1148550411634647238),(2083,7423673909680134724389216618659881),(2085,4685909891720541315093),(2094,1499160),(2095,442392),(2096,69826370822199),(2102,98530332310453589293457414),(2103,136901479989398),(2104,38085258954455229361668140),(2106,85772108308513),(2109,1819484488779169821)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2753221 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x14c401782ab1691 0x11fc38e8200805f 0x9b40bd4213934e 0xd446b4417b89d6) (w 0x56638a81588437 0x2872111c8710271 0x193c4be870904be 0x3f3c2ce4225879a)) (q (w 0x14ac0e68619041e 0x10e416241cd8806 0x5662968158841f 0x2dd2113c04d1135) (w 0x8be283850d162e 0x227211ccee11109 0x1164453889915ea 0xea47328c1c8487))) (q (q (w 0x227438e8dfe84ab 0x1444378425d8bde 0x10f447142618c6a 0x99e6cf800e84cb) (w 0x22fa0b4c9ef02d1 0x225a13bc8e50026 0x234a13cc8890026 0x19c213ec8bb0026)) (q (w 0x13a40c042818806 0x25ec468418188ea 0xa2e06e88948513 0x4aa14ec5270329) (w 0x407a151c125006e 0xa9e37b835b15c2 0xaae460801311d5 0x2bba158c5371ae9)))) (q (q (q (w 0xcc35342b38542 0x7941a18740858b 0x2d320f2c5d70c76 0x364430486f70d0e) (w 0x1b7c44d42dd8682 0xc16031822685bf 0x22a2186ce671131 0x1054502431b8066)) (q (w 0x2dbc47f89a3045a 0xcde04f889a8643 0x21021a1c0331171 0x182c63b43518992) (w 0x3d445143599496 0x5ea07ac8a11152 0x564442417b8a5a 0xdd622c85f886bb))) (q (q (w 0x8021bbc8251add 0x14a41bb417782ee 0x80638a85e90816 0xc721bbc479154d) (w 0x221218ec7150906 0x12f41f943919586 0xb7c4534393899e 0x17141d443978876)) (q (w 0x18c4534399958e 0xe9e2838b348737 0x2284621838116c5 0x260c5528479110a) (w 0x4c4548b37114e 0x11e400581088767 0x3a005c6b9085e 0x426273838d146a))))) (q (q (q (q (w 0x2a9408483b30015 0x10bc35c88a71306 0x33ca005cf3f08f2 0xc2402c41098e2e) (w 0xe5c005c00b114a 0x229438b8e8c8767 0x3a3a1ddc43b127e 0x121405943bd8e2e)) (q (w 0x22940048d27110a 0x377445440b38776 0x2cc45284850612 0xaf444e40b39136) (w 0x229c00583b30166 0x39940c182408017 0x2db4603874b09be 0xbc0c940b38ae2))) (q (q (w 0xbe08b80cd01ae 0xd044ee80e505e9 0x2c42240d78c5e 0xaf6127885c8327) (w 0x368c44e86951af6 0x7440c586150806 0x229c03183370326 0x1c9460f82bc8317)) (q (w 0xcdc00986a3113a 0x35c45042bd80c6 0x62c73382bc81af 0x22120c5c193114e) (w 0x229c642818b0b42 0x38a46ac885c8317 0xcdc16b86a3049e 0x2a0c133424f80c6)))) (q (q (q (w 0x2272133c42f06f2 0x64c12782bd9cce 0x93e0c588a70016 0x9bc4fc80bb037d) (w 0x3c03b820d17b6 0x6540258051146e 0x10bc1bc8a831a92 0xafc336856f022e)) (q (w 0xf8c36c8aae8097 0x8fc137856b02aa 0xfbc10685b1032e 0x14dc6d483f70702) (w 0x1384552854f1892 0x12c3b08c89096a 0xba42b7866d03be 0x185459b82bf085e))) (q (q (w 0x228444e802d022e 0x128421d830d110a 0x229c0c5824f0016 0xff42e389268017) (w 0x3e146df8ba30f9e 0x228c317802d0536 0x227459b88a10016 0xcdc18684a1110a)) (q (w 0x18c21d8575049e 0x2e1cb818b114e 0xcbc19f8bcb02e1 0x1d4c7ab88610622) (w 0x38a40d4829b1ab2 0xb5c03188490d46 0x14618387288097 0x22944518477021d)))))) (q (q (q (q (q (w 0x229423b805080ef 0x240f540bb8016 0x2e00588a4821f 0x228c450814714e9) (w 0x54c08780091152 0x2c15e81a908ee 0x2ee05d88a70326 0x1684087c2391139)) (q (w 0x163405d889b0326 0x43a0a3c8a70016 0x163438b85ef15b6 0x246431388a282a7) (w 0x143c004888505fa 0x227400488a11dc2 0x64c0a381530b1a 0x229c00580bb1136))) (q (q (w 0x51e6e288a88177 0x54e18383df1fe1 0x1dcc55286211271 0x270419c8c791fbe) (w 0x307c42e819f0e16 0x51c45488a30e16 0x163444e414782a6 0xc1c0974147828e)) (q (w 0x64c05d8146825f 0x2b0c005c00b114e 0x51e2fd88448177 0x23fc283810506ed) (w 0x54e44d83410016 0x272c10e82b50919 0x3f4565815583c2 0x2dbc7a483310656)))) (q (q (q (w 0x3c7400741718682 0x120c01d84eb1486 0x2dfc59b85710b96 0x196c0b88b370c8a) (w 0x136c1d483cd0d9e 0xee0058483195a 0x13c1958c370cd1 0x144c31b829b06c6)) (q (w 0x23fc5b781710a0e 0x1b3c01d871f1706 0x136c1d483cd0dd2 0x2ec44e8483195a) (w 0x54c45283410016 0x114201dc845028e 0x9b43b18e651312 0x22a4199885d015e))) (q (q (w 0x1eec0e885011c46 0x3dfa0a9c03b0016 0x3c03386fb00c2 0x37c401e893309ae) (w 0xcd201ec26d035a 0x1dcc28282250702 0x85c6a58b6d2076 0xcc41958339067e)) (q (w 0x3f2c0d58b37010a 0x196c01e882b0086 0xccc42e826d08aa 0x2532030c5750016) (w 0x193c1818701010e 0x20ac45083990a76 0x1c9c451804301f2 0x21740d680611706))))) (q (q (q (q (w 0x14fc36788a90666 0x2c01d8153066e 0x24cc1bc89e280c3 0x70402b81b50276) (w 0x167c0a88f29089e 0x228c14d84830d9e 0x25c418040678016 0x35845218b910d3e)) (q (w 0x120c65683a909d6 0x22845bf857109b6 0x1b3c454831d00ce 0x54c030889d0016) (w 0xee42288a50076 0x9fc1bf86750565 0x1860db852d09d6 0xd047ab8331011d))) (q (q (w 0x2cc35a88a11ee2 0x2c44d8337113a 0x98459440679146 0xd1c35a889d0896) (w 0x3c8c3178cf9068a 0x1b0c44e40858016 0x99a042c067010a 0x22842b884991ac6)) (q (w 0x2142e585d31136 0x19e19b806703a2 0xcc45d9808f1ead 0xea042c6b50682) (w 0x12942a0406780ce 0x77c45181d1026a 0x15c7988c0d1d6e 0xccc6ab8129002a)))) (q (q (q (w 0x3bc005843b0352 0x21e44e803b00ce 0xec033828d0015 0x226a033c89d010e) (w 0x2c043c6cf0246 0x2ce34e8d2a811f 0x22820a9c08f00cd 0xd7c4e782e50b56)) (q (w 0x3bc35a83411b22 0x3447988c468317 0x4a400a832b058e 0x5ec42e819d1b6e) (w 0x3bc201818b1152 0xec0a988a30016 0x104c450415380ce 0x64e07784b90316))) (q (q (w 0x1861368ee700c1 0x116c2d48e190a31 0x10ac75b84571d26 0x3f6c11d87f1181a) (w 0x5448983310f46 0xad407880ef034a 0x2174030882b05a6 0xccc454853f0876)) (q (w 0x23c0e88193032b 0xec03381530016 0x15dc4cb4067914a 0x22846218ba30656) (w 0x1d4c1988b37066e 0xcac3e98a00811f 0xcdc0a9c6b51746 0x2c047859f0662))))))) (q (q (q (q (q (q (w 0x217420b8f16811f 0x69444d882b113a 0x21a20c9c19d0352 0x64c46088cd15e2) (w 0x23e04781a9033a 0x23c14d89c9066d 0x64e3cb88a0811f 0x2bc444d419f866e)) (q (w 0x6a40f5c85d113a 0x19c0058333011e 0x116c836408f8076 0x28cc2158eb71d26) (w 0xcc452e80ef0f72 0xb1c19580151d06 0x8e600580ef044b 0x134c0c585e31141))) (q (q (w 0x227442e817b1152 0x8e40ce81a90016 0x62c0f388a28317 0x19c01d808f0016) (w 0x19e1d88c1a8077 0x417c01dc03b1149 0x62e61b8f8e811f 0x20aa01dc03b1109)) (q (w 0x1ad40178f710db6 0x226c450833703d6 0xbe0ab80cd0016 0x18bc67c83311f69) (w 0x1ad445081eb1e46 0xcdc0ab80cd0016 0xbe01d802f1146 0xbc11ccb7d0015)))) (q (q (q (w 0x38fc195857e805f 0x1b5c1d88504847f 0x249425a832b0a9e 0x2f4c12f87630d66) (w 0x31f41d4823f1152 0x196c450848f06e6 0x1154066811b0aea 0xb419882bf05d2)) (q (w 0x23c01d802f0016 0x80c152423f8a7e 0x47c451424f857e 0x1684017800b047e) (w 0x15211fc08f0076 0x28c1ca839900f2 0x534120821b0406 0x44c0d884eb02de))) (q (q (w 0x3dec0d880f3001e 0xba422a80cd0236 0x8fc44e84eb057e 0xbc047803b0b42) (w 0x3342d08b370472 0x2142017c8a50076 0xee421884f1a42 0x11345ed81e31311)) (q (w 0x199c3678b7f085e 0x226c005802f08ee 0x1e605982e880ab 0x952047c02f0bde) (w 0x2f4c7538cc90d2a 0xbc388826d011e 0x28e18383b6811f 0x13ac22640b3805e))))) (q (q (q (q (w 0x1c747468844829b 0x49a0b7cac3113a 0x78e450812781de 0x2cc004805502de) (w 0x5be01783410016 0x5bc240810f1281 0x15401786a30876 0x2274076803a82df)) (q (w 0x15401780090176 0xee0b7800b0d6a 0xbc05dc00903c5 0x2cc02a803b0682) (w 0xc243298ac48077 0x10ec4a0802f108a 0x282a0b7c02f0d46 0x24ac1d483ab045e))) (q (q (w 0xce419f84cd078e 0xcac047812710ba 0x2c12e81a9030e 0xec0b788a90e22) (w 0x52c01780550166 0x12bc1a8408f805e 0x153c2578bc483c7 0x296c4e0833f03c6)) (q (w 0x2c0d481871146 0x2cc0b7808f01de 0x2c45be405580aa 0x2c02a88a9113a) (w 0x24450803b005e 0xba005c885005e 0x1562005c00b0f8a 0x18f4502402f8c2a)))) (q (q (q (w 0x7445a18da28077 0x37cc2a040558806 0x8c2047c06b0e62 0x2292058c00f00e2) (w 0x1eec42240b38066 0x21740d186d282df 0xe9c47f42039146 0x3dc4020421b8682)) (q (w 0x1ad45aa87dd0662 0x196c45383370656 0x150c2ad422f9142 0xcc4316815303e2) (w 0x2c35a8a011b22 0x8bc19b859f0cb6 0x3d8459a422f914e 0x2262118c34103d2))) (q (q (w 0x1d943df42398016 0xae462f838701ee 0x272c17286390b4a 0xd040f48b551886) (w 0xc7c7bf901a81ef 0xcda0d9c1b31faa 0x34c411fcb3701ee 0x185469888a10c2a)) (q (w 0x8fe11f88a084ab 0x155440086471941 0x185412a81d7047e 0x512117c00b045e) (w 0x8bc44241459302 0x2cc2117c147114a 0x14446638041075a 0x41ec19783290a9e)))))) (q (q (q (q (q (w 0x20fc5d184c71516 0x219a020c34120ea 0xcac116423f8346 0x9562628a0516de) (w 0xcc419583211145 0xcdc5c188a70682 0x163c09983a884bb 0x2064640831f100a)) (q (w 0xac2099c57109ca 0x14dc1c68fd1017e 0x15c409989ab0142 0x20dc46f8145017f) (w 0x14fc019872501ee 0x381c0ab874504ba 0x51c117800b1706 0x2fc0cf4133820a))) (q (q (w 0x414099882b028a 0x97470381570e8a 0x2c019853f0e4a 0x8e41018147045e) (w 0x211411783411346 0x9743678227066e 0x2214117800b028e 0x2b0c11340bf914a)) (q (w 0x2ed2099c4550016 0x1a8421186b505da 0x4cc443828b01ba 0x196c22a800b0aea) (w 0x116c3f0823a81bb 0x2a4c1988e11123e 0x8436b8a651da2 0x23948018cfd0bfe)))) (q (q (q (w 0xccc21f85d706ca 0x2f9c45384230006 0x37416288b9112e 0x2c01984550bf6) (w 0x2c0264021817e 0xe8447240dd8722 0x23ac5f388a70eb6 0x115406e82c51172)) (q (w 0x224206ec00b0066 0x23aa0cfc8870e5e 0x67c09988b90e5e 0xcc05f802101ba) (w 0x2b0c1ba40218016 0xcc010884310ae 0x8645280bf0016 0x15c2a78be91975))) (q (q (w 0x77c341813507ee 0x418474c87f70c5a 0x2143908bc1062a 0xa14615824701b2) (w 0xcc29f89c9005e 0x100c0e8865b0352 0xba05fc00b0472 0x29c2017c40303a2)) (q (w 0x21644a380db073a 0x2fbc651833107a2 0xbc478818910fa 0xcc2ba8239017e) (w 0x2fe32d81a90016 0x376005802f0d41 0x37401d802f1129 0x74401080bf04f2))))) (q (q (q (q (w 0x3b8445c402f8806 0x35f40c440bf8066 0xcc05f80911ad6 0x3768258738817f) (w 0xcc05f8887112e 0x7a43fb8f12817f 0x3144337831520c2 0x4ce40a81a91392)) (q (w 0x114099800b0635 0x6a411c875318c6 0x2c05f802f0cb6 0x2cbc37241358042) (w 0x2c25a86a10c2a 0x22546518f528313 0x152c2888bfb1746 0x36a44d5419f8352))) (q (q (w 0x76c34f8bc7001e 0x67c30a82d5059e 0x144427f82bb17b6 0x6242a5854f0a0e) (w 0x4d444382791112 0x46c0d4802f1c52 0xbe0058021017e 0x7cc02e862f053d)) (q (w 0x1dec519879117d2 0x1fdc6498cc71976 0xc545cb90611d32 0x91c26284c31782) (w 0x2f143c8829e817f 0x13fc05587e316ae 0x2fc2a5854f0a22 0x364615824701d6)))) (q (q (q (w 0x27245fd8dd917ee 0x22a4055c1a90682 0x2fe00582390066 0x6a44e4829b0265) (w 0xf4c0a8864081b3 0x8ec2e3846b0496 0xebc2ef829b1eae 0x11440a80d911d6)) (q (w 0x8e405f875318c6 0x22140d4800b0066 0x19a010c021005e 0x1fdc2a5854f0a16) (w 0x7445178558805f 0x6bc37d40458d6a 0x6a4198807480cf 0x8601088a480eb))) (q (q (w 0x25da05fcdc511d9 0x39c0758a7f0032 0x660d48db70256 0x8e469a864d1151) (w 0xc242f78ad71136 0x36642288850042 0x6e468f8d13001d 0x36606c88a281cf)) (q (w 0x4ce010800b0415 0x1ea426280451151 0x11611c85ef060e 0x1c4444d80790709) (w 0x1d42f788a9019e 0x3640998239008a 0x11645188850042 0x116444d830b1089)))))))) (q (q (q (q (q (q (q (w 0x8e402283411382 0x136445440758042 0x226c03a88450612 0x8e401088a708b2) (w 0x3662628ad280eb 0x1b12051c0a30041 0x364099c82b0b72 0x8403a88450612)) (q (w 0x4ca03ac239008a 0x1d40d580210612 0x59c6d7820480eb 0x1d442240d98a72) (w 0x6a41a44075910a 0x229c38581d28267 0x8444c81110266 0x11403a800b0146))) (q (q (w 0x1ecc02d8be88043 0x36c06983711d6a 0xfe44a38d511fee 0x33c5f78bab0a9e) (w 0x840d489c3098a 0x1142ba80a31132 0x86442800b00ea 0x152022c4870d61)) (q (w 0x1c6c3a440558f76 0x228c01080551096 0x11f40bb4055914e 0x2274051c71b00eb) (w 0x8411c84591136 0x239a067c845114e 0x230423e8231040e 0x15406788cd10a2)))) (q (q (q (w 0x8e422c88a70042 0x371403a88d280ab 0x845d884591136 0x212c04d885680eb) (w 0x8e4453802100ea 0x7fc473407580aa 0x2334155885111d6 0x8422c805500ea)) (q (w 0x23c05840558472 0x7442cf87bb0dce 0x4ba03ac8450806 0x8444e408f8e3a) (w 0x115411883368137 0x33e10988a508fa 0x18e44e583310421 0x146308b550c76))) (q (q (w 0x1ac2069c1e90066 0x844a188a50612 0x26c067800b01a6 0x15611c805500ea) (w 0x1b72022c3090089 0x15dc1988691056e 0x7a462189cb0fba 0x211203ac5d70d6a)) (q (w 0x1bca02ac8a300aa 0x20042aa862d16c2 0x1df2067c00b0c2a 0x28c453412f8306) (w 0x2db480381f08267 0x4cc42741358016 0x1c6c44d8cb7026a 0x4ce45384590c2a))))) (q (q (q (q (w 0x2dbc19583310f55 0x36e4172413591fe 0xa1c0f081bb0442 0x1b3c59b813516f6) (w 0x76c36541518682 0x4142938a2b0b76 0x59e60385e308fa 0x4cc2fd847d02a2)) (q (w 0x54611c80550136 0x1540a8816704ed 0x54604d8239000a 0x4d414381e101a9) (w 0x54444d40d58682 0x54611c809b000a 0x54404d80451149 0x133c097897c808b))) (q (q (w 0x28147ad832b0752 0x28042ff861707b6 0x2dbc31681f10662 0x2db42b8800b0682) (w 0x215c424812f980e 0x178c4298201000a 0x4cc022884f0012 0x11604d80550472)) (q (w 0x414293802700f9 0x9e27881bb08fa 0x149c633859b00f9 0x21ec23e8571020a) (w 0x14460847d0267 0x239c11c88510136 0x11402a88df0012 0x3540728be082a3)))) (q (q (q (w 0x442fd8b830c36 0x2804198850700fa 0x230423e8151114e 0x239c00282ab0682) (w 0x11446f88510012 0x4611c80550136 0x11624b860d0881 0x744453871b0501)) (q (w 0x60c1d440558136 0x1d2c69882410c2e 0x3562b88b6d180e 0x2c44c83930075) (w 0x15401dc3410042 0x54622a81d10806 0x83c21c802b0399 0xe1433582930552))) (q (q (w 0x149420181d10016 0x54404f88ef0e2a 0x54604d81f70b3e 0x3560e880d511c1) (w 0x1d2c0b3c4a50481 0xec13b857116da 0x100c02a815101aa 0x26c0fb845503a2)) (q (w 0x1a4402288988077 0x285417289cb0186 0x15d45aa85d70c72 0xd0422a80210016) (w 0x1160fb88a503d2 0xd0445080cf114d 0x2fc4774045808a 0x1154022833700ab)))))) (q (q (q (q (q (w 0x1d4450404583ee 0x2c2ba8899025e 0x4404d803b008a 0x27c04d81f7114a) (w 0xee04d81f7114a 0x125a022c00b0771 0xb94348811d1d72 0x11404d40759396)) (q (w 0x229205fc03b008b 0x23e04d80bf011e 0xd0400881271135 0x23c45280091142) (w 0x2f4a047c03b017e 0x14b403c80c38526 0x2c44c865910ba 0x17bc38e889b1152))) (q (q (w 0xec05f808f114a 0x142008c09b0022 0x44451403b88f6 0x5f42214011910a) (w 0x1084173890680a3 0x23e1838cfa80f3 0x38242e381ed05b9 0x2fe008862f0682)) (q (w 0x1fd439687e306d1 0xf5423485170fd6 0x1a1c34486bb0b5a 0x1bcc5fb8d1b01d6) (w 0x2fa067c62f1dbe 0x4432d88d508aa 0x2641a940bf9142 0xec05f88a481ab)))) (q (q (q (w 0x29c0b3403b8136 0x218c37f882b036e 0x38cc04d8011114e 0x165c1e1837b0056) (w 0x51c005849903a2 0xae01d85710826 0x275c15a81df1395 0x1b3c314823d05d2)) (q (w 0x165c24c83c30056 0x74401d85710826 0xae37480110cb6 0xee42280ed1149) (w 0x64c00840bf8136 0x2554099411d8056 0x26c22a8021108a 0x1b1463f8d9e825f))) (q (q (w 0x4bc08e41338a4e 0x4cc04d412f914e 0x24097811b1c52 0x1f2097c02b023a) (w 0x1f6422847d1ace 0x228403e811b01bd 0x126c34982b50a0e 0x13c3e58f8f045a)) (q (w 0x141c1b1832b095e 0x2dbc38f88ff0c6e 0x196c2ba86a30bbe 0xd04367809b0dd2) (w 0x1ad40158d210536 0x472015c011025e 0x114015c02b0d4a 0x2475f4045914a))))) (q (q (q (q (w 0x4411c8111008a 0xd0c45a402b8056 0x22940158336808b 0xcc00288d280fb) (w 0x4be13a8912823b 0x2d5c559875f0881 0x1e8c198823b025e 0xcec19f842308b2)) (q (w 0x474452412f834a 0xac022802100fa 0x35b404d40218016 0xac01083df060e) (w 0xfe01f85ba80fb 0x253401a81d90a05 0xd616580d900a6 0x7e2015c02b1151))) (q (q (w 0xd40b1871308f6 0x1c4c23d80090016 0x58c008865b02be 0x26c19380310a4a) (w 0x2fa018c02b0042 0x3bf201ac0210d46 0x49c19c8d770c5a 0x24640f4889b01de)) (q (w 0xc401a87130cb6 0xac008807d0012 0x2445080210136 0x35404e40118042) (w 0x3b9c542800f022a 0x2f6c33a89ef09e2 0x2212010c1b70a4e 0xae2d080118022)))) (q (q (q (w 0x1bd44f581d70281 0x1f3c2e387da8063 0x15d45d18f8512a6 0x442ea829b005a) (w 0xc201ac62f0056 0x45c422801105f6 0x109c13140318022 0x2d5c2f587370986)) (q (w 0x16c2b040538f62 0x314452e80530ede 0x8e40158575051e 0x92c0298fb280fb) (w 0x1f4110821d00b6 0xce419e87a503be 0x318c5d182bf0aea 0x175c008802d0472))) (q (q (w 0x14441e040538056 0x1b9425a854f0a96 0x2fec2ba8079107a 0x185411c8011005a) (w 0x2c24888a300a6 0x4401881170236 0x334450889d114e 0x27c018c8a50022)) (q (w 0x14c02a88e680a7 0x155c6c140318062 0x2ce414e8ea30d2e 0x14e1b183391bae) (w 0x3a8c34b840b07c5 0x185438d8dd71672 0x14c0088117050a 0xb4453871b022e))))))) (q (q (q (q (q (q (w 0x228c00880cd0056 0xd445040318062 0xc44528011019a 0x1e1a02ac09f00a7) (w 0x1e600882fb14ae 0x1f60088165150d 0x6fc17482af0fe5 0x11c1d183e700fa)) (q (w 0x303c0cb820d0cae 0x2a5412d8e0f04f6 0xd5456c853902e6 0xac06682bf022e) (w 0x1b04018865b0022 0x23b402988ef00f2 0xc4c1a6403180aa 0x1b04018870f0fde))) (q (q (w 0x14c02a88ed11de 0xbc50240318022 0x98a017c6b5098a 0x1cdc2f58427099e) (w 0x3cfc008404796ae 0x11a02ac84500a7 0xd6c09a40478aea 0x1e2c0238e7d0a6a)) (q (w 0x29743b781c90f5e 0xcac198857518c6 0xb411c80551746 0x33459b802b0022) (w 0x11a03cc0110056 0x1e414d85df0a6a 0x1e2c3b787af0392 0xcac5d18c6314ba)))) (q (q (q (w 0xb42ba80550662 0x27c01580110472 0x87a018c8a50062 0x11e0088a8d0696) (w 0x2a340088a570add 0x4401882fd022e 0x239439988ee8063 0x1140158011019a)) (q (w 0xc444d40558016 0x213c39988528063 0x14c0158011019a 0xa0a029c0310472) (w 0x15d40018331005e 0x11640158011005a 0x233a017c0310472 0x8e4029802f01ba))) (q (q (w 0x14452402f8062 0xbe11c8031005e 0xc401780b300a9 0x2d2c69f402f8016) (w 0xbc17e82bf008e 0x19dc01a402f8022 0x114015802f0baa 0x33400588b1116a)) (q (w 0x2292005c0310022 0x2c015802f0e5e 0x2e00887c50062 0x1a40c7814f012d) (w 0x460d781150132 0x4400781210591 0x1b6c41182ad035e 0x2f6c5008bb30a0e))))) (q (q (q (q (w 0xccc3dd8851107e 0xae45386b50682 0x228442e887b1a85 0x4ea017c479085e) (w 0xdf47e586f90e8a 0x2e3c0418479020a 0x229c199802b1c52 0x2a92015c00b0682)) (q (w 0x260c23c81051b06 0xac4228031885e 0xac02c88448057 0x73c170402b910a) (w 0x41416a8bdb035a 0xac44c40358f76 0x214453402b9136 0x227a023c00b000e))) (q (q (w 0x30f42a740538016 0x169c02985831906 0x2ada02ac1a90d86 0x172c1ee89111b3e) (w 0x77c283862d00aa 0x3a645cb90611766 0x268c1238bc10d7a 0x6a400389c91856)) (q (w 0x2c1b28341085e 0x1b3c0ab8bdb0ec2 0xa7c02e812a80ab 0x3ac5e1878f042a) (w 0xca44418a5d0e6a 0xd044e48c2b048e 0x11c02a885d00bb 0x221400581a9000e)))) (q (q (q (w 0x1e52023c02b114a 0x1e3c3a7873b0036 0x1c21687c70f86 0x226200dc00b0352) (w 0x33547894047808e 0x6c3ec856d03e6 0x3a648308b970fee 0x3ac1238bc10d7a)) (q (w 0x37645fb8c2b1346 0xd040428f5700ba 0x6a40238889117a 0x2274005802b000e) (w 0x4174003808c8037 0x227400d802b8016 0xccc7b3802e8037 0x21144428031114e))) (q (q (w 0xa5c16e402f8036 0x1b0c1d78f570c5e 0x1c32d83411042 0xbc442800b0352) (w 0x226c44c88a50036 0xac44e401b913a 0x3cfc424401b8036 0x14444fb82948057)) (q (w 0xca467b854f06c6 0x2174377802f8346 0x14c1a089a30876 0xba018c01b006a) (w 0xbe1a089a3098e 0xc644280311089 0x2ecc1da81e104a1 0xcc436b8093026a)))))) (q (q (q (q (q (w 0xd0435a84c50666 0x13e40d9404781ee 0x345407181370752 0x41441588a1028a) (w 0x229c4f78bdb0e8a 0x227a02ac85d1c0e 0x228a017c00b005e 0x1ea017c02f00aa)) (q (w 0xea44d58089150a 0x213c4f781af01c6 0xbc42880411046 0x381c07b8047114e) (w 0x2c018801b0876 0xd442e402f910a 0x1bcc1b389028063 0xca428880fd052a))) (q (q (w 0x173c1b1854f065e 0x14c26381a319ee 0xbc1a089a30062 0xbc3fe88450036) (w 0xbe44e88850016 0x268c32d80350405 0x2dc5d440318682 0x14dc1c680a10562)) (q (w 0x22844158e791356 0x414218800b10ba 0xd8c45381990346 0x236414d876704aa) (w 0x1ba432d87250062 0xd044d1802f1036 0x2214422800b0036 0x2ac442402f913a)))) (q (q (q (w 0xbc44e800b000e 0xdac028401b8036 0xbe19487370632 0x178200dc01b1149) (w 0x324c3fc86f3162a 0xcc4195887d07fe 0x282c1a089a30d6a 0xd617d88448063)) (q (w 0x45c17888750add 0xafc82e800705f2 0x110a00dc00b0036 0x49421380c71802) (w 0x87402d8b571466 0x6c44e40418442 0xd6c00f85848037 0x322c14d8c870432))) (q (q (w 0x39a4204838a803f 0x77c02086eb054e 0x7c1b1833905ee 0x12d425f84d10f82) (w 0x1ef43ea85eb012a 0x322c3c58a5d0e9a 0xcbc5d18c63057e 0xa8c09590390666)) (q (w 0x7e016812501ca 0x3a00dc01b1135 0x1464c080478d9a 0x229a02ac3d91599) (w 0xc1c4da40699402 0x1e4034888480f3 0x2f344be40698036 0x44023407b85d6))))) (q (q (q (q (w 0xcc403d80311056 0x22842628bdb0656 0x196c3518009114e 0x29dc0298507060e) (w 0x154034850b0a22 0x6c1ec83070d5e 0x226c00d8079110a 0x1314052401196fe)) (q (w 0x1ab4453805314ee 0x1ba40088723060e 0x142008c89d0036 0x1dc4508107022a) (w 0x14c23b86a30012 0x4400d83071136 0x12623f80488063 0x3843c987b70795))) (q (q (w 0xd040d489a30986 0xd4c1c783be80ab 0x4540d780992056 0x19d402a854b0a0e) (w 0x206c0d488991056 0x1734317874103be 0x12442283411146 0x14c03c8981008e)) (q (w 0x226c38186e90062 0x221400d83070022 0x24450801b00f2 0x11fc6e740498036) (w 0xc1c44d8ad70452 0x6202ac8450036 0x41ba00cc3411036 0x644428875022e)))) (q (q (q (w 0x46c44c8a7910ba 0x15418387031146 0x6c008889b0062 0xb92008c89d0092) (w 0x660f4846d01ca 0xa640d589c9149d 0x3fc5bf80e71056 0x211423f83090212)) (q (w 0x6c00888a3000e 0x213a018c89d0016 0x126005884d0f6a 0x2b5a02ac9b51085) (w 0x2402480698912 0x1a2024c00b0cb6 0xc432d80698012 0x154005801b0022))) (q (q (w 0x440188049138e 0x2c00880070036 0xb3a008c89b113a 0x106c119840713e2) (w 0x229c22a83048037 0x4416b810e8063 0x15643a89d28093 0x134008815b114d)) (q (w 0xcc408c40778022 0x143c35a8ae90792 0x1ee0088ac3049a 0xef4422407780ee) (w 0x1dc03ec8a71146 0x20c0248a168107 0x752024c07b00ee 0x22643268885005a))))))))) (q (q (q (q (q (q (q (q (w 0x239a024c0490022 0x1a7c65a40839876 0x3cf45548f64810b 0x124008850f0352) (w 0x213479f888c8113 0x8fc4e140938016 0x168c41540958f6a 0x25040cd8845060e)) (q (w 0x10ec35180110a1e 0x22604480770092 0x229c104809500a5 0x1dc00480490cb6) (w 0x1dc50b800b0112 0x25674588848113 0x24450850f19f1 0x4402480770112))) (q (q (w 0x12402680108093 0x204a008c89d00f6 0x71461f86930852 0xe22024c7370f0a) (w 0x10ac749807788b6 0x4203dce8301d2 0x67402e40898146 0x9a403a836280bb)) (q (w 0xd04008853f1856 0x1ad46c88a0107b6 0x25e325813c80eb 0x26d204dc5d71e91) (w 0x276005888d199e 0x226a050c5cf06b1 0x16642287bb00b2 0x7a417582111395)))) (q (q (q (w 0xd0447f8b6f07b6 0x29602985dd0662 0x54c09a836102a9 0x1642ee8331014a) (w 0x441a08d05114e 0x3414453405980a6 0x22245788b70814b 0xac46180108157)) (q (w 0x4402c80a50156 0x16633f80108057 0x149c01f40a5908a 0x9c43481a1106e) (w 0x11f411880a311be 0x5a2013c3410022 0x3a8c6b2403f89e2 0x2112051c1b701c6))) (q (q (w 0x226c45380a5004e 0x22479f8890804f 0x229c44d8027108a 0x16602c889a804f) (w 0x272c00b80371ea9 0x5e0f08221043a 0x86c09a8461050e 0x14c2ee80270682)) (q (w 0x141c2cf85fc806f 0xbcc19c88ff026a 0xbec5d1815d0dea 0x11f415f802d0216) (w 0x11f401b88850022 0xde02c80270022 0x54c2308361002d 0x441a080d3026a))))) (q (q (q (q (w 0x1642ee80270662 0xac01b88ab00a6 0xa644aa849c802f 0x440da853f06c6) (w 0x9c19c8930804f 0x5c354802d05f6 0x4429f8059006e 0x4200bc8450056)) (q (w 0xc3c1d440278076 0xae30184f117e6 0x217200bc017004d 0x4402e88a7007e) (w 0x399c4534037802e 0x2f0c4c340598022 0x161c4e582e50492 0xd042b681e903ca))) (q (q (w 0xa644e4405d8bba 0x149c0514089834a 0x228404488a71056 0xdc02c889900ba) (w 0xde02980170022 0x36c16c834f0a41 0x4d424b84250ada 0x14fc03a8ce31eee)) (q (w 0x2dbc47f83db0022 0x5c0298bf70662 0x21c44c40598682 0x2b2a02cc01100b2) (w 0xcc41f9839f0656 0x14fc5b78ce300ea 0xd0402980170022 0x174091889880bb)))) (q (q (q (w 0xdc36780590b9e 0x221a01bc0530022 0xdc33e40599cce 0x1d6461889880bb) (w 0x91202cc8a700b2 0xa8c4158bcf0192 0x46c53c9039024a 0xb4293803f18c6)) (q (w 0x229c38d8059110a 0xdc00b801100ba 0x1f7c25e85ea807f 0x221202ccce3079e) (w 0x10203ac01100ea 0xce43d281df06b6 0x1e2c52e8059026a 0xb41958ba318c6))) (q (q (w 0x17403a8885057e 0xdc02980170662 0x19f201fc03f0d6a 0x14c01b803f0bba) (w 0x13c42728bd6806f 0xdc44d403f8e36 0x15c1428758806f 0x394016812906c6)) (q (w 0x2934177833905e6 0x228a02cc2bf05f2 0x23c4524037806e 0x1a6406f405d914e) (w 0xae16b8fff0056 0x46c53c90391055 0x226445285f3036e 0x17401585270302)))))) (q (q (q (q (q (w 0xdc45380170236 0x11ec04a40178022 0x44453871b114a 0x5e44d8037002e) (w 0x2df2015c0371149 0xac29385f30362 0x228c44d80170022 0x6d42418096802f)) (q (w 0x4400288990057 0x229400b816f108a 0x99420d835e806f 0x3b7c1728f430b56) (w 0x115414580ef0682 0xd0416d846080bb 0x221403ac01701de 0xbe400b805d010f))) (q (q (w 0x70464a4089806e 0x8544f587b10256 0x142e7802d1c2e 0xb45de83cf0022) (w 0x25e02980170b9e 0x229c38d898f007d 0x99404b80250362 0x4422a805d00b2)) (q (w 0x115c7c34025802e 0x25f47718a5d0852 0x15b405087dd0706 0xcac35a833100ea) (w 0x1644508053002e 0xdc0448025010e 0x16ac5b74025914a 0xd0407789cf05ca)))) (q (q (q (w 0xc400b4037802e 0x280428a8170807f 0x221400b80530bba 0xd6012803f006a) (w 0x347c09e812d1441 0x2c24181b50286 0xd60088035108a 0x3f407281e102d5)) (q (w 0x118409a85150656 0x26c1a08a011b22 0xcc400880050a7e 0x14c00b85dd0d6a) (w 0x14fc4a78d0e80b3 0x17600b8011000a 0x40c02e833310bd 0x6d402c86a905f6))) (q (q (w 0x115429f8035108e 0x9401f8011000a 0x115c0244035802e 0x15b405083831dc6) (w 0x5c35a80530bba 0x1b42024c78b14ba 0x1efc03d8a330c3e 0x3a0c3c68a5d0f3e)) (q (w 0x2e8c19583330092 0x44002802d1d06 0x5c02985dd0662 0xd403a888500ea) (w 0x772012c025007e 0x5d407982d304ae 0x9445240358016 0xd634f8034804b))))) (q (q (q (q (w 0x3384008403f84e6 0x14fc1214049804a 0x228202ec30700b3 0x2b6c0048885006e) (w 0x174024871d07b2 0xde0088017004a 0x5c01b80bb0049 0x5e44280490682)) (q (w 0x228c00b87c50049 0x2562012c767002f 0x9445085bb0052 0x11f433f810511b2) (w 0x442938017036a 0x221444d88450016 0x2dea014c8451e7e 0x122433f4025804a))) (q (q (w 0x2400b865b15ae 0x2c00880291136 0x11d406b4029908a 0x228201bc0170022) (w 0x14fc01b8899019e 0xa400b83410022 0x1260378010806f 0xa8c1d78dd3005d)) (q (w 0x217453c819d0292 0x44374882b0042 0x5c37f83410236 0xdc2cf80491132) (w 0x17641a08bf7114e 0x221400b802900a6 0x77404c82528043 0x27bc16a800f1dce)))) (q (q (q (w 0xa4442e84a7150a 0x2c008853f1056 0x3f6c1b18199033a 0x5c14d8341114e) (w 0xa408d80211c52 0x3e42010c8a5110a 0x12bc3fa8517147a 0x23fc5b786370c6a)) (q (w 0x196c008853f0682 0xbe0058021002e 0xcc45788467110d 0x3c2442d86370656) (w 0x207c506832d0896 0x5c32d8011111a 0x84017800b0d6a 0x1bb400f4021914a))) (q (q (w 0x229c44c8c230082 0x1cd452e876b0392 0x17c1258fb31782 0x77c110821d00b6) (w 0xce419e88c30f4a 0x236414d8ba306c6 0x5c008853f011a 0x8401682bf0052)) (q (w 0x8200fc8a50016 0x7ac44c4029811a 0xcac5d1805308ce 0xa6c5dc83310666) (w 0x4429f802911b2 0x7c010802d002e 0x584047401f8016 0x2400b865b114e))))))) (q (q (q (q (q (q (w 0x86005801108f6 0xa61a08f23002d 0x7c01080091142 0x122403c4021910a) (w 0x2423d8021126e 0x5c32d8011003e 0x71a00fc89b0016 0x7a010c7350ed6)) (q (w 0x4006402f8062 0x31ec2c180210d1e 0xcc431b8ee31496 0x28145b788ff0656) (w 0x1ad400f86010bb2 0xd0401780171ece 0x62a006c00b113e 0x144c1b1832b009e))) (q (q (w 0x23fc5dc86370a0e 0x342ef829b16de 0x1c7c00f80110682 0xbc36780170cb6) (w 0x3644286e90d46 0x8600682d70139 0x38e4000801d0159 0xd6c334840506de)) (q (w 0x1ecc3eb874d11fe 0x31ec257878b0f4e 0x44002853f0152 0x1ad46d383310656) (w 0x176400f802f0c02 0x7044f54001802e 0x17645028f090002 0x5c17c80210c02)))) (q (q (q (w 0x34016802f0d6a 0x1dec24681f48003 0xcac5d1867714ba 0x42ef829b0662) (w 0x3416b82bf005a 0x6017801f002e 0x1600083071149 0x440028af51149)) (q (w 0x4013400d8002 0x8600088a4803b 0x1abc0e085cb0151 0x5342298e2306ca) (w 0x44240801709d6 0x229c0148b7a804f 0x309c0628f22805f 0xbc4478b1b1582))) (q (q (w 0x140108009004e 0x7c00b800d114e 0x3bc4714400580a6 0x6144e4400d8022) (w 0x3457a8d591126 0x1414d80110002 0x3600e811b002e 0x13ac0a681b10069)) (q (w 0x2400b85db004a 0x223a012c0110902 0x18040048025157a 0xa6c00688a700a6) (w 0x9ca012c005002e 0x21ac34f84eb0362 0x947148333059e 0x7408d800d114e))))) (q (q (q (q (w 0x2c0008011000a 0x16026801e8003 0x1ad400b88090f4d 0x5fc00f8a010682) (w 0x5c02980291162 0x1444286b50012 0x42000c0010042 0x8417e801f00b2)) (q (w 0x378c17740058002 0x18bc2e68b0903be 0x401082fd057e 0x2c44f8005002e) (w 0x601080091142 0x16424801310ad 0x226c47380c111dd 0x4002400d8002))) (q (q (w 0x460008336800b 0x1eec16786cd0109 0xeb43c440178016 0x7e1cd8010803b) (w 0x7c0228459066d 0x229200fc8a50002 0xcc47e040218022 0x31ac10b81e30a96)) (q (w 0x173c2b6832b177a 0x24d409c40258356 0x944158073014e 0x12ac44e81ad015e) (w 0x7c42288a90f76 0x14c2e78003008a 0x7c5be80010042 0xa6015889c804f)))) (q (q (q (w 0x9403287430f99 0x6a45de8129002a 0x962e787a301de 0x28f46a781c10329) (w 0x22a444e817b1146 0x2df40058001004a 0xc0228027110a 0x84029801f0b9e)) (q (w 0x135c11140038002 0xc452401f835a 0xcc410b897c8007 0x1eb452d833f0352) (w 0x4bc7ed402181de 0x3c5978aae804b 0xe0468002804f 0xd32015c0011151))) (q (q (w 0x9c0fe82ef10e6 0x9e17c82bf05a2 0x17dc22e822b05c5 0xb440588501056a) (w 0xd5c0728071039e 0x7c499810101f6 0xbe00587bb015e 0x1ac5108131003d)) (q (w 0xcc3dd801b00e2 0xc942be401b8016 0x7c1ab865103f6 0xbc00d8727015e) (w 0x44031853f0f76 0xa442e802b0066 0x211401580330f76 0x18c4538333110a)))))) (q (q (q (q (q (w 0x6e01580330022 0x3a4c75b845b0195 0x1bf401c8c0d0856 0x6a46ab8129002a) (w 0x3c4415401f81de 0x401980f500c2 0x21740198063114e 0x10ec001801f113a)) (q (w 0x6c008802b0066 0x1a4403b8a90803f 0x1cb477787b705c6 0xb1c00a80d10072) (w 0x7c0ce8db70252 0x6c008800301de 0x153200ac8a5110a 0x132c0d481a7046e))) (q (q (w 0x6c286818c8037 0x6e0d481a70996 0x15cc47280270065 0x15200fc00b0002) (w 0xafc001801f149a 0x238200fc01505f2 0xbe400f88ef06da 0x40018015057e)) (q (w 0x2264242813e8007 0x5a00ac003060e 0x4fa00bc003090a 0xc183889b08fe) (w 0x2444b78b7e803f 0xc1838015003e 0x5e00b8898802b 0x294a00ac1050029)))) (q (q (q (w 0x227c45088a30b9a 0xc18387a90012 0x5444e81110016 0xac1838d0d002e) (w 0x1ddc45140158006 0x229c005889f1142 0x8a400789990586 0x2400a807100d6)) (q (w 0xc183802b0f52 0x1ea44568ba6801f 0x26f200ac00b060e 0x164465a87e90bce) (w 0x11443b18988802f 0x72c34f82c10482 0xc1c59782d5059e 0x3e0078844803f))) (q (q (w 0xc0158015114d 0x2b9c2178016802b 0x2c0048477074a 0x9e1508240802f) (w 0x5e29f86cf002d 0x1442e28e31003d 0x20ac00581af060e 0xcac199802110ba)) (q (w 0x6a400b889b030e 0x3c44280091142 0x5400183070056 0x545c6889c802b) (w 0x2264001802b060e 0xb3434f8da8802b 0x11c4d581cb1326 0x26043718ba7083e))))) (q (q (q (q (w 0x1c2c36083070f52 0xf8200bc00b0006 0x229c3d480171372 0x14fc21d83071152) (w 0x400180150222 0xac3d488a2802f 0x86001801f860e 0x19d405a8c03008d)) (q (w 0x20ac4dc8bdb035e 0x5c262853f15a6 0xc1c01587a9002a 0xa600080210006) (w 0x7bc2208a5b1b69 0x173421180ef030e 0x2eac450889b0ada 0xc004802900a6))) (q (q (w 0x5c00a84c50352 0x5c5be8021001e 0x2f40134017910a 0x357433a81790d92) (w 0x3b9c2b2827f0172 0x217441581b10a5a 0x57c44d8659004a 0x22744508e3b0e26)) (q (w 0x5418380091152 0x5c00f865b001e 0x3e44280010006 0xc1c52f89810cf1) (w 0x1dda001c00f0006 0xc015400f857e 0x1154009800c8007 0x5618b88c0801b)))) (q (q (q (w 0x3400a83170105 0x3603e802b114e 0x5644d80131149 0xa00bc03d1055) (w 0xc2ee80170086 0x22640298015114a 0x345be88a3108a 0x221444e802b1132)) (q (w 0x211429e88a2801b 0x343518941002b 0x21140158b850056 0x3418e88a2801b) (w 0x3644c88450056 0x1c07781a90449 0x1f2200bc00b0006 0x304a00fc0030532))) (q (q (w 0x3884524829916a6 0x3b4c6db40218006 0x93c5104025a0f6 0xd544c489e906fe) (w 0x2882013c00b18fa 0x9c2da82350226 0x3a0c010882b035e 0xd545be802d0666)) (q (w 0x123c4538017110a 0x4c16f83370ffa 0xac006811b0d46 0xc005889d1146) (w 0x370c7bf40218002 0x9e0d78df100ce 0xc00380ef08c9 0x9b401340298016)))))))) (q (q (q (q (q (w 0xc5c014805716fe 0x22140f4801f1056 0x2274006889f0ba2 0xac01088a50296) (w 0x1f1400580031146 0x244a010c021114a 0xc44a886d18a6 0x21740ce80248053)) (q (w 0x221419b80ef02f6 0x9c2012c0010006 0x7c415402f8e2a 0x17440f4802f036e) (w 0x9445284810296 0xac451889f001a 0x2c00188850042 0x229c0ac8b7c801b))) (q (q (w 0x84451800d1606 0xa006c8990056 0x1b4699402198da 0x2c01f4025826e) (w 0x24244402f8006 0x1140ff88468063 0x13ac01740338002 0x1c4c2448dfe805f)) (q (w 0xd6001800b0012 0xebc110803904b1 0x1d1c40a86411d7a 0x36241fe89b10f82) (w 0x28f4339861114de 0xa6c32d80f9113e 0x22740088063114e 0x2c00080030bbe)))) (q (q (q (w 0x2b12008c00d110a 0x211445283090062 0x44018c0030016 0x361a008c00d0cb6) (w 0x20ec0d78399165e 0x3a0c01487270672 0x12c08f8f57095a 0xa6c32d80070352)) (q (w 0x46c3518e290026 0xa22014c0030016 0xc014827d03ce 0x47c13c40298002) (w 0x4c014888b0516 0x153a014c0010006 0x6c50540378322 0x824487885d0a0e))) (q (q (w 0x1c077865b114e 0x2c00180091142 0x78c0e180368037 0x6c51e818718ca) (w 0x296c1b1833f0676 0x227c45280091142 0xac014829b0cb6 0x1c07781a9001a)) (q (w 0x6e00580030022 0xde0058f2d0005 0x4e015801305bd 0x19cc53780230039) (w 0x5b43008b0f1a9e 0x229c79f884d000a 0x3414d80370026 0x12009c0030016))))) (q (q (q (w 0x1645380631e7e 0x19946c4826b20e1 0xcc41b186010656 0x227400980050126) (w 0xb5c006829b006e 0xc0008011005a 0x2264006865b0062 0x2dfc39f802e800b)) (q (w 0x211416f88a70666 0x4002853f013e 0x22e2008c0050076 0x400280110066) (w 0x2c003827c800b 0x2322008c0010006 0xb5c08f83310102 0xb414d83630622))) (q (q (w 0x2c00080030022 0xa40088063114e 0x460158005001a 0x1f1444e801b1109) (w 0x3212008c011114a 0xd445388a51cce 0x34000865b1152 0x22c1b140138022)) (q (w 0x79c4428331005a 0x227c01a88a5066e 0x196c00880131152 0x4002800d0536) (w 0x1644c800b0006 0x296c823400d8876 0x8c0010006 0x0)))))))
set_option maxRecDepth 65536 in
private def delta4 : List (Nat × Nat) := [(0,127),(1,40),(2,84),(3,1026874047126118425),(4,2040039),(5,229),(6,213),(7,6789226046583984676965),(8,7423639244638877834622858254729238),(10,1148554808673566744),(11,68725986746393),(12,549710667370013796276510318633),(15,57177154986001),(16,3691372576),(18,119307280457865),(19,9408924964959372320904),(21,254),(27,925801),(29,15100477464),(41,100),(52,9187559537976680849449),(63,1787976884513071108),(74,140754200231990),(89,17114792148),(97,9445881516150320627869),(118,16711950489),(134,140202430668945),(136,14362312789),(165,2039910),(383,702645113142812754),(401,596752993067486653897050923153),(430,1148550411231404086),(526,495452590638030889),(556,8322211925),(563,2535581006341135234067634657280044),(580,1080992019110461481),(599,27448549422),(600,9408924968811823866001),(608,9445818456959444689053),(812,47834460299289),(1165,1153061708313116883),(1179,136904768684215),(1202,463926291520102405),(1247,1148554806459515033),(1251,136901613240344),(1326,217707194990636),(1586,486445391383175204),(1657,140754200223897),(1694,140754200363062),(1821,1148554809278390456),(2075,17114013750)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : fits4 (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).1 delta4 = true := by rfl
set_option maxRecDepth 65536 in
private def bank4 : Store4 := carry4 6 s2753221 delta4
set_option maxRecDepth 65536 in
private def prog5 : Prog := (q (q (q (q (w 0x4403f836b12c9 0xcac2578a5d102e 0x11640d583310042 0x1162008c0050006) (w 0xaa009c0050666 0x119a00dc00d0166 0x18cc3188c650386 0x18042b681e90b5e)) (q (w 0xcac0028003006e 0x22740038844803b 0x33cc003c00b0006 0xac00d84550e22) (w 0x84034801a8043 0x62010c00b0006 0xc383891b0672 0x115401080068033))) (q (q (w 0x64316841c800f 0x52c44280030a4a 0x1c4c71d82fd00a6 0x6c015800708f6) (w 0x940868026800f 0x4c42e80111056 0x22740298845002a 0x196c00d80071136)) (q (w 0x5c44e40118056 0x1400381110022 0x4600d80091142 0x122a009c2bf137d) (w 0x1c4e386ad206e 0x4400d802b0e22 0x122c04a4015801a 0x1c4400380150236)))) (q (q (q (w 0x34008801b0056 0x223400988dc8023 0x4e000800b0036 0x56029801d1145) (w 0x4c451800f1109 0x1c0888309002a 0x3e00280110036 0x1c08880151109)) (q (w 0x3c2458937000a 0x240088489000e 0x2c00680030036 0x3600d80091142) (w 0x6a007c0071135 0xc8a008c00d01da 0x12c429680c30982 0x217441581bd082e))) (q (q (w 0x22a401d8659003e 0x7a400686a30e3a 0x6c00780530ba2 0x60018001000a) (w 0x14c003801d0221 0x228400088a3000a 0xd74000c01b0012 0x4401582ff001a)) (q (w 0x3c21180070222 0x1c4c69e4005800a 0x2400284890056 0xc000800d0036) (w 0x16 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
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
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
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
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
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
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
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
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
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
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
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
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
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
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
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
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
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
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h26 h28 h30 h32 h36 h44 h58 h59 h64 h74 h79 h100 h122 h123 h188
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u94 := (R u30 Z1500 30)
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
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
  have u17 := (R (R Z3993 u36 36) u100 100)
  have u81 := (R (R Z3994 u36 36) u100 100)
  have u90 := (R (R (R Z4038 u26 26) u36 36) u100 100)
  have u33 := (R (R Z4079 u36 36) u100 100)
  have u97 := (R (R Z4080 u36 36) u100 100)
  have u53 := (R (R Z4108 u36 36) u100 100)
  have u117 := (R (R Z4109 u36 36) u100 100)
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2753221 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3795,(R u1 Z3 1),(R u1 Z3 1)⟩,Z972,Z2031,Z2764⟩,⟨⟨(R Z272 u5 5),Z4032,(R Z272 u5 5),(R Z272 u5 5)⟩,(R u85 Z1171 85),Z2261,Z2909⟩,⟨(R u79 Z543 79),Z1429,Z2379,(R Z3258 u123 123)⟩,⟨(R u79 Z756 79),Z1765,Z2560,Z3506⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3871,(R u1 Z44 1),(R u1 Z44 1)⟩,(R (R Z1014 u28 28) u148 148),Z2064,Z2796⟩,⟨⟨(R u79 Z335 79),(R (R Z4107 u36 36) u100 100),(R u79 Z335 79),(R u79 Z335 79)⟩,Z1214,(R Z2299 u173 173),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨Z570,(R u85 Z1488 85),(R u79 Z2412 79),(R Z3313 u96 96)⟩,⟨(R u32 Z791 32),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2600,Z3604⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3922,(R u1 Z103 1),(R u1 Z103 1)⟩,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R (R (R Z2140 u44 44) u58 58) u170 170),(R Z2832 u53 53)⟩,⟨⟨Z405,Z4129,Z405,Z405⟩,(R u121 (R u90 Z1268 90) 121),Z2339,(R u121 Z3132 121)⟩,⟨Z616,(R u32 Z1560 32),Z2437,Z3352⟩,⟨Z883,(R u101 Z1936 101),(R Z2641 u123 123),Z3661⟩⟩,⟨⟨⟨Z158,Z3951,Z158,Z158⟩,(R u21 Z1130 21),Z2198,Z2875⟩,⟨⟨(R Z483 u26 26),Z4151,(R Z483 u26 26),(R Z483 u26 26)⟩,(R (R (R Z1364 u28 28) u59 59) u155 155),Z2361,(R (R Z3206 u94 94) u122 122)⟩,⟨(R u30 Z691 30),(R u32 (R u30 Z1620 30) 32),Z2483,Z3427⟩,⟨Z941,(R Z1983 u167 167),(R Z2672 u36 36),Z3745⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3816,(R u65 Z19 65),(R u65 Z19 65)⟩,Z982,(R Z2037 u36 36),Z2768⟩,⟨⟨Z288,Z4055,Z288,Z288⟩,Z1188,(R Z2270 u100 100),(R u57 Z2924 57)⟩,⟨Z547,(R u90 Z1436 90),Z2383,(R Z3263 u123 123)⟩,⟨(R u79 Z764 79),(R (R Z1788 u33 33) u36 36),(R (R Z2566 u58 58) u178 178),Z3522⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3902,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1031,(R u57 Z2076 57),(R Z2803 u117 117)⟩,⟨⟨Z370,(R (R Z4113 u36 36) u100 100),Z370,Z370⟩,Z1221,(R u101 Z2311 101),(R (R Z3099 u122 122) u123 123)⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R u32 (R u30 Z1503 30) 32),Z2416,Z3317⟩,⟨(R u32 Z796 32),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z2610,Z3613⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3930,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u21 Z1080 21),Z2154,Z2840⟩,⟨⟨(R u1 Z421 1),Z4133,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u121 Z1280 121),Z2343,(R u121 Z3144 121)⟩,⟨(R (R Z644 u5 5) u15 15),(R Z1579 u15 15),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3378⟩,⟨(R (R Z908 u17 17) u26 26),(R u101 Z1941 101),(R Z2646 u123 123),Z3668⟩⟩,⟨⟨⟨Z173,Z3957,Z173,Z173⟩,(R u21 Z1142 21),Z2214,(R (R Z2885 u64 64) u184 184)⟩,⟨⟨Z516,Z4163,Z516,Z516⟩,Z1372,Z2367,Z3211⟩,⟨Z712,Z1730,Z2487,Z3449⟩,⟨Z945,(R u101 Z1988 101),Z2678,Z3750⟩⟩⟩,⟨⟨⟨⟨Z35,Z3822,Z35,Z35⟩,Z989,Z2051,(R Z2777 u53 53)⟩,⟨⟨(R Z296 u69 69),Z4061,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1194,(R Z2275 u100 100),(R u57 Z2928 57)⟩,⟨Z554,(R u30 (R u21 Z1449 21) 30),Z2390,Z3295⟩,⟨(R u79 Z773 79),Z1810,Z2583,Z3550⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3909,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1039,(R u121 Z2096 121),Z2812⟩,⟨⟨(R Z376 u136 136),Z4117,(R Z376 u136 136),(R Z376 u136 136)⟩,(R Z1233 u96 96),(R u101 Z2322 101),(R Z3104 u122 122)⟩,⟨Z600,(R u32 (R u30 Z1515 30) 32),(R u79 Z2421 79),Z3321⟩,⟨(R u79 Z807 79),(R u37 Z1908 37),(R (R Z2618 u59 59) u179 179),Z3639⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3936,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u30 (R u21 Z1085 21) 30),(R (R Z2168 u74 74) u122 122),Z2850⟩,⟨⟨Z460,Z4139,Z460,Z460⟩,(R (R u90 (R Z1338 u74 74) 90) u122 122),Z2347,Z3166⟩,⟨Z650,(R u79 Z1596 79),Z2467,Z3412⟩,⟨(R u90 Z924 90),(R u37 Z1960 37),Z2651,Z3691⟩⟩,⟨⟨⟨Z181,Z4018,Z181,Z181⟩,(R u85 Z1157 85),(R Z2221 u123 123),Z2897⟩,⟨⟨Z528,Z4167,Z528,Z528⟩,(R Z1390 u123 123),Z2371,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R Z721 u94 94),(R (R Z1735 u33 33) u36 36),(R u121 Z2516 121),Z3493⟩,⟨(R Z957 u17 17),(R u101 Z1998 101),Z2686,Z3755⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3854,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1001,(R Z2058 u100 100),Z2792⟩,⟨⟨(R u79 Z331 79),(R (R Z4103 u36 36) u100 100),(R u79 Z331 79),(R u79 Z331 79)⟩,(R u32 Z1199 32),(R u37 Z2284 37),(R u121 Z2941 121)⟩,⟨Z558,(R u21 Z1461 21),(R Z2406 u15 15),Z3302⟩,⟨Z777,(R (R Z1814 u97 97) u100 100),(R Z2591 u122 122),Z3599⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3915,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u21 Z1050 21),(R Z2112 u97 97),Z2823⟩,⟨⟨Z401,Z4123,Z401,Z401⟩,(R u57 Z1251 57),Z2332,(R u57 Z3112 57)⟩,⟨(R Z612 u74 74),Z1553,(R u79 Z2427 79),Z3326⟩,⟨Z814,(R u101 Z1932 101),Z2630,Z3645⟩⟩,⟨⟨⟨Z146,Z3943,Z146,Z146⟩,(R u85 Z1109 85),(R (R (R Z2191 u44 44) u59 59) u171 171),(R Z2856 u117 117)⟩,⟨⟨Z472,Z4145,Z472,Z472⟩,Z1352,Z2354,Z3187⟩,⟨(R u30 Z681 30),(R Z1601 u96 96),Z2478,Z3418⟩,⟨Z928,(R u37 Z1971 37),Z2658,Z3697⟩⟩,⟨⟨⟨(R Z192 u100 100),Z4025,(R Z192 u100 100),(R Z192 u100 100)⟩,(R u85 Z1167 85),Z2253,Z2903⟩,⟨(R Z538 u15 15),(R u90 Z1422 90),Z2375,Z3239⟩,⟨(R u79 Z752 79),Z1758,Z2547,Z3500⟩,⟨Z968,Z2019,(R Z2696 u100 100),Z3767⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3810,(R u1 Z5 1),(R u1 Z5 1)⟩,Z979,(R Z2032 u36 36),Z2765⟩,⟨⟨Z284,Z4033,Z284,Z284⟩,Z1180,Z2262,Z2910⟩,⟨(R u79 Z544 79),Z1430,Z2380,(R Z3259 u123 123)⟩,⟨(R u79 Z757 79),Z1782,(R (R Z2562 u58 58) u178 178),Z3517⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3895,(R u1 Z45 1),(R u1 Z45 1)⟩,(R (R Z1015 u28 28) u148 148),(R u57 Z2067 57),Z2797⟩,⟨⟨(R u79 Z343 79),(R (R Z4110 u36 36) u100 100),(R u79 Z343 79),(R u79 Z343 79)⟩,Z1215,(R u101 Z2304 101),Z3052⟩,⟨Z576,(R u85 Z1490 85),Z2413,(R Z3314 u96 96)⟩,⟨(R u32 Z793 32),(R u101 Z1889 101),Z2604,Z3608⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3924,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1076,(R (R (R Z2141 u44 44) u58 58) u170 170),Z2837⟩,⟨⟨(R u1 Z408 1),Z4130,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u121 (R u90 Z1271 90) 121),Z2340,(R u121 Z3137 121)⟩,⟨(R Z617 u74 74),(R u32 Z1562 32),Z2439,Z3353⟩,⟨Z896,(R u101 Z1937 101),(R Z2642 u123 123),Z3663⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3952,(R Z163 u36 36),(R Z163 u36 36)⟩,(R u21 Z1131 21),Z2201,(R (R Z2880 u64 64) u184 184)⟩,⟨⟨(R Z484 u26 26),Z4152,(R Z484 u26 26),(R Z484 u26 26)⟩,(R (R (R Z1365 u28 28) u59 59) u155 155),Z2362,(R (R Z3207 u94 94) u122 122)⟩,⟨(R Z693 u142 142),(R (R (R u32 (R Z1631 u28 28) 32) u64 64) u160 160),Z2484,Z3428⟩,⟨Z942,(R u101 Z1985 101),Z2674,Z3746⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3817,(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z983 u81 81),Z2045,Z2770⟩,⟨⟨Z290,Z4056,Z290,Z290⟩,(R u32 Z1190 32),(R Z2271 u100 100),(R u57 Z2925 57)⟩,⟨Z548,Z1440,Z2385,Z3291⟩,⟨(R u79 Z767 79),(R (R Z1789 u33 33) u36 36),(R (R Z2567 u58 58) u178 178),Z3524⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z3906 u36 36) u100 100),(R u65 Z65 65),(R u65 Z65 65)⟩,Z1036,(R u57 Z2080 57),(R Z2804 u117 117)⟩,⟨⟨Z372,Z4114,Z372,Z372⟩,Z1224,(R u101 Z2313 101),(R (R Z3100 u122 122) u123 123)⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),(R u32 (R u30 Z1504 30) 32),(R u79 Z2417 79),Z3318⟩,⟨(R u32 Z797 32),Z1905,Z2613,Z3632⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3931,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u30 (R u21 Z1081 21) 30),(R Z2164 u122 122),Z2841⟩,⟨⟨(R Z429 u137 137),Z4134,(R Z429 u137 137),(R Z429 u137 137)⟩,(R u90 Z1316 90),Z2344,(R u121 Z3150 121)⟩,⟨(R u79 Z645 79),(R u79 Z1591 79),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3380⟩,⟨(R u90 Z920 90),Z1957,Z2647,Z3670⟩⟩,⟨⟨⟨Z175,Z3958,Z175,Z175⟩,(R u21 Z1144 21),(R Z2217 u123 123),Z2887⟩,⟨⟨Z520,Z4164,Z520,Z520⟩,Z1373,Z2368,Z3226⟩,⟨(R (R Z718 u74 74) u94 94),Z1732,Z2488,Z3488⟩,⟨Z946,(R u101 Z1995 101),Z2680,Z3752⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3823,(R u1 Z36 1),(R u1 Z36 1)⟩,Z990,Z2052,(R Z2778 u53 53)⟩,⟨⟨(R Z298 u69 69),Z4062,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1195,Z2276,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨(R u79 Z555 79),(R u30 (R u21 Z1452 21) 30),Z2394,Z3296⟩,⟨(R u79 Z774 79),Z1811,Z2586,Z3557⟩⟩,⟨⟨⟨(R Z87 u74 74),Z3910,(R Z87 u74 74),(R Z87 u74 74)⟩,Z1040,(R u121 Z2100 121),Z2813⟩,⟨⟨(R Z377 u136 136),Z4120,(R Z377 u136 136),(R Z377 u136 136)⟩,(R Z1234 u96 96),Z2325,Z3105⟩,⟨Z601,(R u32 (R u30 Z1516 30) 32),(R u79 Z2424 79),Z3322⟩,⟨(R u79 Z808 79),(R u37 Z1910 37),(R (R Z2619 u59 59) u179 179),Z3641⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3937,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1103 85),(R (R Z2169 u74 74) u122 122),Z2851⟩,⟨⟨Z463,Z4140,Z463,Z463⟩,(R (R (R u90 (R Z1339 u74 74) 90) u94 94) u122 122),Z2348,(R u30 Z3168 30)⟩,⟨(R u79 Z656 79),Z1597,Z2472,Z3413⟩,⟨Z925,(R u37 Z1961 37),Z2652,Z3692⟩⟩,⟨⟨⟨Z184,(R (R Z4022 u36 36) u100 100),Z184,Z184⟩,(R u85 Z1158 85),(R Z2222 u123 123),Z2898⟩,⟨Z532,(R Z1391 u123 123),Z2372,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R (R Z722 u74 74) u94 94),Z1755,(R (R (R Z2537 u81 81) u97 97) u117 117),Z3495⟩,⟨(R Z959 u17 17),(R u101 Z2000 101),Z2688,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3866,(R u1 Z40 1),(R u1 Z40 1)⟩,(R (R Z1010 u28 28) u148 148),(R Z2060 u100 100),Z2793⟩,⟨⟨Z332,(R (R Z4104 u36 36) u100 100),Z332,Z332⟩,(R u32 Z1200 32),(R u37 Z2287 37),(R u121 Z2942 121)⟩,⟨Z565,(R u21 Z1462 21),(R Z2408 u15 15),Z3304⟩,⟨Z788,(R u37 Z1873 37),(R Z2592 u122 122),Z3601⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3916,(R u1 Z92 1),(R u1 Z92 1)⟩,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z2117,Z2824⟩,⟨⟨Z402,Z4124,Z402,Z402⟩,(R u57 Z1254 57),Z2333,(R u57 Z3117 57)⟩,⟨(R Z613 u74 74),(R u32 Z1554 32),(R u79 Z2428 79),Z3327⟩,⟨Z816,(R u101 Z1933 101),Z2632,Z3647⟩⟩,⟨⟨⟨Z149,Z3945,Z149,Z149⟩,(R u85 Z1112 85),(R (R (R Z2193 u44 44) u59 59) u171 171),Z2859⟩,⟨⟨Z474,Z4146,Z474,Z474⟩,Z1355,Z2356,Z3192⟩,⟨(R u30 Z683 30),(R u32 (R u30 Z1608 30) 32),Z2479,Z3420⟩,⟨(R u90 Z929 90),(R u37 Z1972 37),Z2660,Z3703⟩⟩,⟨⟨⟨(R Z193 u100 100),Z4026,(R Z193 u100 100),(R Z193 u100 100)⟩,(R u85 Z1168 85),Z2255,Z2906⟩,⟨(R u79 Z539 79),(R u90 Z1423 90),Z2376,Z3245⟩,⟨(R u79 Z753 79),(R (R Z1760 u97 97) u100 100),Z2548,Z3501⟩,⟨Z969,Z2020,(R Z2698 u100 100),Z3769⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3811,(R u1 Z9 1),(R u1 Z9 1)⟩,Z980,(R Z2033 u36 36),Z2766⟩,⟨⟨Z285,(R (R Z4053 u36 36) u100 100),Z285,Z285⟩,Z1182,Z2265,Z2911⟩,⟨(R u79 Z545 79),(R u90 Z1434 90),Z2381,(R Z3260 u123 123)⟩,⟨(R u79 Z761 79),Z1785,(R (R Z2563 u58 58) u178 178),Z3519⟩⟩,⟨⟨⟨(R Z61 u130 130),Z3896,(R Z61 u130 130),(R Z61 u130 130)⟩,Z1020,(R u57 Z2070 57),Z2798⟩,⟨⟨(R u79 Z346 79),(R (R Z4111 u36 36) u100 100),(R u79 Z346 79),(R u79 Z346 79)⟩,Z1218,(R u101 Z2307 101),Z3096⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),(R u85 Z1493 85),Z2414,(R Z3315 u96 96)⟩,⟨(R u32 Z794 32),(R u101 Z1891 101),Z2606,Z3610⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z3928 u36 36) u100 100),(R u65 Z116 65),(R u65 Z116 65)⟩,(R u21 Z1077 21),(R (R (R Z2143 u44 44) u58 58) u170 170),Z2838⟩,⟨⟨(R u1 Z414 1),Z4131,(R u1 Z414 1),(R u1 Z414 1)⟩,(R u121 Z1274 121),Z2341,(R u121 Z3138 121)⟩,⟨(R (R Z639 u5 5) u15 15),Z1566,Z2444,Z3357⟩,⟨Z899,(R u101 Z1938 101),(R Z2644 u123 123),Z3665⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3953,(R Z164 u36 36),(R Z164 u36 36)⟩,(R u21 Z1133 21),Z2205,(R (R Z2881 u64 64) u184 184)⟩,⟨⟨Z512,Z4153,Z512,Z512⟩,(R (R (R Z1366 u28 28) u59 59) u155 155),Z2365,(R (R Z3209 u94 94) u122 122)⟩,⟨Z701,Z1712,Z2485,Z3430⟩,⟨Z943,(R u101 Z1986 101),Z2675,Z3747⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3820,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z985 u81 81),Z2046,Z2771⟩,⟨⟨Z291,Z4057,Z291,Z291⟩,(R u32 Z1191 32),(R Z2273 u100 100),(R u57 Z2926 57)⟩,⟨(R u79 Z550 79),(R Z1445 u96 96),Z2387,Z3292⟩,⟨(R u79 Z771 79),Z1808,Z2579,Z3525⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3907,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1037,(R Z2086 u33 33),Z2806⟩,⟨⟨(R Z374 u136 136),Z4115,(R Z374 u136 136),(R Z374 u136 136)⟩,Z1227,(R u101 Z2317 101),(R (R Z3101 u122 122) u123 123)⟩,⟨Z596,(R u30 Z1510 30),(R u79 Z2418 79),Z3319⟩,⟨(R u79 Z804 79),(R u37 Z1906 37),(R (R Z2615 u59 59) u179 179),Z3633⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3932,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u21 Z1083 21),(R (R Z2166 u74 74) u122 122),Z2842⟩,⟨⟨(R u65 Z450 65),Z4137,(R u65 Z450 65),(R u65 Z450 65)⟩,(R (R (R u90 Z1336 90) u94 94) u122 122),Z2345,(R Z3155 u117 117)⟩,⟨(R u79 Z647 79),Z1592,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3388⟩,⟨Z922,Z1958,Z2648,Z3689⟩⟩,⟨⟨⟨Z178,Z3959,Z178,Z178⟩,(R Z1154 u151 151),(R Z2219 u123 123),Z2888⟩,⟨⟨Z521,Z4165,Z521,Z521⟩,Z1375,Z2369,Z3227⟩,⟨(R Z719 u74 74),(R (R Z1733 u33 33) u36 36),(R u57 Z2490 57),Z3489⟩,⟨Z954,(R u101 Z1996 101),Z2682,Z3753⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3824,(R u1 Z37 1),(R u1 Z37 1)⟩,Z992,Z2053,Z2790⟩,⟨⟨(R (R Z321 u5 5) u15 15),Z4063,(R (R Z321 u5 5) u15 15),(R (R Z321 u5 5) u15 15)⟩,(R u32 Z1196 32),(R u37 Z2278 37),(R u121 Z2939 121)⟩,⟨(R u79 Z556 79),(R u30 (R u21 Z1456 21) 30),Z2399,Z3298⟩,⟨(R u79 Z775 79),(R (R Z1812 u97 97) u100 100),(R Z2588 u122 122),Z3560⟩⟩,⟨⟨⟨Z88,Z3911,Z88,Z88⟩,Z1041,(R u121 Z2102 121),Z2814⟩,⟨⟨Z382,Z4121,Z382,Z382⟩,Z1235,Z2329,(R u57 Z3106 57)⟩,⟨Z610,(R u30 Z1520 30),Z2425,Z3323⟩,⟨(R u79 Z810 79),(R u37 Z1911 37),Z2626,Z3642⟩⟩,⟨⟨⟨Z139,Z3938,Z139,Z139⟩,(R u85 Z1106 85),Z2170,Z2852⟩,⟨⟨Z466,Z4141,Z466,Z466⟩,(R (R (R u90 (R Z1340 u74 74) 90) u94 94) u122 122),Z2349,(R u30 Z3178 30)⟩,⟨(R Z669 u69 69),(R u79 Z1598 79),Z2473,Z3415⟩,⟨(R u90 Z926 90),(R u37 Z1969 37),Z2654,Z3694⟩⟩,⟨⟨⟨(R Z190 u100 100),Z4023,(R Z190 u100 100),(R Z190 u100 100)⟩,(R u85 Z1159 85),Z2250,Z2899⟩,⟨(R Z533 u15 15),(R Z1392 u123 123),Z2373,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R (R Z723 u74 74) u94 94),Z1756,Z2541,Z3496⟩,⟨(R Z962 u17 17),Z2009,Z2691,Z3757⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3867,(R u1 Z42 1),(R u1 Z42 1)⟩,(R (R Z1011 u28 28) u148 148),(R Z2062 u100 100),Z2794⟩,⟨⟨Z333,(R (R Z4105 u36 36) u100 100),Z333,Z333⟩,(R u32 Z1202 32),(R u37 Z2290 37),(R u121 Z2943 121)⟩,⟨Z566,(R u85 Z1484 85),Z2409,Z3307⟩,⟨(R u32 Z789 32),(R u37 Z1875 37),(R Z2593 u122 122),Z3602⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3917,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u85 Z1060 85),Z2135,(R Z2829 u53 53)⟩,⟨⟨Z403,Z4125,Z403,Z403⟩,(R (R Z1256 u17 17) u26 26),Z2335,(R u57 Z3118 57)⟩,⟨(R Z614 u74 74),(R u32 Z1557 32),Z2429,Z3328⟩,⟨Z818,(R u101 Z1934 101),Z2636,Z3649⟩⟩,⟨⟨⟨Z152,(R (R Z3949 u36 36) u100 100),Z152,Z152⟩,(R Z1128 u94 94),(R (R (R Z2194 u44 44) u59 59) u171 171),Z2862⟩,⟨⟨Z477,Z4147,Z477,Z477⟩,Z1358,Z2358,Z3198⟩,⟨(R u30 Z687 30),(R u32 (R u30 Z1609 30) 32),Z2480,Z3424⟩,⟨(R Z932 u81 81),(R u37 Z1973 37),Z2662,Z3706⟩⟩,⟨⟨⟨Z247,Z4027,Z247,Z247⟩,(R u85 Z1169 85),Z2256,Z2907⟩,⟨Z541,(R u90 Z1424 90),Z2377,Z3251⟩,⟨(R u79 Z754 79),(R (R Z1761 u97 97) u100 100),Z2551,Z3503⟩,⟨Z970,Z2025,(R Z2699 u100 100),Z3773⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z3814,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,Z981,(R Z2034 u36 36),Z2767⟩,⟨⟨Z287,Z4054,Z287,Z287⟩,(R u32 Z1187 32),Z2268,(R u57 Z2923 57)⟩,⟨Z546,(R u90 Z1435 90),Z2382,(R Z3262 u123 123)⟩,⟨(R u79 Z763 79),(R (R Z1787 u33 33) u36 36),(R (R Z2565 u58 58) u178 178),Z3521⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3900,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1030,(R u57 Z2074 57),(R Z2802 u117 117)⟩,⟨⟨(R Z349 u69 69),(R (R Z4112 u36 36) u100 100),(R Z349 u69 69),(R Z349 u69 69)⟩,Z1220,(R u101 Z2310 101),Z3097⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),(R Z1496 u94 94),(R u79 Z2415 79),(R Z3316 u96 96)⟩,⟨Z795,(R u101 Z1895 101),Z2607,Z3612⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3929,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u30 (R u21 Z1078 21) 30),Z2148,Z2839⟩,⟨⟨(R u1 Z420 1),Z4132,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u121 Z1277 121),Z2342,(R u121 Z3143 121)⟩,⟨(R (R Z642 u5 5) u15 15),Z1571,Z2450,Z3359⟩,⟨(R (R Z904 u17 17) u26 26),(R u101 Z1939 101),(R Z2645 u123 123),Z3666⟩⟩,⟨⟨⟨Z172,Z3954,Z172,Z172⟩,(R u21 Z1140 21),Z2211,(R (R Z2884 u64 64) u184 184)⟩,⟨⟨Z515,Z4162,Z515,Z515⟩,Z1369,Z2366,(R (R Z3210 u94 94) u122 122)⟩,⟨Z706,Z1729,Z2486,Z3447⟩,⟨Z944,(R u101 Z1987 101),Z2677,Z3749⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z3821,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,(R Z988 u81 81),Z2047,(R Z2776 u53 53)⟩,⟨⟨Z293,Z4058,Z293,Z293⟩,(R u32 Z1193 32),(R Z2274 u100 100),(R u57 Z2927 57)⟩,⟨(R u79 Z551 79),Z1447,Z2388,Z3293⟩,⟨(R u79 Z772 79),Z1809,Z2580,Z3545⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3908,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1038,(R u121 Z2093 121),Z2811⟩,⟨⟨(R Z375 u136 136),Z4116,(R Z375 u136 136),(R Z375 u136 136)⟩,(R Z1230 u96 96),(R u101 Z2320 101),(R (R Z3102 u122 122) u123 123)⟩,⟨Z599,(R u32 (R u30 Z1514 30) 32),Z2420,Z3320⟩,⟨(R u79 Z805 79),(R u37 Z1907 37),(R (R Z2616 u59 59) u179 179),Z3635⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3933,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u30 (R u21 Z1084 21) 30),(R (R Z2167 u74 74) u122 122),Z2849⟩,⟨⟨(R Z455 u74 74),Z4138,(R Z455 u74 74),(R Z455 u74 74)⟩,(R (R (R u90 (R Z1337 u74 74) 90) u94 94) u122 122),Z2346,Z3158⟩,⟨(R u79 Z648 79),(R u79 Z1595 79),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3390⟩,⟨(R u90 Z923 90),(R u37 Z1959 37),Z2649,Z3690⟩⟩,⟨⟨⟨Z179,Z3960,Z179,Z179⟩,(R u85 Z1156 85),(R Z2220 u123 123),Z2892⟩,⟨⟨Z522,Z4166,Z522,Z522⟩,(R Z1389 u123 123),Z2370,Z3231⟩,⟨(R (R Z720 u74 74) u94 94),(R (R Z1734 u33 33) u36 36),(R (R (R Z2511 u17 17) u33 33) u53 53),Z3491⟩,⟨Z956,(R u101 Z1997 101),Z2684,Z3754⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3825,(R u1 Z38 1),(R u1 Z38 1)⟩,Z995,Z2057,Z2791⟩,⟨⟨(R (R Z326 u5 5) u15 15),Z4064,(R (R Z326 u5 5) u15 15),(R (R Z326 u5 5) u15 15)⟩,(R u32 Z1197 32),(R u37 Z2281 37),(R u121 Z2940 121)⟩,⟨(R u79 Z557 79),(R u21 Z1458 21),(R Z2404 u15 15),Z3301⟩,⟨(R u79 Z776 79),(R (R Z1813 u97 97) u100 100),(R Z2589 u122 122),Z3598⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3914,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u21 Z1044 21),(R u121 Z2106 121),Z2815⟩,⟨⟨Z400,Z4122,Z400,Z400⟩,(R u57 Z1248 57),Z2330,(R u57 Z3111 57)⟩,⟨Z611,(R u30 (R Z1525 u26 26) 30),(R u79 Z2426 79),Z3325⟩,⟨(R u79 Z812 79),(R u37 Z1913 37),Z2627,Z3644⟩⟩,⟨⟨⟨Z141,Z3939,Z141,Z141⟩,(R u85 Z1108 85),Z2188,(R Z2855 u117 117)⟩,⟨⟨Z470,Z4144,Z470,Z470⟩,Z1341,Z2353,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨Z671,(R u79 Z1599 79),Z2474,Z3417⟩,⟨(R u90 Z927 90),(R u37 Z1970 37),Z2656,Z3696⟩⟩,⟨⟨⟨(R Z191 u100 100),Z4024,(R Z191 u100 100),(R Z191 u100 100)⟩,(R u85 Z1166 85),Z2252,Z2900⟩,⟨(R Z534 u15 15),(R Z1393 u123 123),Z2374,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R u79 Z751 79),Z1757,Z2544,Z3498⟩,⟨Z967,Z2011,(R Z2694 u100 100),Z3765⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3868,(R u1 Z43 1),(R u1 Z43 1)⟩,(R (R Z1013 u28 28) u148 148),(R Z2063 u100 100),Z2795⟩,⟨⟨(R u79 Z334 79),(R (R Z4106 u36 36) u100 100),(R u79 Z334 79),(R u79 Z334 79)⟩,Z1205,(R u37 Z2291 37),(R u121 Z2944 121)⟩,⟨Z567,(R u85 Z1487 85),Z2411,(R Z3312 u96 96)⟩,⟨Z790,(R u37 Z1879 37),Z2594,Z3603⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3918,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1066 85),(R (R (R Z2138 u44 44) u58 58) u170 170),(R Z2830 u53 53)⟩,⟨⟨Z404,Z4126,Z404,Z404⟩,(R u121 (R u90 Z1265 90) 121),Z2336,(R Z3129 u53 53)⟩,⟨(R Z615 u74 74),(R u32 Z1558 32),Z2435,Z3351⟩,⟨(R Z829 u96 96),(R u101 Z1935 101),Z2639,Z3651⟩⟩,⟨⟨⟨Z155,Z3950,Z155,Z155⟩,Z1129,(R (R (R Z2195 u44 44) u59 59) u171 171),Z2869⟩,⟨⟨(R Z480 u26 26),Z4150,(R Z480 u26 26),(R Z480 u26 26)⟩,(R (R (R Z1363 u28 28) u59 59) u155 155),Z2359,(R Z3205 u122 122)⟩,⟨(R u30 Z690 30),(R u32 Z1614 32),Z2482,Z3425⟩,⟨Z936,(R u37 Z1974 37),Z2665,Z3742⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4030,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u85 Z1170 85),Z2259,Z2908⟩,⟨Z542,Z1428,Z2378,Z3257⟩,⟨(R u79 Z755 79),(R (R Z1762 u97 97) u100 100),Z2553,Z3505⟩,⟨Z971,Z2026,Z2753,Z3774⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  have checked4 : Good4 f bank4 := spliceBase (depth:=6) (n:=217) (p:=prog4) (a:=delta4) baseGood checked3 ready4
  exact refute (finish_target 6 217 checked4 prog5 ready5)
