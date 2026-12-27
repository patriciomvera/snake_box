import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1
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
private def s2694603 : Store4 := (node (node (node (node (node (lf 141838207991812) (lf 1441187619047702576) (lf 1245208) (lf 141838207991812)) (node (lf 10537312403) (lf 1810525) (lf 10537312403) (lf 10537312403)) (node (lf 55528894275589) (lf 1657386792661942320) (lf 55528894275589) (lf 55528894275589)) (node (lf 1387141674136125476) (lf 3375413) (lf 1387141674136125476) (lf 1387141674136125476))) (node (node (lf 22541666164743) (lf 13758931077) (lf 22541666164743) (lf 22541666164743)) (node (lf 1253527) (lf 16980353181) (lf 1253527) (lf 1253527)) (node (lf 1384489) (lf 2072701) (lf 1384489) (lf 1384489)) (node (lf 12953526425) (lf 3424585) (lf 12953526425) (lf 12953526425))) (node (node (lf 756688309476966532) (lf 8707854109071898083468) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 14698373275) (lf 129757943210180) (lf 14698373275) (lf 14698373275)) (node (lf 12684992677) (lf 3187075) (lf 12684992677) (lf 12684992677)) (node (lf 68723570810925) (lf 3490145) (lf 68723570810925) (lf 68723570810925))) (node (node (lf 10035244958226898321416) (lf 132505178595473) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 12953329809) (lf 139104396091621) (lf 12953329809) (lf 12953329809)) (node (lf 62126769446929) (lf 3293463) (lf 62126769446929) (lf 62126769446929)) (node (lf 139100905906333) (lf 3252619) (lf 139100905906333) (lf 139100905906333)))) (node (node (node (lf 2483101701) (lf 175926223011888) (lf 1474612) (lf 2483101701)) (node (lf 99516071190661) (lf 68725987057741) (lf 99516071190661) (lf 99516071190661)) (node (lf 125906229469349) (lf 8892402629997261095088) (lf 125906229469349) (lf 125906229469349)) (node (lf 103916265447573) (lf 3375425) (lf 103916265447573) (lf 103916265447573))) (node (node (lf 2751537157) (lf 22012362760) (lf 2751537157) (lf 2751537157)) (node (lf 1253401) (lf 123160269373646) (lf 1253401) (lf 1253401)) (node (lf 6789194545579406164104) (lf 139104127525053) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 12819341499) (lf 3244363) (lf 12819341499) (lf 12819341499))) (node (node (lf 95118293082253) (lf 1712209) (lf 95118293082253) (lf 95118293082253)) (node (lf 8117414157133615939732) (lf 24025776166) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1433647) (lf 3260675) (lf 1433647) (lf 1433647)) (node (lf 139101174472891) (lf 3539301) (lf 139101174472891) (lf 139101174472891))) (node (node (lf 7674638256168252850312) (lf 132506252353681) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 106113677893785) (lf 139104127590605) (lf 106113677893785) (lf 106113677893785)) (node (lf 132503030849681) (lf 3473689) (lf 132503030849681) (lf 132503030849681)) (node (lf 1564735) (lf 3375485) (lf 1564735) (lf 1564735)))) (node (node (node (lf 11074117765) (lf 9445602264933327044768) (lf 1966192) (lf 11074117765)) (node (lf 12147990677) (lf 16980353243) (lf 12147990677) (lf 12147990677)) (node (lf 1026915284316102788) (lf 1007715) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 101167217803412) (lf 3506497) (lf 101167217803412) (lf 101167217803412))) (node (node (lf 2751668233) (lf 1794255) (lf 2751668233) (lf 2751668233)) (node (lf 153933305790472) (lf 193520556802128) (lf 153933305790472) (lf 153933305790472)) (node (lf 1433773) (lf 1153060608667254972) (lf 1433773) (lf 1433773)) (node (lf 68723839311931) (lf 3359063) (lf 68723839311931) (lf 68723839311931))) (node (node (lf 918828892453707908) (lf 7583965261) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 999903581619568782) (lf 16108036264) (lf 999903581619568782) (lf 999903581619568782)) (node (lf 8781505959783715618958) (lf 3350935) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 106115557138605) (lf 3457383) (lf 106115557138605) (lf 106115557138605))) (node (node (lf 1220629) (lf 2801746) (lf 1220629) (lf 1220629)) (node (lf 1351717) (lf 1957999) (lf 1351717) (lf 1351717)) (node (lf 132504104607917) (lf 3375401) (lf 132504104607917) (lf 132504104607917)) (node (lf 12953575611) (lf 3359103) (lf 12953575611) (lf 12953575611)))) (node (node (node (lf 10134560903) (lf 5167947781) (lf 10134560903) (lf 10134560903)) (node (lf 1677910023) (lf 15101304989) (lf 1677910023) (lf 1677910023)) (node (lf 11745435815) (lf 811059) (lf 11745435815) (lf 11745435815)) (node (lf 12953526453) (lf 3227973) (lf 12953526453) (lf 12953526453))) (node (node (lf 84122371432581) (lf 7315628109) (lf 84122371432581) (lf 84122371432581)) (node (lf 10537361555) (lf 1876069) (lf 10537361555) (lf 10537361555)) (node (lf 1417261) (lf 141304224686273) (lf 1417261) (lf 1417261)) (node (lf 68723839311925) (lf 3318163) (lf 68723839311925) (lf 68723839311925))) (node (node (lf 13892722831) (lf 7583965201) (lf 13892722831) (lf 13892722831)) (node (lf 12953329821) (lf 68726792429613) (lf 12953329821) (lf 12953329821)) (node (lf 35737416605713) (lf 3211535) (lf 35737416605713) (lf 35737416605713)) (node (lf 139101174472877) (lf 3285391) (lf 139101174472877) (lf 139101174472877))) (node (node (lf 29139004497941) (lf 1843353) (lf 29139004497941) (lf 29139004497941)) (node (lf 29139809902597) (lf 132507191861423) (lf 29139809902597) (lf 29139809902597)) (node (lf 132504104607889) (lf 3522857) (lf 132504104607889) (lf 132504104607889)) (node (lf 1564859) (lf 3473791) (lf 1564859) (lf 1564859))))) (node (node (node (node (lf 1106053) (lf 175926223028284) (lf 98966515908636) (lf 1106053)) (node (lf 12147925139) (lf 68725987057755) (lf 12147925139) (lf 12147925139)) (node (lf 99517413531813) (lf 1657386792527724592) (lf 99517413531813) (lf 99517413531813)) (node (lf 1387141674136125460) (lf 3391797) (lf 1387141674136125460) (lf 1387141674136125460))) (node (node (lf 1677795335) (lf 15369543813) (lf 1677795335) (lf 1677795335)) (node (lf 10268893319) (lf 9298167940976811278492) (lf 10268893319) (lf 10268893319)) (node (lf 1333088032240467976) (lf 1711436586065690684) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 12416524441) (lf 3457353) (lf 12416524441) (lf 12416524441))) (node (node (lf 1155085) (lf 7449747535) (lf 1155085) (lf 1155085)) (node (lf 10478164998020038557708) (lf 129757741613220) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 11611185293) (lf 3195139) (lf 11611185293) (lf 11611185293)) (node (lf 68723570810909) (lf 3514795) (lf 68723570810909) (lf 68723570810909))) (node (node (lf 10035389090457605734408) (lf 132506252353741) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 15100813457) (lf 132507057823949) (lf 15100813457) (lf 15100813457)) (node (lf 106114751783081) (lf 3375385) (lf 106114751783081) (lf 106114751783081)) (node (lf 9298023808194401697964) (lf 3449251) (lf 9298023808194401697964) (lf 9298023808194401697964)))) (node (node (node (lf 4630585349) (lf 7121298999747529801888) (lf 1572928) (lf 4630585349)) (node (lf 10268876933) (lf 53332555702301) (lf 10268876933) (lf 10268876933)) (node (lf 125906229502117) (lf 9445818464107209818288) (lf 125906229502117) (lf 125906229502117)) (node (lf 103915996881045) (lf 3408193) (lf 103915996881045) (lf 103915996881045))) (node (node (lf 22541666230281) (lf 181425459019852) (lf 22541666230281) (lf 22541666230281)) (node (lf 1261021641035644936) (lf 1843297) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 8560118009301034123428) (lf 140754468831452) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 12685107355) (lf 3293515) (lf 12685107355) (lf 12685107355))) (node (node (lf 112710479126669) (lf 6510223439) (lf 112710479126669) (lf 112710479126669)) (node (lf 8117414157133615890572) (lf 24025874470) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 4228243471) (lf 3293443) (lf 4228243471) (lf 4228243471)) (node (lf 103916399665309) (lf 3359079) (lf 103916399665309) (lf 103916399665309))) (node (node (lf 7674638256168252833928) (lf 745555) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 123705863938193) (lf 130307497500845) (lf 123705863938193) (lf 123705863938193)) (node (lf 106114751766697) (lf 3490073) (lf 106114751766697) (lf 106114751766697)) (node (lf 4362592315) (lf 3391869) (lf 4362592315) (lf 4362592315)))) (node (node (node (lf 11074183301) (lf 9445602263833815416992) (lf 2064508) (lf 11074183301)) (node (lf 12147925125) (lf 14832853149) (lf 12147925125) (lf 12147925125)) (node (lf 1368103) (lf 1007699) (lf 1368103) (lf 1368103)) (node (lf 103366241058964) (lf 3522881) (lf 103366241058964) (lf 103366241058964))) (node (node (lf 84122371432583) (lf 14631420108) (lf 84122371432583) (lf 84122371432583)) (node (lf 153933305774088) (lf 17248821471) (lf 153933305774088) (lf 153933305774088)) (node (lf 1532077) (lf 25636585582) (lf 1532077) (lf 1532077)) (node (lf 68723570860085) (lf 3424599) (lf 68723570860085) (lf 68723570860085))) (node (node (lf 1216014783430647814) (lf 5436448785) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 999903581619536014) (lf 1941613) (lf 999903581619536014) (lf 999903581619536014)) (node (lf 1450033) (lf 3416479) (lf 1450033) (lf 1450033)) (node (lf 106115557138589) (lf 3539303) (lf 106115557138589) (lf 106115557138589))) (node (node (lf 15944596496403) (lf 22951903254) (lf 15944596496403) (lf 15944596496403)) (node (lf 29140078370853) (lf 925807) (lf 29140078370853) (lf 29140078370853)) (node (lf 132503030833297) (lf 3408169) (lf 132503030833297) (lf 132503030833297)) (node (lf 12953575599) (lf 3383707) (lf 12953575599) (lf 12953575599)))) (node (node (node (lf 11208302727) (lf 6778560517) (lf 11208302727) (lf 11208302727)) (node (lf 1252013892092182534) (lf 123709890863261) (lf 1252013892092182534) (lf 1252013892092182534)) (node (lf 11342766215) (lf 679987) (lf 11342766215) (lf 11342766215)) (node (lf 12416622761) (lf 3342661) (lf 12416622761) (lf 12416622761))) (node (node (lf 92918464454789) (lf 15906513101) (lf 92918464454789) (lf 92918464454789)) (node (lf 12550643867) (lf 1603340847750594628) (lf 12550643867) (lf 12550643867)) (node (lf 3288703013) (lf 141304224555201) (lf 3288703013) (lf 3288703013)) (node (lf 35738221912093) (lf 3375457) (lf 35738221912093) (lf 35738221912093))) (node (node (lf 11745222791) (lf 101553901350691461298487312) (lf 11745222791) (lf 11745222791)) (node (lf 15100813469) (lf 68726792233005) (lf 15100813469) (lf 15100813469)) (node (lf 35737416572945) (lf 3457297) (lf 35737416572945) (lf 35737416572945)) (node (lf 103915996946589) (lf 3375473) (lf 103915996946589) (lf 103915996946589))) (node (node (lf 29138736029701) (lf 1835160) (lf 29138736029701) (lf 29138736029701)) (node (lf 55528894308389) (lf 16040706222) (lf 55528894308389) (lf 55528894308389)) (node (lf 3959857203) (lf 3244331) (lf 3959857203) (lf 3959857203)) (node (lf 1564847) (lf 3539327) (lf 1564847) (lf 1564847))))) (node (node (node (node (lf 1204357) (lf 1441187619047702576) (lf 1277980) (lf 1204357)) (node (lf 86321931657349) (lf 53332555816989) (lf 86321931657349) (lf 86321931657349)) (node (lf 125905692598437) (lf 9445818464107210014928) (lf 125905692598437) (lf 125905692598437)) (node (lf 1387137825643986964) (lf 3506485) (lf 1387137825643986964) (lf 1387137825643986964))) (node (node (lf 22541666164741) (lf 22012362820) (lf 22541666164741) (lf 22541666164741)) (node (lf 1237139) (lf 15101321435) (lf 1237139) (lf 1237139)) (node (lf 1333091880732508168) (lf 1711436586065559612) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 106115288703129) (lf 3539273) (lf 106115288703129) (lf 106115288703129))) (node (node (lf 86321394720901) (lf 14966989007) (lf 86321394720901) (lf 86321394720901)) (node (lf 103914386186381) (lf 1062977070777794724) (lf 103914386186381) (lf 103914386186381)) (node (lf 12684992653) (lf 3227907) (lf 12684992653) (lf 12684992653)) (node (lf 106115557187765) (lf 3375461) (lf 106115557187765) (lf 106115557187765))) (node (node (lf 7674566190327676371080) (lf 123709085556881) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 15101075617) (lf 139104396091597) (lf 15101075617) (lf 15101075617)) (node (lf 106114751783057) (lf 3408153) (lf 106114751783057) (lf 106114751783057)) (node (lf 9298023808194401632412) (lf 3187075) (lf 9298023808194401632412) (lf 9298023808194401632412)))) (node (node (node (lf 4630814725) (lf 9445602264933595545760) (lf 1835104) (lf 4630814725)) (node (lf 12147957909) (lf 68725987057693) (lf 12147957909) (lf 12147957909)) (node (lf 125906229436549) (lf 9445818464106941382832) (lf 125906229436549) (lf 125906229436549)) (node (lf 103366442524836) (lf 3440961) (lf 103366442524836) (lf 103366442524836))) (node (node (lf 1677860873) (lf 1695949) (lf 1677860873) (lf 1677860873)) (node (lf 153933305790484) (lf 23623114844) (lf 153933305790484) (lf 153933305790484)) (node (lf 8560118005452542083208) (lf 140754468700348) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 1548349) (lf 3342667) (lf 1548349) (lf 1548349))) (node (node (lf 112711552868493) (lf 7583965263) (lf 112711552868493) (lf 112711552868493)) (node (lf 855771900466610318) (lf 132506789388457) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 12819243183) (lf 3318163) (lf 12819243183) (lf 12819243183)) (node (lf 139100906021045) (lf 3408231) (lf 139100906021045) (lf 139100906021045))) (node (node (lf 1543675923) (lf 679955) (lf 1543675923) (lf 1543675923)) (node (lf 123708011454621) (lf 1135039063399170220) (lf 123708011454621) (lf 123708011454621)) (node (lf 97318390276241) (lf 3522841) (lf 97318390276241) (lf 97318390276241)) (node (lf 4362592303) (lf 3416479) (lf 4362592303) (lf 4362592303)))) (node (node (node (lf 13221798021) (lf 1613893) (lf 13221798021) (lf 13221798021)) (node (lf 1237015) (lf 15101305037) (lf 1237015) (lf 1237015)) (node (lf 3154452519) (lf 1007667) (lf 3154452519) (lf 3154452519)) (node (lf 846777897163456660) (lf 3547567) (lf 846777897163456660) (lf 846777897163456660))) (node (node (lf 92918464454791) (lf 1679437) (lf 92918464454791) (lf 92918464454791)) (node (lf 12416393365) (lf 9445746397716005126304) (lf 12416393365) (lf 12416393365)) (node (lf 1532079) (lf 25636585534) (lf 1532079) (lf 1532079)) (node (lf 35738221977645) (lf 3473751) (lf 35738221977645) (lf 35738221977645))) (node (node (lf 9731956871) (lf 7584096337) (lf 9731956871) (lf 9731956871)) (node (lf 10805813401) (lf 62129722662957) (lf 10805813401) (lf 10805813401)) (node (lf 35737416622121) (lf 3547567) (lf 35737416622121) (lf 35737416622121)) (node (lf 139101174472885) (lf 3178861) (lf 139101174472885) (lf 139101174472885))) (node (node (lf 29138736029715) (lf 22951903254) (lf 29138736029715) (lf 29138736029715)) (node (lf 24741763391493) (lf 909391) (lf 24741763391493) (lf 24741763391493)) (node (lf 132504104607913) (lf 3424553) (lf 132504104607913) (lf 132504104607913)) (node (lf 1581247) (lf 3408255) (lf 1581247) (lf 1581247)))) (node (node (node (lf 11208351879) (lf 1459221259950268420) (lf 11208351879) (lf 11208351879)) (node (lf 10268893331) (lf 16980353229) (lf 10268893331) (lf 10268893331)) (node (lf 11745419399) (lf 1024123) (lf 11745419399) (lf 11745419399)) (node (lf 12416622745) (lf 3375433) (lf 12416622745) (lf 12416622745))) (node (node (lf 92919001325701) (lf 14027432077) (lf 92919001325701) (lf 92919001325701)) (node (lf 14698127515) (lf 1603340847750594596) (lf 14698127515) (lf 14698127515)) (node (lf 7315267629) (lf 141303419248833) (lf 7315267629) (lf 7315267629)) (node (lf 68723839311917) (lf 3408225) (lf 68723839311917) (lf 68723839311917))) (node (node (lf 927837190414786694) (lf 132506252353743) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 10805780625) (lf 13429734148748914294828) (lf 10805780625) (lf 10805780625)) (node (lf 62126769446953) (lf 3277077) (lf 62126769446953) (lf 62126769446953)) (node (lf 139100905971885) (lf 3441009) (lf 139100905971885) (lf 139100905971885))) (node (node (lf 10182836931262867980292) (lf 14967070875) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 55528088969221) (lf 1974385) (lf 55528088969221) (lf 55528088969221)) (node (lf 3557187603) (lf 3309867) (lf 3557187603) (lf 3557187603)) (node (lf 1581121) (lf 85771570872336) (lf 1581121) (lf 1581121))))) (node (node (node (node (lf 9798992004) (lf 175926223028272) (lf 1376296) (lf 9798992004)) (node (lf 10537345173) (lf 68725718605853) (lf 10537345173) (lf 10537345173)) (node (lf 99517145063557) (lf 9445818464107210014896) (lf 99517145063557) (lf 99517145063557)) (node (lf 1387141674136010772) (lf 3522869) (lf 1387141674136010772) (lf 1387141674136010772))) (node (node (lf 1677795333) (lf 22012264456) (lf 1677795333) (lf 1677795333)) (node (lf 1237127) (lf 15101321423) (lf 1237127) (lf 1237127)) (node (lf 1333091880732491784) (lf 141304224522429) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 101716973658265) (lf 3162443) (lf 101716973658265) (lf 101716973658265))) (node (node (lf 112709673787525) (lf 14966972559) (lf 112709673787525) (lf 112709673787525)) (node (lf 8117288054694580748428) (lf 24025874530) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 15906218125) (lf 3252619) (lf 15906218125) (lf 15906218125)) (node (lf 106115557187741) (lf 3391845) (lf 106115557187741) (lf 106115557187741))) (node (node (lf 7674638256168252850316) (lf 132505178579089) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 88521223381137) (lf 139104396091565) (lf 88521223381137) (lf 88521223381137)) (node (lf 132504104607919) (lf 3424537) (lf 132504104607919) (lf 132504104607919)) (node (lf 9298010295745849426076) (lf 3219847) (lf 9298010295745849426076) (lf 9298010295745849426076)))) (node (node (node (lf 9463472261) (lf 9445602264933595480224) (lf 1867876) (lf 9463472261)) (node (lf 99516339626117) (lf 15101305051) (lf 99516339626117) (lf 99516339626117)) (node (lf 810742502202318980) (lf 9445818463007429755056) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 103366442524820) (lf 3473729) (lf 103366442524820) (lf 103366442524820))) (node (node (lf 2751602697) (lf 1794253) (lf 2751602697) (lf 2751602697)) (node (lf 1261021641035644936) (lf 23623114832) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 163831125229612) (lf 139104060407996) (lf 163831125229612) (lf 163831125229612)) (node (lf 35738222026805) (lf 3178833) (lf 35738222026805) (lf 35738222026805))) (node (node (lf 774704907479523460) (lf 6510223437) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 999903581619568790) (lf 15638233256) (lf 999903581619568790) (lf 999903581619568790)) (node (lf 11745419407) (lf 3326211) (lf 11745419407) (lf 11745419407)) (node (lf 139100906021021) (lf 3424615) (lf 139100906021021) (lf 139100906021021))) (node (node (lf 84672462880915) (lf 14765555860) (lf 84672462880915) (lf 84672462880915)) (node (lf 123708011454609) (lf 1135037413527748780) (lf 123708011454609) (lf 123708011454609)) (node (lf 132503030833321) (lf 3391773) (lf 132503030833321) (lf 132503030833321)) (node (lf 12953575611) (lf 3539325) (lf 12953575611) (lf 12953575611)))) (node (node (node (lf 2617434119) (lf 6778626117) (lf 2617434119) (lf 2617434119)) (node (lf 1677910035) (lf 16980386013) (lf 1677910035) (lf 1677910035)) (node (lf 2751782919) (lf 811091) (lf 2751782919) (lf 2751782919)) (node (lf 104465954029718) (lf 3178821) (lf 104465954029718) (lf 104465954029718))) (node (node (lf 92919001325703) (lf 5436448837) (lf 92919001325703) (lf 92919001325703)) (node (lf 6789122479188201341064) (lf 827491) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 12483674284) (lf 141304224686305) (lf 12483674284) (lf 12483674284)) (node (lf 35738221977629) (lf 3539287) (lf 35738221977629) (lf 35738221977629))) (node (node (lf 11745239183) (lf 6510223377) (lf 11745239183) (lf 11745239183)) (node (lf 10805813393) (lf 68726792429645) (lf 10805813393) (lf 10805813393)) (node (lf 35737416605737) (lf 3383707) (lf 35737416605737) (lf 35737416605737)) (node (lf 106115557073053) (lf 3342701) (lf 106115557073053) (lf 106115557073053))) (node (node (lf 15944596496389) (lf 2801686) (lf 15944596496389) (lf 15944596496389)) (node (lf 55528357437477) (lf 909359) (lf 55528357437477) (lf 55528357437477)) (node (lf 132503030800529) (lf 3457321) (lf 132503030800529) (lf 132503030800529)) (node (lf 12953575599) (lf 3441023) (lf 12953575599) (lf 12953575599)))) (node (node (node (lf 1122313) (lf 15369609413) (lf 1122313) (lf 1122313)) (node (lf 10268893319) (lf 14832738461) (lf 10268893319) (lf 10268893319)) (node (lf 95668787273862) (lf 1007707) (lf 95668787273862) (lf 95668787273862)) (node (lf 12953526441) (lf 3408201) (lf 12953526441) (lf 12953526441))) (node (node (lf 92919001391241) (lf 15906480269) (lf 92919001391241) (lf 92919001391241)) (node (lf 12550627475) (lf 1603336999258325028) (lf 12550627475) (lf 12550627475)) (node (lf 12685025453) (lf 3162371) (lf 12685025453) (lf 12685025453)) (node (lf 68723839311901) (lf 3440993) (lf 68723839311901) (lf 68723839311901))) (node (node (lf 1187857) (lf 123709085573265) (lf 1187857) (lf 1187857)) (node (lf 12953329817) (lf 13429788193594314162220) (lf 12953329817) (lf 12953329817)) (node (lf 62125695639569) (lf 3211543) (lf 62125695639569) (lf 62125695639569)) (node (lf 139100905971869) (lf 3482023) (lf 139100905971869) (lf 139100905971869))) (node (node (lf 10268876947) (lf 122060556427418) (lf 10268876947) (lf 10268876947)) (node (lf 55528894341157) (lf 1657386792662171696) (lf 55528894341157) (lf 55528894341157)) (node (lf 1482805) (lf 3326251) (lf 1482805) (lf 1482805)) (node (lf 35738356260913) (lf 1179664) (lf 35738356260913) (lf 35738356260913))))))
set_option maxRecDepth 65536 in
private def p2694603 : Prog := (q (q (q (q (q (q (q (q (w 0xab41b383e3077d 0x105e18e8334882b 0xf1a20cc3130669 0xec413b43c787da) (w 0x2c41b1841b86ae 0x107e1f983b0883b 0xef4210c3ed07d5 0x9cc20f8362877b)) (q (w 0x108e1f983f084e7 0x6dc212c0790305 0x7dc09b44278636 0xadc16341f183e2) (w 0xdbe1f6836e83ef 0x1034214c0e50815 0xe2e1f6838a8857 0xfc4216c3f30775))) (q (q (w 0x69c203442f855e 0xf441ef83b4834f 0x9c421683b0876b 0xf061e183c0885b) (w 0xe2c1c144318722 0x69e0d384088867 0x26a21ac3f30711 0x354066435f86be)) (q (w 0x100e0468402886f 0x10220b5c16b026d 0xd341b04439811a 0xdf41dc83aa869b) (w 0x63a1b0c12f0456 0xd441bf443b8106 0xc6415f437f825e 0x100e0438402887b)))) (q (q (q (w 0xfc221fc3ed0705 0x10cc10443f1886a 0x11061698330886b 0x4ba221c3f30795) (w 0xa34192437d86fa 0x111e1c48202888b 0xe321c5c38b07d5 0xaa2224c37507c6)) (q (w 0xf8c1d9427d84fa 0xece13883f70553 0xefc1d0c3e30741 0x112e15783bf8452) (w 0x41bd83e10689 0x113e0ee8136889b 0x113a1bac3e306e9 0xef4192444f839a))) (q (q (w 0x73c0f08136877b 0x7861a8834e839f 0xab21a7c1ef0419 0x10cc1014351885a) (w 0xef4156442d8306 0x8241c58322877b 0xd541b644338372 0x8440eb81f086db)) (q (w 0xd1400044518426 0x10540594345868e 0xc3411d82ee868f 0x92418642ef860e) (w 0x114e05d80ce882b 0xde222ac031044d 0xd541c3437986aa 0xe1e226812e86ab))))) (q (q (q (q (w 0x8aa097c37b025d 0x71409b437b8752 0x76c0e581368753 0x9fe05e827e8397) (w 0xfb61c183ed06c9 0xe8a226c141031d 0xc5419a43a387be 0xd0419f800088af)) (q (w 0xda41ef8376867f 0xd9e1f183668683 0x3ec0914377871a 0x116e05c80c888b3) (w 0xfac0c183150649 0x9c21f5c3530706 0xd4c1d88383084e 0xd4e1b1836506ae))) (q (q (w 0xa0e141826b06a1 0xd5e04080b900dd 0xe0e03c83530165 0x78a1d8c3f306e1) (w 0x53c02e41e38356 0xfce0ad820880bb 0x7921d4c1d10751 0x6fc10441418282)) (q (w 0x61418c82bc884f 0xc3411d830688bb 0x49601881248477 0x9d4186c317058d) (w 0x8340b283a888bf 0x96411441658422 0x118e02b806888c3 0xfda232c2f30665)))) (q (q (q (w 0x75c09b446787c6 0x4440c641c7838e 0xbdc1b041338266 0xc5c164436185ea) (w 0x4dc0e3834e88d3 0xd3e228817102ce 0xf3a228c08d0321 0x5c40f8446788ce)) (q (w 0xf42235c20d0426 0xec41e543d187be 0x63c0d481408763 0x2340c741418322) (w 0x54602b81508797 0x322236c2970661 0x784000446f8176 0x11c602b80d283c3))) (q (q (w 0x642086c10d0321 0xbcc17f444d889a 0xe4e1ca839288e7 0x7ec0cb814f01a5) (w 0xe56134806a829f 0xb2223ac0110195 0x7c41084477856e 0xf8c1e7447981ca)) (q (w 0x7640e48136879f 0x4c409a81e683b3 0x7440b88212826b 0x79e0ea818e83a3) (w 0x200ec01d00b9 0xd0c000405d8696 0x61a480008687 0x8aa1a4c3a70455)))))) (q (q (q (q (q (w 0xeb4115434b8756 0xd6e1ef835a8457 0xd221b5c3c306d5 0xf9c1a1434987ca) (w 0xe661f083988687 0x172000c3d90001 0xee41a5405d8772 0xe9e07d845c8697)) (q (w 0xeae07d843d0301 0xeb60be817b070d 0xeae21f83c70755 0x276051809d000d) (w 0x842051c4350301 0x85413743b983e6 0x4e009818c8787 0x45c1c341338266))) (q (q (w 0x4cc0c74115822a 0xc7e18f83328267 0x6321c3c0770165 0x41ae43d98332) (w 0xd7614282ac8003 0xb1a1efc07300b9 0xb7a1f0c2b705e6 0x4f609e834907aa)) (q (w 0x63a16fc349075d 0x7ec0a843498332 0x6000807c82a3 0x63203ec0170591) (w 0xf5a1d7c19903aa 0xadc03e43d586fe 0xf5e018822880fb 0x1a000c06d0001)))) (q (q (q (w 0x94093406d802a 0xd0409343e381fa 0x98403343418166 0x55c1be43e580b2) (w 0x108c19a43e782aa 0xefc15843358712 0xcd619a8202877f 0xd2221ac3770165)) (q (w 0x8ca21ec1d30122 0x384107429d853a 0x35c03240e182f2 0x8c402c82610546) (w 0x8c621a820680cb 0xab2151c31d0779 0x62419643bd8862 0x5c40b381368313))) (q (q (w 0x1176049800682e3 0x82223dc16900cd 0x20c22e438b8716 0x4e009818e88bb) (w 0xcca156c3c10559 0x15c03343c1863a 0x72c0c7447d82d2 0xb5c15d447f8122)) (q (w 0x90c16342bb842e 0x12060ac820885af 0xaba241c1b90645 0x3c028448584ae) (w 0xcaa007c06700d2 0xb841954051866e 0x7640b883b885c3 0xcae19c846b0392))))) (q (q (q (q (w 0x9c219cc44d0221 0xe405b446988d2 0x44c0cb4085810a 0x25c04c81e0890f) (w 0x122e11582770913 0x9dc246c3b5058d 0x107c221845e891f 0x12461ce822888bf)) (q (w 0xad2249c2b70579 0x9ba24ac33704d2 0xdcc09344978446 0x126e0ad82068933) (w 0xbb224ec02d0161 0xe841c64147828e 0xc060ae830085db 0x99e133804b00d5))) (q (q (w 0x82224fc121059d 0x58c0b544a18726 0x1be041806e82d7 0x11121d6c3ad0305) (w 0x1132222c31d0386 0xab41c244a38112 0xac0ad8230855b 0xe160fd81968463)) (q (w 0x79a252c02b0165 0x6b422041e7811a 0xb94131830e8883 0xc1e0a98306894f) (w 0x51a233c46708c9 0x8b40324147847e 0xf7e03b83de80cb 0x77e0ef82a10659)))) (q (q (q (w 0x9d220ac2f10829 0xcc2254c26d012e 0x1142173c2e703ba 0xad2198c08d0672) (w 0x119214dc2630536 0xd0c1af4339885e 0x12ae0cd818c86bf 0x226044819d0219)) (q (w 0x1142256c09304dd 0x67419844af833a 0x12c613582708663 0x12ce0d781b506fd) (w 0x107c211841904e1 0x107c22184688833 0xc4422182c688d3 0x95415783390776))) (q (q (w 0x107c13a425585e6 0xf3c186827084eb 0xc361e083f70552 0x82219cc3bd0411) (w 0xecc23243bd886a 0xc5c1e782c68767 0xbcc23283b307ee 0xece07d8180858f)) (q (w 0x11961048449024d 0xcca25ac1f50421 0x454164433385ea 0x3dc0ab8126822b) (w 0x96e16f825a81ef 0x172164c0a506ad 0xd1216fc0b3004a 0x7ac1be435784da))))))) (q (q (q (q (q (q (w 0xb6419144b783da 0x12e6015812685b3 0x61a181c1610605 0x61a25dc0fb036e) (w 0x12da07fc1b501fe 0x6f416c44bd81ee 0x14e0a5805285b3 0x65a091c4870245)) (q (w 0x7bc0b5414b814e 0xee20f7c213041a 0x7bc0e481d902d6 0x6bc0da837c82d7) (w 0x72615b82be835f 0x7be06a80dd07f9 0x32402480bb026d 0x12aa106c1cf0196))) (q (q (w 0x7e409b42138212 0xcf41a741f983f6 0x7e42298136869f 0x29c05280068773) (w 0x63c227814087fb 0x12ae01683fe88a7 0x12fe12f82650465 0xb82260c2a70465)) (q (w 0xed40fb44c3866e 0x131605e8232876b 0x9c2263c3a30451 0x117c24843b5876a) (w 0xf5416e44c985e6 0x9c4188848c85bb 0x80a188c2f3058e 0x2f406343d5886a)))) (q (q (q (w 0x260048226817b 0xe9a246c4c5019d 0x2ba1d3c1870882 0x16c09b444187da) (w 0x13161f6818680b7 0xc12231c16908c5 0xfc422b44cb85f2 0x5f40bd811487e3)) (q (w 0xae0158340822b 0xef2058c0210161 0xfc4216417d8062 0xef601980068683) (w 0xd3a1f8c337094d 0x67c0b5434f81da 0x73e0e7832c82d7 0xee2216c2a50981))) (q (q (w 0x6121dcc1f908e2 0x684195418581f2 0xd061a082028657 0xad2099c1cd0265) (w 0x10b415a41cd84be 0x113c196425f81b6 0x10fc1e383a688af 0x9cc05643a781f6)) (q (w 0xeb2056c26d012e 0x3fe07f81870202 0x34a080c4b70405 0x1a2139c2a700b2) (w 0x91602c80d3048a 0x4da148c2910539 0xa04156414d829a 0xab600f8434853b))))) (q (q (q (q (w 0x60a1d6c4c706d1 0x20422d417b82f6 0x61c09d82088103 0x38c24a413b836a) (w 0x10d610f8232836b 0x122a22dc0230839 0x2c2238c24b0962 0x26422d40b18132)) (q (w 0x1256150827e88b7 0xf9a253c21508a9 0x1306104820303d6 0x1032106c0d70419) (w 0x1c41e144c784f2 0xcaa1d3c3a70756 0xc5c138432b81be 0x33413e80d2862f))) (q (q (w 0x79a122c057048a 0xc6c13841a5834a 0xf141aa841f0766 0xeb405941e78792) (w 0x11dc1d8845884fb 0xeb626280b28757 0xe9a1d8c1b700f2 0x6b419643a7852e)) (q (w 0xf5a1d3c297074e 0x4421d9c1f7082a 0x7541d781990026 0x6260c48196875f) (w 0xf0e07e821b057d 0x6260fc83fd0311 0xec20ecc1d90659 0x1e4059432d81f6)))) (q (q (q (w 0xf5e178848e8763 0x4c60988169001d 0xa2e127828b0561 0xb7a0aac155040d) (w 0x552103c3df015a 0x514007415583da 0x5a409b400f80ce 0xac6189831080cf)) (q (w 0x23413742c7858e 0xce01980b685bf 0x4c2012c025070d 0x55c104413180ae) (w 0xcfc1cb41bb8376 0xc4e0b482448623 0x8a4112800b0439 0x1ec03a81e08017))) (q (q (w 0xcfe136835e844b 0x12e215ac0e30569 0xb1c208415f82be 0xe5e205832b070f) (w 0x9dc03e8029067d 0x10640ff812704e2 0x79c1bc841f0886 0xa607d83c9078a)) (q (w 0x7a40f3c48708d1 0x12ec1a0838103ff 0x6dc13780b500e2 0xbd409e84a0816b) (w 0x9c41da8285076e 0x2d209ec2c706a2 0x4f418d8181053a 0x2d607d81b70142)))))) (q (q (q (q (q (w 0x1014150808704dd 0x124c10a8217016a 0xadc07d8029057e 0x103420784070812) (w 0x9ec1cb80a90642 0x264010841c8053 0x9ac14283508043 0x2d603b84890456)) (q (w 0xe9c0ad802f0931 0xcdc20783ff01f6 0x60613c8400827b 0x59c1d942178052) (w 0xe9c0ec839f079a 0xa5c20782cf0816 0xbc40a841d9866e 0x49c0fb81cf02a6))) (q (q (w 0xdcc1e684050226 0xe9c19683ab027a 0xc420781d901f6 0xa414b8337080e) (w 0xa62048387042e 0xca419c82f9060d 0x6b425682810522 0x114403681370026)) (q (w 0x1400184a30266 0x6942058331033a 0xa420682cf0802 0x107c1e18470800b) (w 0x2cc1b28363078e 0x92c127841d016a 0x101415b80310896 0x77c206840f080e)))) (q (q (q (w 0x1042002c0050052 0x14206806d84aa 0x54193826e800b 0xcc40ce8451031e) (w 0x14014827b011a 0x12f2046c181000b 0xdb41bc8419040e 0x107404c83a5073a)) (q (w 0x47400340b58062 0x9bc25681890106 0xb9c05a8455042a 0x102c0ef840508ae) (w 0xa5c173808d075e 0x101c2078029000a 0x6b41974029870e 0xb541a584b70402))) (q (q (w 0xc7c128824d05a6 0xf6c1fc830105fe 0xf4c22183d10726 0x10440ae82f307c2) (w 0xcdc20784070816 0x1414b80290676 0xa6049810c800b 0x5c2046c31705ad)) (q (w 0x7442358479038a 0x4361708386816b 0x1619d816b0009 0xcec00282970219) (w 0x140fe8428800b 0x55c0de8464800b 0x2fe05f81e4821b 0x6b40df8403031d))))) (q (q (q (q (w 0x584104411d82fe 0xa0422e826e8267 0x54614c826e827b 0x32a0b0c0750685) (w 0x8720b5c0c703c6 0x59c17d4181846e 0xa8a0c4c30f060a 0x2a0d2c28d035a)) (q (w 0xd5c1bd400b8732 0x9fa0e2c2f504e2 0xa4c05e41cf8526 0x58603d8160817b) (w 0x4fe0d4813f0299 0x86c135807d0389 0xaec15f827104ee 0xfdc1e382a9079e))) (q (q (w 0x1f618682b707ea 0x9ac0e2821b0011 0x7dc13b82bb002e 0xf1c03e847704e2) (w 0xf3c1d082a907ea 0x902004c2b707ee 0xf6200bc221008e 0x11e0f883a90216)) (q (w 0x109a03ec4350581 0x2c41a2414d82b6 0x27c0194025804a 0xa3c14a82328067) (w 0x6a60718272813f 0xee2023c1f3008d 0xcf405a41c581ae 0xae0ad802a816b)))) (q (q (q (w 0x10920e8c1bd0901 0xcdc23641d98386 0x78e134847a83bf 0xc441148181044d) (w 0xce06e80328303 0x19a0f2c031068d 0xe2c16c406782e6 0x4320f9c1bd02ae)) (q (w 0x92c15740f581ea 0x8061d48408821b 0x11f20eac1d50811 0x15c06b80d1018a) (w 0x260048416818b 0x3460ec83ed0761 0x33606782470199 0x65a0ccc1990811))) (q (q (w 0x102200cc01b0032 0x71c237401b887a 0x36606c816702e2 0x59e0aa81af0981) (w 0xdfa0d7c3150905 0x6bc0c141bd837a 0x1be03784088307 0x10220d7c15d084d)) (q (w 0x11040ec40918122 0xc7421941c780f2 0x74e0e9840883b3 0x102209ec13d0811) (w 0x106422340138026 0x77e17281de840f 0x10220edc1db0811 0x64420441038206)))))))) (q (q (q (q (q (q (q (w 0x63e0c784088323 0x10220c9c1930811 0x23c2044195832a 0x20e0418408811f) (w 0x1022049c0930811 0x66c2044107820e 0x6760ce84088337 0x1022084c1090811)) (q (w 0x5fc087410b8216 0x62e0c58408821f 0x10220eec1dd0811 0x72c204418d831a) (w 0x85622684088397 0x10220a0c1410811 0x5942044217889e 0x4d60bf813482cb))) (q (q (w 0x1022110c3490811 0x12b4204422788fe 0x2260448408846f 0x1022123c4530811) (w 0x115c20442138426 0x47608e8408849b 0x102205ac0b50811 0x5fc0b542518796)) (q (w 0x5fe16f840882d7 0x102212ac43b0811 0xa42044047808e 0x9ce25784088053) (w 0xec20c3c0f3030d 0x1ec0c2402d805a 0x6c60d881bc830b 0x60a039c0730159)))) (q (q (q (w 0x8da056c43f0842 0x39405a41838446 0xc9c2658216816b 0x11c0cc819681cb) (w 0x88e0858192837b 0x73211bc2690569 0xb9418541cd854e 0xa0623383e084ff)) (q (w 0x101c01d8035000d 0xdec12d800a850b 0x84e10984068017 0x354066801d086d) (w 0x33612c8302803b 0x1012084c109080d 0x75420981d3034a 0x69613c8221081a))) (q (q (w 0x69201bc037080d 0x4b420341a58872 0x7ac0ab837e825b 0x55425982030412) (w 0x3c40fc812282ab 0x10b2091c191042a 0x31402b81e30096 0x216073808480af)) (q (w 0x472062c0e30399 0x6e405640e78372 0x39619480e4815b 0x101a08ec16d080d) (w 0x40c203415782de 0x58e0b184068207 0x101a0b6c175080d 0x67c203416f859a))))) (q (q (q (q (w 0x5de0bb840682eb 0x101a01fc03f080d 0xec203403d807a 0xd601a84068077) (w 0x101a083c107080d 0x66c203419f8346 0x46608c84068337 0x101a082c105080d)) (q (w 0x4ac203411b8236 0x4a609484068257 0x44208fc121023d 0x48408741118242) (w 0x68e09082d0821f 0x942020c1210081 0x5d40cb4121833a 0x5b40ba8210839b))) (q (q (w 0x4060e8810083a7 0x1140bb80eb0729 0x74608d800681d7 0x7da0eac16f0611) (w 0x5bc18741e385ea 0x11820b6c16d067a 0xe1a0fbc3ff0956 0x82611f823d02da)) (q (w 0x904108c2e3070d 0x88614a821f04ca 0xb2c04a81130399 0x7360f882f30992) (w 0xb0a11ec44304b2 0xe7411e82eb020a 0x41625583ff03ee 0x5b613182e302d9)))) (q (q (q (w 0x87c14a82090481 0x82425f81048413 0x87c13c8401045e 0x732082c16d0822) (w 0x7dc12c839d0886 0xbac11083ff0956 0x104408282e9028e 0x41613c840102da)) (q (w 0x34c0de8055023d 0xa415983fd029e 0x47e077819902ca 0xb141bc80f102bd) (w 0xbf40fb81a3074a 0x6c02740f187fe 0x461618011021e 0x90400881430585))) (q (q (w 0x414078841104c6 0xa5410f82790802 0x43c08f40118422 0x90402681f10586) (w 0x8440088265002e 0x4614a821f020a 0x8bc11681a300f9 0xa1c046800a809f)) (q (w 0xe8c0df80c30452 0x104c1b7841f0886 0x77c1b2836306d2 0x8d4038818b0166) (w 0x9bc17e80310556 0x102c15c810f009e 0x87c13c84010022 0x13420282c3052a)))))) (q (q (q (q (q (w 0x5c12080430096 0x99402f8295043e 0x45c0068180802f 0xdd42548125024e) (w 0x3622a80310552 0x32026c4730821 0xf74026400d8742 0xb8c208815d001a)) (q (w 0x102c15c801705a6 0x5e13c84010022 0x102c07882d30199 0x2440a8404d87fe) (w 0x104c0a681b9080a 0x10441f981ad03be 0x341c683dd009a 0xae400b83ff02b6))) (q (q (w 0x102c10f82790802 0x5bc03e40118022 0x44117822d05c6 0x7dc17681328023) (w 0x441c3401787fe 0x46c1fe81968023 0x13e0c2848a809b 0x1a02fc10704e5)) (q (w 0x34c05c80bb00b6 0x6cc0bd405b819e 0x30e11c82dc80fb 0x13a066c0ed0535) (w 0x13e138831b04d6 0xde01b803d000d 0x4a201ec1030319 0xf2069c11b006a)))) (q (q (q (w 0x8ca01ec19b03ba 0x47403540ed80b2 0x64a078c0d70092 0x88a047c08f08ea) (w 0x2e4003410583b6 0x12c01a803b018e 0xd60bb8267053e 0x1a201dc08b000d)) (q (w 0x12e06b826701da 0x99c02582610465 0x2ec00e404b82ee 0xe4c1aa813a803b) (w 0x12e06b804a8117 0x2e6252837707e5 0x61a063c2ad0405 0x10bc19940d78382))) (q (q (w 0x5d41a740ed8496 0xa7c1498232821f 0x47e1f28232823b 0x3be19e80ef0969) (w 0xce0198085000d 0x2aa042c2ab04f5 0xac414040ab8956 0xd8c18d8274824b)) (q (w 0x102c002827a824f 0x8b412e825e8267 0x10b40e78232828f 0x49c0e3414f84c6) (w 0x2ae03c84ab0156 0xc40e38127015d 0x2ac0bc80ef02ea 0x2ae200838700f2))))) (q (q (q (q (w 0x12c4114825306c1 0x117c1d1807d01ae 0xd8c1b4843f083e 0x1f601880af06ca) (w 0x127c17782b707ad 0xcf412f8011081e 0x53c057c4050532 0x1c406c820f03ae)) (q (w 0x104c20083ff00fa 0xcf42028299028e 0x75c057407d870e 0x1f40bc826901c2) (w 0x7d40558405021e 0x214206842b067a 0x4cc209840b070e 0x3cc221811480fb))) (q (q (w 0xeb41b1831901f2 0x1e4018802d01a2 0xbec11d40ab8386 0x5e4070849f026a) (w 0x27c11b842d0022 0x101405583ff0352 0x104c1c3833d0802 0x3342464005800a)) (q (w 0x78c02740ab867a 0xf141aa841f0886 0x62416982bd0792 0x103c24f82b701f6) (w 0x10b411a82630022 0x1414c81470156 0x74c1c3833d0802 0x214206842b067a)))) (q (q (q (w 0x1f40fa8095070e 0xa1402540058816 0xbec13f842c809f 0x3140bb81b508c6) (w 0xffc00f80e304d2 0x1e41a9802d0166 0xa5c2008005080a 0x104c1c3827b066e)) (q (w 0x10b424a8232805b 0x1f4172805080fb 0xa5c0168051828e 0x104c1c3827b066e) (w 0x141c18404805b 0xa5c028407d8802 0xc403e8051866e 0x10041c38413005a))) (q (q (w 0x73c027402d84f6 0x30a027c3870592 0x2b41c8813b01fe 0xd941b5843f07d6) (w 0x14a055c1b90166 0xf0403080630486 0xe241c7842306b6 0x7b41be810102b2)) (q (w 0x14e18e833503d6 0xffc02780350859 0x4e40b5804300a6 0x1741ac829906fa) (w 0x1c403d807502c2 0xcd40f681eb0156 0x7f41c382fd08b6 0x1f406d81b90642))))))) (q (q (q (q (q (q (w 0x1004016831d04f6 0xa140754035800a 0x1152021c0a507fa 0x7cc16d83a1043a) (w 0x59c25b81d9071a 0x89402e839b07ce 0x7ac055807b00ea 0x6e422d833503da)) (q (w 0x10041c382fd063a 0xd60028035005a 0xb4c20782f103a9 0xfec19182d90782) (w 0x17425b808b07de 0x101403c8073066a 0x9a401380230372 0xe1c255817704f6))) (q (q (w 0xc7420080350062 0x712002c02d000a 0x12c0788043054a 0x9a4018801f000a) (w 0x9ec20080350956 0x1b41958005870e 0xfa2011c40b0826 0x2da013c4450836)) (q (w 0x9c20280870142 0x12016c00501be 0xb601680358342 0xffc12b84690921) (w 0xb240cb80330226 0x21c050803383ea 0x7c0028027080a 0x102c0118035005a)))) (q (q (q (w 0x9e01b80b68047 0xb600281a10815 0xd6205832b0825 0x21c05b801f0065) (w 0xd4146840501d2 0x254016806d0816 0x105a019c0050046 0xc941f4842303fe)) (q (w 0x1401a831d0066 0x8c016806d012a 0x5e400e81708047 0x7d405081970416) (w 0xd40e1840501d2 0x102c002802d00da 0xea00ec023035a 0x2dc02a802380fe))) (q (q (w 0x92406e803f00d2 0x1214157815307fe 0x10641c483bb040a 0x2840cf81e6805b) (w 0xfc01180b68067 0xeec24283ff01ba 0x7a40cb811b0066 0x740db80a1005a)) (q (w 0x9a011c005033e 0x67c05080d50592 0x8c2028005010e 0xbc12b844a8047) (w 0x3e41f380a2804f 0x9b404d835f069a 0x9dc13881170636 0x14054841f08d2))))) (q (q (q (q (w 0x8c0db820703d6 0x434115402d803a 0xeec0aa828b06ba 0x10c41f9402f8712) (w 0xb40174033890a 0xef2016c01d0046 0x19408e402f8072 0x5cc133811e806b)) (q (w 0x1404380bd02d6 0xe60fd8312806f 0xda01dc2a10419 0x740fe82ab006a) (w 0x15405d8436806b 0x12400381f9026e 0xe401d8035008a 0x28404382c9005e))) (q (q (w 0x1401983ff03de 0x74011806d0556 0x912019c02d080a 0xec017806703f6) (w 0x35404080c90176 0xffc04382a10142 0x6b40dc8413004e 0x8c01684050066)) (q (w 0x74155800500da 0x742638004803b 0x760538006800b 0x8e144824f077d) (w 0x642016c00d0719 0x1421c8109034e 0xdc400f8122805f 0x44c06e8469016e)))) (q (q (q (w 0x67410381e9032e 0x9c1ff8089013a 0x10e409081ad000a 0x102c2638005005e) (w 0x21400fc005034a 0x103414b84c2805f 0xce1c38413005e 0x78201ac0050169)) (q (w 0x64201bc22b00ee 0x6201cc0050106 0x66c095812d027e 0x2d201dc0050236) (w 0x4a201fc0050332 0x11c100801902c6 0x1408d82130212 0x7e00f84008033))) (q (q (w 0x5c026813f01a5 0x640b7840b0822 0xa40d680070076 0x4240cd82130072) (w 0x16a00bc005003e 0x1406d82990306 0x640c183fc8033 0xa6400881f9085a)) (q (w 0xbc2068091020a 0x3041194019800a 0x56c016814c8053 0x33c0d48028805b) (w 0x7e409b842d01c6 0x27c24b80408053 0x51402a805900d6 0x42c0b98193001e)))))) (q (q (q (q (q (w 0x2a400881310052 0x140718269003e 0x2c10c8454801f 0xe8c02e84b1011a) (w 0x7ac1f3841f0886 0x5f413e836306d2 0x3c03880b307aa 0x107404a80970132)) (q (w 0x10140df802d07fe 0xc401982b90032 0xbc206801f002e 0x64202400b85fa) (w 0x574006838d035e 0xcc15c800b0822 0x792005c01f002e 0x8c0108073006e))) (q (q (w 0xc414680ed0506 0xfc1c3400d863a 0x5c019800d081a 0x102c00d8405003e) (w 0x12da005c0050016 0x12240d8833501ea 0x107417b834b0456 0xc3407682830046)) (q (w 0x642006c31d0062 0x140c7400f800a 0x5e00281928023 0x24200cc0050329) (w 0x14041401b800a 0x860028092803f 0x72a011c0050871 0x1410a4029800a)))) (q (q (q (w 0xbe0028140805b 0x2019c005042d 0x141134001800a 0x4e0028012806f) (w 0x91a01cc00500dd 0x14126403b800a 0x10e002817e8083 0x952022c0050279)) (q (w 0x141394047800a 0x12e002819c8093 0x692026c00501c9 0x14083404f800a) (w 0x156002819a80a7 0x48202cc0050205 0x1401e405b800a 0x176002805e807b))) (q (q (w 0xd2002c005011d 0x984026403582ea 0x11c0098006809b 0x7c01080068027) (w 0x84029800e803f 0x46c0198012801f 0xf40fc81970232 0x14c00c401380aa)) (q (w 0x6602380070042 0x4a010c00b081d 0x104c200805d013a 0x65c0f480088067) (w 0x742004c19f0232 0xec0d581970072 0x2740048137006e 0x8c02e805b005a))))) (q (q (q (q (w 0x2c2078401033e 0x4641c240098066 0x46c0a5403380aa 0xff4009403b80aa) (w 0x2a413d4013801e 0xa42004c009007b 0x127c1ff8043009a 0x54005805b004e)) (q (w 0x12c024802d0222 0x104c20884010046 0x9e01e800b0012 0xa8c00180150089) (w 0x12401680e70222 0x2c20080230096 0xe01380090816 0x24001800d0815))) (q (q (w 0x13c13d4003804e 0x103401081250006 0xca004c2790007 0x3c01b82c9003a) (w 0x5601a8002801b 0x104a004c0090801 0x6c20240138026 0x460d681bf0022)) (q (w 0x1c01680bf0071 0x1e0078019003e 0x55c03880c70251 0x7a40fc802f00b2) (w 0xff4003811b0076 0xc840078011001a 0x2402a801303fa 0x1c00a840a800f)))) (q (q (q (w 0x5c0a18110800f 0x2c00d80cb000a 0x6fc18e8334800b 0xe84253826e801b) (w 0x126c118838d00e2 0x4c424f83f0801f 0x14413480e302d2 0x3f4015400b8016)) (q (w 0x4bc25b834507be 0x11240dd401183d6 0x116c008401381ee 0x3c009802100e6) (w 0x524202800b07fe 0xcdc14b804100a2 0x84001803f0816 0x2e00380090062))) (q (q (w 0xf8c24e80b10001 0x2e41c6837506ce 0x15a000c15b07e6 0x7ec00083ff04d2) (w 0xa6400281ad0052 0xfc205840501b6 0x86c1e381c88003 0x941a2836501fa)) (q (w 0x7ac097807308b6 0x7cc000800d03da 0x840058413063a 0xfc2058009000e) (w 0x16384110006 0x0 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2694603 : (runProg 5 (evenMask 217) (s2694603,get4 s2694603 0) p2694603).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1.H4 := by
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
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
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h16 h28 h36 h44 h47 h52 h58 h59 h64 h79 h91 h106 h108 h122 h123 h188
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u124 := (R u123 (R u121 (R u91 Z3029 91) 121) 123)
  have u127 := (R u123 (R u121 (R u91 Z3038 91) 121) 123)
  have u115 := (R u123 (R u121 (R u91 Z3040 91) 121) 123)
  have u107 := (R u123 (R u121 (R u91 Z3041 91) 121) 123)
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z4011 u60 60) u124 124)
  have u81 := (R (R Z4012 u60 60) u124 124)
  have u33 := (R (R Z4097 u60 60) u124 124)
  have u97 := (R (R Z4098 u60 60) u124 124)
  have u43 := (R (R (R Z4130 u60 60) u107 107) u124 124)
  have u51 := (R (R (R Z4151 u60 60) u115 115) u124 124)
  have u53 := (R (R Z4156 u60 60) u124 124)
  have u117 := (R (R Z4157 u60 60) u124 124)
  have u63 := (R (R (R Z4166 u60 60) u124 124) u127 127)
  have u35 := (R u51 (R u43 (R u36 Z1773 36) 43) 51)
  have good : Claims4 f s2694603 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R Z1628 u28 28) u64 64),(R (R Z3937 u60 60) u124 124),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,⟨(R u106 Z492 106),Z2329,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z903,(R (R Z2884 u52 52) u64 64),Z903,Z903⟩,⟨(R (R Z1310 u28 28) u58 58),Z3563,(R (R Z1310 u28 28) u58 58),(R (R Z1310 u28 28) u58 58)⟩⟩,⟨⟨Z149,(R u106 Z1756 106),Z149,Z149⟩,⟨(R u91 (R u79 Z544 79) 91),(R u106 Z2374 106),(R u91 (R u79 Z544 79) 91),(R u91 (R u79 Z544 79) 91)⟩,⟨Z989,Z3158,Z989,Z989⟩,⟨(R u91 Z1426 91),Z3654,(R u91 Z1426 91),(R u91 Z1426 91)⟩⟩,⟨⟨(R Z191 u100 100),Z1957,(R Z191 u100 100),(R Z191 u100 100)⟩,⟨(R u79 Z660 79),(R (R Z2588 u113 113) u122 122),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u85 Z1107 85),Z3318,(R u85 Z1107 85),(R u85 Z1107 85)⟩,⟨Z1518,Z3762,Z1518,Z1518⟩⟩,⟨⟨(R Z374 u16 16),Z2047,(R Z374 u16 16),(R Z374 u16 16)⟩,⟨(R u79 Z811 79),Z2790,(R u79 Z811 79),(R u79 Z811 79)⟩,⟨Z1202,Z3428,Z1202,Z1202⟩,⟨Z1546,Z3854,Z1546,Z1546⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z1632 u16 16) u28 28) u64 64),(R (R Z4047 u60 60) u124 124),(R u1 Z38 1)⟩,⟨Z499,Z2343,Z499,Z499⟩,⟨Z924,Z2908,Z924,Z924⟩,⟨Z1326,Z3614,Z1326,Z1326⟩⟩,⟨⟨(R u36 Z157 36),(R (R (R u36 (R Z1843 u35 35) 36) u44 44) u52 52),(R u36 Z157 36),(R u36 Z157 36)⟩,⟨Z565,(R (R Z2429 u107 107) u127 127),Z565,Z565⟩,⟨Z1036,Z3204,Z1036,Z1036⟩,⟨(R u85 Z1475 85),Z3665,(R u85 Z1475 85),(R u85 Z1475 85)⟩⟩,⟨⟨Z287,Z2011,Z287,Z287⟩,⟨Z720,(R (R (R u51 (R Z2618 u35 35) 51) u52 52) u59 59),Z720,Z720⟩,⟨Z1129,Z3323,Z1129,Z1129⟩,⟨Z1530,Z3783,Z1530,Z1530⟩⟩,⟨⟨Z404,Z2057,Z404,Z404⟩,⟨Z815,Z2796,Z815,Z815⟩,⟨Z1218,Z3436,Z1218,Z1218⟩,⟨Z1553,Z3873,Z1553,Z1553⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z1657,(R (R Z4162 u60 60) u124 124),(R u65 Z67 65)⟩,⟨(R u106 Z504 106),(R u106 Z2361 106),(R u106 Z504 106),(R u106 Z504 106)⟩,⟨(R Z932 u81 81),(R u57 Z2923 57),(R Z932 u81 81),(R Z932 u81 81)⟩,⟨(R (R Z1338 u89 89) u122 122),Z3618,(R (R Z1338 u89 89) u122 122),(R (R Z1338 u89 89) u122 122)⟩⟩,⟨⟨(R u36 Z161 36),(R u101 Z1895 101),(R u36 Z161 36),(R u36 Z161 36)⟩,⟨(R (R (R Z590 u16 16) u28 28) u44 44),(R (R (R Z2461 u16 16) u44 44) u64 64),(R (R (R Z590 u16 16) u28 28) u44 44),(R (R (R Z590 u16 16) u28 28) u44 44)⟩,⟨(R u85 Z1060 85),(R Z3210 u122 122),(R u85 Z1060 85),(R u85 Z1060 85)⟩,⟨Z1504,Z3716,Z1504,Z1504⟩⟩,⟨⟨(R Z298 u69 69),(R u36 Z2023 36),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u79 Z774 79),(R (R (R Z2698 u100 100) u115 115) u124 124),(R u79 Z774 79),(R u79 Z774 79)⟩,⟨Z1180,Z3328,Z1180,Z1180⟩,⟨Z1537,Z3789,Z1537,Z1537⟩⟩,⟨⟨Z459,(R (R (R (R u43 (R Z2191 u35 35) 43) u44 44) u47 47) u59 59),Z459,Z459⟩,⟨Z883,Z2806,Z883,Z883⟩,⟨Z1223,Z3508,Z1223,Z1223⟩,⟨(R u79 Z1582 79),Z3880,(R u79 Z1582 79),(R u79 Z1582 79)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u36 Z1725 36),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u43 Z521 43),(R u106 Z2368 106),(R u43 Z521 43),(R u43 Z521 43)⟩,⟨(R u91 Z967 91),(R u57 Z2927 57),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u91 Z1421 91),Z3635,(R u91 Z1421 91),(R u91 Z1421 91)⟩⟩,⟨⟨Z178,(R u37 Z1913 37),Z178,Z178⟩,⟨(R u79 Z645 79),Z2541,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1076,Z3305,Z1076,Z1076⟩,⟨Z1513,Z3756,Z1513,Z1513⟩⟩,⟨⟨(R u79 Z335 79),(R u36 Z2030 36),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u79 Z806 79),Z2771,(R u79 Z806 79),(R u79 Z806 79)⟩,⟨Z1196,Z3384,Z1196,Z1196⟩,⟨Z1541,Z3823,Z1541,Z1541⟩⟩,⟨⟨Z471,(R u108 (R u106 Z2262 106) 108),Z471,Z471⟩,⟨Z897,Z2842,Z897,Z897⟩,⟨Z1228,Z3515,Z1228,Z1228⟩,⟨(R u91 (R u79 Z1591 79) 91),Z3884,(R u91 (R u79 Z1591 79) 91),(R u91 (R u79 Z1591 79) 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z1629 u16 16) u28 28) u64 64),Z3944,(R u65 Z19 65)⟩,⟨(R u106 Z495 106),Z2332,(R u106 Z495 106),(R u106 Z495 106)⟩,⟨Z920,(R (R Z2885 u52 52) u64 64),Z920,Z920⟩,⟨(R (R Z1311 u28 28) u58 58),Z3564,(R (R Z1311 u28 28) u58 58),(R (R Z1311 u28 28) u58 58)⟩⟩,⟨⟨(R u36 Z150 36),(R u106 Z1758 106),(R u36 Z150 36),(R u36 Z150 36)⟩,⟨(R u91 Z546 91),Z2379,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R (R Z1013 u28 28) u52 52),(R (R Z3180 u58 58) u64 64),(R (R Z1013 u28 28) u52 52),(R (R Z1013 u28 28) u52 52)⟩,⟨(R u91 Z1428 91),Z3656,(R u91 Z1428 91),(R u91 Z1428 91)⟩⟩,⟨⟨Z247,(R u37 Z1961 37),Z247,Z247⟩,⟨(R Z697 u16 16),(R (R Z2592 u113 113) u122 122),(R Z697 u16 16),(R Z697 u16 16)⟩,⟨(R u85 Z1108 85),Z3319,(R u85 Z1108 85),(R u85 Z1108 85)⟩,⟨Z1519,Z3763,Z1519,Z1519⟩⟩,⟨⟨(R Z379 u16 16),Z2051,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R u79 Z812 79),Z2791,(R u79 Z812 79),(R u79 Z812 79)⟩,⟨Z1213,Z3432,Z1213,Z1213⟩,⟨Z1548,Z3861,Z1548,Z1548⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1653,(R (R Z4076 u60 60) u124 124),(R u1 Z39 1)⟩,⟨(R u106 Z500 106),Z2344,(R u106 Z500 106),(R u106 Z500 106)⟩,⟨Z927,Z2909,Z927,Z927⟩,⟨Z1331,Z3615,Z1331,Z1331⟩⟩,⟨⟨Z158,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z158,Z158⟩,⟨(R (R Z587 u16 16) u44 44),Z2435,(R (R Z587 u16 16) u44 44),(R (R Z587 u16 16) u44 44)⟩,⟨Z1037,(R (R Z3205 u122 122) u125 125),Z1037,Z1037⟩,⟨(R u85 Z1481 85),Z3668,(R u85 Z1481 85),(R u85 Z1481 85)⟩⟩,⟨⟨Z288,(R u36 Z2016 36),Z288,Z288⟩,⟨Z723,(R (R (R u51 (R Z2619 u35 35) 51) u52 52) u59 59),Z723,Z723⟩,⟨(R u21 Z1143 21),Z3325,(R u21 Z1143 21),(R u21 Z1143 21)⟩,⟨Z1532,Z3784,Z1532,Z1532⟩⟩,⟨⟨Z405,(R u57 (R u43 Z2076 43) 57),Z405,Z405⟩,⟨Z818,Z2798,Z818,Z818⟩,⟨Z1219,Z3437,Z1219,Z1219⟩,⟨(R u63 Z1557 63),Z3874,(R u63 Z1557 63),(R u63 Z1557 63)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z1658,(R (R Z4165 u60 60) u124 124),(R u65 Z69 65)⟩,⟨(R u106 Z505 106),(R u106 Z2362 106),(R u106 Z505 106),(R u106 Z505 106)⟩,⟨Z936,(R u57 Z2924 57),Z936,Z936⟩,⟨(R (R Z1339 u89 89) u122 122),Z3619,(R (R Z1339 u89 89) u122 122),(R (R Z1339 u89 89) u122 122)⟩⟩,⟨⟨Z172,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z172,Z172⟩,⟨(R (R (R Z591 u16 16) u28 28) u44 44),(R u108 Z2467 108),(R (R (R Z591 u16 16) u28 28) u44 44),(R (R (R Z591 u16 16) u28 28) u44 44)⟩,⟨(R u85 Z1062 85),(R (R u63 (R (R Z3232 u47 47) u59 59) 63) u64 64),(R u85 Z1062 85),(R u85 Z1062 85)⟩,⟨Z1507,Z3719,Z1507,Z1507⟩⟩,⟨⟨(R (R Z326 u5 5) u15 15),(R u36 Z2024 36),(R (R Z326 u5 5) u15 15),(R (R Z326 u5 5) u15 15)⟩,⟨(R u79 Z775 79),Z2753,(R u79 Z775 79),(R u79 Z775 79)⟩,⟨Z1182,Z3331,Z1182,Z1182⟩,⟨Z1538,Z3792,Z1538,Z1538⟩⟩,⟨⟨Z460,(R (R (R (R u43 Z2193 43) u44 44) u47 47) u59 59),Z460,Z460⟩,⟨Z894,(R u63 (R u51 Z2811 51) 63),Z894,Z894⟩,⟨Z1224,Z3509,Z1224,Z1224⟩,⟨(R u91 Z1584 91),Z3881,(R u91 Z1584 91),(R u91 Z1584 91)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u36 Z1728 36),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R Z533 u15 15) u27 27),Z2370,(R (R Z533 u15 15) u27 27),(R (R Z533 u15 15) u27 27)⟩,⟨(R u91 Z970 91),(R u57 Z2928 57),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u91 Z1422 91),Z3641,(R u91 Z1422 91),(R u91 Z1422 91)⟩⟩,⟨⟨Z179,(R u101 Z1934 101),Z179,Z179⟩,⟨(R u79 Z647 79),(R (R Z2562 u52 52) u58 58),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u21 Z1077 21),Z3306,(R u21 Z1077 21),(R u21 Z1077 21)⟩,⟨Z1514,Z3758,Z1514,Z1514⟩⟩,⟨⟨(R u79 Z343 79),Z2035,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u79 Z807 79),Z2773,(R u79 Z807 79),(R u79 Z807 79)⟩,⟨Z1199,Z3395,Z1199,Z1199⟩,⟨Z1543,Z3826,Z1543,Z1543⟩⟩,⟨⟨Z473,(R (R u108 (R (R Z2274 u100 100) u107 107) 108) u124 124),Z473,Z473⟩,⟨Z898,(R (R (R Z2858 u115 115) u117 117) u127 127),Z898,Z898⟩,⟨(R u57 Z1242 57),Z3521,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u91 (R u79 Z1596 79) 91),Z3886,(R u91 (R u79 Z1596 79) 91),(R u91 (R u79 Z1596 79) 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z1630 u16 16) u64 64),(R (R Z3958 u60 60) u124 124),(R u65 Z21 65)⟩,⟨Z496,Z2333,Z496,Z496⟩,⟨Z922,Z2906,Z922,Z922⟩,⟨(R (R Z1312 u28 28) u58 58),Z3569,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩⟩,⟨⟨Z155,(R (R (R u36 (R Z1839 u35 35) 36) u44 44) u52 52),Z155,Z155⟩,⟨(R u91 (R u79 Z550 79) 91),(R u79 Z2412 79),(R u91 (R u79 Z550 79) 91),(R u91 (R u79 Z550 79) 91)⟩,⟨(R (R Z1014 u28 28) u52 52),(R (R Z3181 u58 58) u64 64),(R (R Z1014 u28 28) u52 52),(R (R Z1014 u28 28) u52 52)⟩,⟨Z1432,Z3660,Z1432,Z1432⟩⟩,⟨⟨Z284,(R u101 Z1986 101),Z284,Z284⟩,⟨Z705,(R Z2593 u122 122),Z705,Z705⟩,⟨(R u85 Z1110 85),Z3321,(R u85 Z1110 85),(R u85 Z1110 85)⟩,⟨Z1527,Z3775,Z1527,Z1527⟩⟩,⟨⟨Z401,Z2052,Z401,Z401⟩,⟨(R u79 Z813 79),Z2793,(R u79 Z813 79),(R u79 Z813 79)⟩,⟨Z1216,Z3433,Z1216,Z1216⟩,⟨Z1550,Z3866,Z1550,Z1550⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1655,(R (R Z4138 u60 60) u124 124),(R u1 Z45 1)⟩,⟨(R u106 Z501 106),Z2345,(R u106 Z501 106),(R u106 Z501 106)⟩,⟨Z929,Z2910,Z929,Z929⟩,⟨(R (R Z1336 u89 89) u122 122),Z3616,(R (R Z1336 u89 89) u122 122),(R (R Z1336 u89 89) u122 122)⟩⟩,⟨⟨(R u36 Z159 36),(R u101 Z1889 101),(R u36 Z159 36),(R u36 Z159 36)⟩,⟨(R (R (R Z588 u16 16) u28 28) u44 44),(R (R (R (R Z2458 u16 16) u44 44) u47 47) u64 64),(R (R (R Z588 u16 16) u28 28) u44 44),(R (R (R Z588 u16 16) u28 28) u44 44)⟩,⟨Z1039,(R (R Z3207 u122 122) u125 125),Z1039,Z1039⟩,⟨Z1500,Z3670,Z1500,Z1500⟩⟩,⟨⟨Z289,(R u36 Z2017 36),Z289,Z289⟩,⟨(R u79 Z771 79),Z2686,(R u79 Z771 79),(R u79 Z771 79)⟩,⟨(R u85 Z1157 85),Z3326,(R u85 Z1157 85),(R u85 Z1157 85)⟩,⟨Z1533,Z3786,Z1533,Z1533⟩⟩,⟨⟨(R u1 Z408 1),(R u57 (R u43 Z2080 43) 57),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z819,(R Z2803 u117 117),Z819,Z819⟩,⟨Z1220,Z3439,Z1220,Z1220⟩,⟨(R u63 Z1562 63),Z3875,(R u63 Z1562 63),(R u63 Z1562 63)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z1712,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z512,(R u106 Z2366 106),Z512,Z512⟩,⟨(R u51 Z943 51),(R u57 Z2925 57),(R u51 Z943 51),(R u51 Z943 51)⟩,⟨(R Z1340 u122 122),Z3620,(R Z1340 u122 122),(R Z1340 u122 122)⟩⟩,⟨⟨Z173,Z1905,Z173,Z173⟩,⟨(R u108 Z607 108),Z2485,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R u85 Z1066 85),(R (R u63 (R (R Z3234 u47 47) u59 59) 63) u64 64),(R u85 Z1066 85),(R u85 Z1066 85)⟩,⟨Z1511,Z3721,Z1511,Z1511⟩⟩,⟨⟨(R u79 Z331 79),(R u36 Z2028 36),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u79 Z804 79),Z2766,(R u79 Z804 79),(R u79 Z804 79)⟩,⟨Z1187,Z3339,Z1187,Z1187⟩,⟨Z1539,Z3810,Z1539,Z1539⟩⟩,⟨⟨Z462,(R (R (R u43 (R Z2194 u35 35) 43) u44 44) u59 59),Z462,Z462⟩,⟨Z895,(R u63 (R u51 Z2823 51) 63),Z895,Z895⟩,⟨Z1226,Z3510,Z1226,Z1226⟩,⟨(R u91 (R u79 Z1585 79) 91),Z3882,(R u91 (R u79 Z1585 79) 91),(R u91 (R u79 Z1585 79) 91)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z1737 u33 33) u42 42),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u91 Z541 91),(R u106 Z2372 106),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u91 Z979 91),(R u63 (R u57 Z3106 57) 63),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u91 Z1423 91),Z3652,(R u91 Z1423 91),(R u91 Z1423 91)⟩⟩,⟨⟨Z181,(R u101 Z1935 101),Z181,Z181⟩,⟨(R u79 Z648 79),(R (R Z2563 u52 52) u58 58),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u21 Z1080 21),Z3310,(R u21 Z1080 21),(R u21 Z1080 21)⟩,⟨Z1515,Z3759,Z1515,Z1515⟩⟩,⟨⟨(R Z349 u69 69),Z2045,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨(R u79 Z808 79),(R Z2776 u53 53),(R u79 Z808 79),(R u79 Z808 79)⟩,⟨Z1200,Z3417,Z1200,Z1200⟩,⟨Z1544,Z3828,Z1544,Z1544⟩⟩,⟨⟨(R Z484 u42 42),(R u101 Z2317 101),(R Z484 u42 42),(R Z484 u42 42)⟩,⟨Z899,Z2859,Z899,Z899⟩,⟨(R u57 Z1245 57),Z3524,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z1606,Z3896,Z1606,Z1606⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R Z4031 u60 60) u124 124),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,⟨(R u106 Z498 106),Z2339,(R u106 Z498 106),(R u106 Z498 106)⟩,⟨Z923,Z2907,Z923,Z923⟩,⟨(R (R Z1314 u28 28) u58 58),Z3570,(R (R Z1314 u28 28) u58 58),(R (R Z1314 u28 28) u58 58)⟩⟩,⟨⟨(R u36 Z156 36),(R (R (R u36 (R Z1842 u35 35) 36) u44 44) u52 52),(R u36 Z156 36),(R u36 Z156 36)⟩,⟨(R u91 (R u79 Z555 79) 91),(R u79 Z2417 79),(R u91 (R u79 Z555 79) 91),(R u91 (R u79 Z555 79) 91)⟩,⟨(R (R Z1015 u28 28) u52 52),Z3200,(R (R Z1015 u28 28) u52 52),(R (R Z1015 u28 28) u52 52)⟩,⟨Z1434,Z3661,Z1434,Z1434⟩⟩,⟨⟨Z286,(R u101 Z1999 101),Z286,Z286⟩,⟨Z719,(R (R (R u51 (R Z2615 u35 35) 51) u52 52) u59 59),Z719,Z719⟩,⟨(R u85 Z1112 85),Z3322,(R u85 Z1112 85),(R u85 Z1112 85)⟩,⟨Z1529,Z3776,Z1529,Z1529⟩⟩,⟨⟨Z403,Z2053,Z403,Z403⟩,⟨Z814,Z2794,Z814,Z814⟩,⟨Z1217,Z3434,Z1217,Z1217⟩,⟨Z1551,Z3868,Z1551,Z1551⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z1656,(R (R Z4145 u60 60) u124 124),(R u65 Z62 65)⟩,⟨Z502,(R u106 Z2356 106),Z502,Z502⟩,⟨(R Z930 u81 81),Z2911,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨(R (R Z1337 u89 89) u122 122),Z3617,(R (R Z1337 u89 89) u122 122),(R (R Z1337 u89 89) u122 122)⟩⟩,⟨⟨(R u36 Z160 36),(R u101 Z1891 101),(R u36 Z160 36),(R u36 Z160 36)⟩,⟨(R (R Z589 u28 28) u44 44),(R (R (R (R Z2460 u16 16) u44 44) u47 47) u64 64),(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R (R Z3209 u122 122) u125 125),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,⟨Z1501,Z3689,Z1501,Z1501⟩⟩,⟨⟨(R Z294 u69 69),(R u36 Z2022 36),(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u79 Z773 79),(R (R (R Z2697 u100 100) u115 115) u124 124),(R u79 Z773 79),(R u79 Z773 79)⟩,⟨(R u85 Z1167 85),Z3327,(R u85 Z1167 85),(R u85 Z1167 85)⟩,⟨Z1536,Z3787,Z1536,Z1536⟩⟩,⟨⟨(R (R Z455 u89 89) u105 105),(R (R u106 (R Z2168 u105 105) 106) u122 122),(R (R Z455 u89 89) u105 105),(R (R Z455 u89 89) u105 105)⟩,⟨Z823,(R Z2804 u117 117),Z823,Z823⟩,⟨Z1221,Z3452,Z1221,Z1221⟩,⟨(R u91 Z1580 91),Z3879,(R u91 Z1580 91),(R u91 Z1580 91)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u36 Z1724 36),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u43 Z516 43),(R u106 Z2367 106),(R u43 Z516 43),(R u43 Z516 43)⟩,⟨(R u51 Z946 51),(R u57 Z2926 57),(R u51 Z946 51),(R u51 Z946 51)⟩,⟨(R u91 (R Z1388 u89 89) 91),Z3632,(R u91 (R Z1388 u89 89) 91),(R u91 (R Z1388 u89 89) 91)⟩⟩,⟨⟨Z175,(R u37 Z1906 37),Z175,Z175⟩,⟨Z612,(R u57 (R u51 Z2490 51) 57),Z612,Z612⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z3304,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩,⟨Z1512,Z3724,Z1512,Z1512⟩⟩,⟨⟨(R u79 Z334 79),(R u36 Z2029 36),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u79 Z805 79),Z2770,(R u79 Z805 79),(R u79 Z805 79)⟩,⟨Z1193,Z3341,Z1193,Z1193⟩,⟨Z1540,Z3817,Z1540,Z1540⟩⟩,⟨⟨Z470,(R (R (R (R u43 (R Z2195 u35 35) 43) u44 44) u47 47) u59 59),Z470,Z470⟩,⟨Z896,(R u63 (R u51 Z2824 51) 63),Z896,Z896⟩,⟨Z1227,Z3512,Z1227,Z1227⟩,⟨(R u79 Z1587 79),Z3883,(R u79 Z1587 79),(R u79 Z1587 79)⟩⟩⟩,⟨⟨⟨Z141,(R u106 Z1755 106),Z141,Z141⟩,⟨(R u79 Z543 79),(R u106 Z2373 106),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R (R Z985 u81 81) u115 115),(R u63 (R u57 Z3117 57) 63),(R (R Z985 u81 81) u115 115),(R (R Z985 u81 81) u115 115)⟩,⟨(R u91 Z1425 91),Z3653,(R u91 Z1425 91),(R u91 Z1425 91)⟩⟩,⟨⟨Z184,(R u101 Z1941 101),Z184,Z184⟩,⟨(R u79 Z656 79),(R (R Z2565 u52 52) u58 58),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u85 Z1104 85),Z3317,(R u85 Z1104 85),(R u85 Z1104 85)⟩,⟨Z1516,Z3760,Z1516,Z1516⟩⟩,⟨⟨Z353,Z2046,Z353,Z353⟩,⟨(R u79 Z809 79),(R Z2777 u53 53),(R u79 Z809 79),(R u79 Z809 79)⟩,⟨Z1201,Z3424,Z1201,Z1201⟩,⟨Z1545,Z3830,Z1545,Z1545⟩⟩,⟨⟨(R u106 Z489 106),(R (R Z2325 u105 105) u125 125),(R u106 Z489 106),(R u106 Z489 106)⟩,⟨Z901,(R (R Z2881 u52 52) u64 64),Z901,Z901⟩,⟨Z1288,Z3525,Z1288,Z1288⟩,⟨Z1608,(R (R Z3915 u60 60) u124 124),Z1608,Z1608⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2694603 ok2694603)
