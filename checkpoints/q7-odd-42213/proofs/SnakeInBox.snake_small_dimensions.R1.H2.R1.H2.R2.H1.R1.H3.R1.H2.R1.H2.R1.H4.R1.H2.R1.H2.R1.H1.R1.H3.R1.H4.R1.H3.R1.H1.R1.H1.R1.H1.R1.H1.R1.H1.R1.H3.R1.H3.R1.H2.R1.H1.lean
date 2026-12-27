import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1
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
private def s2752872 : Store4 := (node (node (node (node (node (lf 57349) (lf 434227) (lf 193520556818512) (lf 138549740404776)) (node (lf 113809185431687) (lf 1135011022429847708) (lf 1126035161941164210) (lf 113809185431687)) (node (lf 712727) (lf 5436465223) (lf 3350935) (lf 712727)) (node (lf 1026919682631049348) (lf 6376087635) (lf 3359063) (lf 1026919682631049348))) (node (node (lf 11074084997) (lf 103916265447589) (lf 125909249589412) (lf 125358687682646)) (node (lf 12013756563) (lf 14295801989) (lf 8389615675) (lf 12013756563)) (node (lf 101715631349909) (lf 1712209) (lf 3522841) (lf 101715631349909)) (node (lf 26940786663433) (lf 53332555702301) (lf 3244399) (lf 26940786663433))) (node (node (lf 11208302727) (lf 101716906541208) (lf 1941613) (lf 136354877866086)) (node (lf 46732801122309) (lf 127008023044231) (lf 1153060609606779068) (lf 46732801122309)) (node (lf 51129237069845) (lf 14430150867) (lf 3506485) (lf 51129237069845)) (node (lf 1532079) (lf 139103322218653) (lf 3441021) (lf 1532079))) (node (node (lf 11342520455) (lf 8389107765) (lf 139654017630382) (lf 11342520455)) (node (lf 117110136348821) (lf 1679437) (lf 141304359002361) (lf 117110136348821)) (node (lf 123705863938193) (lf 117112082825364) (lf 3227973) (lf 123705863938193)) (node (lf 16040468655) (lf 8523604059) (lf 138548666662936) (lf 16040468655)))) (node (node (node (lf 1106053) (lf 417811) (lf 141302345490593) (lf 1474612)) (node (lf 7674638247921714299016) (lf 17047216302) (lf 17114783975) (lf 7674638247921714299016)) (node (lf 83573018345606) (lf 6375989319) (lf 3547567) (lf 83573018345606)) (node (lf 6912548903) (lf 14967070931) (lf 3178845) (lf 6912548903))) (node (node (lf 11074183301) (lf 828761849185206420) (lf 61029808136231) (lf 138552827412566)) (node (lf 15944596496403) (lf 1026937276964839556) (lf 16980599003) (lf 15944596496403)) (node (lf 828750302635278472) (lf 15101206735) (lf 3522847) (lf 828750302635278472)) (node (lf 101716705222823) (lf 105181121517887267174711324) (lf 3252619) (lf 101716705222823))) (node (node (lf 11208417415) (lf 11585104750433446281242) (lf 139104127393965) (lf 2064508)) (node (lf 86321931657363) (lf 13960265924) (lf 1720444884832075870) (lf 86321931657363)) (node (lf 103914654638235) (lf 14430134419) (lf 3424567) (lf 103914654638235)) (node (lf 7315234853) (lf 139103053652125) (lf 3383707) (lf 7315234853))) (node (node (lf 10268778629) (lf 68723570810925) (lf 1007667) (lf 10268778629)) (node (lf 1237015) (lf 6241755205) (lf 141304291885304) (lf 1237015)) (node (lf 29140078370853) (lf 52232641372183) (lf 3342663) (lf 29140078370853)) (node (lf 16040583343) (lf 140202833862875) (lf 116558702215196) (lf 16040583343)))) (node (node (node (lf 1089541) (lf 102266662445202) (lf 15504023779) (lf 123159530176596)) (node (lf 1812111379) (lf 2621488) (lf 3080313) (lf 1812111379)) (node (lf 1261021641035644936) (lf 14027448519) (lf 3490067) (lf 1261021641035644936)) (node (lf 96218610196615) (lf 9224371956933029675162) (lf 3408225) (lf 96218610196615))) (node (node (lf 1006706695) (lf 20804157478) (lf 1108016365720846502) (lf 1835104)) (node (lf 46732801122323) (lf 1468229558850871302) (lf 1711436586065690716) (lf 46732801122323)) (node (lf 6107144219) (lf 15101206673) (lf 3195179) (lf 6107144219)) (node (lf 828755251310133384) (lf 139103053766869) (lf 3449251) (lf 828755251310133384))) (node (node (lf 1122313) (lf 9224227824150620029082) (lf 69826438291535) (lf 1122313)) (node (lf 117110136283283) (lf 13960265864) (lf 1720444884832075870) (lf 117110136283283)) (node (lf 8117414155484147122316) (lf 51132995510293) (lf 3350935) (lf 8117414155484147122316)) (node (lf 15906218149) (lf 69825498701915) (lf 85772107743256) (lf 15906218149))) (node (node (lf 6198790635083801870468) (lf 139100906021021) (lf 2023635) (lf 6198790635083801870468)) (node (lf 204823) (lf 14832771277) (lf 3162371) (lf 204823)) (node (lf 10773348923201055662084) (lf 1540282755446259734) (lf 3260747) (lf 10773348923201055662084)) (node (lf 3288719377) (lf 140202699579599) (lf 1277980) (lf 3288719377)))) (node (node (node (lf 2483200005) (lf 1387137825643986964) (lf 6778560549) (lf 136353669906516)) (node (lf 12013707411) (lf 14295867589) (lf 16712122552) (lf 12013707411)) (node (lf 153933305774088) (lf 16040714439) (lf 3375385) (lf 153933305774088)) (node (lf 95668787273862) (lf 68725718605909) (lf 3539297) (lf 95668787273862))) (node (node (lf 2617368583) (lf 101716973658265) (lf 8121016421) (lf 1867876)) (node (lf 46730922074117) (lf 15503909063) (lf 141304224653533) (lf 46730922074117)) (node (lf 119859250954395) (lf 6107603027) (lf 3178801) (lf 119859250954395)) (node (lf 483373) (lf 139103322218709) (lf 3219847) (lf 483373))) (node (node (lf 9740061023700435124228) (lf 8389107771) (lf 140203773452495) (lf 9740061023700435124228)) (node (lf 99516071190661) (lf 1695949) (lf 9445881521099734106334) (lf 99516071190661)) (node (lf 157236471218190) (lf 1531274456545656852) (lf 3506497) (lf 157236471218190)) (node (lf 3288719399) (lf 6510338135) (lf 123155503644696) (lf 3288719399))) (node (node (lf 112710479093893) (lf 139100905906333) (lf 2056371) (lf 112710479093893)) (node (lf 5838675991) (lf 13758931085) (lf 3252619) (lf 5838675991)) (node (lf 125905424130181) (lf 1108007568553951382) (lf 3391829) (lf 125905424130181)) (node (lf 11215841098488869093392) (lf 1843297) (lf 116559507521576) (lf 11215841098488869093392))))) (node (node (node (node (lf 155653) (lf 3959857203) (lf 193520556802128) (lf 116560312827956)) (node (lf 113811198713999) (lf 1135011022027194524) (lf 17114800375) (lf 113811198713999)) (node (lf 5838659591) (lf 6376005711) (lf 3416479) (lf 5838659591)) (node (lf 1368103) (lf 14967087323) (lf 3408215) (lf 1368103))) (node (node (lf 13221568645) (lf 101716973625493) (lf 129757741613220) (lf 126458199326806)) (node (lf 14161240211) (lf 15369543813) (lf 8523833435) (lf 14161240211)) (node (lf 720660063086346376) (lf 53331750412305) (lf 3326235) (lf 720660063086346376)) (node (lf 2751782921) (lf 68725987057693) (lf 3285391) (lf 2751782921))) (node (node (lf 13355786375) (lf 136351858458792) (lf 1639370194458083372) (lf 138553901154406)) (node (lf 83417800140907063963435012) (lf 14027382981) (lf 1139548160517701820) (lf 83417800140907063963435012)) (node (lf 51131384569883) (lf 14698586323) (lf 3522869) (lf 51131384569883)) (node (lf 12483674284) (lf 139103053717709) (lf 3506557) (lf 12483674284))) (node (node (lf 84122371432581) (lf 4094009373) (lf 131407076245678) (lf 84122371432581)) (node (lf 117110136283269) (lf 5436448837) (lf 141304359002337) (lf 117110136283269)) (node (lf 88521156264080) (lf 990909030104334484) (lf 3293509) (lf 88521156264080)) (node (lf 12819226791) (lf 8523604055) (lf 139648178307096) (lf 12819226791)))) (node (node (node (lf 1204357) (lf 12550840499) (lf 1153045214564942032) (lf 138550545711156)) (node (lf 7674638256168252850316) (lf 21475328048) (lf 17114783959) (lf 7674638256168252850316)) (node (lf 117657945956498) (lf 7449731143) (lf 3383707) (lf 117657945956498)) (node (lf 6912598055) (lf 16846151899) (lf 3277149) (lf 6912598055))) (node (node (lf 13221666949) (lf 846776247694688404) (lf 127008828350631) (lf 139652339056726)) (node (lf 29138736029715) (lf 1630279) (lf 17114816731) (lf 29138736029715)) (node (lf 828750302635262088) (lf 14027448465) (lf 3309861) (lf 828750302635262088)) (node (lf 101716168335497) (lf 123709890978005) (lf 3375481) (lf 101716168335497))) (node (node (lf 13355901063) (lf 12819341499) (lf 130307430383788) (lf 2080894)) (node (lf 99516071190675) (lf 114362498449544) (lf 210015244730478) (lf 99516071190675)) (node (lf 121508719730843) (lf 14698569875) (lf 3506487) (lf 121508719730843)) (node (lf 7315365933) (lf 9298167940976811278492) (lf 3441023) (lf 7315365933))) (node (node (lf 11342520453) (lf 68723570810909) (lf 679987) (lf 11342520453)) (node (lf 1677910035) (lf 7315497029) (lf 141304291885280) (lf 1677910035)) (node (lf 29139809902597) (lf 1540282755446358086) (lf 3162443) (lf 29139809902597)) (node (lf 16040452239) (lf 123710025162959) (lf 117658213859356) (lf 16040452239)))) (node (node (node (lf 1409359877) (lf 1482805) (lf 15436906723) (lf 125358553464916)) (node (lf 82814444134824463330082835) (lf 21475328048) (lf 17181909238) (lf 82814444134824463330082835)) (node (lf 153933305790484) (lf 14966989007) (lf 3178773) (lf 153933305790484)) (node (lf 127005338443943) (lf 1810525) (lf 3440993) (lf 127005338443943))) (node (node (lf 2617319431) (lf 20804157462) (lf 1071983720075411622) (lf 136354475212896)) (node (lf 29139004497941) (lf 14430101703) (lf 1711436586065690684) (lf 29139004497941)) (node (lf 10404369013426366930962) (lf 1008921229322190992) (lf 3244331) (lf 10404369013426366930962)) (node (lf 828759099802173576) (lf 121510733455517) (lf 3506553) (lf 828759099802173576))) (node (node (lf 22541666164743) (lf 1548349) (lf 69826438291503) (lf 22541666164743)) (node (lf 86321931657349) (lf 13960249480) (lf 141304358985967) (lf 86321931657349)) (node (lf 8117414157133615890572) (lf 1531274456545771588) (lf 3375425) (lf 8117414157133615890572)) (node (lf 15906349229) (lf 6510338139) (lf 98966247473176) (lf 15906349229))) (node (node (lf 86321394720901) (lf 103915996946589) (lf 2023603) (lf 86321394720901)) (node (lf 5838675991) (lf 15906513101) (lf 3187075) (lf 5838675991)) (node (lf 99517413531813) (lf 135804653068439) (lf 3293515) (lf 99517413531813)) (node (lf 3288703017) (lf 1144037465621479638) (lf 136349911810076) (lf 3288703017)))) (node (node (node (lf 4630683653) (lf 1387141674136010772) (lf 59930162274341) (lf 138552693194836)) (node (lf 14161191059) (lf 15369609413) (lf 17181909176) (lf 14161191059)) (node (lf 88520954929301) (lf 16040845519) (lf 3408153) (lf 88520954929301)) (node (lf 126455515504774) (lf 53332555767885) (lf 3178861) (lf 126455515504774))) (node (node (lf 2617434119) (lf 136901614280873) (lf 6913040425) (lf 136354743648356)) (node (lf 46732801155093) (lf 14430036103) (lf 141304224653501) (lf 46732801155093)) (node (lf 119859250946194) (lf 5704933395) (lf 3375413) (lf 119859250946194)) (node (lf 163831125229612) (lf 123709890928797) (lf 3375485) (lf 163831125229612))) (node (node (lf 9731907719) (lf 68723570860085) (lf 140203773452463) (lf 9731907719)) (node (lf 117108257235077) (lf 1794253) (lf 9445881521099734106302) (lf 117108257235077)) (node (lf 157236471185422) (lf 121510330785989) (lf 3522881) (lf 157236471185422)) (node (lf 7449485359) (lf 69825498701903) (lf 126454038577176) (lf 7449485359))) (node (node (lf 918828892453707908) (lf 851282596235411612) (lf 1859795) (lf 918828892453707908)) (node (lf 188435) (lf 15906611405) (lf 3260675) (lf 188435)) (node (lf 125906229436549) (lf 1108003719927611542) (lf 3424597) (lf 125906229436549)) (node (lf 97318524493969) (lf 53332690051153) (lf 117659019165736) (lf 97318524493969))))) (node (node (node (node (lf 155655) (lf 3557187603) (lf 141302345490653) (lf 117659824472116)) (node (lf 114910844690577) (lf 12819316910) (lf 16712130791) (lf 114910844690577)) (node (lf 118207768879251) (lf 7449747535) (lf 3449251) (lf 118207768879251)) (node (lf 3154452519) (lf 16846135515) (lf 3424599) (lf 3154452519))) (node (node (lf 11074117765) (lf 846777897163571364) (lf 1892455) (lf 1753174)) (node (lf 7748434236364146507923) (lf 125908377247941) (lf 8523833403) (lf 7748434236364146507923)) (node (lf 828750302635278484) (lf 53331750395921) (lf 3359007) (lf 828750302635278484)) (node (lf 3288670217) (lf 68725718556749) (lf 3309935) (lf 3288670217))) (node (node (lf 10134610055) (lf 136351858458776) (lf 139104127590605) (lf 139653412798566)) (node (lf 83418980732527781374738436) (lf 13356277897) (lf 1153060608667254972) (lf 83418980732527781374738436)) (node (lf 51131384569877) (lf 14295916691) (lf 3359031) (lf 51131384569877)) (node (lf 3288703013) (lf 121510330736797) (lf 3539325) (lf 3288703013))) (node (node (lf 9731907717) (lf 8389107757) (lf 139654017433774) (lf 9731907717)) (node (lf 6641530511650192507012) (lf 6241787981) (lf 141304358969569) (lf 6641530511650192507012)) (node (lf 123156108116112) (lf 120960574849172) (lf 3342661) (lf 123156108116112)) (node (lf 11745419407) (lf 8523604047) (lf 92369446043676) (lf 11745419407)))) (node (node (node (lf 1204359) (lf 12148170899) (lf 1013431976714698912) (lf 139650057355316)) (node (lf 7674638256168252833928) (lf 21475328048) (lf 16577781975) (lf 7674638256168252833928)) (node (lf 117657945956486) (lf 7449862223) (lf 3211529) (lf 117657945956486)) (node (lf 6912532487) (lf 14967070875) (lf 3318163) (lf 6912532487))) (node (node (lf 13221798021) (lf 846777897163456660) (lf 131407143297191) (lf 125359358771296)) (node (lf 46730922074131) (lf 56630687948871) (lf 16846119099) (lf 46730922074131)) (node (lf 1269787) (lf 15101206733) (lf 3211559) (lf 1269787)) (node (lf 101716168319113) (lf 139103322218715) (lf 3408249) (lf 101716168319113))) (node (node (lf 13356032135) (lf 12685107355) (lf 138554371571884) (lf 138555109113976)) (node (lf 117108257235091) (lf 114362498449544) (lf 210015244730462) (lf 117108257235091)) (node (lf 6936696433977169445004) (lf 981902380739747986) (lf 3522871) (lf 6936696433977169445004)) (node (lf 12684992677) (lf 1826911) (lf 3539327) (lf 12684992677))) (node (node (lf 10268844169) (lf 103916399665309) (lf 2056439) (lf 10268844169)) (node (lf 1677910035) (lf 7315628109) (lf 141304291852512) (lf 1677910035)) (node (lf 55528894308389) (lf 1540282755446358038) (lf 3195211) (lf 55528894308389)) (node (lf 1450033) (lf 140202833862871) (lf 123155772080156) (lf 1450033)))) (node (node (node (lf 2483101701) (lf 1387141674136125476) (lf 1876069) (lf 126458065109076)) (node (lf 10134659219) (lf 1613893) (lf 140754200477880) (lf 10134659219)) (node (lf 1261021641035644936) (lf 16040730831) (lf 3227925) (lf 1261021641035644936)) (node (lf 127004935774343) (lf 53332555817045) (lf 3490145) (lf 127004935774343))) (node (node (lf 4764803079) (lf 170427658059798) (lf 1108012517094375590) (lf 139653010145376)) (node (lf 46731190542357) (lf 15503843527) (lf 1711436586065559612) (lf 46731190542357)) (node (lf 120407060603027) (lf 1728595) (lf 3309867) (lf 120407060603027)) (node (lf 828759099802157192) (lf 139103053766813) (lf 3539321) (lf 828759099802157192))) (node (node (lf 22541666164741) (lf 4094124085) (lf 69826438094895) (lf 22541666164741)) (node (lf 99516339658901) (lf 745549) (lf 141304358953199) (lf 99516339658901)) (node (lf 157231907782670) (lf 1531274456545771540) (lf 3408193) (lf 157231907782670)) (node (lf 15906218125) (lf 53332690001999) (lf 116558433779736) (lf 15906218125))) (node (node (lf 95118293082253) (lf 139100905971885) (lf 2056419) (lf 95118293082253)) (node (lf 1677910023) (lf 14832738501) (lf 3195139) (lf 1677910023)) (node (lf 125905692598437) (lf 1108007568553951430) (lf 3342667) (lf 125905692598437)) (node (lf 3288702993) (lf 1144037465621479630) (lf 138548935098396) (lf 3288702993)))) (node (node (node (lf 4630814725) (lf 101716973740181) (lf 129757741859012) (lf 139652204838996)) (node (lf 10403111059) (lf 13758931077) (lf 8523849851) (lf 10403111059)) (node (lf 101715094462613) (lf 16040714383) (lf 3424537) (lf 101715094462613)) (node (lf 1384489) (lf 68725987057749) (lf 3309933) (lf 1384489))) (node (node (lf 4765048839) (lf 136901614280857) (lf 8121016361) (lf 139653278580836)) (node (lf 29139004465157) (lf 15503777927) (lf 1153060609606910172) (lf 29139004465157)) (node (lf 1286173) (lf 6107619411) (lf 3391797) (lf 1286173)) (node (lf 1433773) (lf 139103322218701) (lf 3391869) (lf 1433773))) (node (node (lf 92919001325703) (lf 4094074925) (lf 131407143362735) (lf 92919001325703)) (node (lf 117110136316053) (lf 1794255) (lf 9445881521099733975230) (lf 117110136316053)) (node (lf 88521223381137) (lf 120960574963908) (lf 3547567) (lf 88521223381137)) (node (lf 7449468967) (lf 8523620447) (lf 1245208) (lf 7449468967))) (node (node (lf 1140973575) (lf 1135011022429913260) (lf 1859763) (lf 1140973575)) (node (lf 5838659603) (lf 15906480269) (lf 3293443) (lf 5838659603)) (node (lf 810742502202318980) (lf 1108007568553853078) (lf 3490133) (lf 810742502202318980)) (node (lf 97318390276241) (lf 193520556818524) (lf 123156577386536) (lf 97318390276241))))) (node (node (node (node (lf 141838207991812) (lf 483379) (lf 141302345490641) (lf 126455917625396)) (node (lf 6493974569610265067656) (lf 17047216314) (lf 16712130775) (lf 6493974569610265067656)) (node (lf 118207768879239) (lf 5436465167) (lf 3514795) (lf 118207768879239)) (node (lf 2751782919) (lf 14832853147) (lf 3490135) (lf 2751782919))) (node (node (lf 13221601413) (lf 846777897163571348) (lf 6912794663) (lf 136353804124246)) (node (lf 1220629) (lf 125908377182341) (lf 17114833147) (lf 1220629)) (node (lf 828746454143238280) (lf 1513254010252525584) (lf 3490079) (lf 828746454143238280)) (node (lf 101716168335525) (lf 68725718556701) (lf 3342703) (lf 101716168335525))) (node (node (lf 13355835527) (lf 136351858360472) (lf 139104127590573) (lf 2031736)) (node (lf 83418980840616371454885892) (lf 14027382921) (lf 2089087) (lf 83418980840616371454885892)) (node (lf 88521223397525) (lf 14698602707) (lf 3408183) (lf 88521223397525)) (node (lf 4094042157) (lf 139103053717661) (lf 3359103) (lf 4094042157))) (node (node (lf 92919001325701) (lf 8389107741) (lf 1007699) (lf 92919001325701)) (node (lf 7822230220957683957892) (lf 7315529805) (lf 141304224751841) (lf 7822230220957683957892)) (node (lf 1351717) (lf 1761367) (lf 3227975) (lf 1351717)) (node (lf 16040452263) (lf 123710025195735) (lf 98966515908636) (lf 16040452263)))) (node (node (node (lf 9798992004) (lf 12550824083) (lf 1153045214564941984) (lf 117661971955796)) (node (lf 1543675923) (lf 2621500) (lf 2039929) (lf 1543675923)) (node (lf 1253401) (lf 7449731087) (lf 3293455) (lf 1253401)) (node (lf 10847144907794660253702) (lf 14698569883) (lf 3375457) (lf 10847144907794660253702))) (node (node (lf 7231862348606289805445) (lf 170427658059798) (lf 1108016365720846534) (lf 126458870415456)) (node (lf 29139004465171) (lf 56630687883271) (lf 2072701) (lf 29139004465171)) (node (lf 3959660571) (lf 14027432081) (lf 3162411) (lf 3959660571)) (node (lf 792726454291169416) (lf 123709890977949) (lf 3424633) (lf 792726454291169416))) (node (node (lf 7305658333200028598407) (lf 12550824091) (lf 1957999) (lf 139654620758136)) (node (lf 117108525670547) (lf 13289160840) (lf 210015244632158) (lf 117108525670547)) (node (lf 8117288054694580748428) (lf 1744981) (lf 3359035) (lf 8117288054694580748428)) (node (lf 11611185293) (lf 53332690034775) (lf 1179664) (lf 11611185293))) (node (node (lf 11342651529) (lf 139100906021045) (lf 2023651) (lf 11342651529)) (node (lf 47830433718291) (lf 14027432133) (lf 141304157634784) (lf 47830433718291)) (node (lf 55528894341157) (lf 1540278906820018198) (lf 3244363) (lf 55528894341157)) (node (lf 3288719401) (lf 140202699612375) (lf 125354795368476) (lf 3288719401)))) (node (node (node (lf 4630585349) (lf 1387141674136125460) (lf 7315693637) (lf 1736788)) (node (lf 10403094675) (lf 1459221259950268420) (lf 140754200477880) (lf 10403094675)) (node (lf 153933305790472) (lf 14966972615) (lf 3277077) (lf 153933305790472)) (node (lf 127005338427527) (lf 53332555816989) (lf 3514795) (lf 127005338427527))) (node (node (lf 1543626759) (lf 20804059158) (lf 1108016365720617126) (lf 126459138850916)) (node (lf 29138736029701) (lf 13893165191) (lf 1711436585126035516) (lf 29138736029701)) (node (lf 102265051635858) (lf 5839167571) (lf 3326251) (lf 102265051635858)) (node (lf 385069) (lf 123709890928845) (lf 3187075) (lf 385069))) (node (node (lf 22541666230281) (lf 4094124061) (lf 1648378493358686254) (lf 22541666230281)) (node (lf 117108525703317) (lf 181425459019852) (lf 141304358887647) (lf 117108525703317)) (node (lf 157236471218198) (lf 1531270608053633044) (lf 3440961) (lf 157236471218198)) (node (lf 1433647) (lf 69825498701911) (lf 117657945423896) (lf 1433647))) (node (node (lf 112710479126669) (lf 139100905971869) (lf 2056403) (lf 112710479126669)) (node (lf 47830433718279) (lf 15906480325) (lf 3227907) (lf 47830433718279)) (node (lf 125906229469349) (lf 999917328870719638) (lf 3178833) (lf 125906229469349)) (node (lf 3288670225) (lf 1144037465621446862) (lf 139648446742556) (lf 3288670225)))) (node (node (node (lf 10000343173) (lf 99517816152213) (lf 129757741858980) (lf 123159664394326)) (node (lf 12013723795) (lf 15369674949) (lf 8389615707) (lf 12013723795)) (node (lf 101715094462601) (lf 8781650092566125265038) (lf 3490073) (lf 101715094462601)) (node (lf 26940786663461) (lf 53332555767837) (lf 3211631) (lf 26940786663461))) (node (node (lf 10134560903) (lf 136901614182553) (lf 8120999977) (lf 1884262)) (node (lf 46732801187861) (lf 127008023109831) (lf 1153060609606910140) (lf 46732801187861)) (node (lf 33537051025429) (lf 5839151123) (lf 3424565) (lf 33537051025429)) (node (lf 1532077) (lf 123709890863261) (lf 3416479) (lf 1532077))) (node (node (lf 10268778631) (lf 4094074909) (lf 139654017630414) (lf 10268778631)) (node (lf 117108525670533) (lf 14631420108) (lf 9408965512754617893054) (lf 117108525670533)) (node (lf 123705863938201) (lf 120960574963860) (lf 3178821) (lf 123705863938201)) (node (lf 11879702695) (lf 6376087639) (lf 136349643374616) (lf 11879702695))) (node (node (lf 9961593105863934074886) (lf 1135011022429913244) (lf 1728691) (lf 9961593105863934074886)) (node (lf 188423) (lf 1695823) (lf 3326211) (lf 188423)) (node (lf 1026915284316102788) (lf 6376104027) (lf 3539285) (lf 1026915284316102788)) (node (lf 1466419) (lf 1585320401457348688) (lf 1376296) (lf 1466419))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xab615683d506d5 0x194628e85b10b25 0xdb2329c49d0999 0x119c1a94655866e) (w 0x119c26646578962 0x17c034800e8cb3 0x142c2c083708cb7 0x19761ec81170a32)) (q (w 0x85a32fc3d906e1 0xdd2330c2010176 0x1602331c48b07e2 0x17242a246658b92) (w 0x8cc334c5190ccf 0x19ae05d82010226 0x1644336c5bf0b79 0x19c607c81128cdf))) (q (q (w 0xb7c03d80810111 0x11c423b84d88103 0x51c04b81368113 0x54c126813a828f) (w 0x11a4119413b829e 0x172c2a58673899a 0x16142c385050a0e 0x19de235836c8ceb)) (q (w 0xac33cc0cf001d 0xd7a33dc35d06be 0x8ca33ec4bd08ee 0x129c25e467f8402) (w 0x1a0e19b83548d03 0x171a342c48b06f1 0x19d41b646878b92 0x1a2619b810107c6)))) (q (q (q (w 0xdde1bb847106f9 0xd821bec3eb0566 0x1a36071868b8542 0x197a347c0b3042d) (w 0x1384340465f81e6 0x1a4e11d84988d23 0x155234ac23d0935 0x16e42b646978b7e)) (q (w 0x1a6625384c08adb 0x171c34dc5c90b1d 0x139424d469d8802 0x121427084928d3f) (w 0x13e15d804e8d43 0x15e2351c6670a75 0x1a6c2c046a58b7e 0x1a9e15c84348d37))) (q (q (w 0x14f22cac5970b29 0xffa145c28b0d2e 0xae41bd46a98b22 0x1ab62d8857a8d57) (w 0xd72357c4670991 0x129c25f46b18532 0x1ad615d83768d67 0x154a35bc5c90aa5)) (q (w 0x11cc11346b98cce 0x1af614c83648d77 0x15ca35fc2010431 0x6ec16b85350b1a) (w 0x1b0e068800e8d83 0x14da362c2bb001d 0x126229bc1bb0a02 0x16fc2d646c7890e))))) (q (q (q (q (w 0x1b2e24886c98a7a 0xd041af46cd8d7e 0x1b4632c836a8d9f 0xd7a369c2770981) (w 0xf1416f46d5878e 0xbbc16846d78766 0x16fc29e46d9859e 0x1b6e2cb85408b7f)) (q (w 0x16ba2e3c6b70b8d 0x16b235bc5570b62 0xcdc24883570d4a 0x1ad61f386b48dbb) (w 0xe42251c4a30999 0x11ac1ab46df8952 0x14d629a81ba8dc3 0x1b4a371c1950365))) (q (q (w 0x4d41c846d38782 0x19641b641358696 0x1b9e35c828e8dcb 0x170233dc6d70cf5) (w 0x38c36146e98b62 0x1bae2aa828e8d87 0x85c376c53d0a06 0x12d2378c2010ddf)) (q (w 0x97c37846f38746 0x181437bc0b30deb 0xb4c010822a8df3 0xd941e182f10502) (w 0xd1416f800f0532 0x1202010c47f0686 0xb7c1068281870a 0xd7c1508299001e)))) (q (q (q (w 0x86361802106c2 0x8ec0cc81bd0382 0x121424c813d0df2 0xa6406f83648df3) (w 0xd1416f800f078a 0x1af237dc67b0686 0xd0c16f83c5878a 0xb4c17883648d7b)) (q (w 0xd1416f865b0532 0x137c27546fd8686 0xb7c1c183b1070a 0x1bf41b0835f0532) (w 0x36c066800e89bf 0x8ba26fc4df0dfb 0x8c2117c28f0d72 0x1a5c2de46ff8dce))) (q (q (w 0x4aa380c28f0d2f 0xad426f470381a6 0x1082216c42d009a 0x12b424044df853e) (w 0x19ec07086bc895b 0x6640de81c10042 0x80412f86fe8043 0x8233dc5d30306)) (q (w 0x19ec010c4990476 0x121415a86fb0ba2 0x167a33dc42b009a 0x15b622b82d70ada) (w 0x141c2e585870da1 0x8c42a4854b0a0a 0x16c42c2459f87ae 0x13341b585858b96)))))) (q (q (q (q (q (w 0xf5c2cf846908d6 0x1af625384d88b3f 0x172c2a4c5b10a91 0x1c1626682310da3) (w 0x14cc383c5a909ed 0x7442264709800e 0x70a385c41d0842 0xe4c1b1427584ea)) (q (w 0x9be13782748e1b 0xb5c00387070add 0x1c1e153870a84eb 0x15ba387c2010429) (w 0xf5c1b547118b52 0x1c56222841c8e27 0x70a38bc2010461 0x13fa138c27104f2))) (q (q (w 0x83405242798a02 0x14062cb858689ff 0x163c1fe47198a96 0xdaa38ec39d0e37) (w 0xcdc38e850b0b02 0x17841ec82ab0e3b 0x19ec2ea82b90bae 0x19ee155859e8bab)) (q (w 0x60c2ea84e10bc6 0x12022eac2b90bae 0x121424945d78952 0x85a2eac5d50e3f) (w 0xcdc1b5472184c2 0x1c0638084b486d7 0x662391c2b90c09 0x12ca0d4c1df0352)))) (q (q (q (w 0x1c6411a46978d2e 0x3e410083710e33 0x1976079865c8e4b 0x179a290c5090a41) (w 0x1ab42e04727816a 0x12d423383548d5b 0x141428385c10afa 0x1a29fc53f0a82)) (q (w 0xd5227bc4f909ee 0x170423585050af6 0x13e629f84b5042e 0x12c2282c0bb04c2) (w 0x14242a6457b85d6 0x17060c981c28a9b 0x150a394c0bb0d7d 0x1c240dd45098a12))) (q (q (w 0x14fe29f82168a87 0x98405d870988d2 0x1cae1ce85058a0a 0xb5a299c5330375) (w 0x9b40e1456f8ade 0x119c25a426d84e6 0x140c2bc85bd06a6 0x15e6270864884e7)) (q (w 0x6fc142472d8c96 0x86605d82188e5f 0x1c9a398c0f10cd5 0x28410847278176) (w 0x1cce03981528143 0xa4239ac1ff0455 0x111c20f47378aae 0x1cee07882368e73))))) (q (q (q (q (w 0x8c439ec4690999 0x1d0633481168e7f 0x1a3a1c6a50a35 0x8da278c4f309e2) (w 0xdbc2c385070a96 0xcdc0c182ab01f2 0x141e1cf83fc89e7 0x3e4100871906dd)) (q (w 0xd543a181128e33 0x1d1e1fc84ea8e8b 0x1892349c4850d25 0x13ce2ea82b909e6) (w 0x14723a4c0f5022d 0x11ac11a451d8b62 0x1d2e25384da8b63 0xaac2cf82b90c1d))) (q (q (w 0x1c7c270861d0306 0xe4c1af474d89e6 0x163c0898403014e 0xec416f474f8a32) (w 0xd841af82f50ea3 0x1d461e187508ea7 0x254007802b06ba 0xafc1a083790ea6)) (q (w 0x17aa3a9c04d090a 0xc8416946f98df2 0x1bec33d86f88eab 0x1340c182b9056a) (w 0x19ee2ea874d0856 0xaac39282b90c55 0xf6431546f98306 0x1be41e687530eaf)))) (q (q (q (w 0x19ec270860d0e9a 0x8233dc5d50e3e 0x10ac0268485056a 0x10ae3a6867b0043) (w 0x10822d8c5b106dd 0x16042d8467b854e 0x127438045458a8a 0x13cc01086168b03)) (q (w 0x16c613084b28043 0x462279c4f30c2d 0x13437d46f9816e 0x1d1e26387468df7) (w 0x1d3610b84690969 0x140e281853d0b7a 0x14f605982610ddd 0x16f627982b50df5))) (q (q (w 0x16ec3a783fb0969 0xcd423385450a16 0xaac38c872501f2 0xfec15c85ea87f7) (w 0x9842ea84f30306 0x1754100853d0b7a 0x147c36d821687f7 0xf6439244f38226)) (q (w 0xaac1fd82b90c52 0x182421585d50306 0x15043a640218042 0x167c39143fb8b86) (w 0x8f430584e10c1a 0x126401082ab0306 0x10ae2428493090a 0x165c2c383d906d5))))))) (q (q (q (q (q (q (w 0x18ac15587170a96 0xae4312450b8c3a 0x10b428582ab0b3e 0x1340cc81e307f2) (w 0x124c24c823f09c2 0x8421582b9090a 0x1d1c396442b8306 0x10ae24284930856)) (q (w 0x142e13580bf0a7d 0x98429ec6ed0429 0x98410086fe8a7f 0x15f42cb83fa8a8b) (w 0x9f6126827c87f7 0x15122bec06f0255 0x12622c3c42b0306 0x8f424c459f890a))) (q (q (w 0x10b61fc842c8b77 0x10b430183d90e39 0x8fc302819903c6 0x1341558485047a) (w 0xae42c3842b0042 0xa0a010c4850932 0x124a0f1c27f037e 0x8da010c4850042)) (q (w 0x18c213fc2910d72 0x1c7c325828389ca 0xe9c285442b8042 0x142e1f184cc885b) (w 0x161e07887410e75 0x2d42dec3a70d05 0x17561d383548b87 0x4be09781310d81)))) (q (q (q (w 0x4c624284110869 0xdd2301c3eb06e9 0x1192302c34707ce 0x114c360460b8632) (w 0xf8c329460d88a2 0x1b6e03487028d73 0x16be25a86e90b5d 0x1952374c6650b55)) (q (w 0x4041f186b90b0a 0x1c0e02184348df7 0x89238cc0dd06c1 0x122421a471d88fa) (w 0x1c9623e82288e47 0xdda13cc279000d 0x123421a474187da 0x10fc31c47478822))) (q (q (w 0x1d3e2e384ce8e9b 0x1a123a9c2bd05a1 0x7dc2e7468587da 0x156e2ae855a8eb3) (w 0xf8c285858506d9 0x127425a450b893a 0x1d6e14f817e8b0b 0x42e086800d0215)) (q (w 0x1752086c3b906bd 0x1044217475d817e 0x14a62ae85288ebf 0x157624886b70521) (w 0xa5c16b87110ac1 0x1c4624384928ac3 0x1b8a050c24f0141 0x40411b424f80c2))))) (q (q (q (q (w 0x13f627e80068dc7 0x1a27ac4f5000d 0x1444049400789f6 0x13ee29781ba8127) (w 0x9220ddc5310375 0x15ac16b42498a9e 0x14be2b882d68a23 0xb5a298c57305ad)) (q (w 0x172429242d78aea 0x9262e482488a4b 0x149a28fc5970a3d 0x165c04945278b2e) (w 0x13ee2db84fa8127 0x13d2288c5b70a21 0x16e40dd44f58b72 0x14562d485148377))) (q (q (w 0x1a2a7c5a90acd 0x168c29740078b46 0x143e2c6850e8a5f 0x13f22b1c58d0ac5) (w 0x163429844fd8b1a 0x148e2a885228a63 0x3a040c0090101 0xd942a8c3450542)) (q (w 0x1d722b3c3b906be 0xfee05f83a707f6 0x15ae12f82610be9 0x8ca2b8c29f05a5) (w 0x153411945738202 0x74c26045758b9a 0xbdc23b858d8896 0x19f41af83650b2f)))) (q (q (q (w 0x83411445a38772 0x1adc14745a982ee 0x97c2dcc4910b6f 0x1d7621c863e8b93) (w 0x179e13082670bcd 0x3a2c6c58d0979 0xbdc2c64761868a 0xee434084a706ba)) (q (w 0x1ade35b84908d03 0x13323b1c2670b71 0xce413a4765894a 0x1d0c1ac42758676) (w 0x1a9437082168e87 0x1c2427c46e18b7e 0x1c2625384dc89f3 0xff2251c3d10945))) (q (q (w 0x3d413c43d387a6 0x46408b80b9015a 0x3b405681128ecf 0x15402982788ed3) (w 0x8ca3b3c7690ece 0x1db6076876b8412 0xf461ca83d107f9 0xf4a3b7c48b0e11)) (q (w 0x3ac08943d3872a 0x1dc617d844a81d7 0x1a94343865906a9 0x1dce1fe85910b1e) (w 0x8ca3bac3ef05bd 0x1c28b477788d6 0x145e1ee84ce800f 0xd7a3bcc2b70595)))))) (q (q (q (q (q (w 0x1df61e3877b81c2 0x1ac23bfc2b30cc5 0x19404643c38786 0x14c3a4408d80e6) (w 0x1c36053870c8e93 0x4ba3c0c0f10465 0x56c0ab8517061e 0x152c2a485270b96)) (q (w 0x1a1c28c412f87ba 0x6842348111099a 0x29c097873b0466 0x3c41c983a106be) (w 0x1a1c339412f87ba 0x16642c7854d061f 0x172e1ce84028a93 0x133a339c4a10969))) (q (q (w 0x14442bb41db83b6 0xae41ba4327864e 0x1df42fb4577891a 0x1e160ec82368f07) (w 0x31a339c2590ce5 0x2e408c4007800e 0x14842da40c780aa 0x2b405483a88f0f)) (q (w 0x15bc29784f70b16 0x8ac23c84c08a5f 0x162e15c842e88f3 0x10023bdc3410ef5) (w 0x9641474307860e 0x1e261a086aa84b3 0x1e2e1b082f50795 0xb9e17182e70cad)))) (q (q (q (w 0x195e298859d0885 0x150a3c6c5a708ad 0x96406387490ed2 0x7cc0f7855b0a42) (w 0xb9c18186c0818f 0x100c1fe83d30ce6 0x31c2bf85990b8a 0x31e1ce81f303de)) (q (w 0x9660f781f30a69 0xd4a2bfc55b051d 0x1d3c14843398672 0x1da63a686468e9f) (w 0x4be0f781f3025d 0x154c187c667061d 0x169422b478f8522 0x11a403f84d10a1e))) (q (q (w 0x8cc01c8189030a 0x199c343815b0e76 0x3c408b85190a4a 0x1fe1a085768073) (w 0x1cea268c2b905a1 0x156c2a682910342 0x1d9c334876c8343 0x143e2b782d709ee)) (q (w 0x15de1d182670e01 0x56a2d2c697051d 0x14742928593060e 0xc1e07881170a32) (w 0x164e1cf80b50ee5 0xe428e81f70e6d 0xe60788307022e 0x143a183c6870e7d))))) (q (q (q (q (w 0xf461e883fd0736 0xb7a287c39d07f9 0x68c08b46698566 0x155c333851d046e) (w 0x31e06382910aa6 0x1b3c14c83b305bd 0x17c41a080e106c2 0x13aa0d1c3410efe)) (q (w 0xd041fc81a30f06 0x13ac3be85f08347 0xfe41a081a3098e 0x3c406386168347) (w 0x145a063c4c70e5a 0x17341e88401060a 0x15402981a10b32 0x192c1ee86170072))) (q (q (w 0x1da40d180c70073 0x154c333823280a7 0x15dc147846900ab 0x4fc08840c784ce) (w 0x3c429481a102ae 0xc1421d8456827f 0x68e06385788343 0xae403f84d7086d)) (q (w 0x68e07881a287a3 0xffc2d381a10a2d 0x7bc09785370b9a 0xa4412b8263027e) (w 0x154c28c858f051e 0x18e432583dd061e 0x4be0d1834101e2 0x14c09781a30071)))) (q (q (q (w 0xd0434640398ed2 0xcbc14e82d280a7 0x4fe14a8754825f 0x16e15d805b05a1) (w 0xb3a0d0c32b05a1 0x6620d1c6d90552 0x95e21a842f03ce 0x4ba131c51d0e6d)) (q (w 0x1b64199412f80ca 0xc4c168451d85a2 0x8c164451d8a3a 0xaa4164455785a2) (w 0x169e0c4827e8aef 0x12da34bc0d106c1 0x7a4231470184a6 0x1cfe3b786bd0e6f))) (q (q (w 0xb2a3aac03f0595 0x196032829d065e 0x1da424380390925 0xcbe1a4800e8073) (w 0x1892264c49d0991 0xc5423240398072 0x7c60f882908ecf 0x110c14b85630b39)) (q (w 0xd540e5801b0ac7 0x56e078815a8397 0x12da3b4c18b0461 0xfbc1ba476f8882) (w 0x1df62d684908ee7 0x131c217842b0861 0x16542d9442b8906 0xa1c0e082888f07)))))))) (q (q (q (q (q (q (q (w 0x1a406c812a850f 0x1e461dc83648513 0xffa381c0410e05 0xe8c300466f8cde) (w 0x119e233836c8f27 0x1a6e1fe869b06d9 0x1a6a3c1c7830801 0x41c094469b87b2)) (q (w 0x49401f812a8f2b 0x1d6e150875a8f2f 0xa5a3ccc7250841 0x10c22afc4f10abe) (w 0x1072010c42f0042 0xd041bd479b8822 0x1e7e3ad83648f3b 0x8624284110041))) (q (q (w 0xd723d0c2b90591 0xa7c1ae47a38682 0x50e0a181568f4b 0xe061bf838106a9) (w 0x12423d3c0f906dd 0x199c2d547a98dd2 0x1eb611984910f57 0x104424047af8402)) (q (w 0x1ece10082168f63 0x1ed61ae802b06bd 0xd4a3a1c7430225 0xf5c33a47b78d4a) (w 0x1eee2d584908f73 0x1ef606f82a106c9 0x10ba3d4c7a906dd 0x1efe2448459056a)))) (q (q (q (w 0x1e409d47c18822 0xfac194840c80f3 0x1044246858a8277 0x12443db85ac8b17) (w 0x1f0e15182ca8f6f 0x85a3e2c29f06c1 0x12341bd47c7817e 0x1f2e0e8817c8f93)) (q (w 0xb3a355c48d0d55 0xf1c26147cd8572 0x15de2ab85768f9f 0x137a369c4a70da5) (w 0x120c24947d18822 0xc5c1bd47d389c2 0x121c1bc47d586f2 0x1f6627384928faf))) (q (q (w 0xd823edc2010f01 0xd7a17ac35f05ea 0x154147478b8f16 0x1f76100826100ab) (w 0x1b623efc1f70521 0x139424947e18572 0x12c1bc47e38906 0xbdc22547e586ea)) (q (w 0x121c1a087e48fcf 0x1fae293854a8fd3 0x1e06078878102ae 0xddc189834705bd) (w 0x121c16886d906f6 0xdea3f6c0410092 0x1d9c16847ef8092 0x125611e84948fe3))))) (q (q (q (q (w 0x136626c873709b9 0xf0a39bc1890e09 0x11a43d647f38682 0x1fd606b86d48f5b) (w 0x1fde1c7838706bd 0x1c8a3fcc2bd059d 0x1c8e15e8411032a 0x1fee16081950e8d)) (q (w 0xb2a3fec32d0819 0x12423ffc32d0536 0xa7c1b248018b66 0x292402c0dd1007) (w 0x414065820d0692 0xdf435a82de814b 0x201e1a2835e8d6b 0x1ad2149c6b70525))) (q (q (w 0x17c08382bb0ffe 0x1ffe0ea844c8d6f 0x1082404c3450f89 0xf9c36f480b8822) (w 0x203e03482ca901b 0x1132408c25f0ddd 0x98425b444d83a6 0x20561a486aa9027)) (q (w 0x121c12b87ed0869 0x1a7426747ed8572 0x205e20887ec8d3b 0x108a40cc29f0591) (w 0xad4168481b82ce 0x17c18982ca903b 0xff240fc10706ee 0x374367482187b2)))) (q (q (q (w 0x209614f87a29047 0x1072413c34706f1 0x11ec3e5c4210f96 0x20ae12f828e9053) (w 0x4a2404c0cd1011 0x5e4210482d80be 0x374114482f8822 0x5160a2828e9063)) (q (w 0xaa20e7c1cf02f9 0x20ce164855705ee 0xcba41ac6770469 0x12341bb83790582) (w 0x20de0f08464865f 0x20e60bb820b0449 0x10ba3d4c3370f51 0xdfc16b483b8912))) (q (q (w 0x12343c4483d85da 0xb6016817c8f13 0x20fe20f841d039a 0x210605880c104f1) (w 0x13fa421c39d04e5 0x2032422c34501a2 0xb7a406c3ad068e 0x8ca196c329065a)) (q (w 0x199c07c88478cee 0x92c0e148498cca 0x212e26084bd03a6 0x2ec2f883c70c2d) (w 0x874108484d8166 0xd1c3b9421d8132 0x9ac37947738916 0xedc35846f3893a)))))) (q (q (q (q (q (w 0x12da427c47b0d63 0x16fc13482150392 0xf41b742698cda 0x16ac2a68665046a) (w 0x1b92428c1030b6a 0x1e1c08c485387ae 0x215602887878922 0x2006089851f1001)) (q (w 0x16823a3c2b90e8d 0x1abc1b645a18a9e 0x215e1a087c48d5f 0x20c242cc6d10995) (w 0x1a0a418c49908e6 0xa7c1b14683873a 0x65415e843486c7 0x217617982d290b7))) (q (q (w 0xb2242fc2f30839 0x218614a82ab0642 0x48a431c6cb0429 0xb941d4486580de) (w 0x12742e284b48753 0x21a615582ce90cf 0x2052435c3ed081d 0xd043454815820a)) (q (w 0xbf617e87fe8d17 0x1ec23ebc3410fad 0x8f441847b1890a 0x1a0627186808fff) (w 0xf4239fc48b0e7d 0x9ac1fd43d1891a 0xfcc16e83f687f7 0x10cc237843687e7)))) (q (q (q (w 0xb9e1d282e687ef 0x10ce167802b0345 0xb5a21bc061001d 0x1af2418c3950736) (w 0x199441a486d89c6 0x1ab42ea48358cce 0x1ab6234846b096a 0x21be0838105001d)) (q (w 0x39e006800901cd 0x157c16b839906a5 0x15ec1a9487184f2 0x15ee33686a5074a) (w 0x21ce27885130185 0x21d608280cb0249 0x12023abc3dd0ead 0x1b9226ac4d509a6))) (q (q (w 0x40c439487787c6 0x1242439c0f901fa 0x1341bb45af8b5e 0x10c1bb48798092) (w 0xae4302487b807e 0xf7c1b64605891a 0x1eb426543df81e6 0x15a62b482b08f5b)) (q (w 0x21f62c684470979 0xb9620082e507f9 0x1bba43fc2a1059d 0x9e2440c3dd0e7a) (w 0x2bc0ab8159006e 0x562441c0bd0282 0x21040998157006e 0x162444183a90162))))) (q (q (q (q (w 0xc1416b85110a46 0x14941fe840105ca 0xa3c2ac85950aa6 0x128c26684a51102) (w 0xde1ee84cf0ca6 0xdc099c57f0b99 0x5c427e852a806f 0x114c42c871682af)) (q (w 0x74c0a941598316 0x17041fb417183aa 0x21e443d804e8317 0x640ab404f820e) (w 0x9ea0abc215042e 0x15ba0e9c1bd0382 0x1f1a0eac3d5079e 0x36c1b242d784be))) (q (q (w 0x7c16543a98542 0x8ca1e7c2a106ca 0xac2229c20101f2 0x4aa252c56f0a9e) (w 0x1c5a288c129012a 0xf8430645238312 0xfda1f0c4cb0ca6 0x3e41b845258556)) (q (w 0x153e13c85688a57 0x156611a846b0f4d 0xb620f802d0839 0x6622b4c0fd06d9) (w 0x4043c7457f8092 0x25c007458987ae 0x1ee41b8402b8056 0x94c149409787ae)))) (q (q (q (w 0x1706064800e8527 0x1e3e0ae812301a6 0x16d42d5854d060d 0x3e43bb87a6860f) (w 0x16ac33285b50a9a 0x95412e85368eef 0x1144420883c8f8f 0x85c2598585031a)) (q (w 0x19b438b84cb099a 0x155433386870b7e 0x1274100828d0aa6 0xe64258418d84c2) (w 0x11cc11244cd893e 0x1fbe02687ee88e7 0x133a373c6e708a5 0x3e43dc86770aea))) (q (q (w 0x10a4382483d87ae 0xf5c3dc80970cee 0xd4a04bc0f9107a 0x19dc2ba4705866e) (w 0x19de0b682148aeb 0x1032295c3d70a55 0x61c27b440d8662 0x3dc13c483d8a66)) (q (w 0x96c25940ef81de 0xa5436e425b8942 0xd401985589083 0x6ec296455981f2) (w 0xcdc2bd418f831e 0x14b60c182368377 0x211a182c3050d81 0x1c5a2bdc3d90202))))))) (q (q (q (q (q (q (w 0x6ba0cfc28d033e 0x30427b41818302 0x21660818278908f 0xdba43cc4e30e11) (w 0x3be0778279055e 0xabe1cc849f0b5d 0x45a24fc0170abd 0x5bc10d4881806a)) (q (w 0x138c369416f84ba 0x17642f185d10bc2 0xe642b746d38ba6 0xba42af456f874a) (w 0x73a441c35506ae 0x9741464025804a 0x3f607e876a839f 0x21423b5c44702f9))) (q (q (w 0x5dc3cc48518402 0x1104380822a8f33 0x1c06210842308fa 0x852442c073005d) (w 0x97429a488788d2 0x57c2be453584aa 0x221e44384b49113 0x222e2ee80bb0c11)) (q (w 0x1c9c2e880bf0ba5 0x1d403b844a8e4f 0x15f203ac1530986 0x5dc40540778472) (w 0xb3617982cc911b 0x17da441c01d1105 0x1484338488f873e 0x406148918b6a)))) (q (q (q (w 0x30e34384ca8003 0xba444c0d51111 0x178a017c42305fa 0x1762449c5f7016a) (w 0x1a6244ac5ed016a 0x5d439c469989c2 0x1c7439c81c2912f 0x6d40ef826f1072)) (q (w 0x5dc037871d8362 0x354136822c8e73 0x1c760bb871c9073 0x70a44cc03d0a9d) (w 0x89c116820b02e6 0x107c14d844c82e7 0xebc1df82de8417 0x11362ac8114875f))) (q (q (w 0x1c02131c263022d 0x192a380c353052a 0xfda34fc6310d3e 0x8fc2cf489b889e) (w 0x227e2378420913b 0x195411a83091131 0x66a450c33706de 0x60c11a419b83be)) (q (w 0x228e155889a83bf 0x70e0fe81fb0385 0x7f61d683bd05bd 0x1a9437088830435) (w 0xc6c38448838b7e 0x108226dc4a709b6 0x1082384c41d0ed6 0x10d23b5c2a302f6))))) (q (q (q (q (w 0x1d342ff48a58092 0x20be151882e914f 0x3e424886e90ca9 0x22a644884908dd3) (w 0x18ba38ac29b0e29 0x1a8c29148ab8876 0x1cf2291c20105ae 0x1bfc14785c78b8e)) (q (w 0x26004817c915b 0x1d2a451c1831145 0x13f429a446388c6 0x11141e484bc8e97) (w 0x22c6179858c915f 0x9ea231c4db08c5 0x22c425e44db8496 0xb5e10082d6897b))) (q (q (w 0x1cca458c8490a31 0x171c377473381a6 0x28c1c7834c8b8f 0xd3611c88888147) (w 0x1ce219ec33d07bd 0xe9c356438f8472 0x9d613a887087bf 0xf1c113847f06bd)) (q (w 0x127a356c27701c2 0x139c38f449f806a 0x21c611e859e8e73 0x1a24444c7d30c95) (w 0x22d627386309167 0x191a22bc5a108ad 0x171c14745a19166 0xaf40cb81308b8f)))) (q (q (q (w 0x15e02b8262832f 0x53a131c0e90d35 0x226411b438d871a 0xcdc05c80f90f4e) (w 0xa8c21b469b81fa 0x10de3cc85a90e3a 0x17fa0b9c26f02e5 0x228c267426f887a)) (q (w 0x19941eb8713060e 0x1b8a183c5ab0d0e 0xaac2a684350306 0x40424887a90b6a) (w 0x104432585a98912 0x1c76453826f0c7e 0x16823ccc2bd001d 0x191238ec6890e3a))) (q (q (w 0x153a44cc63d0872 0x1e9c08b83d50ab2 0x2b405c86e901f2 0x16d4290854d066e) (w 0x22ce24885ab0cca 0x22cc17184390abd 0x1e9c08b8403006a 0x16d429080ad01f2)) (q (w 0x16cc2ca85ab0cca 0x1a941aa83530036 0xb8e19b84910b5a 0x1772459c75d0c71) (w 0x22de2d088a99152 0x1ba43d383090d35 0x16ac2a686650d37 0x177445b84910b6a)))))) (q (q (q (q (q (w 0x16844598425066e 0x1ea414a8868916f 0x22dc03781010dba 0x15ca434c71d0b42) (w 0x80424885b50a9a 0x168445dc6091173 0xaac08087a8917b 0x64c0d981e10316)) (q (w 0x8e40b981bd0382 0x1bc43480a7117a 0x1c742d088b3116e 0x16d42a6857a8317) (w 0x21a624885ab0cca 0x55e0dc825502ad 0x22f42d088411119 0x177245bc71d0316))) (q (q (w 0xe3c2ee48bf80de 0x22f40c5871d1122 0x224a460c5a10922 0x11e413b8895060e) (w 0xe4c0bb848f09da 0xcdc2d686a506a6 0x29c248888d052a 0x168438e88bd0316)) (q (w 0x62c20885a91182 0x8e421b43078b42 0x23040538307086f 0xc1e0c588bd0e3a) (w 0x2b405c80ef1061 0x18fc2ee82ad05c6 0x10dc077c3370c62 0xc1c24885ab0cca)))) (q (q (q (w 0x22f42d088c1014e 0x1a6a156c71d0316 0x16ac3328425066e 0x22dc24885b50a9a) (w 0x51436942e38b42 0x1a241fc8213095e 0x156c352835305c6 0xcdc24885b50b5a)) (q (w 0x223414a82ad0b42 0x1c740c588bd116e 0x22f40c5871d071e 0x9dc39a8234855b) (w 0x2d43d385f1084e 0xcdc31f85dd01f2 0x19942da854d02ee 0x230405384910b56))) (q (q (w 0xab438e818b117a 0x62c38e838f0b42 0xa43c840b5917a 0x104414f84df0e12) (w 0x33c1a286d48317 0xb8e3288112855b 0xa9c33d802906c9 0x6060de8180860f)) (q (w 0x10de20881790cf5 0x1dda23cc0f90f5d 0x1eb4248844f0a4a 0x199c29680f90d0e) (w 0x228c357452581f2 0x114a295c52b106a 0x114e33885190cce 0x3e433286870a55))))) (q (q (q (q (w 0x114c304452b87ae 0x174c45c85de88a7 0x114e22985dc8b43 0x168e1dc88030b45) (w 0x1b541b285970cf9 0xa9416f4597878e 0x16a601a854e854b 0x21da2efc34305bd)) (q (w 0x15342e6854b0a02 0x1c6a328c0f90cfe 0xaf42a8467d87ae 0x154616882d306be) (w 0x11ec1a28703001d 0x15441af83650046 0x90424c4551890a 0x1ee436886e48d13))) (q (q (w 0x182234dc3d70cfe 0x138c2d146518ca2 0x165a2d1c5f70bda 0x165e27183c71006) (w 0x192a2fbc3350da9 0x15343ed45978b2e 0x165c31984910b6a 0x29c32880b30b46)) (q (w 0x165e05a861708a6 0x16a22d1c0b30be1 0x16a61b6836f07aa 0x148421281170bee) (w 0x12442d586650b6a 0x2ac05b80a701f2 0x191c22985970b46 0x14ba055c0b50c2e)))) (q (q (q (w 0x100417280350602 0x197c19e8821022e 0x16541b3875701e6 0x15ca01ac51f0a02) (w 0x18d410080350a96 0x1ce405b8651095e 0x2ac35084530156 0x312055c609006b)) (q (w 0x15a205bc4f10a26 0x2ac2d040c5867e 0x174c080869a81e7 0x178c07987390bb2) (w 0x3ce07986a10156 0x15219ec7590bfd 0xb7a19fc20104be 0x1e32177c2ef062a))) (q (q (w 0xa2c33b44538a6e 0x1406066835e8517 0x144e1d8834306b9 0x15ea059c0b309e5) (w 0x1e02279c6670cca 0x1cba048c2090122 0x97c0594537837a 0x77c21a40b38402)) (q (w 0x15a604a80e483bf 0x16322b9c8b10ce1 0xe84201457b8786 0x16360f782908743) (w 0x40433a85750dc9 0xc2c22b82b08aeb 0x8c4389842903ba 0x40c32c84cf0e7a))))))))) (q (q (q (q (q (q (q (q (w 0x2082081c3d710a6 0xac627981dd8b1e 0x199c33286870205 0x94c2dc41038f76) (w 0x9bc3e0863e8617 0x130422283b105be 0x40c32584a70d66 0x40e318830b114e)) (q (w 0x1c22062c0c510b1 0xc2e14f88050752 0xea43d288051051 0x16cc2ca83fd0726) (w 0xec64538491053e 0x177c240821f06c5 0x1c5420e87bf0972 0x104424487d101e6))) (q (q (w 0x13b431f829f094e 0x40c24783b104de 0x87e1ec88a707f2 0xec608788bf0ae1) (w 0x77e155836903bd 0x1c52195c32b1039 0xe5c297436988f6 0xff417283710602)) (q (w 0xc941d043018802 0x143402c830103aa 0x4c05484f709ea 0x184035800e80b3) (w 0x124419087828153 0x10942ee88b30762 0xc0607985da83ab 0x202414f8799059d)))) (q (q (q (w 0x752192c43700de 0x14020eac21f07b2 0xb4415e800f068a 0xc841c9806f0752) (w 0x165410f840107fa 0x18fc1ec84910b66 0x181a0eac1d50602 0xcd43d3430188f2)) (q (w 0xf1c21380a706c6 0x19942f882350226 0x16ac059854d0a42 0x124407c82010b6a) (w 0xc0421c86090c72 0x2ae0ea810f0156 0x156402c80fd000d 0x19942ca81170026))) (q (q (w 0x16ac2d9854d0a42 0x3e440084910b6a 0x6cc0fd816480b3 0x15f435681730326) (w 0x2ce06e823900de 0x22cc05980590bb9 0x6741fc80b5095e 0xdc202cc213043e)) (q (w 0x2ce3328835084e 0x163c089870d07f9 0xf6407c80b30a32 0xe3c2ee847b053e) (w 0x18fc10f817709be 0x1640bb87d100b2 0xf0a02cc0ab043e 0xb3c18882df06d2))))) (q (q (q (q (w 0xa7c03783b10a26 0xc940bb80f28157 0x9bc31f40b38fa2 0x5ce071800e82cb) (w 0x18c20eac1610819 0x80c0ab405980b2 0x2a419682d282af 0xa7c3d28513068a)) (q (w 0x59445980590772 0x11ec238885a8153 0x436086856703f7 0x20dc1278223035d) (w 0xb441fb83290d02 0xaf40ca806103f6 0x43406880e3001e 0x80440885f083f7))) (q (q (w 0x43405380d70c12 0x16405480f3114e 0x4340fd88a6821b 0x20fa086c0a900b2) (w 0x23c05b41fb8976 0xc2c25c8102811f 0xa7c20e80f30316 0x43405480b30822)) (q (w 0xcb415e82c88207 0x1e7c28980d1001e 0x40c0bd80590772 0xa7c20e80b3088e) (w 0x2a408684110fa2 0x2a612f853c80b3 0x2ce0fc84fb0a71 0x3e404b87b908cd)))) (q (q (q (w 0x94c01b409787ae 0x43612f80368207 0xdd20c5c3e30ae9 0x9842d241f987da) (w 0x8f611e8608843f 0x1c5c127c1851079 0x11042d843018942 0x13c407f82368617)) (q (w 0x110c124859b049e 0x16c425a82ed0282 0x199c05780bd0602 0x5a40b6882b0aa6) (w 0x80437782010a7a 0xc0641585550cda 0x1bfc1248169049d 0x5040a285530a7a))) (q (q (w 0x160405e80af0402 0x139432586ef093a 0x17c432486310402 0x8fc2ff823d0ad6) (w 0x17fc18085f0815f 0x8f4396856b047e 0x2bc1fc84eb098e 0x10bc0268198815f)) (q (w 0x11bc38540bd8862 0x5a6271873e8283 0x2741268149026d 0x1e9425e409d8982) (w 0x9261a183ad0952 0x13040a4880d0c49 0xcc40b180b50952 0x5261d6840f0816)))))) (q (q (q (q (q (w 0x51c13d8221024d 0x12f443e824d0842 0x11bc16182c70982 0x203404e837906ee) (w 0x102c25482db068e 0x18941d6840f02be 0x103a04ec0b50292 0x51e205833102c6)) (q (w 0xeb420582490c2d 0x814441409d813a 0xacc1ba414988d6 0x122c436420587d6) (w 0x9261f3809c8443 0xfd20fcc48b03f1 0x93e1bb837b0712 0x2e408c801706b1))) (q (q (w 0x164435285990a42 0x45c00981128233 0x56c3f586e28027 0x21e2018c0310066) (w 0x13b20adc48b07da 0x9ee26284c3094e 0x1e12161c4850ebd 0xb1e2ae84910f56)) (q (w 0x45c10380330a85 0xb1c11982370026 0x16d42a6876d0a42 0xc2c21140338922) (w 0x86c10b816708d2 0x984431420784c2 0x8de1f887748467 0xb1e100816d0a7d)))) (q (q (q (w 0x1ff2110c3ed0441 0x21941214301877e 0x2c44234125824a 0xc961dd83648617) (w 0x13f219ac48d0d4d 0x11921acc0ad0172 0xd8e21a842f03ce 0x16ba1b4c48504ad)) (q (w 0xfac3f2437188d2 0xe3e1f387e48713 0x1c2a04ec4e30139 0xe86164839790be) (w 0xd8212cc2590521 0xad42bb43c381b6 0x16fc336888687af 0x10361d1872c87c7))) (q (q (w 0xdec1c183170549 0xc5e2468341065e 0x1234217831b06e9 0x95e4528256881f) (w 0x10a624682bf0c05 0x1292218c3450d2d 0x80411944458612 0x53c13e81528467)) (q (w 0x9f61f38826829f 0x16b4284866d040d 0xa841e142078b6a 0x111e1d9835e8787) (w 0xd7a192c0d70649 0x1d8222bc34501a2 0x1e5c095835f0046 0x8e0af83bb064a))))) (q (q (q (q (w 0xc9616c82dd0795 0xd8c16c831507ad 0x1b4437143d7885e 0xb6c1df807888cf) (w 0xefe11e859e80f3 0xffa23cc0d30245 0x21240ee44a18a92 0xde41c5848083bb)) (q (w 0x12021bcc0950132 0xd841c28317013e 0x12341a0837906be 0xb8c201409f8822) (w 0xc5e15f840e85c7 0xc5418880890cc5 0xe2e00d85608113 0xae420881e70869))) (q (q (w 0x103e22f8465091a 0x5a222fc05f0595 0xb043e4416987da 0x21bc06d868a896b) (w 0x1f5c04a800e81b7 0xac1c844bb8fd2 0x12ac26c402b86ba 0x13160e38032897b)) (q (w 0x137442581e90d79 0x12ec36744d9894e 0x225a25dc3410f6a 0x8fc2f044dd8822) (w 0xb1440544ed8c02 0x10440d581ad086a 0xd2408442c5890a 0x122c1f683750e82)))) (q (q (q (w 0xa061a5828089e3 0x3a256c34b0959 0x5ec00744f58cf6 0xd1c2eb417b89ea) (w 0x17e405a85fa89eb 0x10b405f83de89ef 0xf7e24385ba817f 0x1cca04ec3e90139)) (q (w 0x1214217442d82ba 0xe3e1a3838e89f7 0x1e2044c3f10111 0x9ac05f40798016) (w 0x15e0fb8056817f 0xf5a0eec3d903b9 0x20bc00741f7890a 0x127c3d443d78e46))) (q (q (w 0xba42da8521022a 0x12442d686a506aa 0x158208ac6dd066e 0x45432a80030612) (w 0x12442d586650f52 0x81e42082068007 0x45224fc4910176 0x7fc1048227014e)) (q (w 0x122422d81df04da 0x1494155864b1076 0x91c07c86e90f4e 0x170c2f8849f0c12) (w 0x16d42a68337021e 0x16ac33285ad0d4a 0x2d4324848f0922 0x229c0b28411082a))))))) (q (q (q (q (q (q (w 0x14540028000822b 0xe9c1cc856f094a 0xe8414a8353074a 0x1ea432a82ab0612) (w 0x16b43528337016a 0x624885ab0cca 0x2002c2eb0abd 0x2d4324826f0202)) (q (w 0x5944538411022a 0xaac1e6836a8003 0x1c2c1d0815f0602 0x1b742ea82950be2) (w 0x16b435283370002 0x192424885ab0cca 0x229c0b28411016a 0x1242000c1150bba))) (q (q (w 0x110440d41df840e 0xa541a8881307c6 0x54a0ffc2610cda 0x54e012814f039a) (w 0x107c17e8171029d 0x7fc1a9839302a6 0x17c40af81df014e 0x1774000821307f6)) (q (w 0x5943248411022a 0x16b43528337114e 0x22ea000c0b50922 0x1da08ac001069a) (w 0xfec2de8609014e 0x1a9419b85f10c92 0x405a84910b5a 0x4041b74077822a)))) (q (q (q (w 0xd4c14a82cf0556 0x16b43528337074e 0x1bc24885ab0cca 0x57c2f841158002) (w 0x53c08a8648829f 0x192203bc0b500ee 0x3dc0014115816a 0x1b7417484190292)) (q (w 0x1414157821b042e 0x14242ee82610176 0x45424885ad0b6a 0x1dc45440f780ee) (w 0x2b4440854e8293 0x195418481490172 0x22cc21280f90f52 0x19942da85210bba))) (q (q (w 0x52603b84910b56 0xe9413a803d0dc5 0x2e405687010612 0x16d42a68337014e) (w 0x10542d6866d0d4a 0x16ac33286550f52 0xa01ec1770922 0x1b741aa838105d2)) (q (w 0xcdc32a8609007a 0x16ac33285ad0d4a 0x3dc00081150922 0x607c8149082a) (w 0x600080770bb9 0xe1a9838b06a9 0xabc26681cb0671 0x1a9419b82d50732))))) (q (q (q (q (w 0xf624885ad0cda 0x16b2019c2650065 0x105c19c407784e6 0x1a941cc84cd007a) (w 0xf624885ad0cda 0x1a3a07bc1330d71 0xa8c210414984d6 0x54e083800e829f)) (q (w 0x10441b282fb0e15 0x4ce09984ca82e3 0xdb20e5c0cf100d 0x77e07c87a7088a) (w 0x16e2103c4271141 0x9c43e7420984c2 0x91e0d582d0842f 0x186a132c3410d61))) (q (q (w 0x1a423c426d8e62 0x9c61dd87bc84df 0x9d61a183ab0f49 0x67e2a6855b033d) (w 0x20b2157c48309d5 0xd2434242d5820e 0xadc16842e9820a 0xbf606b812a856f)) (q (w 0xb240d682f30845 0x1e3a0d6c29b0db2 0x1c12180c2bb00da 0x2842404339873a) (w 0x3c401940a18146 0xb7425e4033851e 0x10040e383048147 0x76c251876505ca)))) (q (q (q (w 0x1a1c2ca828f0a2e 0x16d42d585b30ab6 0x156c01941db8aba 0xb7a019c4910b6a) (w 0x186a172c38f0712 0x3fc05b4305873e 0x1bbc02a801901f6 0x198205bc2010a7e)) (q (w 0x67c387434d8d96 0xa43e5419f8a12 0xd4614f87c509be 0x1641aac0b50c2d) (w 0xfbc09a86c486d7 0x1b4432941358956 0xbac2b143818fb6 0xe2618586be85d7))) (q (q (w 0x205415c845f001d 0x122c1f788268717 0xb5616a800e871f 0xdc2144c28910ea) (w 0x5260a4826b0746 0x5221b8c36b0c91 0xc7a0a4c4910d92 0x18721fdc2b307d6)) (q (w 0x86a20cc62b0002 0xe8c2f441c98392 0x7c0074427873a 0x88c0b8879a803f) (w 0x5c62cf87d1053e 0xb623281bd0059 0x1e6a222c4ad05bd 0xc1c38382a705f6)))))) (q (q (q (q (q (w 0xa8c1d042a78822 0x1ec217dc4110572 0x1cac30b43078696 0x187a1d0c5dd0c92) (w 0x187a079c0f309ce 0x127410f445b816a 0xdec08f851c843f 0x1fb415c847b06ea)) (q (w 0x11ec12b445f890a 0xafc1f5842906ee 0x11e6109824084af 0x12062f480b50bd5) (w 0x1822244c3c70d9d 0x11ec355449f8072 0x147c22681de8947 0xe941cc86670cca))) (q (q (w 0x1984282853b0a82 0x98419b80f90176 0x1fc20efc0b50c92 0x4c41b481e70082) (w 0x80439041e78822 0x2d43418648889b 0xc8441984c2894b 0x3c408844ab8726)) (q (w 0x834068822a895b 0xd9407182408457 0x98437340e38752 0x84c01a8649097b) (w 0x13cc28c44cd821e 0x1334349860889bf 0x141617782d08a03 0x2da286c2cf07ee)))) (q (q (q (w 0x1b4433f40b784c2 0xdec1e680e9099e 0x192a28ac44f06ea 0x14541fb451d8fc6) (w 0x177228ac4850572 0x11ec28a4525913a 0x116e22d86108a5f 0x121405e860b03cd)) (q (w 0xa2c22140bd8822 0x15b42ce81b703de 0xdfc176830d0a62 0x6de25986530996) (w 0x16120f7c5bb0c11 0x67c2e285cd036e 0x14741308201093a 0x18c439c8649084a))) (q (q (w 0xcba0dbc5250bfe 0x6dc0f7415382a6 0x1f320dbc5dd090a 0x14942cf845f00da) (w 0xcba145c1b707f2 0xdea0a9c153020a 0xae43f0847b023e 0x111a08fc4850fda)) (q (w 0x1c0c3a942ed8686 0xcbe43885dc861b 0x177408087dd077d 0xcbc304437f8c4a) (w 0xfdc074852c865f 0x128c3f643bf86f6 0x11041ce84b68887 0x155420f86170cda))))) (q (q (q (q (w 0x54c1478167054e 0x135c10082610a7e 0x1c7c1ef84eb0c12 0x12bc1fc84110042) (w 0xa9e1bf85dd036e 0xb1c1efc3df0c11 0x17742ff82a70c72 0x1922153c37f0a4a)) (q (w 0xb2163c2a70fa6 0xb620884850b76 0xc6416f871509d5 0x1044010871f03ce) (w 0x18e40db83f90a4a 0xd0c1a8437f858e 0xfe41f986de86a3 0xb425c84a90142))) (q (q (w 0xd44324871f05ba 0x12141bf84110b76 0x14942ee82c7054e 0xfce0db86390042) (w 0x940a880a90901 0x3c0a7802902ce 0x28425c83f30696 0x1924254802d03f6)) (q (w 0xaf4304820106a2 0x121438f81e70b76 0x177416382a70a4a 0x84208837f05ba) (w 0x18e440b81b70c72 0x138426c40258a4a 0x11dc0ae80748053 0x1fd406b875904a6)))) (q (q (q (w 0x17c42c48037078e 0x6dc2ff816d0152 0x138432584150a4a 0x16ec30482010e3e) (w 0xb601284850bba 0xb431280db0885 0xa9c32485250bba 0x36e1538648805b)) (q (w 0x3a410a86a30cfd 0x1b403a812304a6 0xed4254820102ba 0x53e1aa862480eb) (w 0xb40db83f908be 0x149424284990482 0xb7a0a8c0db0426 0x105403a814f023e))) (q (q (w 0x1b41958025005a 0x36c24c824102a2 0x1d61098525090a 0x47421982bd0f1d) (w 0xed41c6414f80da 0x68c16f802706ea 0xae408f828b08f6 0x1d40b684f70fda)) (q (w 0x9420a815d029e 0x544036832b005a 0x121406d84990482 0x1792013c2130a4a) (w 0x192c29281b7021a 0xb601380db0fa6 0xb40b680a90be1 0xcbc0128201004e)))))))) (q (q (q (q (q (q (q (w 0x9e01c8630804b 0xd9c38f84e7004a 0x1002016c693102e 0x17f42a483fd0956) (w 0x1c7c2738277005a 0x11d440b87d30c96 0xdd41e6844301d2 0xae434987ed08f6)) (q (w 0x164c2f2402d890a 0xb401385fd0bf2 0xae423d8375079a 0x941b388170fda) (w 0x1c7c27384850d26 0xc1a013c7d30c96 0xb7c00784a9041a 0x2f438a819708ba))) (q (q (w 0x1a4c20880210ed6 0x139c013845b0fa6 0xd5401c402d8e3e 0x9c27b845b005a) (w 0x1c7c349802509ce 0x1e9c43085ca804f 0x1a94332859906a6 0xe7428d85190a42)) (q (w 0x4fc2e5402d866e 0x1994352858f06a6 0x45c02885a90b06 0x1d1405c80ad005a) (w 0x3e4212839d066e 0x19243128617004a 0x1d63048027005b 0x155a054c1e70585)))) (q (q (q (w 0x1bec30b40ad865a 0x9c32586250c92 0x2a42bb40bd8c12 0x1d414180bc81b7) (w 0x1f8416f40758e3e 0x192c028877f0ee6 0x163c290830f022e 0x18042fc850f0b32)) (q (w 0xd9c01380250072 0xf3422180e9102e 0x1a4c3f6847b06ea 0x22a013c4850572) (w 0x2f641b846503d6 0x15fc0d481e50115 0xfc03880bd07ee 0x1e8416880db05f2))) (q (q (w 0x95c2038409015a 0x9c31887e30c0a 0xae4221847b06ea 0x9408780750fda) (w 0x121424c871f0d26 0x213c16f40278c12 0x12143f6860504ae 0x173429084ac80eb)) (q (w 0x1041fb844f0992 0x29c15e82d100a2 0x101c22b835f001e 0x22e34683cd080a) (w 0xcc4078833d04fd 0xfdc0c1804105a2 0x3409b81c108ca 0x30c28c40bd857a))))) (q (q (q (q (w 0x38405e40c3893a 0xeac23a835f0722 0x1ac415e82df06c6 0x1f8c32586930116) (w 0x121401387390c92 0x22e01286090e3e 0x3c22b83ab05bd 0x9c34686b10116)) (q (w 0x20c0cc408b8c12 0x4ca041c3f7063e 0x2f624e85f104ce 0x10141dd8083089e) (w 0x43c007807108ae 0x192438f8693004a 0xb443f1864b0e72 0x2f2038c2b50652))) (q (q (w 0x1892041c44f0776 0xd7c053811101f2 0xfdc22780c30106 0xb4402880710082) (w 0x1a340458329056a 0x192c39c8649004a 0x1a4c01380750fc6 0x5cc2a840418c12)) (q (w 0xd1423d8485061a 0xedc15a82de80e3 0xcb4186807106d2 0x1214020847b0686) (w 0x10601386090d26 0x144318865d0c49 0xad416f82f105a6 0x1a4c01283690556)))) (q (q (q (w 0xd6c1a0834308f6 0xaf438182ce80e3 0x11ec1ad807100eb 0x1b0c1b04071890a) (w 0x94087810a8107 0xb7c1c388450117 0xaf40418299001e 0x1c434682b50572)) (q (w 0x1d940e384528107 0x9fc45681d70a2e 0x15340c181990b9a 0xc6c1df864b07ee) (w 0xe0c16f82ff0efe 0x110c03f80e9079a 0x9421280390bf6 0xa6400684850d26))) (q (q (w 0x22a05ec431053e 0x14ac33e408b86ce 0x8ac0de875a8187 0x1e2c1fb814b0332) (w 0x30c32584e108b2 0x22c27f87f705be 0x34414c8631017a 0x1a4c012800d0862)) (q (w 0x20c03883930e3e 0x2f61c982b08117 0xe42fd87ef07a1 0x94270800f02e2) (w 0x1a34242871f0d26 0xfdc28287cc8187 0x1fc3f7803f0706 0xe42fd800f0886)))))) (q (q (q (q (q (w 0x1a4c01280c30152 0x1c405e84850d1a 0x9c020808b0106 0x1c602086310c12) (w 0x12601f80490a19 0x17c2041c2a101c5 0x14ac2cc8403081a 0x38408985190a42)) (q (w 0x22e01280f9014e 0x11ec1a182ef085d 0xe2054c35f06ca 0x1e4a045c0250116) (w 0x1664325840309c2 0x19c428c85210a56 0x14a40a140bd804a 0x133c1ff828f0b9a))) (q (q (w 0xc3c22785490aa6 0x3a41e683f70c96 0x110c03f87ef0186 0x179405e85fb0682) (w 0x88c07087d10116 0x1a4c19080a9014e 0x121422b84990e3e 0x3e426f81108117)) (q (w 0x1a4c01285ff0072 0xb442a88051014e 0x3c318808b1032 0x121424c808308ae) (w 0x115c04187990d26 0x1264013804100e2 0x9e3048693090a 0x66201cc0f1022d)))) (q (q (q (w 0x117409881a70012 0x2601382130632 0x1061da83c905bd 0x226a038c255031d) (w 0x3c26787ef0582 0xd0425d87b5079a 0x1734312864b090a 0x80427082310a9a)) (q (w 0x43c0138213006a 0x1c7c1e382ad004a 0x22e12a86ee8107 0xfdc3b381e10301) (w 0x3c03082bd05a2 0x60c2cf87bd0482 0x84c012810f0106 0x13841e382ad004e))) (q (q (w 0x20e30b84150e3e 0x9c04186f70be1 0x27c1524083804a 0x1fec21b87a3001e) (w 0x167c18b82410ea2 0x3cc31683410822 0x94087871f09ce 0xb7a04fc0270426)) (q (w 0xa7c38a80090a26 0x13742cf84110fa2 0x18e42cf80210482 0x84c012810f013e) (w 0x103c3074009804e 0x43c0138213006a 0x184401087d3004a 0x20c00486130e72))))) (q (q (q (q (w 0xc541238130813f 0x904010809f057e 0x184c2cf87390c22 0xd404180090c1e) (w 0x9408780270426 0x2439880248013 0x1dcc16f4009804e 0x64c16883150ece)) (q (w 0x162c3a381ad058a 0x862cf82b9102e 0x183a01ac0bb0e85 0xe4c0788035099a) (w 0xa7c1a580a10722 0x121438582df052a 0x134c3df80210012 0xf5c208842b09ae))) (q (q (w 0x9c109871f0482 0xd6012810f0b3e 0xd414d885d0f35 0x940878241058a) (w 0x13ac2cf80270426 0x111201ac71f0012 0x179c1174083841e 0xbb407884cd0c52)) (q (w 0x60c26a87730132 0x84c27d843506c6 0x2401280270402 0x2661a5871f090a) (w 0x90404fc5010c49 0x940138213021e 0xae4050c4850932 0xd415480990153)))) (q (q (q (w 0xa02005c2df0016 0x12641ae8361043a 0x187a04cc34b090a 0xb205ec61103be) (w 0x6ac3e6402d8012 0xb405e40c3866a 0x109412080c3005b 0x9c1098025021e)) (q (w 0xb7c041800b0132 0xb2005c4850932 0xb60138025084a 0x13ac01682b90ee5) (w 0x20e38f800905be 0x3a04cc09f0049 0x10d40ca81ab10fe 0x2c12080830152))) (q (q (w 0x9c1098025021e 0x13aa005c4850932 0x2438f800b0f7e 0x1dcc1c0864a8017) (w 0x9c012864905be 0x15dc18983cd0012 0x121401682b906ea 0x26005847b006a)) (q (w 0xfdc16881ab0481 0x84c087831b0626 0xdd424c8025004e 0x145201ac4850572) (w 0x1ed404a800f0fde 0x1dcc1c1864b0d9e 0x1aac1ba803505be 0x11ec01384850572))))))) (q (q (q (q (q (q (w 0x2600580090142 0xa643d182f10f41 0xcd40d587e08017 0x20c26686248107) (w 0x167c0048025004e 0x2400580988107 0xfdc26b83f48133 0xae43f083750356)) (q (w 0x121423d8099005a 0x167c00482db05b2 0x1a22004c0830e3e 0x43c00480270426) (w 0x1982004c485004a 0xd416f402d8dda 0x24302800b0682 0x192c0d5852e8017))) (q (q (w 0x12643f1824103ee 0x84c012810f090a 0x8400581a3004e 0xae40048605015a) (w 0x8ec30440098142 0x863d2857a8017 0x1602012c3bb0395 0xcb415b402784c2)) (q (w 0xd04102403585be 0xfa40514083890e 0x1c5a04cc0090906 0x1a54304409f8a9a) (w 0x198c18c86bc8143 0xa054c48b07e2 0x1a940dd84b1082e 0x8d2001c3370cda)))) (q (q (q (w 0x6c0018469040e 0xce425280fd0f52 0x1a942da854d073a 0x12442d586650b5a) (w 0x2f6159881e8007 0x76a061c6050159 0x38430440db87ba 0x35606a860881c3)) (q (w 0x1822071c26109f1 0x84c10840f3841a 0x42e112860881fb 0x1822088c2290c11) (w 0x3743044113844e 0x45e116860881bb 0x1822072c21301c9 0x34430440cb8196))) (q (q (w 0x36606c860881a3 0x182208fc2390c11 0x84c122413182ee 0x4fe10982428267) (w 0x78a0a1c21302f9 0x1c64304414b8426 0x5463928608829f 0x18220b6c68d0c11)) (q (w 0x29430441718ef6 0x14e0298608814b 0x18220b9c8230c11 0x1b0c30441778ffe) (w 0x39e10980e682fb 0x74a0c0c4730c11 0x84c393418f8426 0x65e109888a8327))))) (q (q (q (q (w 0x18220ccc6bb0c11 0x84c26d41a79072 0x6ae10985688353 0x1822092c2130249) (w 0x10c430441ad88ae 0x5ee0bd8608836f 0x18220ddc2890c11 0x125430441d38456)) (q (w 0xd5c235821883af 0x1b3200ac017002a 0x221200bc0c102d6 0x21ec01a416b81a6) (w 0xb6412483ed09e2 0x88427181690632 0x76e3f1864682d3 0x1f1209cc3870271))) (q (q (w 0x10c0be817b08f6 0x10e0db82c905a6 0xe2a0bdc1510841 0x1efa0efc2b9101e) (w 0xae4246837508f6 0xe8c33786f283c7 0x79e1a0877e83cb 0x22ca0f5c7bd0cf1)) (q (w 0xf9c25d8641104a 0x21ec16841f78c0a 0xf3c1af8095001e 0xdf419483eb0566) (w 0x7dc16f41fb8682 0x7de1a086b103f6 0xb7a0fdc7550f39 0x1ed40d5837d0056)))) (q (q (q (w 0xae132834108da 0x42413e866906f5 0x13a40a3410985ca 0x6fc12687e70986) (w 0x2040b14137826e 0xfec23081bd03c2 0xe4416f832d0276 0xdcc01f8045026e)) (q (w 0x1ed41ae800f0d6a 0x42423684870916 0x7dc21288250682 0xac413404584ca) (w 0x2541be82df07ce 0x114132800d035a 0x3c08386b4801b 0xae13283a9019a))) (q (q (w 0x121c32384251165 0x33c084882503ee 0x9941a0802b001a 0xf82006c34106be) (w 0x22cc323402b893a 0x10a404a8857008b 0xd0416f808306fa 0x20600683b70756)) (q (w 0x1f14165887b003d 0x10a40228341053e 0xcb4334808307d6 0xedc1d5834105be) (w 0x19a2006c081001a 0x162a00fc3ad077a 0x3fc11a4045881e 0x41c0914081830e)))))) (q (q (q (q (q (w 0x7fc421408380be 0x2561ce80e304c2 0x44a067c0db0921 0x35409540db81e6) (w 0x42606b87c481ff 0x44e404865b0ae1 0x140a091c2f10795 0xb7a095c26b0746)) (q (w 0x107416782f30622 0x196c1a1847b053e 0xb7a089c1131012 0x9d41db832d0ef2) (w 0x3c02f87a5053e 0x4de08983c31012 0xb2c3a883830245 0x41c15d80bd06ee))) (q (q (w 0x2140d940bd80be 0x5d403d40858252 0x9440e181af010e 0x28c0428121050e) (w 0xe1423e84ef0296 0x5043858383070e 0x12c02680470666 0xb3c19282f10246)) (q (w 0x123c0b280ab0762 0x17c3fc87c5029e 0xf0c404800f026e 0xa7c08981090f4a) (w 0x193c3ab81e4808f 0x28c31985f30c9a 0xf64354404b8926 0x18cc2f9864d0256)))) (q (q (q (w 0x1894053804b015e 0x1264277804a809b 0xb7c0a08383009a 0x1f140a783110ea2) (w 0x2f402f87f90726 0xf0c404800f026e 0xc84023829f0212 0xb3c08987a505e2)) (q (w 0xf0c404800f00be 0x17c169829f0226 0xf0c14f8809001e 0x1dbc21140478226) (w 0x344007404b8cda 0x10a026c85700a6 0x1ee14f8275065a 0xcfa042c32d0815))) (q (q (w 0x120c01440878202 0x28e130834c8053 0x1c3a04ac0950ef9 0xec33f40ab838a) (w 0x121c3ec403b8e2e 0x210c20d83e2815f 0x19b41ce82611026 0x19541ea8002817b)) (q (w 0x12942d5866510e6 0x45424885ad0d4a 0x138c04e80848007 0x63c260409d87da) (w 0x1302068c4a708c6 0x17d2084c4bf0ee2 0x7e2089c427060a 0x1dc24841218572))))) (q (q (q (q (w 0x4ae0da85fe80ef 0x17fa09bc2f70599 0x3cc08841318262 0x32c06d40f38196) (w 0x36e362837a8197 0x17fa088c3390229 0x35c011405d80ba 0x35e0d885fe8047)) (q (w 0xa3a0a0c815001d 0x23a0a3c58d0f8e 0x663d7803b0032 0x262047c0090c45) (w 0xfc40f1409989ca 0x18e031816a8297 0x45204dc09b06f1 0x4077403d807a))) (q (q (w 0x5605c801481df 0x126c05cc23f0bfd 0x1be03785fe829f 0x17fa033c0670bfd) (w 0x6442ff406180c2 0x5960ca85fe82c7 0x17fa0b5c1790bfd 0x47c2ff406b80d6)) (q (w 0x2e00585fe823f 0x5fa0bac1af0bfd 0x6740a14179833a 0x5fe0ce84788287) (w 0xa3a09fc19d027d 0x61e0788291098a 0x107421081d10285 0x63e05c84988287)))) (q (q (q (w 0xf7c0a18191890e 0x67603782ce832b 0xba0d6c39d1025 0x3a017c16b0546) (w 0x103c18a830d0aae 0xae4246858b0822 0x6c636b87bc835f 0x6c43b983b30269)) (q (w 0x24455413583ce 0x1ac030800e8363 0x46c23f80da8367 0x32c08b810b01b2) (w 0xaec01f879c8197 0x3660058498807f 0x50a06dc0fb0e95 0x37c007410b88f6))) (q (q (w 0x35a06fc489055a 0xdb208dc12b0336 0xd720cdc36f0612 0x422085c29f0216) (w 0x42614285370496 0x13c32d87c3001d 0x7a425381090692 0x7f418e80a90112)) (q (w 0x27400f83ed0442 0x19c007401f82b6 0x156c0c3404f80ba 0x144416a405d8b6a) (w 0x4dc13d40898db6 0xddc1f882df0082 0x1ecc1c786c504a6 0x29c08e80c901a6)))))))))) (q (q (w 0x3a43d74041891e 0x224020848f024a 0x10624885b50a12 0x5d429981670711) (w 0xec0c180fb02ae 0x1c5c0fa81ed0f5e 0x8043b485cf0522 0x16d4284854d0ab6)) (w 0x1040ae863f0922 0x22cc03780950c92 0x142416b85f10eba 0x10631884910b6a)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,123703179010133),(1,299610809278993474451109281796),(2,4021840605965778468868),(3,25389360799403214108672004),(4,2040039),(5,136901613223976),(6,15101255893),(9,153933305790469),(10,102770058244427991996243973),(11,544982287713116165),(12,767559397462270828476291547157),(15,9445881522747592073369),(16,9445872513898734330066),(17,1013427026496037017),(18,123709353599123),(19,69827377725493),(20,1148557009912316124),(21,115457101809198391781441580),(22,46733271146521),(23,9298190418837270208552),(24,423386195406430215),(25,8389599257),(26,1013429776617111687),(27,69825498415157),(28,18790686728),(29,20804182023),(30,66526561099861),(31,1108003720128438407),(32,5172583969057025920521200711671848),(33,1031441426616451124),(34,1144041314314805454),(35,15369674905),(36,1040451373978804359),(37,126038966186406545745215548),(38,1031442526463115316),(39,84122438541352),(41,118211795263540),(42,4026941462),(43,22541666271249),(44,139102516093015),(45,118211459817607),(46,25301032985),(48,9195020328),(49,7231862353554964619397),(50,112713230590085),(51,84121834528808),(53,9195003944),(55,10268778536),(56,252558206088528760762347610118),(58,1108012517094359175),(59,4612231004565539422268),(60,8301958159064376705157),(61,125909182619700),(63,127008492937429),(64,170427658084359),(65,968361891083747463),(66,1153045214564942042),(67,5838905373),(68,7932928701998010933384),(69,32439150198804),(70,7674638256169058181253),(71,136903559790678),(72,51678724399123),(73,129660319644891343849947155),(74,8449171802239359688757),(75,572013784035155993),(76,140204444491995),(77,9076816018191837995155),(79,29058572326),(80,140754199715892),(81,563016479579480089),(82,968358592548855860),(85,1387141674136117293),(86,123709689479301),(87,139104932864215),(89,2140043014223769698320),(90,16979255381),(91,562996136466677784),(92,136901614051368),(94,15385147562959034818613),(95,68725181423645),(97,1040455223410737285),(98,15090976935049859096580),(99,68725986533398),(101,609131486028015905785496412212),(103,8523817057),(104,5192928284428498097129128608366645),(106,86321931657268),(107,828753601908244520),(108,136905706864680),(109,2250741493063126925316),(110,117108257234996),(111,1139528917520195718),(112,117108525670452),(113,563000536660877332),(114,5756068780064155664437),(115,954848892909838389),(117,153933305774099),(119,103371643763938370484084757),(121,828752501658509364),(123,69827377684540),(126,102266595065909),(127,6789122481387425824820),(129,103912372445237),(133,8449599694783843311657),(134,69825498357789),(136,1531277205459083332),(137,1135023664799686749),(138,8322211925),(139,846777896022474804),(140,1589821251701121029),(141,8486331026406911295528),(143,101715093651496),(144,1148544913673740498),(145,9298167940976811319452),(146,9150305720623023947829),(149,828759099466383400),(151,13758505093),(152,125905154768936),(153,136351858229301),(154,1148538315932868765),(156,121508518396059),(157,1013430876867518624),(159,136351857418281),(160,1040449721691324548),(161,8449626707035758698537),(162,175928101806101),(163,224871603150889),(164,4612231007312170688537),(165,140203236450511),(167,140754199715880),(168,1022418281489924148),(169,1040453574142926980),(172,572024229797994543),(177,96218475716648),(178,127004801294376),(180,9408979014756534509720),(181,125905155432488),(182,117112082309172),(183,1387164214124453908),(184,990910129816969268),(185,990910129816936500),(187,1121513416210718772),(188,1026915284114505769),(189,8449491592452016078900),(190,117107988676660),(191,101715026550825),(192,1112492474402897972),(195,21475827737),(197,1040471),(198,4686036001306200940592),(199,136905707692072),(200,136903627317288),(201,702645110458195989),(202,75264081897728151540408452),(203,83568588398613),(204,1112492474402766900),(205,1540278906820091926),(206,108864805740584),(207,238048294379561),(208,113812742217864),(209,1026937276561686660),(211,6789185535630768283700),(212,860291444220592181),(213,5756068781163868618805),(214,14020088505352818696245),(215,1144041314314805394),(216,1121519459296346153),(217,9799016488),(219,117111142899764),(221,968375085693083700),(228,11363685274753373151252),(229,120960574529683),(231,175925417607213),(233,959370085729984564),(234,1013431976714281105),(235,1153058410314539060),(237,17114603640),(238,53332488675353),(239,1040449725382819993),(243,140202162692303),(245,990909026547179654),(247,136905707692084),(248,21475221521),(253,74356870965632472479989895),(258,1108009217821393103),(260,8389599285),(261,9298190461722317791396),(267,9335178530960543432861),(271,69827377856565),(281,68727597342756),(283,140202699579596),(286,136901614051380),(295,76775866352537745550262422),(300,222122824122409),(301,1711436585125765173),(305,680096876221620306),(308,15385147558008279416877),(310,1135023662651842585),(311,720662262310944901),(312,123709353599109),(313,15385147558010427047996),(316,224851335888900),(319,3221536790),(329,12684566576),(338,1031444175731146949),(343,1157563659411448032),(344,6510313559),(369,3579082725447514112020),(371,14021056788617746849869),(372,1148541614467260563),(373,490947339595644932),(374,120410818715796),(378,117112082899092),(381,1135034115060064389),(382,7859141725703172726920),(384,7932996254342885589137),(389,1787975784867209222),(403,405368501919383568),(406,15101280465),(428,1824004580007124998),(437,16979533911),(440,8322490455),(443,122060220711062),(459,1135033015347060932),(464,1135023664531251253),(471,123709890871453),(482,117111746961556),(489,193520556793941),(495,136903627317300),(524,9371959417022582866041),(534,8117414155484079988869),(550,169333179719700),(563,25703407654),(591,8412152194057900466201),(592,4685909895569302224918),(594,1531277205459083284),(602,1040449725516660871),(605,1121518367771648213),(606,68725315641369),(616,127008023117960),(630,9298280511169976664088),(633,27716755543),(634,9335160511064878801074),(638,222652312633348),(641,15385147558008749203476),(643,1585320401457291293),(644,3547445),(645,572025877991931926),(647,1585335794821480533),(654,16711950462),(655,3514649),(656,3547417),(657,463917494420447261),(659,3514655),(665,217707194990636),(666,222105442885678),(674,8389042214),(678,3547447),(685,3547457),(686,991280),(688,3689754181594427990020),(697,51682885181460),(700,141304358969468),(704,69827377725500),(707,2550341640),(714,3514721),(723,56628070391830),(731,3088444),(735,3416373),(736,707149264137011332),(739,572008833749524500),(740,8120606749),(741,1585335794821406800),(770,127008694296791),(774,38387490413869084560539692),(809,210015244755038),(811,4021840617514677665836),(818,3383639),(819,3383607),(820,119861197504711),(821,46732801155094),(822,3416445),(825,208915598639163),(831,20804182038),(835,3383679),(840,1148557009912430812),(844,1148557009912299708),(846,572017632325910608),(847,136901546721376),(850,3416405),(859,1031448024155627655),(860,210015244755031),(864,3320765255823988736044),(866,118210855846020),(867,16711868600),(870,66524010545172),(871,120960709206164),(875,121510330744989),(876,13758939272),(880,15384967400829514850324),(885,3407932),(888,4026966036),(890,3557007380),(892,1261037034399662085),(894,117108257235078),(901,1135033015347019972),(904,17181909207),(907,20804182054),(916,1387155418031357977),(920,5704687641),(923,4686022490507922784297),(925,20804059161),(928,1148541614467629206),(930,3394583760612538630164),(931,127008962699430),(932,153934379556871),(934,15301812265),(935,69826371108912),(940,9664077865),(945,8389599261),(946,210015244501051),(948,170431214927919),(953,140202431144134),(959,140202162667727),(963,66522131365896),(964,127008023158934),(970,7932928701997742358663),(974,1108003720128938134),(977,120960709206212),(986,120960574963845),(987,544986138151632964),(990,120960574529669),(994,125908377288852),(995,224854221955118),(1001,17114833145),(1002,1108003719927685270),(1004,139104933036257),(1007,21475172369),(1009,17114800353),(1017,139102651064525),(1018,1139527817807241369),(1030,1139534415481462938),(1034,127008022667411),(1042,125908847091925),(1048,1837521980522930254),(1062,1139532205316579349),(1064,1697904893777846279),(1066,75324666880020),(1075,1945624866401779772),(1076,8120967255),(1077,9445881507354093740192),(1092,16980582526),(1095,9371648620262064889941),(1096,207263780511764),(1100,1144040764491153529),(1103,135805055565988),(1111,9445872513899338244253),(1113,15436906617),(1114,141304224751712)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2752872,get4 s2752872 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2752872 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x14409581ed0ab9 0x2ec394878702ce 0x142424781330bba 0x10602084910b6a) (w 0xba00fc4e3003d 0x2fc00785f101a6 0x7c45986490d6e 0x7e02082e900de)) (q (w 0x17740b480a30c91 0x7e30b8041003e 0x18c431280950229 0x10600f88b3005f) (w 0x7c02080010c49 0x61c2ee401f8c2e 0x1460af80fe8083 0x4ac06581ed0525))) (q (q (w 0x122c037811f0376 0x177400f88b30262 0x17602e8490813b 0x58c08d409d813a) (w 0x1bc08f81a701ae 0x2a605a86248147 0x199431280ef1121 0x28c24885dd0b56)) (q (w 0x12a051c8b30262 0x124403b85ad052a 0x28c2f883a704ce 0x22cc09880a90c92) (w 0xa00fc09d003e 0xf408884a50036 0x7e00f86168007 0x12e037811f00a1)))) (q (q (q (w 0xa3c01d81c700e1 0xee38b829103b2 0xae40ce82a30281 0xb7a028c74702ca) (w 0x1bc3b9814b0db2 0x1de2ee80718572 0x35c2a681830e2d 0x1b3442a85b502ce)) (q (w 0x4cc03b80bb0922 0x1de00f8071091e 0x304002402f805e 0x4440d688510162) (w 0x188408a8337094a 0x162d6866d0d4a 0x1405e83710c49 0x18c401784910b5a))) (q (q (w 0x124007400580ee 0x4843a080ad0692 0x1894017c6050572 0x1403bc001003e) (w 0x276038801e800b 0x12442da855b0081 0x189204ec09d0147 0x2ee04e80b1822a)) (q (w 0xc05fc2670b6d 0x12442d686a50c4a 0x18c404e80050176 0x153400c400380ee) (w 0x185a002c4910b6a 0x10f431f40038006 0x19fc06d819e8033 0x15340408717030a))))) (q (q (q (q (w 0x124400b85b50402 0x1940a040178006 0xa443ac815d0106 0xae40a5877305be) (w 0x12442da855b01aa 0x5e00180170032 0x54c3b9829d05bd 0xc8415c814b03be)) (q (w 0xe7c2838403079a 0x18c400c80170be2 0xc24885b30b2a 0x12442da855b0082) (w 0xc0178018802f 0x3142b24017802e 0x158414b83d50336 0x1294385801b05c2))) (q (q (w 0x1edc3528665052a 0x124401e85ad0b56 0x1d341ce863f0822 0x2d4318843d087e) (w 0x18940008115066e 0xe30b8003002e 0x5e13482eb0359 0x6e27e835901d5)) (q (w 0x22ca017c261033d 0xf60518003008e 0x52441286d70be1 0xf2020c6491166) (w 0x1132032c00300fe 0x142411980bf000a 0x96a002c4910b6a 0x178203bc1b90cae)))) (q (q (q (w 0xb7c00180710fe6 0x1403283f107de 0x16001834f007a 0x177400180470e99) (w 0x48c0fd4005800a 0xd74070817d0d8a 0x1fcc14c82f5036e 0x122c002803d80a6)) (q (w 0xb7c1f680030682 0x1603283f107de 0xbc41af81eb0355 0xb3c164804900d6) (w 0xa641a082b90f12 0xb7c00187f30082 0x43c03283f107de 0xbec0a14049800a))) (q (q (w 0x143a680410822 0xfbc16f82990fe6 0x124001806507e2 0xc1a0848b007a) (w 0xfc41f782df07da 0x1941f6863100ca 0xf6447861c800b 0x20c2020c10d0bd1)) (q (w 0x22a024c3db028e 0x742b040658406 0x17340ec809e803b 0xf6c22a84cf0e9e) (w 0x86c0b7801c80d7 0x1f1c37585bf0dc2 0xe6c1ca88310d82 0x974059401d80ca)))))) (q (q (q (q (q (w 0x1a742e3874f0646 0x19400e83db08a2 0x147c00a86f8803b 0x152c13c85bf0d4a) (w 0x1ac3b488310a8e 0x19ac00e80ed01ea 0x192c0cb85dd0402 0x1f4c24c80b90c7e)) (q (w 0x5632384870012 0x7633481a105bd 0x6fc0e0844b042d 0xb7c25484f501fa) (w 0xaec20982d10626 0x72c01f87f3104a 0x121c30b84bb01be 0xe4c00a86470012))) (q (q (w 0x34422481a8802b 0xa434c84e1046e 0x1ae24380090d22 0xf2038c39f0be1) (w 0x1c41c9806b0082 0x26a01ec0150c8e 0x2094020c2df0826 0x6ac07287d50fe6)) (q (w 0x1b3c3da81910682 0x24243803d0682 0x561c980150c8e 0x1bc201ec0f100a9) (w 0x4d416f83c5014e 0xd0401b864f0efe 0xe8c13086190be6 0xde00a864d073a)))) (q (q (q (w 0x124c14c823709d5 0x12ec3d18055890e 0xf2035c3f90726 0x1c6130803d8402) (w 0xe7409e807f816e 0x5401b806b0226 0x1ae035826c8103 0x20403584ed0d8d)) (q (w 0x1fa00ac037002a 0x8da01bc39d0746 0x129c01484e1115e 0x1ae004863e8053) (w 0x10ec31c407f8c8e 0x185c1c988250103 0x202041c07f002a 0x19241c9864b0052))) (q (q (w 0x18340f981ce8053 0x17340248765099e 0x1c5c333854d0aa6 0xe6c1ca80290312) (w 0x54041839f0be2 0x5603f8647006e 0xa600a88b50e21 0x192c1e682610b8d)) (q (w 0x1b3c053805507da 0xde32484bb0f46 0x139404c83ed0109 0xde01b86168093) (w 0xda02ac4e510d5 0x18c201bc3930052 0x5fc363407f802a 0x21610087368107))))) (q (q (q (q (w 0x1714360843b00ed 0x5640cf83e503e6 0x12741308085031a 0xe941cc80090c7e) (w 0x1dc02a864a80ef 0xdc1c9808302be 0x15603f80290c92 0x1a1c2df81c90055)) (q (w 0xa3c03285530aaa 0x18fc1308197043e 0xb42f1402b8012 0xae130802b0092) (w 0x2e4016c06f0111 0x1fc02a802b02be 0xdc0148649074a 0xa6402040298726))) (q (q (w 0x6ac07287d5104a 0xd043d186cf0f6a 0xae30b84870012 0xde0c986f50bd9) (w 0xdc24387d90c91 0x1061d385f0806f 0x541c9802b006e 0xa94040402b8052)) (q (w 0x12ec3d183eb07ce 0x18c4004863f0c2e 0x10240278794806f 0x1b3c24b80cd0dfa) (w 0x2e424386170976 0x192201bc631006e 0xdc31880af0082 0x541c980290056)))) (q (q (q (w 0xe7430b40158c8e 0xe7430a40298c92 0xae4061402b8c86 0x1060c48544806f) (w 0x1b3a024c3dd0941 0x219a027c0a7109a 0x122017c261005e 0x1e7416880e90642)) (q (w 0x17c406f82bb00c2 0x121c02786f104be 0x5401386490c8e 0x9c3988616804f) (w 0x9e2ee86310c96 0x9840cb85030dd5 0x343ec86490c2e 0x191c2438015004e))) (q (q (w 0x17740388648804f 0x20c32380270fa6 0xc041bd40278c8e 0x5341c3801c8093) (w 0x3c039812f085a 0x1240828107023a 0x652024c48702ba 0xd1c00e829b025e)) (q (w 0x1b4363804908f6 0x154c3ef85cf0206 0x17c431882310cce 0x148c05782010312) (w 0x11c32586170c92 0x74017864a803b 0x15e200ec19100d6 0x124c00e863f0082))))))) (q (q (q (q (q (q (w 0x9c0c884870012 0x1aa00ac0150c8e 0x191c01381910102 0x2f400b4015802a) (w 0x304130866d04e6 0x8200bc39d01c6 0x76249846d08e2 0x862ed80470c6d)) (q (w 0x72013c5810c95 0x1892017c4e70772 0x1062f88015010e 0xf2024c7bd0215) (w 0x25c325869904a6 0xf1c32480090c7e 0x192402081150c2e 0x191c00a86250c62))) (q (q (w 0x1260248080807b 0x11c40c780470101 0x185c01e85dd0fea 0x104004863f0c92) (w 0x543238625022a 0x139c1e0801c807b 0x191c020803d0c92 0x5431281150c2e)) (q (w 0x126201ec071003b 0x10ec05c814f055e 0x18fc2ee80470c72 0x12bc3238009007a) (w 0x2e4011403d803a 0x13e13080f68047 0x12401184bd0bb9 0xf41dd863f0c4a)))) (q (q (q (w 0x1043238009002a 0x98c0934023803a 0x2e403780e3014e 0x185c19b80290c8e) (w 0x18c41d080150c4a 0xa6011801d095e 0x62400b85470461 0x18c430b80290402)) (q (w 0x7432380090c7e 0x13c31240178046 0x191c28e801d002a 0x2ac1464015802e) (w 0xcb4268401784ba 0x14310401d8c0a 0x1432540238c7a 0x3430b40298c4a))) (q (q (w 0x1060678014807b 0x1892024c05d0029 0x82400a405580b2 0x1ae19d809280cb) (w 0x812024c0490bb9 0x123402281af0692 0x3405681a2808b 0x189431882b90c0a)) (q (w 0x3631f804900de 0x3402480510c49 0x1bc00e400d8c7e 0x156c2a6803a803b) (w 0x5421284910b6a 0x12402388b30077 0x45430b4051802a 0x18c404a889880df))))) (q (q (q (q (w 0x7c30e8419022a 0x13c00a803b00a2 0x183a00fc05100de 0x144324801f0152) (w 0x1fd42f7401f80ca 0x1241a08649008e 0x1704092404f803e 0x54247804904de)) (q (w 0x13f4185806a80a3 0x95429a807d0a66 0x4b40f8828f02aa 0x18c00b880d0b9e) (w 0x16fc293855305be 0x4403c82a302d6 0x3c2a3854b0cce 0x3a4082811d0cfe))) (q (q (w 0xb445986b700a2 0x1241e0815f0276 0x80400a801f0076 0x185c32486310be2) (w 0x540068439009e 0x1724020801f06ce 0xd9c0148065002a 0x122006c015003e)) (q (w 0x33c322401180be 0x93c24680178c5e 0xaec1bb82d10626 0x3400a843d000a) (w 0x7e0088049020e 0x43c1a084b50041 0x3400a843d087e 0x7a010c049020e)))) (q (q (q (w 0x49c01080e702be 0x12408380110252 0x5e00b80148023 0xa8c01180cf0c59) (w 0xd9c00b82b9059e 0x5421e843f000a 0x205400b401f801a 0x140248069001e)) (q (w 0x860068015087a 0x8400b801f0281 0x4fc008843d000a 0x1240068015091e) (w 0x7e01b8140802f 0x7c00680190029 0x4fc0088049002e 0x18940068015091e))) (q (q (w 0x19400a864906d6 0xaec03082ce801b 0x154006829f009a 0x104403a40118c92) (w 0x18fc14f804d091a 0x1894008800d087a 0x362008c64900b2 0xfc1674015801a)) (q (w 0x121c14f804d0576 0x443234017801a 0x5200cc0170023 0x11c2ee401f8906) (w 0x2404b863e8043 0x1894010802f0c62 0x222432480110032 0x1ea008c0110c92)))))) (q (q (q (q (q (w 0x1740104019801a 0xbe01e8624805b 0x189400b802d0c8d 0x29c1c982e2802f) (w 0xe5c23d87c506ba 0x12bc14f80430642 0x8407c800d0022 0x643184011802e)) (q (w 0x19c08d40118022 0x41c1bd4017801e 0x192a00cc00f0d8a 0x191c0088003019e) (w 0x1a9433682e68043 0x1cec1e98547064e 0x19cc12c402d8b96 0x148433687490036))) (q (q (w 0x16642c881190ab6 0x18941ef85dc8037 0x340088617022a 0x120c0f740378042) (w 0xfe42ee80a109d6 0x3401b84af0042 0x3c402b802c806f 0x6c28785cb0606)) (q (w 0x69413f401b873a 0x2c0c480f10b0e 0x1894004863f0d8e 0x340088617022a) (w 0x544105817a805b 0xcdc3a280a7022e 0x2c363862501f2 0x3400886170262)))) (q (q (q (w 0xec0c4801a8077 0x18fc01684af073a 0xdc00886170012 0x4430b401b8042) (w 0xb600680e08043 0x5b201bc00d03dd 0x34003403b801a 0xf6006849e800f)) (q (w 0x29201fc00d02e1 0x340294041801a 0x11e00681728087 0x602024c00d02ed) (w 0x340cc404d801a 0x14600683de809f 0x75a029c00d03a5 0x3411e4055801a))) (q (q (w 0x17e00680dc80af 0x4c2005c00d0015 0x3408f4061801a 0x19600680f280c7) (w 0x5a006c00d0095 0x18403180650d6e 0x189431885dd002f 0x8408a84250036)) (q (w 0x10f405786468097 0x6c02586310c4a 0x12e01081150c92 0x5a032c4670d71) (w 0x5e00d8631084a 0x11bc026820b113d 0xde0318061006e 0x191c00080170c49))))) (q (q (q (q (w 0x12c2578021006e 0x5e2ee801b0c62 0x17c41d38267004d 0x1440328624804f) (w 0x10f432380570d3e 0x12c2ee80170312 0x6c31840178036 0x402286248037)) (q (w 0x18fc00486470006 0x4401080170036 0x8600586c6802f 0xeba01bc05d002d) (w 0xf341a481d5040a 0x23402d8653001e 0x1d642e681610662 0x1cec2d3854d03da))) (q (q (w 0x9c324818901e2 0x121c057800b0c92 0x5c01b86470d8e 0x131c00886170036) (w 0x2405186468017 0x5c087800b0c7e 0xa40ed864a8017 0x2e00d83670016)) (q (w 0x45419b80f90a15 0x191c28e80110c2e 0x185c00586250002 0x600880170036) (w 0x14a005c08f0c4d 0x4e40df824d02f2 0x4600080470082 0x5e31880cf0c8d)))) (q (q (q (w 0x177200dc6250042 0x400d8021807a 0x121c24c801700ae 0x6c400b4027802e) (w 0x4013862d0036 0x18e200bc18b0c4a 0x13c24c401b8002 0xec0bc402780ae)) (q (w 0x1240138471039a 0x402f80570932 0xde1b88646804f 0x10e42ee801d0c7d) (w 0x6c21f801b002e 0x14432340178c4a 0x17400b86250bba 0x18fc21d8014802f))) (q (q (w 0x18943238009090e 0x560c5801b002e 0x13cc2b985530289 0x1a00bc3d903ba) (w 0x15cc28c80910026 0x3e41ec801709e6 0x4e36b803e800f 0xa200bc0150c95)) (q (w 0xd4007401d802a 0xbb41e282710366 0x18c42e8802d004a 0x344348630801f) (w 0x34434800e801b 0x19243b185f10006 0x5c00e800300b2 0x79c009400d80ba)))))))) (q (q (q (q (w 0x14640188038801f 0x1e1ec800709e6 0x5a006c00d0c8d 0x191a006c00d003e) (w 0x10ec0064005800a 0x1401b86248027 0x1542ee4005802e 0x5c00284830af2)) (q (w 0x18ec4348022800b 0x3200ec0150002 0x18c400e8647087e 0x7e08080c6803b) (w 0x3c02180110031 0xbf2007c00d0682 0x169c3ac815d00da 0x17c2008c00d0202))) (q (q (w 0x3c3128011003e 0x18c42ee863f00ae 0x1400e80090906 0x193a002c0170c2e) (w 0x178c013800f887e 0x400680150c7a 0x43a6800c8023 0x185c008800503b6)) (q (w 0x34000803c800b 0x1e3188005000e 0x76c2478033006d 0x1c00b8005005e) (w 0x18f2003c34f000b 0x400a800d001e 0x1c0018646801f 0x3e0288003801e)))) (q (w 0x400683670041 0x5c3f1800f0c62 0xac15840018006 0x6a005c62f0016) (w 0x123c004800b0026 0xc00080b1095e 0xa000c007000a 0xa80010a3a))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1.H1 := by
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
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
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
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
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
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
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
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
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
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
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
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
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h16 h27 h28 h32 h44 h52 h56 h58 h59 h64 h79 h100 h108 h120 h122
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u91 := (R u27 Z1341 27)
  have u96 := (R u32 Z1606 32)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u15 := (R (R (R Z3977 u56 56) u79 79) u120 120)
  have u17 := (R (R Z4009 u56 56) u120 120)
  have u81 := (R (R Z4010 u56 56) u120 120)
  have u33 := (R (R Z4095 u56 56) u120 120)
  have u97 := (R (R Z4096 u56 56) u120 120)
  have u53 := (R (R Z4154 u56 56) u120 120)
  have u117 := (R (R Z4155 u56 56) u120 120)
  have u31 := (R u32 (R u27 (R u15 Z1559 15) 27) 32)
  have good : Claims4 f s2752872 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u57 (R u27 Z1239 27) 57),(R (R (R Z2460 u16 16) u44 44) u64 64),Z4032⟩,⟨Z333,(R Z1550 u96 96),(R (R u121 Z2945 121) u122 122),Z333⟩,⟨(R u27 (R u15 Z531 15) 27),(R u37 Z1959 37),Z3328,(R u27 (R u15 Z531 15) 27)⟩,⟨(R Z934 u81 81),(R u37 Z2287 37),Z3716,(R Z934 u81 81)⟩⟩,⟨⟨(R u65 Z64 65),Z1325,(R (R Z2591 u116 116) u122 122),Z4125⟩,⟨(R u65 Z449 65),(R u100 Z1753 100),(R u57 Z3112 57),(R u65 Z449 65)⟩,⟨Z603,Z2011,Z3439,Z603⟩,⟨Z995,Z2344,Z3821,Z995⟩⟩,⟨⟨(R u65 Z117 65),(R (R Z1441 u91 91) u96 96),Z2753,Z4151⟩,⟨Z479,Z1811,(R Z3207 u122 122),Z479⟩,⟨Z678,(R u121 Z2093 121),Z3569,Z678⟩,⟨(R u85 Z1066 85),Z2371,Z3876,(R u85 Z1066 85)⟩⟩,⟨⟨(R u100 Z177 100),(R u32 Z1513 32),(R (R Z2854 u117 117) u120 120),(R u100 Z177 100)⟩,⟨Z504,Z1905,Z3291,Z504⟩,⟨Z818,(R (R Z2167 u108 108) u122 122),Z3635,Z818⟩,⟨(R u85 Z1159 85),(R u15 Z2398 15),Z3938,(R u85 Z1159 85)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u57 (R u27 Z1251 27) 57),Z2471,(R (R Z4046 u56 56) u120 120)⟩,⟨Z402,(R (R (R Z1604 u79 79) u91 91) u96 96),(R u121 Z3036 121),Z402⟩,⟨(R (R Z559 u79 79) u91 91),(R u37 Z1969 37),Z3339,(R (R Z559 u79 79) u91 91)⟩,⟨(R u27 Z945 27),(R u101 Z2313 101),Z3742,(R u27 Z945 27)⟩⟩,⟨⟨(R u65 Z69 65),(R Z1338 u122 122),Z2613,Z4131⟩,⟨Z460,(R Z1763 u97 97),(R u121 Z3137 121),Z460⟩,⟨(R Z616 u108 108),(R u100 Z2042 100),Z3467,(R Z616 u108 108)⟩,⟨Z1020,Z2354,Z3854,Z1020⟩⟩,⟨⟨(R u65 Z128 65),(R Z1470 u31 31),Z2799,(R (R Z4163 u56 56) u120 120)⟩,⟨Z486,(R (R (R u100 Z1865 100) u108 108) u116 116),(R (R Z3232 u59 59) u64 64),Z486⟩,⟨Z700,(R u121 Z2106 121),Z3575,Z700⟩,⟨(R u21 Z1083 21),Z2375,Z3881,(R u21 Z1083 21)⟩⟩,⟨⟨(R u100 Z182 100),Z1518,(R u57 Z2925 57),(R u100 Z182 100)⟩,⟨Z512,(R u37 Z1910 37),(R (R Z3312 u96 96) u120 120),Z512⟩,⟨Z894,Z2188,Z3651,Z894⟩,⟨(R u85 Z1170 85),Z2411,Z3950,(R u85 Z1170 85)⟩⟩⟩,⟨⟨⟨Z35,(R (R Z1282 u81 81) u91 91),(R u121 Z2516 121),Z4115⟩,⟨(R u1 Z411 1),(R (R u32 (R (R (R Z1631 u16 16) u28 28) u31 31) 32) u64 64),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),(R u1 Z411 1)⟩,⟨(R (R Z586 u16 16) u28 28),(R u101 Z1985 101),Z3408,(R (R Z586 u16 16) u28 28)⟩,⟨Z968,Z2325,Z3759,Z968⟩⟩,⟨⟨(R u1 Z89 1),(R (R (R (R u27 Z1363 27) u28 28) u31 31) u59 59),(R Z2642 u116 116),(R (R Z4137 u56 56) u120 120)⟩,⟨Z469,(R (R Z1788 u33 33) u36 36),(R (R Z3179 u58 58) u64 64),Z469⟩,⟨(R u15 Z622 15),(R u100 Z2055 100),Z3519,(R u15 Z622 15)⟩,⟨(R Z1039 u116 116),Z2361,Z3861,(R Z1039 u116 116)⟩⟩,⟨⟨Z141,Z1496,Z2823,Z141⟩,⟨Z495,(R (R (R u100 Z1869 100) u108 108) u116 116),(R (R Z3237 u31 31) u59 59),Z495⟩,⟨Z722,Z2135,Z3613,Z722⟩,⟨(R u85 Z1109 85),Z2385,Z3918,(R u85 Z1109 85)⟩⟩,⟨⟨Z188,Z1536,(R u121 Z2937 121),Z188⟩,⟨(R u27 (R u15 Z518 15) 27),(R u101 Z1933 101),Z3317,(R u27 (R u15 Z518 15) 27)⟩,⟨(R Z906 u17 17),(R (R Z2195 u44 44) u59 59),Z3666,(R Z906 u17 17)⟩,⟨(R u32 Z1190 32),Z2425,(R (R Z3957 u56 56) u120 120),(R u32 Z1190 32)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z1312 u28 28) u58 58),(R u52 Z2557 52),Z4121⟩,⟨(R u65 Z440 65),(R u100 Z1749 100),(R (R (R Z3102 u108 108) u116 116) u122 122),(R u65 Z440 65)⟩,⟨(R (R (R Z591 u16 16) u28 28) u44 44),(R u101 Z1996 101),Z3432,(R (R (R Z591 u16 16) u28 28) u44 44)⟩,⟨(R (R Z983 u81 81) u91 91),Z2335,Z3764,(R (R Z983 u81 81) u91 91)⟩⟩,⟨⟨(R u1 Z100 1),Z1434,(R u52 Z2649 52),(R (R Z4144 u56 56) u120 120)⟩,⟨Z474,(R u100 Z1799 100),Z3198,Z474⟩,⟨(R (R Z668 u69 69) u79 79),(R u57 Z2070 57),Z3545,(R (R Z668 u69 69) u79 79)⟩,⟨(R u21 Z1046 21),Z2367,Z3868,(R u21 Z1046 21)⟩⟩,⟨⟨(R Z164 u36 36),(R u32 Z1504 32),Z2849,(R Z164 u36 36)⟩,⟨Z499,(R u101 Z1889 101),Z3258,Z499⟩,⟨(R (R (R u15 Z748 15) u16 16) u31 31),(R (R Z2143 u44 44) u58 58),Z3618,(R (R (R u15 Z748 15) u16 16) u31 31)⟩,⟨(R u21 Z1130 21),(R u15 Z2389 15),Z3931,(R u21 Z1130 21)⟩⟩,⟨⟨Z291,Z1546,(R u121 Z2941 121),Z291⟩,⟨(R u27 Z522 27),(R u101 Z1938 101),Z3322,(R u27 Z522 27)⟩,⟨Z925,(R Z2219 u108 108),Z3708,Z925⟩,⟨(R Z1205 u56 56),Z2435,Z4023,(R Z1205 u56 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R u57 Z1242 57),(R (R (R Z2461 u16 16) u44 44) u64 64),Z4039⟩,⟨Z336,(R Z1552 u96 96),(R u121 Z3026 121),Z336⟩,⟨(R u27 Z532 27),(R u37 Z1960 37),Z3331,(R u27 Z532 27)⟩,⟨Z936,(R u101 Z2304 101),Z3718,Z936⟩⟩,⟨⟨(R u65 Z65 65),Z1328,(R (R Z2593 u116 116) u122 122),Z4126⟩,⟨(R u65 Z450 65),(R u100 Z1754 100),(R u57 Z3117 57),(R u65 Z450 65)⟩,⟨(R Z613 u108 108),Z2020,Z3449,(R Z613 u108 108)⟩,⟨(R u52 Z999 52),Z2345,Z3823,(R u52 Z999 52)⟩⟩,⟨⟨(R u65 Z118 65),(R (R Z1442 u91 91) u96 96),(R (R Z2776 u53 53) u56 56),Z4152⟩,⟨Z480,(R u100 Z1845 100),(R Z3209 u122 122),Z480⟩,⟨Z681,(R u121 Z2096 121),Z3570,Z681⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2372,Z3878,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩⟩,⟨⟨Z178,(R u32 Z1514 32),(R (R Z2855 u117 117) u120 120),Z178⟩,⟨Z505,(R u37 Z1906 37),Z3293,Z505⟩,⟨(R (R Z824 u79 79) u96 96),(R Z2168 u122 122),Z3639,(R (R Z824 u79 79) u96 96)⟩,⟨(R u85 Z1166 85),(R u15 Z2401 15),Z3939,(R u85 Z1166 85)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u121 Z1268 121),(R Z2482 u108 108),Z4048⟩,⟨Z403,(R u32 (R (R (R Z1627 u16 16) u28 28) u31 31) 32),(R u121 Z3037 121),Z403⟩,⟨(R (R Z561 u79 79) u91 91),(R u37 Z1970 37),Z3341,(R (R Z561 u79 79) u91 91)⟩,⟨(R u27 Z954 27),(R u101 Z2316 101),Z3746,(R u27 Z954 27)⟩⟩,⟨⟨(R u65 Z70 65),(R Z1339 u122 122),Z2636,Z4132⟩,⟨Z462,Z1765,(R u121 Z3143 121),Z462⟩,⟨(R Z617 u108 108),(R u100 Z2044 100),Z3495,(R Z617 u108 108)⟩,⟨Z1023,Z2356,Z3858,Z1023⟩⟩,⟨⟨(R u65 Z129 65),(R u85 Z1475 85),(R (R Z2802 u117 117) u120 120),(R (R Z4164 u56 56) u120 120)⟩,⟨Z488,(R (R u100 Z1866 100) u108 108),(R (R (R Z3233 u31 31) u59 59) u64 64),Z488⟩,⟨Z707,(R u121 Z2109 121),Z3578,Z707⟩,⟨(R u21 Z1085 21),Z2379,Z3883,(R u21 Z1085 21)⟩⟩,⟨⟨(R u100 Z183 100),Z1519,(R u57 Z2928 57),(R u100 Z183 100)⟩,⟨(R u15 Z513 15),(R u37 Z1911 37),(R (R Z3314 u96 96) u120 120),(R u15 Z513 15)⟩,⟨Z897,(R (R Z2191 u44 44) u59 59),Z3661,Z897⟩,⟨(R u85 Z1171 85),Z2413,Z3951,(R u85 Z1171 85)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1288,(R (R (R Z2537 u81 81) u97 97) u117 117),Z4116⟩,⟨Z429,(R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64),(R (R (R Z3099 u108 108) u116 116) u122 122),Z429⟩,⟨(R (R (R Z588 u16 16) u28 28) u44 44),(R u101 Z1986 101),Z3412,(R (R (R Z588 u16 16) u28 28) u44 44)⟩,⟨Z969,Z2329,Z3760,Z969⟩⟩,⟨⟨(R u1 Z91 1),(R (R (R (R u27 Z1364 27) u28 28) u31 31) u59 59),(R Z2643 u116 116),Z4138⟩,⟨Z471,(R u100 Z1796 100),(R (R Z3180 u58 58) u64 64),Z471⟩,⟨(R Z643 u5 5),(R Z2061 u120 120),Z3521,(R Z643 u5 5)⟩,⟨(R Z1040 u116 116),Z2362,Z3863,(R Z1040 u116 116)⟩⟩,⟨⟨Z149,Z1500,Z2824,Z149⟩,⟨Z496,(R (R (R u100 Z1870 100) u108 108) u116 116),Z3239,Z496⟩,⟨Z723,(R (R Z2138 u44 44) u58 58),Z3614,Z723⟩,⟨(R u85 Z1111 85),(R u15 Z2386 15),Z3923,(R u85 Z1111 85)⟩⟩,⟨⟨Z284,Z1543,(R u121 Z2938 121),Z284⟩,⟨(R u15 Z519 15),(R u101 Z1934 101),Z3318,(R u15 Z519 15)⟩,⟨Z920,Z2215,Z3668,Z920⟩,⟨(R u32 Z1193 32),(R Z2431 u79 79),Z3958,(R u32 Z1193 32)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z1314 u28 28) u58 58),Z2560,Z4122⟩,⟨(R u65 Z441 65),(R u100 Z1750 100),(R (R (R Z3104 u108 108) u116 116) u122 122),(R u65 Z441 65)⟩,⟨Z592,(R u101 Z1998 101),Z3433,Z592⟩,⟨(R (R Z988 u81 81) u91 91),Z2340,Z3810,(R (R Z988 u81 81) u91 91)⟩⟩,⟨⟨(R u1 Z102 1),Z1435,(R u52 Z2651 52),Z4145⟩,⟨Z475,(R u100 Z1800 100),Z3199,Z475⟩,⟨(R (R Z670 u69 69) u79 79),(R u57 Z2074 57),Z3563,(R (R Z670 u69 69) u79 79)⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z2368,Z3873,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩⟩,⟨⟨(R u100 Z174 100),Z1507,Z2850,(R u100 Z174 100)⟩,⟨Z500,(R u101 Z1891 101),Z3259,Z500⟩,⟨(R (R (R u15 Z749 15) u16 16) u31 31),Z2148,Z3619,(R (R (R u15 Z749 15) u16 16) u31 31)⟩,⟨(R u21 Z1133 21),Z2390,Z3933,(R u21 Z1133 21)⟩⟩,⟨⟨(R Z298 u69 69),(R Z1547 u96 96),(R u121 Z2942 121),(R Z298 u69 69)⟩,⟨(R u27 (R u15 Z524 15) 27),(R u101 Z1939 101),Z3323,(R u27 (R u15 Z524 15) 27)⟩,⟨Z929,(R Z2220 u108 108),Z3710,Z929⟩,⟨Z1214,Z2437,Z4024,Z1214⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u57 Z1245 57),Z2464,Z4040⟩,⟨Z399,(R (R (R Z1600 u79 79) u91 91) u96 96),(R u121 Z3027 121),Z399⟩,⟨Z542,(R u37 Z1961 37),Z3333,Z542⟩,⟨(R u27 Z941 27),(R u101 Z2310 101),Z3719,(R u27 Z941 27)⟩⟩,⟨⟨(R u65 Z67 65),(R Z1336 u122 122),Z2594,(R (R Z4129 u56 56) u120 120)⟩,⟨Z455,Z1755,(R u57 Z3118 57),Z455⟩,⟨(R Z614 u108 108),Z2026,Z3460,(R Z614 u108 108)⟩,⟨(R u52 Z1008 52),Z2346,Z3824,(R u52 Z1008 52)⟩⟩,⟨⟨(R u65 Z125 65),(R (R Z1443 u91 91) u96 96),Z2796,Z4153⟩,⟨Z481,(R u100 Z1848 100),(R Z3210 u122 122),Z481⟩,⟨Z690,(R u121 Z2100 121),Z3572,Z690⟩,⟨(R u21 Z1077 21),Z2373,Z3879,(R u21 Z1077 21)⟩⟩,⟨⟨(R u100 Z180 100),(R u32 Z1515 32),(R (R Z2856 u117 117) u120 120),(R u100 Z180 100)⟩,⟨Z506,(R u37 Z1907 37),Z3296,Z506⟩,⟨(R (R Z827 u79 79) u96 96),(R (R Z2169 u108 108) u122 122),Z3641,(R (R Z827 u79 79) u96 96)⟩,⟨(R u85 Z1167 85),(R u15 Z2402 15),Z3943,(R u85 Z1167 85)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u121 Z1271 121),(R Z2483 u108 108),Z4049⟩,⟨Z405,(R (R u32 (R (R Z1628 u28 28) u31 31) 32) u64 64),(R u121 Z3039 121),Z405⟩,⟨(R (R Z563 u79 79) u91 91),(R u37 Z1972 37),Z3352,(R (R Z563 u79 79) u91 91)⟩,⟨(R u27 Z956 27),(R u101 Z2317 101),Z3756,(R u27 Z956 27)⟩⟩,⟨⟨(R u65 Z71 65),(R Z1340 u122 122),Z2639,Z4133⟩,⟨Z463,Z1782,(R u121 Z3150 121),Z463⟩,⟨Z618,(R u100 Z2048 100),Z3500,Z618⟩,⟨Z1029,Z2358,Z3859,Z1029⟩⟩,⟨⟨(R u65 Z130 65),(R u85 Z1481 85),(R (R Z2803 u117 117) u120 120),Z4165⟩,⟨Z489,(R (R u100 Z1867 100) u116 116),(R (R (R Z3234 u31 31) u59 59) u64 64),Z489⟩,⟨Z718,(R Z2112 u97 97),Z3579,Z718⟩,⟨(R u85 Z1107 85),Z2382,Z3886,(R u85 Z1107 85)⟩⟩,⟨⟨(R u100 Z185 100),Z1532,(R u121 Z2935 121),(R u100 Z185 100)⟩,⟨(R u27 Z515 27),(R u37 Z1913 37),(R (R Z3315 u96 96) u120 120),(R u27 Z515 27)⟩,⟨Z898,(R (R Z2193 u44 44) u59 59),Z3663,Z898⟩,⟨Z1182,Z2414,Z3952,Z1182⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z1310 u28 28) u58 58),Z2541,Z4117⟩,⟨(R u65 Z434 65),Z1712,(R (R Z3100 u116 116) u122 122),(R u65 Z434 65)⟩,⟨(R (R Z589 u28 28) u44 44),(R u101 Z1987 101),Z3415,(R (R Z589 u28 28) u44 44)⟩,⟨Z972,Z2330,Z3762,Z972⟩⟩,⟨⟨(R u1 Z92 1),(R (R (R u27 Z1365 27) u28 28) u59 59),(R Z2644 u116 116),Z4140⟩,⟨Z472,(R u100 Z1797 100),(R (R Z3181 u58 58) u64 64),Z472⟩,⟨Z651,Z2064,Z3524,Z651⟩,⟨(R Z1041 u116 116),Z2365,Z3864,(R Z1041 u116 116)⟩⟩,⟨⟨Z155,(R u32 Z1501 32),Z2826,Z155⟩,⟨Z497,(R u37 Z1875 37),Z3242,Z497⟩,⟨(R (R (R u15 Z745 15) u16 16) u31 31),(R (R Z2140 u44 44) u58 58),Z3615,(R (R (R u15 Z745 15) u16 16) u31 31)⟩,⟨(R u85 Z1112 85),Z2387,Z3929,(R u85 Z1112 85)⟩⟩,⟨⟨Z287,Z1544,(R u121 Z2939 121),Z287⟩,⟨(R u27 Z520 27),(R u101 Z1936 101),Z3319,(R u27 Z520 27)⟩,⟨Z922,(R Z2217 u108 108),Z3670,Z922⟩,⟨(R u32 Z1196 32),(R Z2432 u79 79),Z3959,(R u32 Z1196 32)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1317,(R (R Z2588 u116 116) u122 122),Z4123⟩,⟨(R u65 Z443 65),(R u100 Z1751 100),(R u57 Z3106 57),(R u65 Z443 65)⟩,⟨Z594,(R u101 Z2000 101),Z3434,Z594⟩,⟨Z989,Z2341,Z3816,Z989⟩⟩,⟨⟨(R u1 Z104 1),Z1436,(R u52 Z2656 52),Z4147⟩,⟨Z476,(R u100 Z1801 100),(R Z3205 u122 122),Z476⟩,⟨Z671,(R u57 Z2076 57),Z3564,Z671⟩,⟨(R u85 Z1060 85),Z2369,Z3874,(R u85 Z1060 85)⟩⟩,⟨⟨Z175,(R u32 Z1511 32),Z2851,Z175⟩,⟨Z501,(R u101 Z1895 101),Z3260,Z501⟩,⟨Z814,(R (R Z2164 u108 108) u122 122),Z3620,Z814⟩,⟨(R u21 Z1142 21),(R u15 Z2392 15),(R (R Z3936 u56 56) u120 120),(R u21 Z1142 21)⟩⟩,⟨⟨(R u15 Z305 15),(R Z1548 u96 96),(R u121 Z2943 121),(R u15 Z305 15)⟩,⟨(R u27 Z528 27),(R u101 Z1941 101),Z3325,(R u27 Z528 27)⟩,⟨(R Z930 u81 81),(R Z2221 u108 108),Z3713,(R Z930 u81 81)⟩,⟨Z1220,(R (R (R Z2458 u16 16) u44 44) u64 64),Z4025,Z1220⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R u57 (R u27 Z1248 27) 57),Z2469,Z4043⟩,⟨Z400,(R (R (R Z1602 u79 79) u91 91) u96 96),(R u121 Z3028 121),Z400⟩,⟨Z547,(R u37 Z1962 37),Z3337,Z547⟩,⟨(R u27 Z944 27),(R u101 Z2311 101),Z3722,(R u27 Z944 27)⟩⟩,⟨⟨(R u65 Z68 65),(R Z1337 u122 122),(R u52 Z2604 52),Z4130⟩,⟨Z459,Z1758,(R u121 Z3132 121),Z459⟩,⟨(R Z615 u108 108),(R (R Z2034 u36 36) u56 56),Z3465,(R Z615 u108 108)⟩,⟨Z1017,Z2348,Z3825,Z1017⟩⟩,⟨⟨(R u65 Z127 65),(R (R Z1445 u91 91) u96 96),Z2797,(R (R Z4162 u56 56) u120 120)⟩,⟨Z484,(R u100 Z1851 100),Z3211,Z484⟩,⟨Z698,(R u121 Z2102 121),Z3574,Z698⟩,⟨(R u21 Z1078 21),Z2374,Z3880,(R u21 Z1078 21)⟩⟩,⟨⟨Z181,(R u32 Z1516 32),(R u57 Z2924 57),Z181⟩,⟨Z510,(R u37 Z1908 37),Z3302,Z510⟩,⟨Z883,Z2170,Z3645,Z883⟩,⟨(R u85 Z1168 85),Z2409,Z3944,(R u85 Z1168 85)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R u121 Z1280 121),(R Z2484 u108 108),Z4114⟩,⟨(R u1 Z408 1),(R (R u32 (R (R (R Z1629 u16 16) u28 28) u31 31) 32) u64 64),Z3052,(R u1 Z408 1)⟩,⟨Z565,(R u37 Z1974 37),Z3388,Z565⟩,⟨(R Z959 u17 17),(R u101 Z2320 101),Z3758,(R Z959 u17 17)⟩⟩,⟨⟨Z87,(R (R (R u27 Z1362 27) u28 28) u31 31),(R Z2641 u116 116),Z4134⟩,⟨Z465,Z1785,Z3158,Z465⟩,⟨(R u15 Z621 15),(R u100 Z2050 100),Z3517,(R u15 Z621 15)⟩,⟨(R Z1038 u116 116),Z2359,Z3860,(R Z1038 u116 116)⟩⟩,⟨⟨Z139,(R u85 Z1490 85),Z2806,Z4166⟩,⟨Z492,(R (R (R u100 Z1868 100) u108 108) u116 116),(R (R (R Z3236 u31 31) u59 59) u64 64),Z492⟩,⟨Z719,Z2117,Z3589,Z719⟩,⟨(R u85 Z1108 85),Z2383,(R (R Z3914 u56 56) u120 120),(R u85 Z1108 85)⟩⟩,⟨⟨(R u100 Z187 100),Z1533,(R u121 Z2936 121),(R u100 Z187 100)⟩,⟨Z516,(R u101 Z1932 101),(R (R Z3316 u96 96) u120 120),Z516⟩,⟨Z901,(R (R Z2194 u44 44) u59 59),Z3665,Z901⟩,⟨(R u32 Z1187 32),Z2420,Z3953,(R u32 Z1187 32)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z1311 u28 28) u58 58),(R u52 Z2553 52),(R (R Z4120 u56 56) u120 120)⟩,⟨(R u65 Z437 65),(R (R Z1735 u33 33) u36 36),(R (R Z3101 u108 108) u122 122),(R u65 Z437 65)⟩,⟨(R (R (R Z590 u16 16) u28 28) u44 44),(R u101 Z1995 101),Z3417,(R (R (R Z590 u16 16) u28 28) u44 44)⟩,⟨Z981,Z2333,Z3763,Z981⟩⟩,⟨⟨(R u1 Z99 1),(R (R (R (R u27 Z1366 27) u28 28) u31 31) u59 59),(R Z2645 u116 116),Z4141⟩,⟨Z473,(R u100 Z1798 100),(R (R Z3184 u58 58) u64 64),Z473⟩,⟨(R (R Z665 u69 69) u79 79),(R u57 Z2067 57),Z3525,(R (R Z665 u69 69) u79 79)⟩,⟨(R u21 Z1044 21),Z2366,Z3866,(R u21 Z1044 21)⟩⟩,⟨⟨Z158,(R u32 Z1503 32),(R (R Z2829 u53 53) u56 56),Z158⟩,⟨Z498,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z3245,Z498⟩,⟨(R (R (R u15 Z747 15) u16 16) u31 31),(R (R Z2141 u44 44) u58 58),Z3616,(R (R (R u15 Z747 15) u16 16) u31 31)⟩,⟨Z1129,Z2388,Z3930,Z1129⟩⟩,⟨⟨Z288,Z1545,(R u121 Z2940 121),Z288⟩,⟨Z521,(R u101 Z1937 101),Z3321,Z521⟩,⟨Z924,(R Z2218 u108 108),Z3689,Z924⟩,⟨(R u32 Z1199 32),(R Z2433 u79 79),Z3960,(R u32 Z1199 32)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1322,(R (R Z2589 u116 116) u122 122),Z4124⟩,⟨(R u65 Z446 65),(R u100 Z1752 100),(R u57 Z3111 57),(R u65 Z446 65)⟩,⟨Z599,Z2009,Z3437,Z599⟩,⟨Z990,Z2342,Z3820,Z990⟩⟩,⟨⟨(R u65 Z116 65),Z1440,(R u52 Z2662 52),(R (R Z4150 u56 56) u120 120)⟩,⟨Z478,Z1808,(R Z3206 u122 122),Z478⟩,⟨Z677,(R u57 Z2080 57),Z3566,Z677⟩,⟨(R u85 Z1062 85),Z2370,Z3875,(R u85 Z1062 85)⟩⟩,⟨⟨(R u100 Z176 100),(R u32 Z1512 32),(R (R Z2853 u117 117) u120 120),(R u100 Z176 100)⟩,⟨Z503,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z3263,Z503⟩,⟨Z816,(R (R Z2166 u108 108) u122 122),Z3632,Z816⟩,⟨(R u85 Z1156 85),(R u15 Z2395 15),Z3937,(R u85 Z1156 85)⟩⟩,⟨⟨(R Z323 u5 5),(R Z1549 u96 96),(R u121 Z2944 121),(R Z323 u5 5)⟩,⟨(R u27 (R u15 Z529 15) 27),Z1958,Z3327,(R u27 (R u15 Z529 15) 27)⟩,⟨(R Z932 u81 81),(R u37 Z2278 37),Z3715,(R Z932 u81 81)⟩,⟨Z1235,(R (R Z2459 u16 16) u64 64),(R (R Z4030 u56 56) u120 120),Z1235⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
