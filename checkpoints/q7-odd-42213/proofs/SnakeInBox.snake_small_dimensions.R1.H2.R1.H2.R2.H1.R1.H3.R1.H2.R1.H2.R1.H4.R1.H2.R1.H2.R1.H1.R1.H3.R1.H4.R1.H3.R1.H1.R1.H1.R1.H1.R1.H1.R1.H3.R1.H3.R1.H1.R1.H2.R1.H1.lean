import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1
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
private def s2753252 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 125354795368476) (lf 57349) (lf 57349)) (lf 12819243183) (lf 990910679573217428) (lf 16577650871)) (node (lf 13892722831) (lf 105015777091735) (lf 123709890863261) (lf 141304358904033)) (node (lf 981886983818403986) (lf 6778560517) (lf 59930162520133) (lf 3424567)) (node (lf 56628540203047) (lf 7449731087) (lf 1135037413527748780) (lf 3539301))) (node (node (node (lf 10000343173) (lf 125358553464916) (lf 10000343173) (lf 10000343173)) (lf 62125695639569) (lf 122609976631495) (lf 8523833435)) (node (lf 5570224147) (lf 516155) (lf 69825498701911) (lf 3350935)) (node (lf 10805764239) (lf 12027736550504854511622) (lf 61029808365607) (lf 3342663)) (node (lf 1035927981531660455) (lf 6510223437) (lf 140203907735727) (lf 3457393))) (node (node (node (lf 10134560903) (lf 139653412798566) (lf 10134560903) (lf 10134560903)) (lf 3959873587) (lf 14967087323) (lf 141304224653533)) (node (lf 46732801122309) (lf 1024045) (lf 17114587355) (lf 3277079)) (node (lf 15100813469) (lf 647245) (lf 132506789404901) (lf 3424597)) (node (lf 8560081976655523119240) (lf 1008921229322190992) (lf 9445818464107210014928) (lf 3441021))) (node (node (lf 92918464454791) (lf 101167217918116) (lf 53332555702301) (lf 141304358985919)) (node (lf 1252047976952643590) (lf 12819292335) (lf 123709890961617) (lf 3506473)) (node (lf 125905692598437) (lf 15906513101) (lf 68726792429645) (lf 3211615)) (node (lf 892973) (lf 1744981) (lf 2056419) (lf 1277980)))) (node (node (node (node (lf 1204357) (lf 126455112319016) (lf 1204357) (lf 1204357)) (lf 16040452263) (lf 1761367) (lf 17248887001)) (node (lf 18143082831881) (lf 135802505322663) (lf 139103053717661) (lf 17248952545)) (node (lf 51129505521685) (lf 125907840311429) (lf 1603336999258325028) (lf 3277117)) (node (lf 10847144912193109417990) (lf 16040730831) (lf 62129856897071) (lf 3457383))) (node (node (node (lf 13221601413) (lf 139652204838996) (lf 13221601413) (lf 13221601413)) (lf 132503030849681) (lf 9076798002144061571222) (lf 16980599003)) (node (lf 10403111059) (lf 16845889723) (lf 12913288357932669026382) (lf 3514795)) (node (lf 14966841499) (lf 127008023044231) (lf 1612345298024710182) (lf 3457353)) (node (lf 10920688686960707141640) (lf 7584096337) (lf 131407143362735) (lf 3359091))) (node (node (lf 13355835527) (lf 12148170899) (lf 14698569883) (lf 139105000063196)) (node (lf 117108525670547) (lf 1564735) (lf 17114587343) (lf 3178785)) (node (lf 29140078370853) (lf 1794255) (lf 132506789404841) (lf 3359063)) (node (lf 385069) (lf 5839167571) (lf 9445818463007429755056) (lf 3359103))) (node (node (lf 9887797121271134789636) (lf 101167217803412) (lf 68725718556701) (lf 140204578693311)) (node (lf 12282159239) (lf 1144019321196298414) (lf 9445746397716005191888) (lf 3244331)) (node (lf 99517413499013) (lf 13758931085) (lf 139104396091621) (lf 3440993)) (node (lf 15906218149) (lf 12544200348022960848916) (lf 1859763) (lf 1736788)))) (node (node (node (node (lf 1409359877) (lf 131953475846196) (lf 1409359877) (lf 1409359877)) (lf 1450033) (lf 1540282755446358038) (lf 140753999036632)) (node (lf 6493974569610265067656) (lf 9076626847213796245654) (lf 9298167940976811344028) (lf 3195139)) (node (lf 88521223348365) (lf 1630279) (lf 128108474179749) (lf 3408193)) (node (lf 100616656707719) (lf 13893165199) (lf 69826438291503) (lf 3309933))) (node (node (node (lf 7231862348606289805445) (lf 139652339056726) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 132503030800529) (lf 123709622509781) (lf 16846119099)) (node (lf 7748434236364146507923) (lf 483381) (lf 123710025162959) (lf 3178765)) (node (lf 999903581619568782) (lf 4765294601) (lf 127008828350631) (lf 3195211)) (node (lf 1333091880732508168) (lf 132506252353743) (lf 1974385) (lf 3252619))) (node (node (lf 7305658333200028598407) (lf 837769598330101906) (lf 68725987057755) (lf 69827243663423)) (node (lf 117110136348821) (lf 8523341879) (lf 53332689952801) (lf 3227941)) (node (lf 55528088969221) (lf 6241787981) (lf 15638241449) (lf 3490135)) (node (lf 1532079) (lf 5839151123) (lf 811091) (lf 3473791))) (node (node (lf 112710479126669) (lf 1396149973036711958) (lf 123709890977949) (lf 9445881521099197104318)) (node (lf 963870385950048390) (lf 401441) (lf 9445746397715736690848) (lf 3457327)) (node (lf 810742502202318980) (lf 1695823) (lf 139104396091565) (lf 3539297)) (node (lf 3288719399) (lf 1531274456545656852) (lf 2023655) (lf 1884262)))) (node (node (node (node (lf 2483200005) (lf 126456051843126) (lf 2483200005) (lf 2483200005)) (lf 3288703017) (lf 119311441748167) (lf 140753059381432)) (node (lf 7674638256168252850312) (lf 12416639157) (lf 1826911) (lf 3260675)) (node (lf 8117288054694580748428) (lf 5839052807) (lf 1044961022799544484) (lf 3522881)) (node (lf 127005875364007) (lf 1712209) (lf 140203907735783) (lf 3342703))) (node (node (node (lf 4764803079) (lf 131956697071716) (lf 4764803079) (lf 4764803079)) (lf 1080961229026295952) (lf 123159866687700) (lf 8389615725)) (node (lf 46732801122323) (lf 434221) (lf 15101321423) (lf 3178773)) (node (lf 6509830173) (lf 1477224662940811272) (lf 8781695141208057757862) (lf 3342667)) (node (lf 92919941079177) (lf 123709085556881) (lf 13577312605488510795824) (lf 3309947))) (node (node (lf 1140924421) (lf 3557072917) (lf 53332555767885) (lf 1720444884831944766)) (node (lf 1237015) (lf 11732696719070832541742) (lf 1585320401323032608) (lf 3375401)) (node (lf 10773348923201055662084) (lf 7315628109) (lf 68727060930661) (lf 3440987)) (node (lf 7315267629) (lf 14698602707) (lf 2056439) (lf 92368640737296))) (node (node (lf 918828892453707908) (lf 105015777091763) (lf 123709890928845) (lf 141304359002353)) (node (lf 10537361555) (lf 6778626117) (lf 194620404039779) (lf 3506485)) (node (lf 56628003282983) (lf 6375989319) (lf 130307497500845) (lf 3391845)) (node (lf 7449468967) (lf 121510599237829) (lf 17114783959) (lf 92369446043676))))) (node (node (node (node (node (lf 155653) (lf 139648446742556) (lf 155653) (lf 155653)) (lf 16040468655) (lf 972894631594852500) (lf 17249001657)) (node (lf 11745222791) (lf 101717107859607) (lf 139103322218653) (lf 17249050865)) (node (lf 1286173) (lf 55531042086981) (lf 59930162520101) (lf 3473719)) (node (lf 56628540137479) (lf 100949364644900102929432590) (lf 1957999) (lf 3359079))) (node (node (node (lf 11074084997) (lf 126458065109076) (lf 11074084997) (lf 11074084997)) (lf 7583703057) (lf 122609976533143) (lf 8523833403)) (node (lf 10134659219) (lf 483379) (lf 69825498701903) (lf 3416479)) (node (lf 12819112087) (lf 127008023109831) (lf 61029808136231) (lf 3375433)) (node (lf 1035923583082487942) (lf 7583965261) (lf 132507191861423) (lf 3482023))) (node (node (node (lf 11208302727) (lf 138554572243056) (lf 11208302727) (lf 11208302727)) (lf 3691405331) (lf 14832853203) (lf 1153060609606910172)) (node (lf 10182836931262867980292) (lf 1024029) (lf 140202699579599) (lf 3293463)) (node (lf 15100813457) (lf 181425459019852) (lf 15638257893) (lf 3473749)) (node (lf 8560118005452542083208) (lf 1080978823360118928) (lf 9445818464107210014896) (lf 3473789))) (node (node (lf 92918464454789) (lf 101167217918100) (lf 68725987057693) (lf 141304358887647)) (node (lf 12282159251) (lf 140200551833775) (lf 123709890961569) (lf 3522857)) (node (lf 99517145063557) (lf 14027432077) (lf 13429734148748914294828) (lf 3318163)) (node (lf 11879686309) (lf 51132995625029) (lf 2056403) (lf 1376296)))) (node (node (node (node (lf 1204359) (lf 131952670539816) (lf 1204359) (lf 1204359)) (lf 16040583343) (lf 52232641470487) (lf 17248886969)) (node (lf 82209907429036952849055752) (lf 7010591510958326464662) (lf 139103053652125) (lf 1157564759124345056)) (node (lf 6241394717) (lf 125908377182341) (lf 1603340847750348836) (lf 3211583)) (node (lf 100617059377319) (lf 14027448463) (lf 69826572574799) (lf 3506535))) (node (node (node (lf 11074183301) (lf 123159664394326) (lf 11074183301) (lf 11074183301)) (lf 97318390276241) (lf 9076770979996205891734) (lf 16980598971)) (node (lf 12013723795) (lf 12550824091) (lf 123710025195735) (lf 3547567)) (node (lf 855771900466610318) (lf 117661570228358) (lf 1612349146650951718) (lf 3490121)) (node (lf 1333091880732508196) (lf 6510223377) (lf 140203773255855) (lf 3391859))) (node (node (lf 11208417415) (lf 12550856883) (lf 9224371956933029675162) (lf 140754468831452)) (node (lf 117110136283283) (lf 4228341815) (lf 9371954918371161194702) (lf 3211553)) (node (lf 55528357437477) (lf 14631420108) (lf 15638257833) (lf 3408215)) (node (lf 163831125229612) (lf 6107603027) (lf 1007715) (lf 3383707))) (node (node (lf 86321394720901) (lf 1499191) (lf 105181121531399715726917660) (lf 9445881521099734106334)) (node (lf 14429642887) (lf 516145) (lf 8302034753247350751392) (lf 3260715)) (node (lf 125906229502117) (lf 15906611405) (lf 132507057823949) (lf 3473761)) (node (lf 15906218125) (lf 1531274456545771540) (lf 1728691) (lf 1753174)))) (node (node (node (node (lf 2483101701) (lf 138550545711156) (lf 2483101701) (lf 2483101701)) (lf 3288719401) (lf 1540278906820018198) (lf 140753999036600)) (node (lf 7674566190327676371080) (lf 9076653869361651826838) (lf 9298167940976811278492) (lf 3219847)) (node (lf 121506840682645) (lf 5839118407) (lf 130307497435301) (lf 3440961)) (node (lf 127005875314855) (lf 16040845519) (lf 13503521126143398363182) (lf 3342701))) (node (node (node (lf 1105927) (lf 125359358771296) (lf 1105927) (lf 1105927)) (lf 797232803100295312) (lf 14564384981) (lf 1144052860663316666)) (node (lf 1220629) (lf 483357) (lf 140202833862871) (lf 3244303)) (node (lf 999903581619536014) (lf 5436399625) (lf 131407143297191) (lf 3244363)) (node (lf 1333091880732491784) (lf 123709085573265) (lf 62129856946257) (lf 3449251))) (node (node (lf 1122313) (lf 1482805) (lf 53332555816989) (lf 69826438225983)) (node (lf 117110136283269) (lf 8523341871) (lf 1585320401457348688) (lf 3211559)) (node (lf 55528894341157) (lf 7315529805) (lf 16175145129) (lf 3539287)) (node (lf 12483674284) (lf 14430150867) (lf 811059) (lf 3506559))) (node (node (lf 95118293049477) (lf 1396146124410372118) (lf 139103053766869) (lf 9445881518900173848766)) (node (lf 1269787) (lf 175926021586976) (lf 9445746396616225063072) (lf 3375413)) (node (lf 1026915284316102788) (lf 5436465223) (lf 132507057627309) (lf 3228003)) (node (lf 4228259887) (lf 121510599237843) (lf 2023639) (lf 1966192)))) (node (node (node (node (lf 4630683653) (lf 131953610063926) (lf 4630683653) (lf 4630683653)) (lf 7583703085) (lf 119311441748119) (lf 2056315)) (node (lf 7674638256168252833928) (lf 12416639145) (lf 53332690034775) (lf 3293443)) (node (lf 990879889489084564) (lf 6912794631) (lf 1062975421309026468) (lf 3547567)) (node (lf 127005338427527) (lf 6510223439) (lf 132507192058063) (lf 3375473))) (node (node (node (lf 2617434119) (lf 138553766936676) (lf 2617434119) (lf 2617434119)) (lf 1466419) (lf 1794139) (lf 8389501021)) (node (lf 29139004465157) (lf 434205) (lf 17114603743) (lf 3227925)) (node (lf 6509830161) (lf 180324605132808) (lf 9076843046387410583718) (lf 3359055)) (node (lf 101716705222823) (lf 132505178579089) (lf 1657386792661942320) (lf 3375485))) (node (node (lf 2751537157) (lf 1387137825643986964) (lf 68725987057749) (lf 1720444884026638398)) (node (lf 47832446984211) (lf 12819325111) (lf 123710025212121) (lf 3408169)) (node (lf 10773348927599370608644) (lf 7315496973) (lf 62129722662989) (lf 3490139)) (node (lf 368677) (lf 14430134419) (lf 2023651) (lf 98965710602256))) (node (node (lf 1216014781417381894) (lf 101717107957927) (lf 139103322218709) (lf 141304359002337)) (node (lf 12550643867) (lf 5167947781) (lf 15504023779) (lf 3522869)) (node (lf 30239321546759) (lf 7449731143) (lf 139104127393965) (lf 3424613)) (node (lf 7449600047) (lf 121510599237781) (lf 17114783927) (lf 116558702215196))))) (node (node (node (node (node (lf 141838207991812) (lf 98967321215016) (lf 141838207991812) (lf 141838207991812)) (lf 12819226791) (lf 990909030104334484) (lf 16577798329)) (node (lf 13892968591) (lf 105015642841255) (lf 139103053717709) (lf 17249050849)) (node (lf 1946378261) (lf 55531042021381) (lf 1603340847750594628) (lf 3506487)) (node (lf 10846928735012546469894) (lf 14027448519) (lf 69826572574823) (lf 3408231))) (node (node (node (lf 13221568645) (lf 131955623329876) (lf 13221568645) (lf 13221568645)) (lf 97318524493969) (lf 9076798002144061571270) (lf 13946306041455445753914)) (node (lf 10403094675) (lf 12819325107) (lf 69825364451415) (lf 3449251)) (node (lf 14966841505) (lf 118211393151111) (lf 1612349146651181126) (lf 3408201)) (node (lf 1384489) (lf 5436448785) (lf 140203773452495) (lf 3506545))) (node (node (node (lf 13355786375) (lf 139654083887216) (lf 13355786375) (lf 13355786375)) (lf 12282405043) (lf 14832853147) (lf 140754468946156)) (node (lf 10182981046450943836164) (lf 8388976669) (lf 14967038159) (lf 3326231)) (node (lf 123705863938193) (lf 1695949) (lf 128108608659625) (lf 3490133)) (node (lf 8560118009301034123400) (lf 1080987069898670224) (lf 8892402629997261095088) (lf 3506557))) (node (node (lf 92368171745412) (lf 828761849185206420) (lf 68725718556749) (lf 141304358887615)) (node (lf 14429642899) (lf 17114325175) (lf 123709890896033) (lf 3162411)) (node (lf 125906229469349) (lf 14832738501) (lf 13429788193594314162220) (lf 3375457)) (node (lf 15906250925) (lf 51132995510293) (lf 2056371) (lf 1474612)))) (node (node (node (node (lf 9798992004) (lf 139649252048936) (lf 9798992004) (lf 9798992004)) (lf 16040452239) (lf 52232641372183) (lf 17248755897)) (node (lf 114909770817679) (lf 9076653869361651925158) (lf 9298167940976811344076) (lf 3162371)) (node (lf 88521223397525) (lf 116561924366468) (lf 130307766132933) (lf 3277119)) (node (lf 96218610196615) (lf 14966972615) (lf 69826572574767) (lf 3539303))) (node (node (node (lf 13221666949) (lf 126458199326806) (lf 13221666949) (lf 13221666949)) (lf 132503030833321) (lf 9076798002144061472918) (lf 17114816731)) (node (lf 12013756563) (lf 16845856923) (lf 140202833862875) (lf 3383707)) (node (lf 999887088542466190) (lf 126457663250566) (lf 131407277777095) (lf 3539273)) (node (lf 10920688686960707141640) (lf 7583965201) (lf 1080995317645164718) (lf 3424627))) (node (node (lf 13355901063) (lf 12282388627) (lf 1810525) (lf 2089087)) (node (lf 99516339626117) (lf 8523341883) (lf 1843297) (lf 3244321)) (node (lf 29139809902597) (lf 1679437) (lf 16175145189) (lf 3424599)) (node (lf 1433773) (lf 5704933395) (lf 1007699) (lf 3408255))) (node (node (lf 112709673787525) (lf 34638307680279) (lf 123709890978005) (lf 9445881521099734106302)) (node (lf 14429905047) (lf 516129) (lf 9445746397716005191840) (lf 3309867)) (node (lf 125905692565637) (lf 15906480269) (lf 132507057823917) (lf 3490145)) (node (lf 1062946280693858444) (lf 1531270608053633044) (lf 1126035161941164210) (lf 1835104)))) (node (node (node (node (lf 4630585349) (lf 123157516910646) (lf 4630585349) (lf 4630585349)) (lf 62125695688745) (lf 1540282755446259734) (lf 140753998905528)) (node (lf 7674638247921714299016) (lf 9076653868811560468630) (lf 9298154428528259072156) (lf 3227907)) (node (lf 121506840682637) (lf 6912860231) (lf 1062977070778040516) (lf 3473729)) (node (lf 127004935774343) (lf 16040714383) (lf 13503584177088541343790) (lf 3211631))) (node (node (node (lf 1543577607) (lf 126458870415456) (lf 1543577607) (lf 1543577607)) (lf 1080961229026328744) (lf 15101272279) (lf 2072701)) (node (lf 29139004465171) (lf 1024059) (lf 15101321431) (lf 3440913)) (node (lf 999903581216882830) (lf 5436383241) (lf 9076870068535266394310) (lf 3260747)) (node (lf 97318121824421) (lf 132505178595473) (lf 1657386792662171728) (lf 3187075))) (node (node (lf 1140924423) (lf 3557187605) (lf 68725718605909) (lf 1720444884832075870)) (node (lf 810733704834072708) (lf 69823216705591) (lf 1585320401457348640) (lf 3227943)) (node (lf 55528894275589) (lf 6241755205) (lf 1080992019110461608) (lf 3359067)) (node (lf 1417261) (lf 14698586323) (lf 679987) (lf 3539327))) (node (node (lf 112711552835717) (lf 1396149973036613654) (lf 121510733455517) (lf 9408965512754617893054)) (node (lf 50029725442067) (lf 1613893) (lf 1859683) (lf 3391797)) (node (lf 1368103) (lf 6376005711) (lf 139104127590605) (lf 3342691)) (node (lf 7449485359) (lf 119311307530437) (lf 2023607) (lf 2064508)))) (node (node (node (node (lf 4630814725) (lf 138550679928886) (lf 4630814725) (lf 4630814725)) (lf 3288670225) (lf 122610110881991) (lf 8523849851)) (node (lf 1543675923) (lf 12416622761) (lf 69825498701915) (lf 3318163)) (node (lf 990879889489084556) (lf 56630687948871) (lf 1062977070777794724) (lf 3211591)) (node (lf 127005875298439) (lf 7583965263) (lf 132507192058031) (lf 3408241))) (node (node (node (lf 4764917767) (lf 139653278580836) (lf 4764917767) (lf 4764917767)) (lf 3691421747) (lf 6376104027) (lf 1711436586065690716)) (node (lf 46731190509573) (lf 1024053) (lf 140202699612375) (lf 3211543)) (node (lf 1297089471455658000) (lf 180325276237832) (lf 9076870068535266164902) (lf 3375445)) (node (lf 101716168335497) (lf 132506252353681) (lf 1657386792527724592) (lf 3391869))) (node (node (lf 2751602697) (lf 101716973740197) (lf 53332555767837) (lf 14093884496544365527102)) (node (lf 47832446984199) (lf 140200551866551) (lf 141302345490649) (lf 3424553)) (node (lf 99517413531813) (lf 14027432133) (lf 62129722662957) (lf 3178845)) (node (lf 3020201997) (lf 14698569875) (lf 2023635) (lf 125353990062096))) (node (node (lf 9731956871) (lf 101717107957911) (lf 123709890928797) (lf 17249067249)) (node (lf 14698127515) (lf 6778691653) (lf 15436906723) (lf 3359031)) (node (lf 56628540153895) (lf 5302181903) (lf 1080994217999302828) (lf 3457381)) (node (lf 91277957943850287122137102) (lf 119311307415701) (lf 16577781975) (lf 117658213859356))))) (node (node (node (node (node (lf 1106053) (lf 125355600674856) (lf 1106053) (lf 1106053)) (lf 11745419407) (lf 990910679573102740) (lf 16577667257)) (node (lf 927837190414786694) (lf 100617327796375) (lf 121510330736797) (lf 141304224686305)) (node (lf 2214830101) (lf 125908377247941) (lf 1603340847750594596) (lf 3522871)) (node (lf 10847144907794660253702) (lf 14966989007) (lf 62129856897103) (lf 3424615))) (node (node (node (lf 11074117765) (lf 138552693194836) (lf 11074117765) (lf 11074117765)) (lf 132503030849705) (lf 8191327264458147414166) (lf 17114833147)) (node (lf 14161191059) (lf 12819325083) (lf 69825364418639) (lf 3482023)) (node (lf 12819062935) (lf 127007486173319) (lf 1612349146651181094) (lf 3424585)) (node (lf 22542605918217) (lf 62128917192781) (lf 140203773452463) (lf 3539313))) (node (node (node (lf 11208351879) (lf 139654889193596) (lf 11208351879) (lf 11208351879)) (lf 12550840499) (lf 14967070875) (lf 140754468946140)) (node (lf 99516339626131) (lf 11658900732827557789724) (lf 17114587351) (lf 3293467)) (node (lf 1351717) (lf 1794253) (lf 16175145191) (lf 3539285)) (node (lf 8560118009301034107016) (lf 1728595) (lf 9445818464106941382832) (lf 3539325))) (node (node (lf 1155085) (lf 99517749035156) (lf 51132995575837) (lf 140204578824383)) (node (lf 118209782145171) (lf 17114325167) (lf 141302345441441) (lf 3195179)) (node (lf 125905424130181) (lf 15906480325) (lf 13429788191944442740780) (lf 3408225)) (node (lf 11611185293) (lf 1531274456545771588) (lf 1859795) (lf 1490998)))) (node (node (node (node (lf 1089541) (lf 123157382692916) (lf 1089541) (lf 1089541)) (lf 8781505959783715618958) (lf 1540282755446358086) (lf 15638143161)) (node (lf 114910844559503) (lf 9076653869361651925142) (lf 8265136760400524181660) (lf 3187075)) (node (lf 86322065875085) (lf 125358017388676) (lf 130307766132901) (lf 3375425)) (node (lf 127005338443943) (lf 16040714439) (lf 69826438291535) (lf 3178861))) (node (node (node (lf 13221798021) (lf 131955757547606) (lf 13221798021) (lf 13221798021)) (lf 132503030833297) (lf 9076798001593970114710) (lf 17114816699)) (node (lf 14161240211) (lf 1126004372998078618) (lf 15101321435) (lf 3178761)) (node (lf 999903581619568790) (lf 5436399685) (lf 128108608413863) (lf 3162443)) (node (lf 1333088032240467976) (lf 62128917192721) (lf 1144046262788145326) (lf 3506547))) (node (node (lf 13356032135) (lf 12550824083) (lf 53332555817045) (lf 69827243663455)) (node (lf 117108525670533) (lf 4228309039) (lf 53332690051105) (lf 3178789)) (node (lf 55528894308389) (lf 5436448837) (lf 132506789388457) (lf 3473751)) (node (lf 1532077) (lf 6107619411) (lf 1007667) (lf 3441023))) (node (node (lf 95118293082253) (lf 1396149973036711974) (lf 139103322218715) (lf 9445881521099733975230)) (node (lf 118209782145159) (lf 4228259873) (lf 9445746397716005126304) (lf 3326251)) (node (lf 125906229436549) (lf 8707854109071898083468) (lf 139104396091597) (lf 3514795)) (node (lf 1433647) (lf 12544200348022960848916) (lf 2089207) (lf 1867876)))) (node (node (node (node (lf 2483134469) (lf 125356540198966) (lf 2483134469) (lf 2483134469)) (lf 7583703087) (lf 122610110882003) (lf 135255501242552)) (node (lf 7674638256168252850316) (lf 101717107974313) (lf 9298167940976408625308) (lf 3252619)) (node (lf 720662262378037388) (lf 6912925767) (lf 1062977070778040484) (lf 3506497)) (node (lf 100617059360903) (lf 8781650092566125265038) (lf 13503584176538181550126) (lf 3285391))) (node (node (node (lf 2617319431) (lf 126459138850916) (lf 2617319431) (lf 2617319431)) (lf 1080961229026328720) (lf 15101272277) (lf 68727732019293)) (node (lf 46731190509587) (lf 8389091357) (lf 140202833862863) (lf 3457297)) (node (lf 1318945) (lf 180325276237892) (lf 9076870068535266394278) (lf 3293515)) (node (lf 101716168335525) (lf 132506252353741) (lf 1657386792662171696) (lf 3219847))) (node (node (lf 2751537159) (lf 29140480991253) (lf 51133398294557) (lf 1720444884832075838)) (node (lf 954848892909928580) (lf 69823216672815) (lf 1585320401457250336) (lf 3309863)) (node (lf 10773132750418941878276) (lf 7315497029) (lf 1941613) (lf 3391835)) (node (lf 401453) (lf 14295916691) (lf 1666398938913718322) (lf 1179664))) (node (node (lf 918828891648401540) (lf 11437260579116744491030) (lf 139103053766813) (lf 17249067261)) (node (lf 1270046982634954770) (lf 5704884293) (lf 6913040483) (lf 3473717)) (node (lf 30239724216359) (lf 7449747535) (lf 139104127590573) (lf 3375461)) (node (lf 4228243495) (lf 117112149942421) (lf 17114783975) (lf 2080894)))) (node (node (node (node (lf 9463472261) (lf 139650191573046) (lf 9463472261) (lf 9463472261)) (lf 7583703081) (lf 119311441649815) (lf 8389615707)) (node (lf 1812111379) (lf 101717040857256) (lf 53332690001999) (lf 3326211)) (node (lf 990879889489035404) (lf 56630687883271) (lf 1892455) (lf 3227975)) (node (lf 819750800968704134) (lf 62128917192783) (lf 140203907735759) (lf 3441009))) (node (node (node (lf 4765048839) (lf 131956831289446) (lf 4765048839) (lf 4765048839)) (lf 3959857203) (lf 104576584825608357357961242) (lf 141304224768237)) (node (lf 46732801187861) (lf 368669) (lf 14967070935) (lf 3227927)) (node (lf 10805813393) (lf 180325276221448) (lf 9076870067985174806694) (lf 3391829)) (node (lf 8560118009301034123428) (lf 1080987069898670284) (lf 141303419347121) (lf 3416479))) (node (node (lf 9740061023700435124228) (lf 101716973625493) (lf 68725987057741) (lf 141304358985967)) (node (lf 1252030384766599174) (lf 17114325179) (lf 123710025179297) (lf 3457321)) (node (lf 95119098552453) (lf 14832771277) (lf 68727060930637) (lf 3277149)) (node (lf 7315234853) (lf 981902380739747986) (lf 2023603) (lf 131951059927056))) (node (node (lf 11745239183) (lf 105015777091751) (lf 139103322218701) (lf 17249067233)) (node (lf 120407060603027) (lf 5704818693) (lf 1876069) (lf 3408183)) (node (lf 56627600613383) (lf 7449862223) (lf 1135039063399170220) (lf 3506533)) (node (lf 11879702695) (lf 990910679573217476) (lf 16577781943) (lf 123155772080156))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x12424c317081d 0xa4a425c0db01ba 0x1da2145c28b0bbe 0x5a413442938f66) (w 0x914147484d819a 0x3340b18268909f 0x214e30e865890a3 0xf9a42ac3c90821)) (q (w 0x1d0c42bc63d0b9a 0x1df435286a70f82 0x156417e850b0ef6 0x216e2e6865890b3) (w 0x1e7442ec7bf0ef1 0x21861b4807690bf 0x218e2fc84c30849 0x1c8c432c7cb0e91))) (q (q (w 0x21a63e586fc90cf 0x1d9c435c7bf0f79 0x5dc137486d8c7a 0x1ba40ac81cb05ae) (w 0x1a5434786970d9e 0x14da437c0050d1a 0x195a438c5df0bd2 0x178c33548738b0a)) (q (w 0x173c13848758bba 0x1aa43e787050cb2 0x21de3a687510d4a 0x21e625c84af0695) (w 0xb443dc0c90019 0x190a43ec3ff0802 0xf241f5487f8c4e 0x10a42fe832c9103)))) (q (q (q (w 0x1f2c3e44883884e 0x3e40638116910b 0x109c2ee842c910f 0x10b6435879c884f) (w 0x402444c5b50c7a 0x21fa445c24d0496 0x15a4410488d8cee 0x190a447c825104e)) (q (w 0x13dc29248918bb2 0x1d243e5873c9127 0xf2420783e9112b 0x225e3db873087d3) (w 0x1d9244cc6270c8d 0x22763e4889b8f96 0x22541f6489f89ae 0x1ab43d485d69143))) (q (q (w 0x228e33d88988f53 0x1842452c2e703a5 0x1e8c3a748a78cee 0xb9414548a98f12) (w 0x22b62e885089157 0x22be2fd82e5051d 0x1d9c458c7bf0e7d 0x22d645787f69167)) (q (w 0x1db244dc89b0e91 0x22de38b876d8ede 0x22d43f348b989ae 0x22ee3d98740916b) (w 0x103c45ec5cd0ca9 0x23060b28518917f 0x1962461c6270c89 0x65402848c585a2))))) (q (q (q (q (w 0x23263e5870e918f 0x1c3a06fc6bd01bd 0x232e179826f10d2 0x98a466c15d03a5) (w 0x1af407048cf8bbe 0x234e37e826e91a3 0xb6246ac5570c91 0x8fe2e7823f0caa)) (q (w 0xb662f785f31061 0x1e0c418c7cb0f35 0x23662b4864a91af 0x16f234ec69d0d85) (w 0x1d8c39b46c390be 0x236e0e583430dda 0x98a46ec5f50c29 0x238606588df8492))) (q (q (w 0x22fa471c0cb0019 0x191a1bec37d0702 0x1a843774381889a 0x17ec14746ef8396) (w 0x239642d840e917f 0xbca473c76709b1 0x1ec435f48e98592 0x23ae24484008d7f)) (q (w 0x23b623a84870695 0x74a362c6a10d89 0x1efc37a48ef83c6 0x122c2b7864a91e3) (w 0x1d143b786f891e7 0x23d61f686f984b6 0x1e8c3a148f7847a 0x14241f688f98efa)))) (q (q (q (w 0x23f645984d891f7 0x23fe0c985ff0a79 0x1fba16ec2dd03a5 0x23243e449018ab2) (w 0x240e47e83f09193 0x184a482c76f0e89 0x1fd2483c5ef0cee 0xa74309490988b6)) (q (w 0x24362f5842a9217 0x109a487c5570c95 0x1f2c3c14911896a 0x196248ac7771227) (w 0x17ac14849178c42 0x11dc1a549198bba 0x1bb637681ca9237 0x1f2248ec5ef0c29))) (q (q (w 0x196c2dd88319062 0x24864188656923f 0xd2a491c4830c8d 0x3fc225492586ca) (w 0x120c3f040ff87ba 0x249e464887287bb 0xa42494c85b0821 0x914131492b8c02)) (q (w 0x1ab437e8272925b 0x24c6476887c925f 0x238a499c7b30f81 0x1e742de48e381a6) (w 0x24de16187e0926b 0x1fd43f483d31262 0x1f9414c87e69273 0x220c24c88c49277)))))) (q (q (q (q (q (w 0x9d413780d90b9e 0x1c3c35686fd0f92 0x9ba49ec2d105e6 0x145c3f7493f85a2) (w 0x1f924a0c5570ab2 0x1ecc38949438576 0xd9c2bf49458dba 0x111e22384ca928f)) (q (w 0x2526099812b071a 0x1fda4a5c6310bd9 0x103c16484a10cea 0x253637e874904de) (w 0x324a7c6830fe9 0x4dc09949518146 0x255626c80d912a7 0x1f944abc2bd0fe9))) (q (q (w 0x16f40a3894092b3 0x256e1d4821f0356 0x178c43e848912b1 0x21f64a187e1009e) (w 0x164c1a188970f29 0x25760a381aa912f 0x13c19583d31261 0x17c414f86169263)) (q (w 0xcda4afc1a50a5e 0x101c4b0c72305ea 0x1d2406783a90d5a 0x1284207800d0fe6) (w 0xf1c1eb86830912 0x19d42f689590fee 0xc444af827f04f6 0x185c2988533009e)))) (q (q (q (w 0x21f429785f10c22 0x24c419187eb071a 0x239243ec9430fc2 0x1a9435487cf0ea2) (w 0x128413787010e0a 0x2643eb48e585a2 0x255a4b1c13712bf 0x8f447287f70cee)) (q (w 0x21f43f181930fce 0x1f8449883230fd6 0x5d418887e51286 0x21f629785f10c22) (w 0x1a9c36e87a112b5 0x1c4c38a89658d4a 0x18f422683fe92cf 0x1ef4393833705ea))) (q (q (w 0x51c35186a51282 0x256c0d5879d0f3e 0x100a4b4c21f0752 0xcdc4a082f504be) (w 0x1aa43cf872b0b7a 0x25a436e86e10d4a 0xe3433a85e30c36 0x87c1d487f50622)) (q (w 0x24c449b49698fe6 0x19dc33e87f512d2 0x8143f1861102ea 0x185c14e8299033e) (w 0x4e449e4969809e 0xcac49883d30fc2 0x1d32498c04f02ea 0x103c3e7896b8f66))))) (q (q (q (q (w 0x173c2ea88c512db 0x24e2472c4a111ca 0x24c410f87f30d06 0x1fdc47287eb0646) (w 0xa7449d87e312d2 0x185c308887d04a6 0x13c0ba85f10622 0xf8429885330a5e)) (q (w 0x24c615d87e090fb 0x8cc49cc133027e 0x8ce2e385c103ca 0x1da44b4c7b30e4d) (w 0x135c4b8c33d12df 0x25d609d805d12e7 0x1fcc1d489390fae 0x66413f87e30466))) (q (q (w 0x24ec3f382830536 0x8ce0ba88e50942 0xa744bbc2bd0fc9 0x8143fa819f12f3) (w 0x19ac339862704fe 0x8ce2f882330fee 0x1c024bdc6270cd5 0x9bc4bec7cf0f66)) (q (w 0x1744b1497f8cb2 0x1d9419e84d700a6 0x183411949638e46 0x260602e87d68467) (w 0x1ba44c1c7b10d29 0x14544804985800a 0x261e28a87ee9203 0x145428c81e90afd)))) (q (q (q (w 0x262e31985ec9313 0x26360c988e50fcd 0x96a4c7c1750622 0x1d2437a840f0baa) (w 0x1b6436d86ad0d46 0x5c237ac14f0356 0x145428c85770056 0x238c3f286f50fde)) (q (w 0x1bd63f183110166 0x1e7c4c8c7b30db9 0x51c2de81ab1327 0x265628a85190aae) (w 0x134c1e3844d0809 0x1a943a48769081e 0x128436c86dd0d5a 0x266613487e4932f))) (q (q (w 0x6ac3f78147029e 0xc4437a8997132a 0x14c4297804f02ea 0x16c4326868b0942) (w 0x1bd63f1821f099a 0x36409b82c91291 0x105426b885b132b 0x1d243e48769081e)) (q (w 0x1c8c39386ad0d4a 0x263c37a82f5066e 0x8cc30984cd0752 0xcac1c88385071a) (w 0x17c4188804f0a66 0x1fac250864d0a5e 0x135a37ac87d0866 0x1da420a8853132a))))))) (q (q (q (q (q (q (w 0x1ab435287490f92 0xc4419b87230e4e 0x1fac250864d099a 0x3cc09b8130931f) (w 0x11441e7843f09aa 0x1e5434987310686 0x195416482d30b26 0x1d643b487cf10a6)) (q (w 0x1cca079c61d0942 0xd0c00289839306 0x16c1e780a1132b 0xcec207841500ae) (w 0x3cc35287270e9a 0x1284188898f0742 0xb4c2c940a18fd6 0x263e30e88530caa))) (q (q (w 0x4cc09a813f1115 0xb6c4c5488b851e 0x212c3f3888b050a 0x740d7488b81b2) (w 0x1ccc34b86951116 0x10541e383cf0686 0x1a9436e874d081e 0xeac19a80f30fae)) (q (w 0x128432681750742 0x25a4079498b8fea 0x5600a82fb067a 0xd5c35687bb0c79) (w 0x263c1a187c906aa 0x1a4c34b87950e66 0xf3c44586910d2a 0x1fd430e864d078e)))) (q (q (q (w 0x3cc1aa84d285f7 0x1d3435686a50eca 0x1f5a079c4a10e92 0x103c4ba841505f6) (w 0x2844c5801501e6 0x1fd43f584a10622 0x1a4434980de802b 0x543f140a1800a)) (q (w 0xe341c883710692 0x1a0c4c6804f0656 0x5d428f86f50fe6 0xe141c682330c26) (w 0x10cc3f5832b0722 0x13c299853110fa 0x5629785f10622 0x157c22f886d09a5))) (q (q (w 0x179433a40df8b9a 0x212c3f388b505ca 0xa3a079c0d90fee 0xbee12685ed0cc2) (w 0x1bd609a80f9126d 0x19842f6824912ed 0x3c00686f58dea 0x1ccc34b869501e6)) (q (w 0x36420580df0686 0x37e1e783c70fee 0x25da205c3c70de9 0x4d4080810d04c6) (w 0x179431786610266 0x58c4718268821b 0xa14152819f04a2 0x43433a85ed040a))))) (q (q (q (q (w 0x4361e3840b001a 0x15434a80590009 0x4fc19c86970fae 0xd0c3f082f50e66) (w 0x113422f8463080a 0x4dc391876509b2 0x17b43308131125e 0x3c405180ab0152)) (q (w 0x2622054c17504d6 0x9843f240f18616 0x141c0a3814f0817 0x16f43ce86a30ef2) (w 0x38c00646618ab2 0x19843f780f10deb 0x64c14387e3043e 0x37c08680a90fce))) (q (q (w 0x17442ea83cf07a2 0x14bc0278311078e 0x1fdc3f585310a66 0x2a63f983a90fea) (w 0xcda06fc0e305f5 0x25844c4410d8e46 0x8f4317894c85f7 0x5940b087e503a6)) (q (w 0x198413489768cc3 0x1ab43fa8175031e 0xbee3f983a905f6 0x1aa40a386e10355) (w 0xcdc2bf872b0a2e 0x1f8c0cf821f039a 0x3406f87e705f6 0x3c417a83fd07ea)))) (q (q (q (w 0x13c0ba83111312 0xea429885330a5e 0x260c1a140df8fe6 0x103c209849b01e6) (w 0x72c165827481e7 0x1a4c34886e71096 0x86c10b85970f2a 0x1e6c38285bd0b6a)) (q (w 0x1d243a886ad0d52 0xea417c830101e6 0x174c175826e81e7 0x1de43cf85050b7a) (w 0x1ab435186a50dfa 0xcdc39187250e4e 0x1f9c2ac83a901e6 0x91413240f382ea))) (q (q (w 0x53c3f288e305f7 0x1a9436e81ab028e 0x1f8c10f85bd0f3e 0x1fbc2ac80f30326) (w 0x1fcc1d480a901be 0x1fdc33b867d0fea 0xe341198613002a 0xd241b88391070a)) (q (w 0x10cc3f5832b068a 0x17c428f831110fa 0x14cc297804f02ea 0x2a6250840e802b) (w 0xbd417e8557130d 0x1eec1f3863d01bf 0x103c3a486ad0e7a 0x116c1e484a10c3a)))))) (q (q (q (q (q (w 0x1f5c09d84d881e7 0x79435180950ece 0xf9c28b873f0afe 0xc340148025005e) (w 0x1fd422d898905ea 0x1efc39242338fd2 0xf9c19b86618e7e 0xea411987ef05fa)) (q (w 0x3cc3fb867d0fe6 0x1fa41e487f508b6 0x24e411c40f38622 0x1d243f186ad12c6) (w 0xa0c14d819904fe 0xea449d87e7081e 0x1fdc3f988e50942 0x185c07986770d06))) (q (q (w 0x10e41a28391070a 0xc4420483c90656 0x13c0ba84cd0be2 0x543f485310a5e) (w 0x136445983e681e7 0x19243f7844d05fa 0x4ec0da81e50a2e 0xea43eb8239046e)) (q (w 0x4d20dac1ff0fe6 0x74c20f82ab054a 0x14bc0dd822b0c2e 0xf642f886290bda) (w 0x1f92119c1ff0a62 0xa1414382451272 0x6d4119819f046f 0x1fa4297804f03fe)))) (q (q (q (w 0x18a42f68683002a 0x3cc3f583d90be2 0x4dc04c41b58a62 0x1c3c0d882f300a6) (w 0x9bc37e86ad0db2 0x87c11b87e705a2 0x1e2119c23b02ea 0x584320800d01fe)) (q (w 0x25428c851502ce 0xbd417e80530fde 0x18a41888337067a 0x1c8c35688d2846f) (w 0x64c3f382d1046e 0x13c0ba82330fc6 0x8ec1d485310a5e 0x1f9c16888ca8467))) (q (q (w 0x8de11d81750326 0x117422580fd0fc1 0x1a943b484d9089a 0x1f8c02e833d0e4e) (w 0x1f5c111813b046e 0x1fa418881b50466 0xea433b87f7002a 0x18a42f686830fe6)) (q (w 0xc8c1a583d90be2 0x6d629880f30fd6 0x8ce07e84770895 0x8de0c9893f0fcd) (w 0x16f211cc23b02ea 0x37e10f833701be 0x1e8411c884b8fc6 0x1a9435386fd0e4e))))) (q (q (q (q (w 0x1d943b4876b0d5a 0xea4298852f0622 0x15d428a42398fe6 0x21b617a82fd0fde) (w 0x1a943cf88d50b79 0x21f610f83370e4e 0x24ec09b82d105e5 0x1fbc036814f0126)) (q (w 0x14c02e85170fae 0x6ac0d88557028e 0x1c4c3cf86e10b7a 0x1c9c39586a50d52) (w 0x145a036c21f066e 0x1ab4086488b8aea 0x8f4137810d8dfa 0xa743f387e505a2))) (q (q (w 0x185c03687e30326 0xc441ed8419001a 0x14bc02781750be2 0x434139406d8a62) (w 0x220c3f280d9047a 0x5d4188860d053a 0x18ac2f6410d809e 0x58400681d3049e)) (q (w 0x15d428a85170612 0x232e2e9826e916b 0xb440ba81470a12 0x235611e826e91a7) (w 0xfb405988d31332 0x1a8c37e873f0ef2 0xcdc39187250d5a 0xb4408688b50fde)))) (q (q (q (w 0xc440c9818f0fce 0xc8c02781750be2 0x19dc3fb80f30fd6 0x21b434187f30752) (w 0x14bc29880150fd2 0x4ec029895e821b 0xbcc0d881ff026e 0x5d413582d1033e)) (q (w 0x1c404948b58fc6 0x4e402987d70fc2 0xbcc0d881370276 0x135c076895291a7) (w 0x1f9c46982c90ca6 0x1e7c37085bb116a 0x1a9435487130ed2 0x87c19b87270e56))) (q (q (w 0x21b4036810d0fc6 0x13c0ba8311036a 0x543f485310a5e 0x19dc3fb80f30fd6) (w 0x1b634187f30752 0x11743f0813f023d 0x1cfc1f683e70166 0x21b419b87250d46)) (q (w 0xf141df835f06c6 0x14bc266831100da 0xc8c00a87e90a62 0x1fcc1d480f30fd6) (w 0x47c3f0406d8d06 0xfb41f380b308ba 0xcdc39286a30e7e 0xd7c1b1808d10da)))))))) (q (q (q (q (q (q (q (w 0x1fcc1d484cd077e 0x436245891a811b 0x342bd802d06dd 0x3ec052834b03a6) (w 0x43408f811d01fa 0x3431480fe836b 0x6d4038806b0696 0x8e42f640ff821a)) (q (w 0x8e629883d90c52 0x8e41a5886d07cd 0x13643b386a30e7e 0x14c4297845d0272) (w 0x8e63f983a90646 0x8e43f0813f01fd 0x1b41038087011a 0x14bc02785f10622))) (q (q (w 0xc8c00a87e90a62 0x1fdc34180f30fd6 0xac0f6406d8cee 0x18ac05281d3001a) (w 0x23c324811f023a 0x3fc1df836106c6 0x2360868207010e 0x1f8c047c14f0a11)) (q (w 0x1f94351822b0ef2 0xac066872503da 0x2940e9800d066e 0x47c08e87ef0c56) (w 0xd8c43685150c92 0xf141df835d06c2 0x1962052c10d0622 0x234413b4239913a)))) (q (q (q (w 0x1a443f3869305a2 0x1543f180050326 0x1adc045805d00b2 0x1dac35686a70dfa) (w 0xba21b1c1750eca 0xdbe099812d054e 0xf163f3827701b2 0x74c1a580750019)) (q (w 0x4b416d80fd01f2 0x1203ac0ed0266 0x1c8a02ac05900aa 0xce41e286b790d2) (w 0x1d43f3805505a2 0xd0c39986970d2a 0x135c22c83e30946 0x6d4033836309b2))) (q (q (w 0x3fc3eb82230276 0x14bc0ba8311014a 0x1fcc1d487f70a62 0xf341e585d50ba2) (w 0x13c3f58323011a 0x21b41df4067899a 0x1c3c39188b5066e 0x9bc37e86ad0db2)) (q (w 0x1f8c3f3821f05a2 0x234033818f0332 0x13c0ba84cd0622 0x1fac19185310a5e) (w 0x17543f983a90fee 0x1d6350869e80cf 0xd0c19c873900aa 0x135c22c83e30946))))) (q (q (q (q (w 0xf2c391876509b2 0x9240584055879a 0x1ac43da872e811b 0x7741ad80690686) (w 0x22c2de81ad002e 0x1aa435a879f0dc2 0xcf4393872b0d4a 0x1f9c0c987e300ba)) (q (w 0xc4432b858b04de 0x5e111810302ea 0xd2c2f2886d10f9 0x4d430680fd051e) (w 0x3b43f180871106 0xb443f381930332 0x1bf43e480170592 0x4fc3eb80550d5a))) (q (q (w 0xc440868067026e 0x14c4297804f0be2 0x1fdc07987eb0646 0x1a0c3f983a90cee) (w 0xf2c2ea85cd078e 0x5e00a87e900da 0xbd417e88c10fdd 0x37c11b87e280ab)) (q (w 0x1a9c37e87270f42 0x1da43b586ad0d4a 0x117409c84d90eca 0x1b42ea80170fc2) (w 0x1a0c3fb87f30752 0x14bc0ba83110cee 0x5e00a87e90a62 0x14640f285bf128d)))) (q (q (q (w 0xa740b28517038e 0x17b4317868a80cf 0x74c0068419049e 0x6dc0b081670c2e) (w 0x1fd4033897680d3 0x1fbc034851880db 0x13c26682f505fa 0x6e403687ee80d3)) (q (w 0x173431e89410ab2 0x1a8c39f87bd07ce 0x1fcc03483370e4a 0x1fa43fa845b0622) (w 0xf9c2ea826e80d3 0x1ab435186fd0e7e 0x15419b87230e4a 0xaf43fb87e505a2))) (q (q (w 0x5d418880690cfa 0x1f9c3f487f508b6 0x1b62e8850480d3 0x1a8c39f877907ce) (w 0x416180c2810f 0x1a4c35c86bd01c2 0x9dc39787310d1e 0x12742ea83cd0686)) (q (w 0x1d0442983e707e2 0x1ab435286fd0f92 0x155c31e87bb0f82 0x1714168861d00aa) (w 0xaf411887f70fca 0xeac3f987d70cfa 0xe641d0839b0752 0x64c0c787e700d2)))))) (q (q (q (q (q (w 0x14cc29781750be2 0x1fd422d87eb0a62 0x32000c0150fd2 0x98c02ac0cd018e) (w 0x1f9449d87e1048a 0x1a613582bd0586 0x67a045c24b0bd9 0x402780ff80d2)) (q (w 0x6b600b87f501e6 0x1bfc3b3895504e9 0x1f3c2c986568373 0x9bc25187010d4a) (w 0xbfc06141dd92fe 0x175412183e707d6 0x1a4c35c879503ba 0x72c37286e70d1e))) (q (q (w 0x18f40f082b50586 0x187422d873f0f7a 0x127444b423785a2 0x214c32b83a10736) (w 0x8dc35187cd0372 0x6643f382bd05a2 0x6b40f78207040a 0x16c433e87f70c3a)) (q (w 0x1fd422d81750a3e 0x6b600b80150fd2 0x341af8021023d 0x1c44438091012e) (w 0x4ec3f287e10fae 0xbcc15e82c3026e 0x1da44b2876a846f 0xd6c17684d886b7)))) (q (q (q (w 0x19d4316834b046e 0x133410f868b12ce 0xd6e3f983a90fea 0xd6a1b1c76d09a5) (w 0x17c4103820503fe 0x14cc297804f02ea 0x116c3f583230a62 0x6b400a87e90fea)) (q (w 0x3cc00b80010fc6 0x1c943ce80de835b 0x13c0d680fe86b7 0x3cc00b80010fea) (w 0x3ce2ab8900802f 0x1c140d6c76f0ea1 0x237a1f1c40f078b 0x53c0d545bf818e))) (q (q (w 0x1a8612581d28d3f 0x214a358c0cd1259 0x1d943e784d505da 0x1d243a686ad0d4a) (w 0x1ad622d83c9081e 0x155c2e281ff01fd 0x1eec269863d0732 0x1a43f340ff8eca)) (q (w 0x1f2430e8499118a 0x1ad400080ff0d5a 0x1fdc3fa861d08b6 0x13c188867d0d06) (w 0x543f485330a5e 0x212a07fc0170932 0x14c429783110002 0xcac20480150fd2))))) (q (q (q (q (w 0x1a94393804f071a 0x1dac35387a10ed2 0x3fc3f983a909a6 0x2352000c0170932) (w 0x1f9c3f286b585a2 0x37c3f18193053a 0x185c00086770fee 0x1a9c37e87270f42)) (q (w 0x1da43b586ad0d4a 0xcac269841d0eca 0x5d42f883110752 0x1fa4298852f009e) (w 0x5c1c68499002a 0x1fba000c0ff0fe6 0x33408f40df8a32 0xd2c07c8071001a))) (q (q (w 0x1f5c09b84bf0256 0x81410f8975127a 0xa740cf87e3040e 0xc443f2893b0532) (w 0xe3424c804f02ea 0xea42108423083a 0x12fc038834a8847 0x4ec05287d70136)) (q (w 0x1ab43b284d7026e 0x6ec0de86fd0b96 0xa7c46a897f031e 0x133413582d1047a) (w 0x14c4297804f02ea 0x1fcc1d4838d0932 0x17441f641bd84a6 0x47c0da80b3014a)))) (q (q (q (w 0x1cfc4368071027e 0x25d4351834b0fae 0x1f8c2f6835b0c52 0x1f9c0c9819904f6) (w 0x185c1d48423037a 0x13c188841d0842 0x3fc3f9838d0932 0x1fdc22e87e1089a)) (q (w 0x422d87f50cee 0x13342978531002e 0xcac00a87e90be2 0x60278017071a) (w 0xfaa00bc6290bd9 0x74a052c45d017e 0x18a4315834b0af6 0x3fe086864b0c8e))) (q (q (w 0x17c40dac4390c21 0x1024000852f099a 0x8dc18641bd802a 0x3cc4a08967005e) (w 0x155c2e187f3043e 0xe642e387f281e7 0x1b6c3ce81b912b6 0x3cc31e87bd0d46)) (q (w 0xb443f4845b0c3a 0x191c222813481e7 0x87c0ee41b98c52 0x4dc34982f30f2a) (w 0xd0c38781330e62 0x1bf424e84a30d5a 0x776168826f12fe 0xbcc3ca821f0b25))))))) (q (q (q (q (q (q (w 0x4cc39881370d26 0x195c24e84a30686 0x1a8c3e487110cb2 0xf9c39e873f0d5a) (w 0xd3443681dd0baa 0x6e616881b90696 0xf9c17a82fd01bd 0x1bf412e86ad0e7a)) (q (w 0x173c30d826f0bda 0x37e16881b90b9a 0xea4282885d06b5 0x15d42b787ef0fe6) (w 0x7741a585d310da 0x192c30d86290aae 0x37c22684590c8e 0x7fc07987f50622))) (q (q (w 0x67c0f78207040a 0x24ec14c829d0fc6 0x13c0ba851f0fca 0x543f485310a66) (w 0x107420f84190646 0x184c0de87eb0c22 0x37e000852f0be2 0xaec3fa80ff0fc1)) (q (w 0xa7c0c780f3857a 0x1fac191826b04a6 0x14bc2f88613037a 0x3fe3fb80df0002) (w 0xc8c06f819901e5 0x1f9c0de87eb0002 0x184a06fc7f701fe 0x14bc2f880f392f2)))) (q (q (q (w 0x107419540ff8002 0x67c1028673071a 0xaf449d41b9809e 0x37c07f81b904d6) (w 0x17c430986110a66 0x235207fc0010a5e 0x103c3a886a90e0a 0xa743f241b98592)) (q (w 0x67c1e481b9037b 0x126410287eb0fce 0x19ac336841d04fe 0xc4431386110c26) (w 0x1fd20dcc04f02ea 0x406f81b901fe 0x14bc2f880150fd2 0xf2420740018a66))) (q (q (w 0x37e1d484d8802b 0x3fe2e381e50b81 0x6e6339841d0c21 0x16020eec4330c21) (w 0xcaa11bc5c101fe 0x6ec0cf435b871a 0xd6c339441983fe 0x108631781d286b7)) (q (w 0x1aa4370821f0361 0x108e1d4833d0e56 0x1caa298c3c504e5 0x18be370857b8ede) (w 0x10a2349c1b1067a 0xebc26b46a7897e 0x1ab617e83f08d53 0xf9a19cc2fd0671))))) (q (q (q (q (w 0x22ec3e046bd85fa 0xbd431e83f10e03 0x1cae28b85190aae 0x1a5634b86950009) (w 0x4ba34bc2f510ad 0x133421c474181f6 0x36413a477987c2 0x1f261ec894a8f7b)) (q (w 0x205a425c6ef0f31 0xd5c31e486d85fa 0x1a86350828e90fb 0x1c9c19b48838332) (w 0x221e26c87690d4a 0x1b7244bc24504c1 0x1aac37142938526 0x1b8e35587068dbb))) (q (q (w 0xcf2383c18f03a5 0x1aac37d48b58752 0x1bee4c281ca8d57 0xbea460c16b112d) (w 0x25bc26c42fb8532 0x1ba637481ca91a3 0x234e31e870107d5 0xd0a46fc5cb0a09)) (q (w 0x1e8c3d047338e66 0x16f4480c76b0f43 0xbf4443491b89b2 0xbf419b492f8752) (w 0x19dc33e88429273 0x211c34188449087 0x3f422548439086 0x250631684c1127b)))) (q (q (q (w 0x240a4a3c45d1205 0x2174392494b8752 0x254e10f869e929b 0x98a4aac85d0db5) (w 0x1e8c394495b8056 0x2b605682508e53 0xfb2128c06f03d9 0xa6444b495f8cc2)) (q (w 0x258e07d82ae92c3 0x145a4b2c299109d 0x173c32c49678aee 0x25d622c83e692df) (w 0x1a36347868d0009 0x1a3e351873f07d5 0x1b7a351c8650de5 0x117426a46df8f46))) (q (q (w 0x260e298841292f3 0x37a4c2c0d90829 0x3f41a540df8ece 0xbcc3478710930f) (w 0x2636313866c9317 0x23124c7c3c90151 0x1a963a686a50f9e 0x6ba3a6c30b0a31)) (q (w 0x1bc04b4997829e 0x105444d84d69337 0x267e1178096933b 0x26861eb824d0bd9) (w 0xcaa4d1c0f90161 0x22dc26c49a583ba 0x269e3918938916f 0x26a63b7877f0a15)))))) (q (q (q (q (q (w 0x1bf44d5c7cb0db1 0x26b634185c68dfb 0x2924d7c0fd0235 0x2961e4845d11fa) (w 0x10a247ec5590c79 0xaac2f649b187a6 0x226c26942ad855a 0x9dc1e284129367)) (q (w 0x195441885b684ef 0x26d630e88c4878b 0x6e41ad49b78942 0x13c0cf82050373) (w 0x26e6313895886b7 0x242c4dc84bb0cd5 0x14cc2f8852f06b6 0x6e21adc0010fda))) (q (q (w 0x13c2f8835b04fe 0x17c430985330a5e 0x17c430841b98a5e 0x26e614c861286b7) (w 0x261a0dcc1b90fed 0x21e4099812f0722 0x264e4c981b090f3 0x1fdc4ddc67f0fd9)) (q (w 0x100a0dcc0010372 0x1f2c3bb49bd87a6 0x96c2e98506937f 0x171c1b085c29383) (w 0x271621986169387 0x1972490c9210b6d 0x14924e3c5250b96 0x2624e4c4130ba2)))) (q (q (q (w 0x161432a49cb80fe 0x273e3d987ce939b 0x184a4e8c4370c29 0x17c42a389d38d12) (w 0x150c27d853a93ab 0x1bc08f49d78be2 0x276e330833e93b3 0x1092499c9330ef5)) (q (w 0x256c4b049dd8962 0x12ac212495b848a 0x22b41f649df87b2 0x12ec33749e185fa) (w 0x14ac454841293c7 0x279e3df878493cb 0x27a6026804f0521 0x16ba4f5c49509d1))) (q (q (w 0x164446d49ed871e 0x174429449ef8b1e 0x27ce433833a93e3 0x1e7a4fac4fb0a6d) (w 0x1e1c2db89f78f66 0x27ee3cd85ba93f3 0x16da4fcc9f90a4d 0x1e2c29449fd90be)) (q (w 0x1d463a885d30ede 0x9da4ffc5cb0a49 0x1dea13bc4130ea2 0x23e428247518f66) (w 0x28062ab86448ef7 0x1e224e7c9cf0f0d 0x279c39f47898f46 0x279e1d884f08e7f))))) (q (q (q (q (w 0x280e1d884b109e1 0x14fa3c1c9ab0f05 0x5d44d5c5830622 0x1d164d48744940b) (w 0x14be215852f0521 0x26a60ba80d90521 0x185a3bec7a30ef9 0x1c9a503c5f10a86)) (q (w 0xcfc2de872793ee 0x83a4fbc05d075a 0x17941314a0980fe 0x113405986471417) (w 0x142a506c3e707da 0x98c0a385e51402 0xc4429d4a0f84d2 0x6641464a1182ea))) (q (q (w 0x26c621889b09427 0x67a50ac2f50a11 0x15a43224a178096 0x20be18b882e9433) (w 0x104c28489bf0e91 0x1d2627b831705fa 0x14ea477c20111dd 0x126409949bf808a)) (q (w 0x18f421685bc9437 0x28762f0866c885b 0xcfa50fc5e904c1 0x1d40024a21875a) (w 0x288e02e833e80eb 0x4ca512c19d0521 0xb8c16e4a2780fe 0x28a60b7826485bb)))) (q (q (q (w 0xb8c33682090519 0xa42515c5fb0c4e 0x28b6122884f040a 0x74a517c8c90cb5) (w 0x28c62ec862b145a 0x213a519c4f70a4d 0x257c19d4a358bfe 0x5d4164828a946f)) (q (w 0x87c10e87de9473 0x1c6638d87188fbf 0x14a238dc3ad0b79 0x8d251dc31709ee) (w 0xc5c4f24a3d83c6 0x11c0484a3f8b0a 0x1c06b4a418086 0x12c1464a438016))) (q (q (w 0x291e4e7865a948b 0x1f5a3c3c7b30f0d 0x11ec2004a49875a 0x293627d85349497) (w 0x195a3a2c74507cd 0x16842104a4f8c3a 0xbca528c6730cde 0x178428d4a538e32)) (q (w 0x74c16f866e94ab 0x17643394a578842 0x79c0b946718ce2 0xa44304673804e) (w 0x25962fa896490c3 0x2b20eec5f303b9 0x17d44dc40ad8556 0x26e62f989c48557))))))))) (q (q (q (q (q (q (q (q (w 0x220a4adc29912b5 0x50443c48838bfe 0xdf6253837c90f3 0x8fa110c22113ed) (w 0x1a6c002423f847a 0x1a4634880048d37 0x72a002c6990009 0x1b9c0e546998dca)) (q (w 0x72e37581ca8dcb 0xd0a0fec6f103f9 0x1cc41a146e78e5e 0x1bc639a83428dd7) (w 0xd0a397c7370685 0x1cec1c143438e72 0x1cc63aa843e8707 0x10fa39ac757087d))) (q (q (w 0x1d6421f47378eb6 0x1ce63b984f8887f 0x175a27cc77509f1 0x1eb42eb473b8f56) (w 0x175e3d785d68eab 0xe0a312c7b90c49 0x1f2c39843838f96 0x1cd63df87348e63)) (q (w 0x7f239dc7bf0e75 0x1ecc3aa41fd8f46 0x1cde3b787368eab 0x1b9a34cc7b50d31) (w 0x1edc34846e78f6a 0x1b963db86e48d23 0x1aea375c7b70dd5 0x1ec436846bb8f62)))) (q (q (q (w 0x1b563d886d48da3 0x1ce238fc7b10e3d 0x1e5c00247398f62 0x72e3cb81ca800b) (w 0x1b1a378c7970de1 0x1d8c34d46c78ec6 0x1cbe3b1872e8d37 0x19a3abc8830515)) (q (w 0x53c4e040678aa2 0x1d6e2ff853a8eb3 0x1b8c13847638326 0x10042f186468edf) (w 0x156438d477388f6 0xec4274471b8446 0x21dc42a4775896e 0x1e8e3be85068f2f))) (q (q (w 0x23123d5c4890c95 0x131c4bd47ad8c46 0xac13047af8bf2 0x141c2e5863c8f63) (w 0x26523d9c85d10d6 0xcfa3dac3cd0796 0x234419f47b78752 0x9a40a385088f73)) (q (w 0xfc41f380b30ba2 0x1f2e0f4857c8f7f 0x220e458885d0f7d 0x23462f984330c29) (w 0x5ca4e0c6270cdd 0x984131802b03d2 0x271632586470bca 0x26a4fbc1750355))))) (q (q (q (q (w 0x245a52cc1b300a6 0xe9c1a14917893a 0x17943244a5b873e 0x297e2f1842a94bb) (w 0x258a530c17d1465 0x194c26b4a63848e 0xf641194a658b76 0x2c2119c629097e)) (q (w 0x3e412483db01ca 0x1e9c53240b1818e 0x1e442b34a658ee2 0x227426a4a678e5e) (w 0x29a6227849d122e 0x1cea535c24304e1 0x113c1f345018a02 0x29be24e84d494db))) (q (q (w 0x131c4e04a71889e 0x17e44e04a738bf2 0x29de25e834a94eb 0x28f253cc14704cd) (w 0x18ac3234a7b8406 0xb1c0e5870894fb 0x1c262298a6e858f 0xc3a537c1e302e5)) (q (w 0x14a253fc367005e 0x3442004a8182fa 0x191a542c4891507 0x16142924a8786d6) (w 0x173c1374a8989ee 0x2a360bd82729517 0x2a3e03e806f0121 0xc3a548c5590a09)))) (q (q (q (w 0x47c20283690052 0x17e433a4a9381a2 0x394075800c952b 0x7cc0fa8656952f) (w 0x1b9c3c7856483eb 0x2a6e00d850a9533 0x25ea504c2e11411 0xb944e04a9d8cf2)) (q (w 0x2a862e98528953f 0x2a8e07780e70019 0x2a962b08303010d 0x2a9e01d803d0a51) (w 0x9c2554c4c70cdd 0x131c4234aab8ba6 0x2abe27b8504955b 0x191a54dc1511535))) (q (q (w 0x1e4a558c2670bca 0x188c32c4ab38dde 0xd642824ab5859a 0x2ae627b8aa6956f) (w 0x3255dc5570c85 0x158c31e4abd805e 0x2b0624c8426957f 0x21a561c1470a15)) (q (w 0x2b021a7c34f06a6 0x128c32c4ac18622 0x2b1e3118656958b 0x2b2620183650925) (w 0x25a565c5711185 0xe5a566c081076a 0x2041da859b0646 0x1e442b14acf898a)))))) (q (q (q (q (q (w 0x1e642c94ad18e5e 0x84c10c86ec95a7 0x16740cc853695ab 0xbcc4a281b095af) (w 0x25c64b884d8928b 0xbca56cc3cb07cd 0x1db426c4a2f945e 0x2b763c181b095b7)) (q (w 0x5f42848955035d 0x24cc282495589ee 0x2b7e1e383e69267 0x1952570c2d70dd9) (w 0xc442134ae38b06 0x14d410481d295cb 0x15c42f0862b0a76 0xc3a573c64b0c8e))) (q (q (w 0x2ba6200840306ca 0xed4249813f0125 0x295a249c3490102 0x2b2c53a897b0416) (w 0x225c4ad817294eb 0x22b41f34acb8532 0x10044928402915b 0x19ac2f08536924b)) (q (w 0x2bae2a3867d0b32 0x433585e10a69 0x19f42a38aeb0b32 0x2bb6371878c95d7) (w 0x1cba577c2e714a1 0x1cca578c4a3093a 0xfb2579c4a3093a 0xf2c5364af59162)))) (q (q (q (w 0xf4c219840094db 0x2be633e81dc95ef 0x23ca57dc7d50cb5 0x2b742944afd8d06) (w 0x22ba56ec4f702fa 0x19dc4614aff81da 0x155c22680869603 0x2c0e3138b010c8e)) (q (w 0xefa582c5590b79 0x116c26a4b07870a 0x2c2e2f282649613 0xc82089c11301ad) (w 0xc442174b0d8e3a 0x179c29d4b0f81b2 0x15640434b11885e 0x21742824b1388b6))) (q (q (w 0x99c3398116962b 0x2c661148096962f 0x109258dc61f0c79 0x8240cf4b1d898a) (w 0xfc258fc53b0a6a 0x1c3c1794b219166 0xa4e14981b09647 0xfaa592c17d1289)) (q (w 0x2ca626a8b279166 0x16b23d8c7b104c5 0x2a1c5804b2b8416 0x187449382f2950f) (w 0x2cb61ed800c924f 0x2cbe26a889d0ca9 0x8da598c61d0ca9 0x121443f4b338b3e))))) (q (q (q (q (w 0xb9c336487f8ade 0xb845094b358b42 0x2cde06882629427 0x2b2c32281e912c1) (w 0x99a565c6770c4e 0x184259cc6730bd6 0x216259dc5ef0cfa 0xde426b4b3d88b6)) (q (w 0x141259fc39b066e 0xc3a5a0c2f90ac2 0xc8419b4b4386ce 0x1dfc48283e6968b) (w 0xb3c0c0826e968f 0xddc1b985249693 0x26400f809686e7 0x2d3625e84249697))) (q (q (w 0x14d40dcc1b90a6d 0xcb25a7c5ef0c9a 0x14b62968b51871e 0x124624b83470921) (w 0x25c04c801f00f1 0x1e609c8978803f 0x247204bc6850c29 0x187449044978cfe)) (q (w 0xf7c2f6491d8ab2 0x25e62b486429243 0x28925a9c7d30cb5 0x1e842dd4a258bfe) (w 0x14b6296866a96ab 0x25ca4dfc043137d 0x226c2084973862e 0x14cc0d14b5789aa)))) (q (q (q (w 0x21225acc04f0412 0x1a0c30a4b5b90ca 0x10a41c6832c96bb 0x161c18a852496bf) (w 0x2d8e2c2865a96c3 0x2d962dd890109b1 0x14d25b3c2fd1205 0x1bc04d4b698622)) (q (w 0x163431188da96d7 0x103c32d865906f6 0x14aa5b6c865110a 0x27c442448d791ae) (w 0x15b40b5851693e3 0x2dc62f8861296df 0x1d125b9c5470c25 0x4e4052474585fa))) (q (q (w 0x14d40008536814b 0x16140d68b5296eb 0x13ec28b4b539092 0x2de62a6861296ef) (w 0x13ec28a4b7b8cfa 0x3a40064b7d8a86 0x10aa5c0c0e316ff 0x6744eb4b8387a6)) (q (w 0x17d45228964970b 0x1a0c5bc4a45848a 0x2e2602581a2970f 0x2dd211cc23909a9) (w 0x2e2e2f8854309f6 0x2e362f885430c25 0xe0a5c7c1df1531 0x21942c5831306fa))))))) (q (q (q (q (q (q (w 0x22a4292437d910a 0x2e1a5c8c4150707 0x2a42448c5691122 0x20c42da4a9189ee) (w 0x2e4e2f789c09063 0x2e5627b82fd11f5 0x272643289131391 0xcf25cbc1ff0345)) (q (w 0x11ec3254b998e46 0x2e764e786569737 0x28a25cfc77b07d9 0x3bc5c14ba1819a) (w 0x2e9607482909747 0x27a421a80ef1221 0xfb2488c5f5048a 0x13dc283406d80da))) (q (q (w 0x2ea627d85ec974f 0x2eae1ff802d0801 0x9a413182491579 0xb4443b4bad880a) (w 0x160c5c548778942 0x1e62508078975f 0x4ca2d0c5a10ce1 0x19aa5d8c671041a)) (q (w 0x19c25d9c5f70b32 0x10aa5dac59f096e 0x7a40b84bb78bfa 0x2eee28984049773) (w 0x19c25dec4bb0ce1 0x19225dfc59f0992 0x189c4914bc18912 0x1dbe3b787529787)))) (q (q (q (w 0x13c2491c6851245 0xe342154bc58766 0x10cc2144bc78852 0x19dc5c94bc98be6) (w 0x10041b284029727 0x2b2656484009797 0x2f3637b877d0a11 0x18425e7c21d05e5)) (q (w 0x195a5e8c5f10a8e 0x150c1ad4bd385a2 0x2f5e2f7861097ab 0x50c2784bd98cfe) (w 0x1094026842897b7 0x3ac192842697bb 0xf4c2198bdc97bf 0xe4c2d74be18be6))) (q (q (w 0x2f8e29d85350336 0x17cc21a86890c21 0x2f9e2b4851697cb 0x16d25f4c04b0855) (w 0x2fb62828beb90be 0x217410f83a91269 0x2fbe0a084ec926b 0x2fc611e82d104e1)) (q (w 0x2fce3358b2b0cdd 0x1b8c49f4bf58bde 0x23925fcc78d17ef 0x111420048e582fa) (w 0x178c5ee4bfb8892 0x8f439d4bfd8bb2 0x300625984e897ff 0x15fa601c3d70801))))) (q (q (q (q (w 0x13ec28c4c0583d6 0xffc2f18642980f 0x2f6a604c35d06c2 0xeb42dd4bdb8976) (w 0xf645ee4c0b8446 0x303e2a58616981b 0xcda608c21f0b75 0x2bea609c74f0e52)) (q (w 0xb41344afb8dc6 0x26e428c888b061a 0x196a60ac29d02ca 0x1c404d4c17913e) (w 0x19e453a4c198776 0x306e196842494eb 0xa52353c3d90d4d 0x5d40d84c1d8592))) (q (q (w 0x30861ec8428983f 0xa520e1c1930385 0x19dc30a4c238c02 0x14142268aba984b) (w 0x309e12b873a9577 0x184a614c6830c25 0x8740d94c2b8cfa 0x30be23d83fe985b)) (q (w 0x294a618c1930521 0x151c6144a538592 0x30d636a81889867 0x14620f3c1e702e1) (w 0xec45994c3787fa 0x298a599c681068a 0x298e0e9842105be 0x2cb261cc22f0452)))) (q (q (q (w 0x17f421384290652 0xca403e88c6965b 0x30ee10185ae918f 0x28ec18b81a70675) (w 0x22e2ff808a987b 0xb5616a82d711b5 0x5c261fc4370c21 0x1a0c46c4c41805e)) (q (w 0x311627d87629887 0x91414c80d104c9 0x2e40608074988f 0xb9c33b8aa89893) (w 0xf645a64aa98c4e 0x15e428d4b4d8bf2 0x31162a28c449897 0x1b4406e8a8d02b1))) (q (q (w 0x2a3637686e90d36 0x313610683950b59 0x313e16884a11251 0x1d22628c2fd0a11) (w 0x22a420a47498792 0x252629c3171476 0x284a088c0990222 0x6644fa4a138bfe)) (q (w 0x22f645e841093eb 0x231a62ac16b12cd 0x291c29348c780c2 0x315e1d485ba948f) (w 0x9462cc3670619 0x317621a849698b7 0x184a395c0b30e55 0x195262fc5ef0cfe)))))) (q (q (q (q (q (w 0x2202630c61d0942 0xeac26c4c6388b6 0x319e1c7832a98cb 0x16645a74c698a6e) (w 0x17d414d861698d7 0xdb40f5857c98db 0x31c61fc8b7c98df 0x191a639c5e30809)) (q (w 0xe1c2794c758912 0x31e6310873a98ef 0x16f24fac5ff13e9 0x258a63dc35906a2) (w 0x19f45b949638496 0x31ae2a38c6a96e7 0x292a63ec02f0619 0x2732525c3d30862))) (q (q (w 0xdb46024c7f939e 0x291614c8a44980b 0x30925e4c3d31791 0x17dc5b94c258bde) (w 0x1dd6340877496e7 0x2dd2575c5f715d5 0xd7c6044b758be2 0x2ea62f88ba89813)) (q (w 0x22425d1c6011745 0x17e455448918d06 0x231e07588c69553 0x2a1a552c4651549) (w 0x17fc2974a878c4e 0x124e1a284928a5f 0x30521bec4a706f9 0x19dc5814c158aa2)))) (q (q (q (w 0x14e42ed853c9607 0x14f62f78b7a8a73 0xd3a543c677150d 0xe741be434f86a2) (w 0x29d62fc8a7486fb 0x44a488c2991221 0xd0a089c0070016 0x23a5bdc44f08b2)) (q (w 0x178c5dd4c8189ee 0x1224323864b1562 0x29fc2024bbb81a2 0x191c558864b0bc6) (w 0xfb253fc48901a2 0x31bc08f4c83984e 0x2a9c37d4c6f8c96 0x96c0f982a1013a))) (q (q (w 0x1aac46a82730356 0x5f411e86e30dba 0x32140eb81aa990b 0x96a0ebc17d0dba) (w 0x8f435581d70022 0x1e04198850883af 0x5f429481af03ae 0x27bc39c41d789ee)) (q (w 0x7840fd82a10dd2 0x1f4c31e88530caa 0x6b4435873b0e6a 0x36c04f88550e96) (w 0x1ba204fc3c90486 0x19540f081fb0542 0x21ac3e9863d10a6 0x374209874b035a))))) (q (q (q (q (w 0x1ae435d868d0632 0x7841508ae083f7 0x21ac3e9863d10a6 0x1ba2198c74b035a) (w 0x1ea43dd863d03c2 0x1aee13682a105ae 0xd0c06181050e6d 0x1f343e9873b04aa)) (q (w 0xc5c27c86bb0cb2 0x1d4198840f0626 0x7ec06e86950d36 0x10fc08280f683f7) (w 0x1e3c2b1858b0e5e 0x78415082d70d32 0x1b1c31e88530caa 0x25ac198886b0fa6))) (q (q (w 0x7ec42a874b035a 0xbfc17e83c9013e 0x13e43d4409f85ee 0xc5c06d826d00ea) (w 0x103c20888530632 0xfaa07bc865110a 0xbfc07b873d013e 0x164a04fc3c905fa)) (q (w 0x1bbc3cc84f90ab2 0xa8416b81e10bae 0x18f4189831704da 0x103c20888530caa) (w 0x241443288850f8a 0xf2404f83e70e7a 0x3de0aa825a813f 0xbf4082c9db07cd)))) (q (q (q (w 0x19ec4bd41fb8792 0x17d414d861284ab 0x19cc0a0811e84db 0xcc623b86468543) (w 0x1cfc51d443f8c52 0x1df461e85088b27 0x1cf43a189130e52 0x175e27b83c90d7a)) (q (w 0x237235dc3670c95 0xd9463e46c78532 0x145439bc5170e6b 0x2dea39cc5691122) (w 0x1af41f6878f9892 0x276e2a9826c91bb 0x2a7a4f7cbcd04b5 0xa8c1374a9f8bf6))) (q (q (w 0x232e46585268547 0x14460178511061d 0x13dc570c3170a49 0x32162b8864a979b) (w 0x12a2643c47f0695 0x104a254c6eb0ec2 0x156c2824761862e 0x10ba17cc5d105f2)) (q (w 0x9ca644c5f907b2 0x323606d8c8b8486 0x22c4232887d07cd 0x7e42cb487d90d6) (w 0x1a3435c80c2991f 0x56e367815a9923 0x13b2107c583041d 0x19dc4bd4c7798ee)))))))) (q (q (q (q (q (q (q (w 0x36c06e8c909927 0xedc24084ee992b 0x7c40fc85ba992f 0x326e42e87589933) (w 0x16d42dd81d914cd 0x227e44f89cc83b3 0x9c4137803b01c1 0x1040228426993b)) (q (w 0xd5c2ae88da993f 0x19521abc5090a0e 0x4b2650c621094a 0x129c46d4ca38286) (w 0xecc1a54ca5894a 0x19ec54f4ca78772 0x32a62f38404953f 0x32ae26b835109a9))) (q (q (w 0x32b62f986830c21 0x31b2657c39b11b5 0x17cc5ae4cb18aa2 0x32d621987ea9967) (w 0x32de2a58551106d 0x32e641386831049 0x61a4edc68313b5 0x30a265dc69b0dae)) (q (w 0x32f63f387f50bea 0x20fa65fccb50fd1 0x20be2a9854b105e 0x14da41fc8710521) (w 0x330627d81930a8a 0x207a661c68d0d5d 0x207e13686130bde 0x61637486d50309)))) (q (q (q (w 0x196a36ac5ef1925 0x10d404b4cc5894e 0x33261d4891e998f 0x332e2f785f11081) (w 0x33361cd8313066d 0x96a35dc3650d75 0x8c0df4ccf829e 0x179432141bf838a)) (q (w 0x292652487f299a3 0xc5c18c8c4909f1 0x335614b889699a7 0x17f40ca83290a75) (w 0x336604e8c9099af 0x336e24f849b0e65 0x265266ec2dd0ce9 0x17fc6184cdf85ee))) (q (q (w 0x33862fa8b5c9863 0x14da59ec14f1679 0x17fc6604ce382ea 0x3396022832a9983) (w 0x339e30e84a1013d 0x21ca674c17d11a9 0x2b942954ceb8c3a 0x33b62e98ae095cb)) (q (w 0xa3a1b1c3630f49 0x175a5c4c28d1712 0xc5c19b45d785fa 0x33c62fb866c99df) (w 0x261614a83111309 0x1452679c5590b6d 0x1702620c5171882 0x6c64a4cf5877a))))) (q (q (q (q (w 0x1241b74cf787ce 0x21dc20a4cf9809a 0x119c3994cfb8942 0x33f634a8c9108ae) (w 0x2eaa67fc4350655 0x10a2680c47b07a6 0x161462b4d039232 0xac415c86ee9a0b)) (q (w 0x221442d88489a0f 0x1d43904d0990ca 0xad416088da8e43 0x343617e8c809a17) (w 0x18f24f8c31713e1 0x2ef230fc61f08aa 0x2a841374bbd8592 0x343e37189131543))) (q (q (w 0x34460768919085d 0x282689c5df04c1 0x13c5f44d158172 0x219448989f097d3) (w 0x1a7c3c18a3293e3 0x34664898a609a2f 0x1d942e5891315c1 0x16141d484d7113e)) (q (w 0x1a6c36b4d1b8942 0x21242e88ae09a3b 0x31843e7896b0f0e 0x12842694c618942) (w 0xbac4394d1f8752 0x1e243cd87d10b6e 0x18742c285591226 0x14144a683369a43)))) (q (q (q (w 0x348e11d826e929b 0x236a692c72718ad 0x1af2693c55d0ab6 0x2732380c63d0e02) (w 0x34845444d2992da 0x17443c38ae09a57 0x16144e68d290f9e 0xb445924d29862e)) (q (w 0x34b6024832c964b 0x1952697c2fd07d9 0x2b62698c4a30b1e 0x34d617e8d3388aa) (w 0xc5c1e784a5081d 0x54418285089a6f 0x2b1e1668ac69a73 0xd3e2ad834f0b79))) (q (q (w 0x134a69dc1750519 0x5ec34a4d3d8752 0x87c2de4d3f8dd2 0x350e1e886949a83) (w 0x135426b845114b5 0x351e026832a9a8b 0x1bb26a4c45909b1 0x14aa6a5c2d3059a)) (q (w 0x27fc4394d4d8b0a 0xc326a8c5851a9f 0x5d42954d538012 0x29c454c4d558516) (w 0x2a662e5852694e3 0x32ba6abc585139a 0x5f44f84caf88a2 0x356606e869493e3)))))) (q (q (q (q (q (w 0x1664e80050d81 0xfc2360c24d1345 0xbf44414d5b85fe 0x2f3e09d8bce9abb) (w 0x1a526afc44d09b1 0x52c3764d618182 0x16ea6b2c72f1ac7 0x2a7a6b3c37f06ea)) (q (w 0x2adc1f34a9f8976 0xdec5984ab78606 0x11aa598c4a7081e 0x34ba378c6f10ebe) (w 0x35a6458875f8792 0x6ba6b5c481023d 0x11941a14d6d807e 0x35c617b83429adf))) (q (q (w 0x2f0a4bac30312e9 0x1f843fa8bc38cf6 0xd2a6b9c7ed0fee 0xc4c4ca4d75895a) (w 0x30d43744d7785fe 0x355c51c8b62986b 0x35e60ce853a9473 0x192c55885571585)) (q (w 0x115c23389949587 0x640d94d7b817a 0x30468a4d7d8022 0xdec31083429a2b) (w 0x1ea232cc65b0cb2 0xbdc6bb8cd30c42 0x1ea605c83c905fa 0x1b9a6bfc07d00a1)))) (q (q (q (w 0xd54235875d0626 0x159e1ac856686ab 0x360623284550e65 0xf9a6c1c09d0141) (w 0xc646bb4d719ae2 0x189c50c4d7785ee 0xe46b64d858cf2 0xec01a81ae9adb)) (q (w 0x1bc26b6cd6d0826 0x9c0f34c7b98f6 0x359c21e8c7a804f 0x33a4329852a83cf) (w 0x15c19d443d82fa 0x2dc6bd46538632 0x35ee2a0851498f7 0xcfa535c0db14d5))) (q (q (w 0x15dc0b84d878022 0xdd61ba83369b13 0xa2a6bdc4fb1af5 0xb3c3764d8b81d2) (w 0x363e45886bc9b1b 0x12a201ac0350361 0x16745044d9185aa 0x358a6c9c1990452)) (q (w 0xde41ba4d638d36 0xde644a876086eb 0x153c0b0856d0a2d 0x36560b28268912b) (w 0xc22d0c2e70b41 0x15146034d9780d6 0xac415c86ec9b33 0x3676428800c9b37))))) (q (q (q (q (w 0x9542d28c870c8d 0x95633d86270bee 0x321e06e83190825 0x4ca6cfc4f70a11) (w 0x17dc16f8671189a 0x2ec26d0ca5703a6 0x2fc3f24bb185ce 0x1c42be4da38fc2)) (q (w 0x369608f864900de 0x36826d3c22300bd 0x2f0c3f64da19762 0x15642854da99b46) (w 0x36b60b28d989b57 0x2426d7c0d9115d 0x3ec0e94db180fe 0x47c08d806f1b67))) (q (q (w 0x36de0b28cd49b6b 0x36e617082db03a5 0x33526ddc38f0cd5 0x20c0284cd582ba) (w 0x4ec3544051831a 0x1aa602a87e0831b 0x165c64782cf11a9 0x302e605813c9b7b)) (q (w 0x30c26dfc5890b75 0x2d6c3bb4dc1848a 0x362e0c88d8a96b7 0x2dc63d80751ae1) (w 0x7e40c34d71817a 0x337e17f8cde830f 0x31e26e1c58d0cad 0x13dc55b4c7989f2)))) (q (q (q (w 0x301a55bc85d1162 0xec68a4c0782ca 0xec42774dc58a56 0x1d040e94dc78d0e) (w 0xb246aa4dc99b72 0x372e2c685b69aab 0x373618b89f3081d 0x61e46a81870cb5)) (q (w 0xbf466f807518f1 0x22145e94c7985fe 0x152c634853a9b9f 0x37464f6853698d3) (w 0x317a454c8a90ec1 0x154430b4dd38aa2 0x147460280309bab 0x375e48085ba8063))) (q (q (w 0x2c9a66accd51b71 0x1e61e4807908ba 0x24b406380cd16fd 0x31c66a8964818f) (w 0x28c4ad80d6818f 0x2c9e06383e1125a 0x17b25bfc9370fe9 0x57427e80a71462)) (q (w 0x256c4b08db701ae 0x2c9c6e0892d16fe 0x31c2fa824507c2 0x1ce0398116818f) (w 0x1f92518c6771131 0x33940e240c7818e 0x27b41c781d3045a 0x152c43887630416))))))) (q (q (q (q (q (q (w 0xa4412585e90516 0x1cfc544422d8bea 0x37e45880de8e7f 0x259a593c54b16e1) (w 0xa6c0634cd582c2 0x33961208ca4818f 0xd2a6e0c59d0a6d 0x4ec6324dd98772)) (q (w 0x376e25c834a98cb 0x371a6eec3030de1 0x37c35e4dc78972 0x128443b885481bf) (w 0xf241bc86bc9bbf 0x35c62528d7086f3 0x2e62547c061151d 0x27fa5ccc37d0626))) (q (q (w 0x15dc0e949ff8b0a 0x378e06d8cde9bc3 0x339a46fc8df11f9 0x169c5a74ce788b6) (w 0x16745ba4de58a96 0x1df43e288de9bcf 0x1af42ac8743120a 0x1d8400c8c949bd3)) (q (w 0x217443283ed0a12 0xcdc39287231162 0x37ae1e484f7062e 0x145a06fc13901bd) (w 0x117406f4ded98b2 0x37be33b864681bf 0x1e9a39fc73f07d9 0x23e45064df18e32)))) (q (q (q (w 0x4467e48f9941e 0x5419d86bd06ea 0x1dfc432857b120a 0x142406d80dd0eee) (w 0x13dc18b8b950e92 0x2c02506c2fd0792 0x1422507ca870afa 0x160c29b4b47968e)) (q (w 0x22cc35e4cfd8cae 0x22ce4598d1e9be7 0x226c0544df58d7a 0x18743fa489b9a3e) (w 0x1fcc54487850e76 0x8ec3f8831709ee 0x2a243f94df784ca 0xc5c1f6873d1226))) (q (q (w 0x1fc46fcc3c905fa 0x1a246fb8dfb8166 0xf246fb4dfd8792 0x37f448585531bf6) (w 0x2da419d4df78fde 0x55c32b80130b06 0x1b440ed84f505aa 0x3604282846508aa)) (q (w 0x18742ac8dab11fa 0x1fcc1be87f505fa 0x2214394877d0f8a 0xfb439e8743120a) (w 0x152c0d283c905fa 0x31c3f382690166 0x55e3f78df713aa 0x1fca0edc55313a5))))) (q (q (q (q (w 0x1fc427b85050ab2 0x2cc1f687430efa 0x1fd417e83c904d2 0x317c3fb46d183b6) (w 0x1b444e9c54b0f8b 0x25320abc1570fde 0xc5c368c3a90ab2 0x1fc43f987ed09ee)) (q (w 0x1fbc5b4c7f505fa 0x10e430b85530a96 0x344c20483e102ae 0x37de50687f082af) (w 0x22143ce81f51b95 0x119422a8b6d194a 0xad4160877710ba 0x15646d5885905a2))) (q (q (w 0x187417e83c90fe6 0x7d44e98df683eb 0x51c06387e70fea 0x7d60ed87ef02ae) (w 0x17c40a38df70fcd 0x7d40ab80c710b3 0x152c5b441f58fde 0x31c42c86170aa6)) (q (w 0x10240fa843902ae 0x18620abc7ef07c2 0x1fc20fac5530d06 0x23e242cc685164e) (w 0x1a1417e83c90166 0x1a6c3c8856491f3 0x36c00983530b66 0x1d845e6833b066e)))) (q (q (q (w 0x21944898729190e 0x2e7c39e874303be 0xf2450688f907da 0xc5c27b82fd0c6a) (w 0x17c460741df90b2 0xea40848dea8acb 0x1fcc6fc8d1b1136 0xbf41e487ed0fee)) (q (w 0x7d42b287f1062e 0x1f9c0ef8439184a 0x55c063840907c2 0x316c28b41098fde) (w 0x13ec6038b2700ce 0x31620abc1650aa2 0x77e28c8517005a 0xb443c487d119d5))) (q (q (w 0x1fc43f9858515c2 0x76c3f387f50fee 0x36540ef85db09ea 0x55c0b285511ba6) (w 0x77c132415787c2 0x55a0edc5db0bbe 0x185c48584390d0a 0x4242a8816503b6)) (q (w 0x31e063840907c2 0x42618f818304ed 0x23320abc2d310a5 0x7d61318269048e) (w 0x1f92132c22b151d 0x12041a540c7818e 0x1dec1f3427788e2 0x1dee6f882f2863f)))))) (q (q (q (q (q (w 0x21661be87231999 0x1da466cabb07cd 0x326465d40778766 0x31e14e80c691f3) (w 0xc7a4e9c2fd1bd1 0xbca506c6ff1556 0x16ac33a4a8f842e 0x321c18c89f28b57)) (q (w 0x2aae186898893e7 0x1f9255dc48317dd 0x2bbc52b40c7818e 0x1e243e989c695c3) (w 0x163c207874f035a 0xc7a4e3c31d094e 0x33b41384aef85fa 0x1d4c3a786e30f12))) (q (q (w 0x22c46414b698ec2 0xf243b087490e96 0x14223a4c4f705fa 0x217439d83ed04ae) (w 0x55447b42579162 0x301e10b8dca96db 0x14e2607c2bd018d 0xc5c5444c598b06)) (q (w 0x303e60787f498b7 0x21c2641c19318d1 0x64c618828b0cca 0x346e5ce8a3299db) (w 0x325cfc2fd173d 0x152c6764d9593d2 0x27cc01b89829b97 0x10342944dd38632)))) (q (q (q (w 0x337c5bd83e69bd3 0xac45a489170dde 0x1b8c45887d30572 0x3743a9874b035a) (w 0x33ec4c789c701b6 0x31c11e83c905a2 0x162c46d4cfb862e 0x119422a88da9bd7)) (q (w 0x158e55985629be3 0x26ce1d489b31091 0xc5c42485cb0705 0x161425083839a52) (w 0x1d0616f87409567 0x13ca6fbc2e10529 0x17d46414df9876e 0x5043f04c8381d2))) (q (q (w 0x37f62a8826c9bf7 0x2c9a5f7c4bb17dd 0x348462d4dff8536 0x380e22d89d29c03) (w 0x2f5a702c4390c29 0x1fbc21c87f70aa2 0x31a62f88c6897af 0x31624e7c9cf16c5)) (q (w 0xc6446e4c598622 0x38266668e079272 0x1b24605cc0b05e5 0x32ec34682170b1a) (w 0x1e8435a8a6b190e 0xaec38c86e310ca 0x5543a3873d0e86 0xbf41e488f707da))))) (q (q (q (q (w 0x257c3db46c985a2 0x382e009833a92bf 0xac4371872910de 0xfb43a387430572) (w 0x61a706c23d11ee 0x1a4443488850da6 0x23dc12d82ff0de6 0x1402707c2d1047a)) (q (w 0x1cbc2de83e70c4a 0xd3c26884cf0562 0x1e8438788b105e6 0x8f4138870310d2) (w 0xb3c4ba88da869f 0x22c415c834f0596 0x4ec11182f2869f 0x31241d183428a03))) (q (q (w 0x85c2c68c0a8c4b 0x1f4465d87190f42 0xb44462897f0faa 0x61a366c6950d9a) (w 0x16d24bac6ff0f9a 0x1cec2b383510c9e 0x1e4c1a183e70572 0x104c6248d7719a6)) (q (w 0x1c143d081ad190e 0x18d41e482710e06 0x129c168823d181e 0x31c05c88b1094a) (w 0xcdc39385b48acf 0xd641a8864f0e4f 0x13e41a183e70e76 0x3742068c4919be)))) (q (q (q (w 0x129c11e83c90ace 0x31c05c88b1094a 0xd641a887268acf 0x312466f834307ce) (w 0xc5c2c28b6901ba 0x31c1e480b90ace 0x22c425284a705a2 0xfac17b86f08acf)) (q (w 0x22c42b3864f87da 0x129c60786350792 0x18947064567894a 0x321c2068cdf066e) (w 0x1c943a5827114d6 0x129c25285670dfe 0xb44063823d0792 0x1f443d08c988acf))) (q (q (w 0xb4435a81871976 0x16f2312c6910da6 0x1ca43d0833f1b4e 0xd641a886250e06) (w 0x8f463c834307ce 0x1a343578c491162 0xf8c31243598182 0xf241ac839d0626)) (q (w 0x1e5c06d80dd034a 0x25d406380c105a2 0x1a4436686d30c42 0x31c11e81a50182) (w 0x2d4c3cb80db01ba 0x135a1acc3c905a2 0x1b8c3b2827105da 0x8f442a875310ca)))))))))) (q (w 0xfb46ee83ea87c7 0x104a366c8b10576 0xaec1f683eb06aa 0x1bfc38288b1035a) (w 0xd5611e83c904e2 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,127006949040225),(2,767548818549701475573201682436),(10,1540282755446382662),(11,9335160511064878760114),(15,515044718053547161499015979150),(19,98967322140813),(24,5111761501465224958596606862622853),(26,10920688686960707035143),(40,7305698876042572267655),(42,99516339626118),(51,77682782100701645718757512),(52,12282019965),(54,107606942218116409841975316),(57,6383294111765882896517),(58,224851335888900),(59,68009789024702986265403524),(60,4685909891720541347860),(67,15385071001765033975876),(69,9224412492627606724791),(70,7748447747163028619411),(71,13134536697924198768681),(75,1139545960756215992),(79,314474553411778489919564587063),(80,243207025469734916),(82,3579060210201847570461),(84,12618144956902162448454),(86,100067639189659),(88,118209647976595),(99,92914571714612),(111,4169419077552741957661),(120,623994323909329235074650570885),(121,1153056760107704445),(123,11363649242107861958661),(127,9445818464106941382829),(130,3394583760616229994504),(132,31133049957874784706674695),(134,139103053660317),(136,62870636581021727692275848),(137,995412076687171719),(171,1720444885033271343),(173,14315123789751604518916),(194,17531416839961858464342022),(195,520002970203373528736757681221962320642054),(198,1585329197751713809),(214,3514711),(218,9445840978806006530260),(220,74357719601440902302195838),(222,12416524340),(223,8560118009301034123397),(225,70126220762173494038659208),(229,220455974060076),(235,886454532439467932373360123940),(236,7464233777429770628539699872514124),(237,74659729681894428019957924),(238,140753059373269),(239,8560320698774942154901),(243,911161349783844494285801390108),(250,828761848916811924),(253,3726656681889508229128),(254,128452426897000134244352014),(263,7010555477762455486575),(272,508966136084504593),(278,628943363319091150979375349910),(281,139102919516317),(283,633901471333153050184327495884),(284,38387896215219308503482400),(287,945882303675396962261567692846),(296,8707655931444088512657),(298,9408979015306290381018),(299,1032478868728189097843257540661),(306,6383334645811997974663),(310,140753059111081),(315,123709890871453),(325,855785096552431766),(329,1589797059492626440),(336,68917073743751320328970388),(337,1396149973305188390),(341,140753059111093),(342,1108009767241474203),(355,4575053767648745979932),(362,38386715538020300621275180),(364,16576921686),(366,140200551833772),(380,1603343596529541197),(381,100617461989524),(399,32644723813301223768604740),(408,1153060609606770845),(412,12101519022650443743240),(417,224306412503116),(423,2556296857885827925859191646248496723601461871561387933718),(426,20604981268843650934540521984508477460),(427,7220817623877866079342033702862884),(428,28082517556779478143783204434642960405),(429,140753059504344),(433,1661881595122647120),(439,76774980719648480066453646),(441,1612345298024800335),(442,180326282944580),(444,3800484193329906098198),(446,1860056472676393039),(448,140754468946013),(449,38387564232377724824117330),(482,38387896287285699708436528),(494,139103322218524),(497,240188780588241035893980700694),(500,28413151353713249686683668),(517,101167016476724),(524,833265998501306502),(528,140204578291884),(529,4169401048307872350216),(531,999917878962077846),(534,37783433377477284535599152),(542,7261870199318850177467665080557609),(543,140754468692125),(547,9371954918370892693659),(584,1135030266232471708),(585,623994625845600194305648066696),(587,140202833805496),(596,4649011904371877331020),(636,224307217989731),(640,1441214009675595793),(648,128106796458149),(662,633902378359595183829352505478),(663,4726373431238916359465472586301590),(664,1544764912113598486),(668,1071984270166769830),(670,140203907653816),(689,33853944789819433645621292),(690,127008090030249),(691,28082517556780687143425825257199951900),(701,3514697),(713,1535784104560877606),(720,1153061708514443439),(725,77078245480477032680243375),(735,101167217746067),(747,3800484193329906098217),(783,1711436585126027349),(786,3456788387992056902675892833134933862040780804),(791,2695465),(807,6896326303388851185985661870243860),(809,1477228511097069575),(812,123324527485173324740878398),(816,2793801),(824,1153061708313116862),(825,125355601207437),(838,213856219611140),(839,1878051627853299732),(840,216055242866692),(841,2951794330158475034632),(842,218254266122244),(843,114860497536637747409420373),(844,213858904293420),(845,222652312633348),(846,3318039),(847,10920927384338698674214),(848,74355948497810652302508182),(849,2810165),(850,1544804499364495415),(851,1108005919353659542),(852,99515802632220),(853,3547445),(854,1531279404817883156),(856,828762948898103429),(858,1396185707164639270),(859,2695479),(861,140754468577477),(862,1531279404817883218),(863,3252503),(864,7748456756011550802067),(865,1607847196626649136),(866,3350807),(867,140751985369269),(868,172882219810333073853934883964348073836564),(870,69288524549172498158357863427345915924),(872,37783101282035265012547652),(874,140204713033950),(878,3547433),(879,3481897),(881,3547447),(882,216057927548972),(883,213861052039244),(884,217707194990636),(885,216060075294796),(886,222105241501740),(887,224854020571180),(888,37480242601799905253621788),(890,100615448477828),(892,1535756613347213332),(893,2140029502323630850052),(894,2548009),(896,37783433354955438108090450),(899,1040433780048076967),(900,12987079838376621506589),(908,3547457),(909,1657393389933207569),(911,3252551),(912,179771359150084),(916,3481929),(917,4706086072895540253909463344054357),(919,222657145061452),(920,124826092304153396034289690),(921,217709342736460),(922,121510263562405),(923,71335183677961896854192325),(924,76473450466229846103720120),(925,1878068121400131634),(927,2576145825246207120014071694917652),(928,9408839379524223475862),(930,3984951634066867372068),(932,36876037982436770821087254),(934,8560320698775009263749),(936,3449189),(938,1896082519909613618),(939,8523251547150365327510),(940,107605761626495690282967060),(941,8560329705973257527462),(943,1531279404482338836),(944,1540287703248683030),(945,8560329705973257527465),(950,3514721),(951,1544768760739938326),(953,9445872500154570547348),(954,9408924968811891458255),(956,119311373705301),(957,202864056467488),(958,3481957),(961,2941225),(963,3449191),(964,3481959),(967,29319882602901320300142598),(971,38386863152510234679238678),(976,3481969),(977,1914089222039158820),(980,68623971363843204829874295471754878982),(981,1153060608667197597),(982,1720444882952609847),(983,1153061709319880919),(984,101167217918085),(985,15385147566807594008612),(986,3136320334185749331972),(987,1477242806694608904),(988,3579082725450399875080),(990,1396198901773951014),(991,881516073455075025397207441476),(994,127558449823870),(996,9076816018191838306482),(997,1080994217999302821),(1007,131951059410985),(1039,9445777902019252568118),(1047,1049456372263813191),(1048,1724940787072729168),(1055,609138438975003848568770707606),(1057,141295700902000),(1060,1540287703718486098),(1061,201764276387884),(1062,828761848849604741),(1063,9076653869361651949718),(1064,828761848581169285),(1065,1720444885033271358),(1066,1540282755446382614),(1067,114860497212369227316109380),(1068,4685981954812272042052),(1069,1720444882952806462),(1070,3416421),(1071,3023205),(1072,108313439240333),(1073,9408812373322977894598),(1074,3383639),(1075,2810185),(1076,3383607),(1077,3416445),(1078,1026920776303419446),(1079,421971238504781358268365899946335844483076),(1080,1071984270166614182),(1081,14093884496544566927422),(1082,1153061708313116883),(1083,12655038445049581330454),(1084,8301953676907440742550),(1085,959353042293014660),(1086,15385147574503101579341),(1087,9445881522748665798861),(1088,1531274456680013844),(1089,126037305911851280644087876),(1090,3383679),(1091,3579082725450534387744),(1092,37783433377478385121067088),(1093,9335097462319832735908),(1094,140204713017564),(1095,8744711522236567945300),(1096,1139543212245614776),(1097,1612349146651205702),(1098,1085493419445690537),(1099,101167352160420),(1100,140754603188444),(1101,38387564173824881884545094),(1102,3137889),(1103,314473646385412920766806753312),(1104,1544781406935744532),(1105,140204712927452),(1106,140200551858348),(1107,1148557009711071448),(1108,1616848896913981462),(1109,1148519072331514006),(1110,107606942186586264648056868),(1111,1148519072331612310),(1112,3416405),(1113,12581251477551507538007),(1114,1477242806694625288),(1115,1445708812874547232),(1116,1445708813008764960),(1117,3449173),(1118,115465033918161135642271766),(1119,9408695262688423854230),(1120,1031425482020004013),(1121,140754603188460),(1122,1720444884831944759),(1123,1040449722765156487),(1124,3137857),(1125,108210298332287599078989862),(1126,59157542465595771808195836590479261764),(1127,135802035544212),(1128,140751918506168),(1129,37783433354950489835978772),(1130,1396149973036736550),(1131,1661888742552027174),(1132,1153060609002873052),(1133,3320765255823988736044),(1134,6896269358449091032442938132439046),(1135,940942028867029695485570678852),(1136,117110337872019),(1137,117110136283270),(1138,38387195238940657773371433),(1139,1873550777474744352),(1140,175934678630432),(1141,9335025395928627650708),(1142,121510330744989),(1143,105015844151461),(1144,3416373),(1145,1153060609002676381),(1146,25692699239112873404039188),(1147,25692699239113973116993556),(1148,7464206539423253271344979938164740),(1149,30528992889958886600376340),(1150,14020088513050473963612),(1151,8781695141206178586793),(1152,3023201),(1153,29319845709414273399390228),(1154,3514709),(1155,140204712984760),(1156,138544975421525),(1157,1153056760107802793),(1158,9076770979995400429718),(1159,140754468700269),(1160,1013428125940752519),(1161,3383655),(1162,2941285),(1163,1720444883154198590),(1164,950360688727212182),(1165,34156139337732942207516704),(1166,38388006967750141495722032),(1167,38387564232372776082063408),(1168,619044376919506660841263349906),(1169,139104999973021),(1170,8043753310768959438996),(1171,38388006967746290587664416),(1172,115465033918152339079282710),(1173,7932928714643804045462),(1174,101167352160404),(1175,34155881083315910609518624),(1176,1278005),(1177,1715930838434857028),(1178,1607847196626788393),(1179,1278077),(1180,1477236208819634246),(1181,12415582260),(1182,9224371956933029675165),(1183,1396185707164614694),(1184,1148538865957093533),(1185,1474589),(1186,2287612460464636952584),(1187,29319587432472643843104788),(1188,628941247698974383220416757902),(1189,34155733486841473364394004),(1190,3984951637365066612804),(1191,17248952444),(1192,83023128215684),(1193,10920981453922841731110),(1194,31133566403654604560826376),(1195,2064437),(1196,2064564),(1197,12282404997),(1198,1333156202632519718),(1199,34155733455314626705260552),(1200,12282405028),(1201,1126004372998119581),(1202,104465887043734),(1203,9335097462319832473764),(1204,3449161),(1205,3449175),(1206,1724930340168548422),(1207,1720444882952634419),(1208,3579082725450534092808),(1209,31133418946813199999303688),(1211,1474685),(1212,9445872513900143747292),(1213,9445881522749001547998),(1214,3137847),(1215,38387896201690914952200230),(1216,9664012297),(1217,26297162157928486757777430),(1218,6937193211099269804917620864696407),(1219,113263389155483),(1220,76171182117838041390874820),(1221,27808430166958259168346132),(1222,9445881522749001547966),(1223,12618144956902162473030),(1224,3449129),(1225,1661854653530554376),(1226,3320765255821304053764),(1227,10920927384338228887560),(1228,101166076821556),(1229,62870636653085369849487502),(1230,29319919505397767626555414),(1231,72845455256526777146785932),(1232,9224480046622218576019),(1233,7748434238013413949587),(1234,77380329298372757644959878),(1235,1855538577518755910),(1236,9076626847213795205143),(1237,9076838540034976899143),(1238,9335137999664684073136),(1239,990912325283455124),(1240,9076811516241478590614),(1241,34155954870293305429254226),(1242,1720444885033271351),(1243,14093884498192760496183),(1244,127557778972856),(1245,17249067104),(1246,972895731307806868),(1247,9076843046387410083975),(1248,9445881522749001416894),(1249,9445818464106941358256),(1250,77380587534779237883355304),(1251,4685936913318104653886),(1252,15237506057473788264470),(1253,7674638264415596716168),(1254,14093884496544566927454),(1255,13245334264205454065726),(1256,1153056759638302904),(1257,4612194980716792684626),(1258,132506655137976),(1259,127008962560166),(1260,8117346603139205333137),(1261,139104395649193),(1262,74357239914028594649227462),(1263,9076811514592278274246),(1264,13135613059885548470292),(1265,9445881521099733999806),(1266,33249260460539738727956502),(1267,77380144799411771631329440),(1268,9076694401758298259591),(1269,42540407589477549259031706479166587036),(1270,1144046262788087982),(1271,30528992813381748808515604),(1272,15237474527328594223145),(1273,3210102801381992759303),(1274,8781695141208258961583),(1275,1333157302144147492),(1276,34156213174254881468710950),(1277,1855545176266244144),(1278,1607847196761096240),(1279,13208440781556264263750),(1280,140754468946029),(1281,77380144799408473029337248),(1282,9076838540031285583911),(1283,127008962707640),(1284,8781474434586324025489),(1285,138001058799764),(1286,69122046531144516137217530525982842902),(1287,1148557009308385452),(1288,9076843046387409543207),(1289,1040432681274720431),(1290,1603389776018030628),(1291,819750800968704151),(1292,1153060609606951141),(1293,855771900198109279),(1294,9445881518900173889726),(1295,124806919266468),(1296,1477242804748034056),(1297,1477224662806372369),(1298,8523224525002509566087),(1299,8191210148874247389329),(1300,8449437547608159715461),(1301,77380661434325732129390767),(1302,9076626847213997645974),(1303,4685968442362444513312),(1304,17114833116),(1305,1612349146651205670),(1306,8523251547150365401238),(1307,3136315826187538694152),(1308,7748766889280406320438368174661726),(1309,1612345298226176038),(1310,1080961229026295973),(1311,38387564200843730533793814),(1312,6494006103054195196039),(1313,116558702747783),(1314,104465887043719),(1315,38387453520385336395939878),(1316,16107307089),(1317,1139534415213011092),(1318,9076870068535266418886),(1319,1720444885033402430),(1320,77380661402831873436532908),(1321,238057085599776),(1322,1130533264211607716),(1323,9445881518899099713708),(1324,6004108278935876837928930164154404),(1325,1837530776884428881),(1326,139104060407987),(1327,9261373529272213880982),(1328,13208364209366676987945),(1329,1148517422460141725),(1330,1069618581506742375796047216672),(1331,37480722248671019093557292),(1332,4685909893919564873760),(1333,1396163717401862163),(1334,1531277205727518788),(1335,1026918033095172228),(1336,479138676634410564464328488649847199858720),(1337,1153061709319692478),(1338,1148557009375445207),(1339,1148540514956067020),(1340,99517748903973),(1341,1080995314088083621),(1342,140754468700347),(1343,9445872501803636400285),(1344,13208332681418425950249),(1345,8117540287063797440669),(1346,9335025395928627847325),(1347,17114833101),(1348,13208440776058035019846),(1349,1396183508611162150),(1350,421966752096624259329823143097241952206852),(1351,1441214007326662688),(1352,13134644792563942072388),(1353,68916889244808476659810461),(1354,9408965508355497582782),(1355,14429642884),(1356,1612356293946564646),(1357,13134568224769045602309),(1358,9408979023553701462238),(1359,140204712927415),(1360,108210298300744259745538086),(1361,118209782145156),(1362,1878069770868924493),(1363,1612345298024325127),(1364,140204712845487),(1365,623994323909329235074583462020),(1366,1135029716073300092),(1367,1603340847884836932),(1368,9445872497403442266260),(1369,4685981958111478079570),(1370,210015244501051),(1371,15385048483766427336781),(1372,1612345298225651719),(1373,9445872500154973225117),(1374,108312969494662),(1375,7708216907519667890909368912805932),(1376,972895727079120967),(1377,881490688558689484726147522628),(1378,14093884496543492988990),(1379,210015244632123),(1380,623989487689483388551901184148),(1381,9408979013654204031144),(1382,8892262985418631422092),(1383,1085494518219399313),(1384,33853944789827131569438764),(1385,15053047628335000698926),(1386,222105241526313),(1387,74357830281905344559374511),(1388,1531274456948449348),(1389,1932097572630560800),(1390,31133566412661804285370376),(1391,1531339877957410884),(1392,9445881518900375175340),(1393,1720506457818873950),(1394,886432171481282684980134993958),(1395,633901773749088905377800224966),(1396,8412688192243149996164),(1397,1148550411634589793),(1398,2941239),(1399,3984951637365872042066),(1400,1824027674583752780),(1401,1783495277937418316),(1402,1878047779361161236),(1403,120960709206164),(1404,1148550411701641429),(1405,1400689310483333182),(1406,139104395829405),(1407,1148536114828992690),(1408,17114833132),(1409,15385733114473745129540),(1410,13577366650332836921392),(1411,1080987069898653895),(1412,12987070831177568526368),(1413,1130504673687797908),(1414,14462706768234515324934),(1415,9076798001593969074199),(1416,609136625549340423124380074134),(1417,126035128889805808591347780),(1418,1878060425020194884),(1419,564555368375268550273622294676),(1420,72845455265533976401526924),(1421,1711436585126035547),(1422,9076770979996205965510),(1423,609136625549358428175966994566),(1424,1589821251701473300),(1425,226503556464672),(1426,38387195049768031000723464),(1427,140752992010409),(1428,29319919527918515347783700),(1429,1080995317645164735),(1430,8523395679932774531204),(1431,38387896273767753061204000),(1432,115465033918169381509677135),(1433,77078319244940828349309135),(1434,9445881521099734130863),(1435,959367887847833757),(1436,8412665656650008526989),(1437,140203907678424),(1438,37783101282034714451288105),(1439,12987985061900917964832),(1440,1603350193599430733),(1441,130307430326404),(1442,812187196989031197201966596102),(1443,30528992921485734199197732),(1444,1396172513025081391),(1445,7674638256168252850309),(1446,1148538315999994054),(1447,1148548762434330850),(1448,131407076188294),(1449,38387564200847579160395838),(1450,1914091971422060592),(1451,29319919527919614859411478),(1452,131404995559591),(1453,1607841698129043538),(1454,1139545961829957816),(1455,609136020532996765652402487430),(1456,1612350795918622799),(1457,14093884491596093440062),(1458,34156213124709237045723168),(1459,30528956027997586645581844),(1461,62870636653085369849487496),(1462,250089580634885929502739955717),(1463,8892375604550803300525),(1464,140753059504312),(1465,140203907670200),(1466,1071984270166999137),(1467,1062977070912282788),(1468,1153056760712175800),(1469,1837521980522930254),(1470,129757876101316),(1471,2064540),(1472,12282159236),(1473,9076770979996407218326),(1474,1040457421293019271),(1475,1139545961830064312),(1476,609136019573626447386241253544),(1477,130857387728993),(1478,140752992379064),(1479,37480832969667857997201445),(1480,33249260510085932839911446),(1481,140204712902846),(1482,3800484189481279455252),(1483,1035925232349929606),(1484,4685981949314244141064),(1485,1153060608667295957),(1486,1616862093402554430),(1487,3984951637365402255380),(1488,8449437547608159789189),(1489,7969961830873688367239),(1490,9076626847213796245639),(1491,1603340847884836900),(1492,1126026915805282482),(1493,990910679573217413),(1494,66498779337637093843304582),(1495,127008961847393),(1496,9445881505701805949078),(1497,9445881521099398504670),(1498,9445881516150522241214),(1499,8523368657784919343254),(1500,1067452079008948356),(1501,9445872502353392214173),(1502,1153061708313141311),(1503,1153061708514320574),(1504,1139548160517644445),(1505,140204712927389),(1506,77379554490087314904318097),(1507,9076770979996205965462),(1508,122060220833942),(1509,972894631594926228),(1510,1612349146651205719),(1511,1441205211233591313),(1512,140753663484120),(1513,1720444884832075831),(1514,140752992379096),(1515,77379517560568168892579940),(1516,140203303641304),(1517,9445881507353825247377),(1518,9076798002144061571207),(1519,999917878962151559),(1520,122060220833927),(1521,5152341178370962201361577613508743),(1522,132506722246871),(1523,9335137996365948010660),(1524,9076770979996205637767),(1525,1607847196761096272),(1526,34156213174253781957345348),(1527,9445881507354093748381),(1528,1396185707164639254),(1529,633902378359595187678180262094),(1530,77380661420845722727334094),(1531,1950128461331185702),(1532,1616862088905768998),(1533,986407079945396372),(1534,1130525566757953671),(1535,15385134050509878386741),(1536,77380661308244735987212496),(1537,990910679572709523),(1538,138554573168781),(1539,1657394489444892719),(1540,9445872495206566863053),(1542,9076798003793396162695),(1543,138549807210581),(1544,1657386792661942313),(1545,188571613446212),(1546,9335083949870944788649),(1547,38387453493361538668937248),(1548,72845344589573134576918664),(1549,609136020754362200886062203014),(1550,9076622340864584368191),(1551,1333157302144147464),(1552,9076798003793396162710),(1553,7932955736241568268438),(1554,140204712853688),(1555,126035018141776923609833493),(1556,1139545961830088888),(1557,1148553161084829880),(1558,1333088032106094600),(1559,9335065929974743187652),(1560,8523224525002509721750),(1561,1139545961830080696),(1562,30829748465705265861550086),(1563,70126147164367078200475797),(1564,9408924944619749482641),(1565,1144046262788145329),(1566,886464203846024866999950450725),(1567,1153056760108163285),(1568,71335183677961894102401192),(1569,139104396026076),(1570,1040457421293019305),(1571,959367338091905181),(1572,1842018980395655174),(1573,8449626711987856973988),(1574,131957436235919),(1575,115465033918153988346667030),(1576,1603336999258464292),(1577,3800484194429417340950),(1578,9335097462319832539309),(1579,1657386792662081584),(1580,1044962118283944007),(1581,13208440776058035019863),(1582,140202833797304),(1583,140203303641272),(1584,4686036005155699957847),(1585,12544348973408069525524),(1586,193520556802065),(1587,131406002446470),(1588,8523413693228685508742),(1589,140203907670242),(1590,127557845835945),(1591,633901773527669423096294776980),(1592,8707903660213745164501),(1593,1130524467044843668),(1594,1153060609606721693),(1595,9445746396616225054880),(1596,69288585398873864350756518063218245638),(1597,3431477246561202905094),(1598,116561924366501),(1599,13245334269153927553118),(1600,13134545706772720951337),(1601,8523413693229625057431),(1602,1153060609002799277),(1603,1540278906819895303),(1604,9408839397120100843670),(1605,1396146123604934675),(1606,1396163716931960851),(1607,13503584176538181550119),(1608,1918587496001439842308),(1609,1148557009711120606),(1610,26296165952668867930267652),(1611,77380144799411770892746909),(1612,1657386790648406055),(1613,126041880375618785197236244),(1614,93702007797182400056147986),(1615,999917878961578119),(1616,1720444884026613847),(1617,8302034716959037333646),(1618,38386900045993434027507756),(1619,123709689569425),(1620,1022438075987951764),(1621,1585320401457225760),(1622,1139543212446908631),(1623,309514329703929954547395837996),(1624,125908578394281),(1625,1139543211373158584),(1626,14564368470),(1627,128104446869604),(1628,1157541660789178452),(1629,30829305680793252013326340),(1630,1085495065894158390),(1631,14563328084),(1632,1071983720276615337),(1633,145686498689028),(1634,14093884489945752133694),(1635,1139545960756207800),(1636,38387564232374426289029168),(1637,16576921702),(1638,1477234009930588228),(1639,11363649242107862130708),(1640,1153060608667254963),(1642,9335097462319832473769),(1643,8560329705974398263431),(1644,1918587497101152796676),(1645,1783478785128718412),(1646,77078245480485829779841196),(1647,3320796782121629925382),(1648,1139543211372904631),(1649,9076870068535266394151),(1650,314465485176778209904411656236),(1651,4686035998007800537143),(1652,11437445230550093045801),(1653,14093884498193834369086),(1654,636378257774015576790543966358),(1655,1477237308465479748),(1656,9445881521099197178046),(1657,13577366650333441073200),(1658,77380144857966264442429585),(1659,56494056017969720086927536568496480277),(1660,76774980796214072717869191),(1661,51081801815636898629722167),(1662,7748489605220487460358430080843838),(1663,1013429226996031622),(1664,9335065929974877429893),(1665,609133602681357522099328303254),(1666,13577375657532226019376),(1667,27447959598),(1668,15237582618667923464254),(1669,562999436679675950),(1670,13134545706773861802025),(1671,130881457447797740938911782),(1672,74357129229051205170684070),(1673,135802035544228),(1674,3136189716049103593478),(1675,33249260523574189116170278),(1676,15237506057474727665705),(1677,38387896273771052065603622),(1678,162179173105668),(1679,12987079847173117673559),(1680,13245334270803194994789),(1681,1396214294936739878),(1682,1481746407194632240),(1683,34156176249234388490338350),(1684,4686022496006085263447),(1685,4686036006804967432262),(1686,126457663250575),(1687,1531279404348096532),(1688,14093884496543895789647),(1689,1531292598890307652),(1690,1531292599561445461),(1691,1540300898462031959),(1692,13134536697925339521029),(1693,9076653869361651925031),(1694,1585329197751713884),(1695,143617668984422448746939432964),(1696,1657386792527724585),(1697,1787976886391980036),(1698,123323420671532149682978848),(1699,117661570228375),(1700,12986944723789992796192),(1701,222109872152620),(1702,13208440776058034765862),(1703,945894393560868001294238400574),(1704,115465624213973144219205694),(1705,116561924366483),(1706,886420685468218481171663208511),(1707,115465624213973144219402278),(1708,14647106637931078631428),(1709,1531274456545263621),(1710,15385413319317783281749),(1711,1585388571379499040),(1712,14647097629632178044934),(1713,250081419057316350360830394372),(1714,250091091644622525645348741157),(1715,1657386791655301168),(1716,1878056575789867028),(1717,8301958159064376705164),(1718,103374078441400680801665031),(1719,15053106165233746616398),(1720,56494765922113493097670342361179398150),(1721,69277554835484),(1722,1148541615004565708),(1723,3320805793169309999122),(1724,74357498236005667501957255),(1725,1085497268072390852),(1726,1333091880732368901),(1727,7305658333200229924999),(1728,1783494178157273166),(1729,243207025671061508),(1730,140204713058533),(1731,1477224662806208517),(1732,76473302878739515617616004),(1733,855785096552456327),(1734,1819488887966720044),(1735,1878056576125411410),(1736,237713202851774116047855476780),(1737,1085494516071653521),(1738,74356280539203979342659716),(1739,59243416400319521383055493),(1740,1040457421158686884),(1741,27112415278),(1742,6789217063576938889350),(1743,1603338098971279396),(1744,77380661375799826956157078),(1745,98966516178965),(1746,5132068672287477190451355664416913),(1748,9408978987260085706773),(1749,13134644792563807584292),(1750,1040457421158785193),(1751,1148519072331612183),(1752,6494042131851214160008),(1753,95669055627419),(1754,8117351106738832703633),(1755,125906363785385),(1756,12819292332),(1757,77380661420849020725223623),(1758,906265805156997957200971751477),(1759,13577312601638340788271),(1760,74357830281905344559308966),(1761,14093884496544566591535),(1762,7261375016048916912284489927024661),(1763,9335137992517053178016),(1764,67102135280663800793243798),(1765,77682892790150197620842646),(1766,3800452665383399751688),(1767,1860056473280561207),(1768,5152341178370962201361576002699430),(1769,26297162148921287502905351),(1770,1108011416911544489),(1771,1589832798251384880),(1772,1013429776953229457),(1773,123710025187532),(1775,4685909891720541560854),(1776,1139541013222080686),(1777,222855504344242878904793227270),(1778,1148544913740521641),(1779,8892375605650314879073),(1780,108202661326193491427246103),(1781,314470926228473253213881352236),(1782,70126147164364328347664516),(1783,140204713132252),(1784,37782363340203724858834988),(1785,1589826199973699666),(1786,314470925859569905735121412178),(1787,9076622340865188479126),(1788,77380144799410672119685280),(1789,15100813340),(1790,140752857784489),(1791,140752992002217),(1792,4686036006804967432279),(1793,4612194980717128228946),(1794,9445840974407288914104),(1795,462838519409067048494691491238549389869109),(1796,56498842701302129943199644926580654133),(1797,1477219165248200709),(1798,172880059469991910523351234741344533626886),(1799,1416236170932551470708474194115873417180889094)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2753252,get4 s2753252 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2753252 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1bfc3ce8dbd0b69 0xc0c18f808709ee 0x2dec52d83430ab6 0xc145b643038f32) (w 0x1c9e3d085bc860b 0xf9c4c784590cb1 0x1b8c45881ad0faa 0x1e4e1e486ff0e0a)) (q (w 0x14023b7c76f10a9 0x1e661d7813b1172 0x263c32d8523030d 0x1ad43698865110a) (w 0x1cf40aa86e30d22 0xf241f688f70e8e 0x377c06d80dd05a2 0x148e195853e830f))) (q (q (w 0xd6606380bf06b1 0x162c662897d0c49 0x6942278b7b14b6 0x14fe03a82d1018e) (w 0xd5245cc2cb1b19 0x230a1aac4a505a2 0x1a143f649758aee 0xcfa5b4cc0f131f)) (q (w 0x79c1a8822300be 0x1e841a186af0d7a 0x312434688b10e52 0x2fc46e986ff0e06) (w 0x303c31a81a50792 0x2e411e84a5094e 0x2fc2b382fd0182 0x19dc3fb4351818e)))) (q (q (q (w 0x303c5b484a116db 0x2acc2b287f09817 0xf8414d84090872 0x2da460786850792) (w 0x303c34187f30fce 0x331660786770fee 0x334e3a986e317e1 0x31c6628c0b10aa)) (q (w 0x1bfc63c87929b1b 0xea45598b990c4a 0x17c624823d0792 0x37406d868d0d5e) (w 0x2da460587991b1a 0x3040d28cc505a2 0x1b8c4374793818e 0x1d1c15c82b10026))) (q (q (w 0x8f41f6818712be 0x61e5b48ab31c1e 0x189429f868f0dfd 0x1e4c3f942ff85fe) (w 0x1fca29fcc0f0d06 0x36c6078683030e 0x363406e853f1816 0xf240d280c7198a)) (q (w 0xbf46cc87ee830f 0x383c0a3818705ea 0x6941e48ab30fe2 0x3746058b69018e) (w 0x1fcc6628d8d01b6 0x2db429f8c0f0d06 0x2dec2694187981e 0x1ca43b38075199a))))) (q (q (q (q (w 0x257c3a188b10026 0x3741e483ed11ee 0x4e1d483e301b6 0x2b9a1f1c9db0fe5) (w 0x20bc3f987f10be2 0x104c3b0844d0622 0x1c1445881ad07ce 0xf242048bf10dfe)) (q (w 0x191a29fc3e30fce 0x1a3e1a586258c52 0x1f8424181411b8e 0xd0c1a687ed0fe6) (w 0x2fc29f80dd1892 0xf8c3f384a5094e 0x31c2508c0f030e 0x321c06e8cd28a7f))) (q (q (w 0x2e41e4853f19be 0xf8c3f384a5094e 0x1bc229fc0c7181e 0x1c8c19b83e70746) (w 0xc5c48986f18e7a 0x1fbc3f882fd18b6 0xf243f38dfd1bfe 0x2fc0c38c0f0c6a)) (q (w 0x129425384a1018e 0x1e9460347938a7e 0x316c19b8cbb0af6 0x244c1d1855b0d6a) (w 0x3124378834310d2 0x159c06e840d05fa 0x6941e4879306a2 0x2fc05c8c0f0c6a)))) (q (q (q (w 0x129c25080c70182 0x248a1a8c53f094a 0x192c2b7834b0c52 0x1fcc2418dc70906) (w 0x61c3f087ed0282 0x14fe06380bf181e 0x1fc21c1c5850705 0xe0c2b3c7e71bfe)) (q (w 0xd440c383c906b2 0x33ec3f843518a7e 0x276c30887e70be2 0xf843f984390aa6) (w 0x13340c38c0f0812 0x381a29fc35106b3 0x1d2c3a788b10e52 0x1842378c2fd0792))) (q (q (w 0x1fc42f887938a96 0x13342048ab30872 0xf241f083510a7e 0xe9402f4351830e) (w 0x1abc1a1833b066e 0x1b3434680750e4a 0xc1666f8e0d060a 0xd5406e80db081a)) (q (w 0x6941e484a7094a 0xd446078635018e 0x197429086b486ab 0x188437187d30e76) (w 0xc143a9874b035a 0xe9618b89c7002a 0x303c1f183550fcd 0xaec1ee8ae68a43)))))) (q (q (q (q (q (w 0x1fb431a83050622 0x23cc6e3834a860b 0xaec3f084830282 0x1a343ae43dd8876) (w 0xfb41f5846b003a 0x1aac45882bb04b6 0xc4c00a87530e96 0x17c41ee83050682)) (q (w 0x18d40d283c90fe2 0x1fb41a88187181e 0x1dbc06d80dd0aa6 0xe9406382d1047a) (w 0xb443b780dd01b6 0xf8c3f987e7047a 0x18d406381a50792 0xd642908c0f06a2))) (q (q (w 0x1fbc17e873e860b 0x159c18b87e71bfa 0xc141a881870792 0x31a4193868e8683) (w 0x14642ba81b713ae 0xfac17a844d16fa 0x152c1e4840907da 0x32ea0dbc4fb164e)) (q (w 0x1e8400786b5180e 0x1d0c2ab830d0dc6 0x146428b888b0e8e 0x1fc43f784fb036e) (w 0x36c65b8e0f028e 0xe0c3b786c901ba 0x6941e483e106aa 0x8f41a88187181e)))) (q (q (q (w 0xd0418280c705a2 0x37406d82fe836f 0xea45598ddf0026 0x6941e481b70942) (w 0xd04063830506a2 0x22c442e88cc8027 0x1d843a4874b0c36 0x6de27b82fd0792)) (q (w 0x217412b861b1199 0x94c6d442579162 0xc16237864685ff 0x324a12ac62704aa) (w 0x545e684990b06 0xbf412b874b0f0a 0xc5c2f783c909ee 0x1fb45e189308683))) (q (q (w 0x10e43c943518fee 0x332c26683e10fe2 0x303c0c3801306a2 0x1fda1aac409018e) (w 0xd045eb43598026 0xd44266840907c2 0xd5406381870026 0x295a009cc0f06b2)) (q (w 0x240426b41878992 0x15dc0c343518b6a 0x189c3238645021a 0x13dc17e8256830f) (w 0xd565718b7484af 0x103a1acc5310821 0x21a44328913087a 0x53c17e88f4874b))))) (q (q (q (q (w 0x20d45c6883287bb 0xfb61d0833e87c7 0xd2a21dc6f907d5 0x13ba21ec1d30b52) (w 0xdba235c38d070a 0x14862d48393072a 0x14c6106894913ad 0x14fe2d782090416)) (q (w 0x347a2b3cdf309a5 0x31244588b7b0ece 0x1bc4054831911ba 0xbf41e483a910b2) (w 0x1b2602e8a208d5f 0xfaa366c3ab1445 0x1c9a378c3c91166 0x153441b46f98aae))) (q (q (w 0xe4c4e047278a8e 0x37d239fc6270cda 0x148429f47498792 0x1d766338b1e8a7f) (w 0xf743b7c5d311f5 0xa2a1eec14f05fa 0x243c3ac47938412 0xb9c4ba8a568eb3)) (q (w 0xe4c6e447999382 0x14c60cc8530905f 0x36e4298882f0b5d 0xcec43380148a63) (w 0x20de04181d2905f 0xd6606e817b06b1 0x216628a8d890a31 0x14da025c04b0a75)))) (q (q (q (w 0x1d9c26948678b4e 0x1b7c3c481d690df 0x355a0ebc14f0e06 0x14ea459c913110a) (w 0x15f432448cd9ba2 0x1af42268ac28afb 0x23de17e88b110ba 0x17dc0e9870710cd)) (q (w 0x2dd42ce81d290cf 0x25262b885e10c56 0x2ecc451c4db1145 0x15c40e949758c4e) (w 0x18ac56b864b1443 0x74a511c6470bc2 0x8a44e54ae385be 0x20fe2ff883e9397))) (q (q (w 0x96a5b4c1ff0b85 0x258c0e94b9992de 0xb440eb8ce892c7 0x2f5e3f387f103af) (w 0x1fda5b4c20916d1 0x2df2605c29f120e 0x1cde2a684fb0e6e 0x2d2464682cb1519)) (q (w 0x5240a686e319d2 0xf241f5843b0e8e 0x145a0a6c17d047a 0x6d221dcc4103c6) (w 0x53c3a24a8d8bea 0x303e22688988e8b 0x237216fc2df1149 0x22964828ccd0ca6))))))) (q (q (q (q (q (q (w 0xcea46ec31711c9 0x15ec11483171302 0x168c3bf85c70fe2 0x74c28583b115ae) (w 0x18ac2ab85710696 0x23cc32585e10c52 0x2a346d184831246 0x17d4341840907c2)) (q (w 0x194c68a4a8d85fa 0x1fc40db82570e4a 0x53c17e8a8d0a8e 0x9ac34183c907ba) (w 0x11343a241b78fde 0x189c58086470aae 0xa7c5b88bd68e8b 0x2f5e2a38bd6951b))) (q (q (w 0x151c3fb83410fe1 0x302e0db86831816 0x1a0c6058bd71519 0x6de3f287ef036e) (w 0x145428b86bb18f9 0x15a43418a190bc2 0x2f5e1f08a8d8a9a 0x24ea605cdb90265)) (q (w 0x2f5c0db4c5b84d6 0x1d2c054880c836f 0xf2418b82570682 0x6de0db87e284af) (w 0xbf41e4857b1149 0x22962a08b768683 0xd562f0861b06a9 0x191c2ab861b0789)))) (q (q (q (w 0x21946b643c58c96 0x2e9a5ebcc490dba 0x36e43ab49fd93fa 0x31f634d8d9a98f3) (w 0x5dc4a986fd11a9 0xd6463e46fd859e 0xd6637e823d0792 0x5ec1a786db12a5)) (q (w 0x126c1818c4901ba 0x18d41e48359093e 0xc0e10f80b90182 0x10442c58b550e9d) (w 0x312468a8b7b14b6 0xd3e22784a10792 0x235636d874b1ad9 0x1f3c36e896b1ad9))) (q (q (w 0x16346f54b558faa 0xac42e58b550caa 0x235442e85090572 0xf9422c844f069e) (w 0x53c1ac821f0792 0xd3e06080b90942 0x258a1acc62b1bc1 0x235632485771b72)) (q (w 0x122e2ba848b0c85 0x160c2c28b8b0fe1 0x190c2f08c4092c7 0x14fe29f8b8a96ab) (w 0x16dc646c35314cd 0x2241794cb79822 0x7f438781a900f6 0x1ad438188690dbe))))) (q (q (q (q (w 0x366c359858d02ee 0xb4410f869b0d2a 0x2fda044c25900f7 0x6a652387d50ba6) (w 0x11343a786f90c85 0x189c3f889b31092 0x10e43f787f717aa 0x87c1d484cd0812)) (q (w 0xf241f083dd0fe6 0x15c68e818883fb 0x1e944a981b31932 0x53c18183410dc2) (w 0xea405c80c1107a 0xf243a24303843e 0x4dc2268c6e8683 0x2c02359c4d709a6))) (q (q (w 0x1e842de86df8aae 0xd0440086b30ed6 0xea405f80b30606 0x1e3a05fc51f043e) (w 0xc0e1f28653199a 0x1e944b4876d09a6 0x2e2c2c18c110f3e 0x304a05fc3a9017e)) (q (w 0x26cc18b884907ca 0x16f21a0c3a90792 0x191c2ab844d06c6 0xd0442086271602) (w 0x1fcc1d4821f017e 0x15dc41c40bf83fa 0xb9c52b87451602 0xf2442285ef1726)))) (q (q (q (w 0x133c44041fd8932 0x1e7438c88b105e6 0x160c1648c110f4e 0x337a1a0cc931726) (w 0xf9c0d9836380ae 0x22c417984cf04b2 0x1e9c3ce87190dba 0x2e4c2c182c91822)) (q (w 0x17bc1a046539926 0x87c1d484990fee 0x1fdc2f786528683 0xea410f83410172) (w 0x126424f849b03fa 0x134a05fc3c9017e 0x38220fec6270702 0x22c41d483c905fa))) (q (q (w 0xd063b489690ece 0x1694198c3310695 0xd044038b8b0916 0x2943fc862703fa) (w 0xe044d941fd8752 0x189c1e481fd1012 0x169412b880883fb 0x11dc2bb834b100e)) (q (w 0x295c3238a871602 0x12646498b930416 0x17bc05287f903fa 0x202c40683a90c4e) (w 0x2a7c14f40a5817e 0x7f61c08880817f 0x20cc5e182bb1001 0xcc212bc3c907ba)))))) (q (q (q (q (q (w 0x2d3c2d286270916 0x1ffa198c54309f6 0x2dc419880bf0576 0x29417f82570a86) (w 0xd6432540bf8fee 0x22c40fe42578c8e 0xb7440a41fd8e96 0x1134580814d0aee)) (q (w 0x103c24c8b930c8e 0x20cc41a831703fa 0x2f0c1e483dd0c4e 0x2fc3fb8da91262) (w 0x1fba052c7e3014a 0x10241f0843917aa 0x1fc205fc3c907ba 0x7f63f9814d9566))) (q (q (w 0x236a17fc61b0c8d 0xd061be83318572 0x2fe05f83c903f9 0x1d0c3d082b9196d) (w 0x2fc3f641fd843e 0x6646fb40bf814a 0xf241ee87ee86b3 0x194e186885888ef)) (q (w 0x16a42ba832b000e 0x6644fa8b5513ae 0x2dc414f8257039a 0x11dc359c54309f6) (w 0x2fc241840907c2 0x7f432744779262 0x16141c184a7094a 0xf7431a87f30fe2)))) (q (q (q (w 0x24c426681030792 0x2fe05280bf08ee 0x10e45ea86af0fdd 0x10241f087f30fda) (w 0xd3e1a7874883fb 0x21543d4823d1a29 0xc64458886507ce 0x347c44d87670eca)) (q (w 0x269a23bc4a10792 0x193e189839d06fa 0x7f605281fd017d 0x5363f9814d0fd9) (w 0x7f605281fd0792 0x120c059814118dd 0x368c24186b31b46 0x7f405f840907c2))) (q (q (w 0xe946e289c88d5f 0xe64608879b1226 0xe0c24c814109de 0x1fc424183170b0a) (w 0x1abc1e487f31b46 0x1f8c05280bf03fa 0x2fe02b88b4814b 0x127c24d8cdf1aee)) (q (w 0x1db418183e709a6 0x1e7c3d288b112d2 0x2e41d483c90f3a 0xb34169834083fb) (w 0x258c62b891f0f36 0x12841d4821f0fde 0xf743788459089e 0x1a145b687ed0792))))) (q (q (q (q (w 0x1c8c0a48bd68683 0x162c53383430e5a 0x16f422c844f0606 0xf240fe84771822) (w 0xd3c1d4821f0c6a 0x7f642f8d408293 0xe741be858b13f5 0xccc60f89d68607)) (q (w 0x1e842078c110622 0x1f3c3e886dd12d6 0xcce10f8ca10faa 0x1fcc1a081490fd9) (w 0x296052868516da 0x1f8a0a4c2171b35 0x1b7c6a040a5814a 0x1f921a0c7430f42))) (q (q (w 0x1eda052c1b7014a 0x446be81b78c5e 0x95e2418256869f 0x1cb466c86dd1af9) (w 0xbf40fd833f18f6 0xdf62d389f483f7 0xf7a1acc5ff06b1 0x3502057c0af0892)) (q (w 0x2bc15743a58f42 0x6c2157c24b0116 0x83429143dd80ae 0x3222041c0850106) (w 0x17cc6634449897a 0x148e2188d0088ef 0x29d2317c5ff15ad 0x17ec66e46af898e)))) (q (q (q (w 0x1b862fe8b108d67 0x340a378c6011a21 0xa6c6e546f98c02 0x1ea62a389488e8b) (w 0x422290c5a50a41 0x153439c410981ba 0x20e10380828e73 0x2b9a04fc61d013d)) (q (w 0x1c5a142078a92 0x17ac2028513175a 0x122413185e50c92 0xc3a289c0d104d2) (w 0xd9c30c850d1756 0x190c21b85dd07fe 0x1a144e885d908f6 0x1fe65dd8a7e8a93))) (q (q (w 0x952132c13f04c9 0x17c461942558cf6 0x201e0ce8ba48fff 0xf243f081391315) (w 0x270416487ed043e 0x191c226848f0882 0x19dc31383e1150e 0x18442a387f28883)) (q (w 0x17c420483e10872 0x151c4ba8b3a9013 0x202633b88090fe6 0x35cc35683a90681) (w 0x40c323844d0fde 0x202433b86270c6a 0x11062f884409017 0x1104419c4bb04a9)))))))) (q (q (q (q (q (q (q (w 0x952220c8091016 0x11045ea84391146 0x10241f087f70cee 0x28c14742558fc6) (w 0x98c0b580d71b72 0x17d414c889712b6 0xb945c440d7848a 0x17d414c86771456)) (q (w 0x95405287f7048a 0x2e1c2ed87388883 0x202624c87988e73 0x13242608a870695) (w 0x29842c1897b1017 0x19dc2f7873d1226 0x19dc1c083c907d6 0xf2459448358c4e))) (q (q (w 0x1fbc40587989073 0x20d633b85ef106a 0x164e1e485931a5d 0x1e6241ac8350fe1) (w 0x20d43f348418976 0x95422087e30fee 0x17d414c8e0484ab 0x24b440386a88883)) (q (w 0x9142fa829900f2 0x201e24189c480f3 0x120c44b850f0c95 0x16140d48b628a1f) (w 0x2e540d385928353 0x10e467048358792 0x373242ac3e10812 0x21b440c84a1106a)))) (q (q (q (w 0x1ffc42a8815102e 0x20561e483e10e72 0x185a03cc0790fd9 0xf8403c85550872) (w 0x281a03cc5f50812 0x1e420483e10872 0x2156529877080f3 0x20541e480790299)) (q (w 0x1e63f382531276 0xbf441a8317146d 0x1ce43ff87ef0fe2 0x29620a6c3c907c2) (w 0x51c3398a3d09c2 0x284c0a18897138a 0x1ca436487d7048a 0x34bc3a387430dba))) (q (q (w 0xf242a187ef05fa 0x5343f9821f0d8e 0x94c49d86850556 0x143c06b467380f2) (w 0xaac0a686730aaa 0x1a14129893b07c2 0x1fc203cc7e700f2 0x10e43f688dd17a2)) (q (w 0xf8406bc6830812 0x2dec02d8074829b 0x1fbc17e874912be 0x37406d891f12c6) (w 0x377c1d4821f0606 0xf243f687f30942 0x349c5cf450f85a2 0x1d2602d89948ce7))))) (q (q (q (q (w 0xbf449c8a370746 0x205669787430e52 0x20d62508baf1991 0x1f5429b86dd13ed) (w 0xccc0a388c50b06 0xbd466f85190c42 0x13ec2a185f10792 0x36c06e821f0606)) (q (w 0xfc2199c2d10f2e 0x28bc3e688b10216 0x115c3a448598cb6 0xc441f4882f08ce) (w 0xccc42c85830a6a 0xb443cb80dd01b6 0xc0c27d85430be2 0x35b466f4333843e))) (q (q (w 0x1b8c36e886514d6 0xfa61e487a70f36 0x21945358c8719bd 0xcd40d986d910d2) (w 0x155c0a383e91a82 0xf2417a85150a32 0x32342dd4335843e 0xfc43a187a10b6e)) (q (w 0x42e17982bf0216 0x42e0858af50e21 0x1e6c08581e707e1 0x1e144898cdf1162) (w 0x28fc29584a501b6 0xc5c0848b530b0a 0x53428741e782fa 0x5dc6b1414d80f2)))) (q (q (q (w 0x188c49f8d3911f6 0x26021f4c5cf0b96 0x2e7c0d8855719ea 0x14d429c84f502ea) (w 0x5432e83110b06 0x221443287470dba 0x115e1e48d2f0e7a 0x142c2e981a7127d)) (q (w 0x1d41a18353173e 0xbf451b833700b6 0x1df439487470dc6 0x2802233cd2f0e86) (w 0x174c29d8b9f0bc2 0x103413a827102ea 0x129425384670622 0xb443a386e314d6))) (q (q (w 0x34bc39e8865190e 0xef43eb44678792 0x160c108821d135a 0xfa4233865d08ae) (w 0x22143be8a6b190e 0x1cf43a186e310ca 0xf2417e8d2f0e8e 0x151c2f8868505a2)) (q (w 0x115c54687ee88af 0x5f42c9445787c2 0x53422b87f10fde 0x115e1f08a8d00f2) (w 0x9c42e982410ce5 0x16342528815081a 0x321c1f48657118a 0x2194442877d14d6)))))) (q (q (q (q (q (w 0x1d1c39e87430dc6 0x87c18182fd1a5e 0xb441e487f30fde 0x21e21f4c45700f2) (w 0x160c29b8535040a 0x95c32583c50aea 0x1e5c3f080d90906 0x13ec34282d10666)) (q (w 0x95e2f88543043e 0x8841a583b30fad 0x192c27785570aea 0xcce241843f0282) (w 0x6c409b801f1301 0xf1638c86dd05e6 0x1b243eb8143003d 0xe1404283c50e5a))) (q (q (w 0xcac20c819f068a 0x14dc29a8175009e 0xccc3f0810b0b06 0x95c24c84a5066a) (w 0x31543f9821f0606 0x17c42a184fb16e2 0x9ac1e484090c6a 0x534342807905a2)) (q (w 0x7e1f484ff08ae 0x1fc410f830303cd 0x7c16883c90fe6 0x133422b83e909fe) (w 0x1f8c31a8079029a 0x288200fc0a504aa 0x1e6323864b0c56 0x7a042c29b0fcd)))) (q (q (q (w 0x179414a401f8026 0xe3c6a3410b8bb2 0x79e0f085b6829b 0x9566dc8a271b91) (w 0x95e3a38d0f0e79 0x165a199caed0a51 0xb3c18983359096 0x315c6a081e10596)) (q (w 0x1e841798849002a 0x1d943b5871910ca 0x87c1e484d70ee2 0xb3c37741e18752) (w 0x22144788b98878b 0x115e387871107d3 0x53c36d83e90db1 0x119e09c87e087d3))) (q (q (w 0x2cc252c2991259 0x7ec02d8c908a1f 0xc0c41a87ef01be 0x35c3f983a9043e) (w 0xb443f8809d01ba 0x1fdc3f388dd1bbe 0x143c12983c90fc6 0x7c05287ed07c2)) (q (w 0x4244e38c7a81af 0x41c17941098bae 0xc5c0be8d4c820f 0x1fbc2eb87f083f7) (w 0x102421c8bd10702 0x164e33b862707c2 0x1fcc1d483410d79 0xf24323844d0fde))))) (q (q (q (q (w 0xd062c986770c4e 0x17bc1f0854d0369 0x19dc22041b58cee 0xd2c26487988883) (w 0x17bc313843f0916 0x17bc40445938cee 0x4e40f045978cee 0x164c2cb87e10fe6)) (q (w 0xd040da84410fce 0x193405283e10812 0x6ca06bc7e301ae 0x22dc28041b5836e) (w 0x16aa0dbc13b075e 0x1fb20f0c4c905ce 0x16945a740d781ae 0x7a1a0c4fb0a86))) (q (q (w 0x2ac21d7c0a50a1e 0xa8634284830542 0x28321d7c3af0fcd 0x191447b844d0aae) (w 0x9ba220c2fd0c8e 0xc7c2e984f519c6 0x138c2ab834b0a42 0x1914226846f08fe)) (q (w 0x17c413586850c8e 0x14dc290834a863f 0x2b0c0ba847f09c6 0x1d0c2e9877d04de) (w 0xbf413586bd168e 0xd2a280c8f70dfe 0x31ec32583710ade 0x99c0a38501089a)))) (q (q (q (w 0xc7c2f085e50c52 0x2f442f888f70dfe 0x1fbc17e87e10a8e 0x37405982a10d0a) (w 0xc7e16883c901b2 0x178413a8a110825 0x23dc22086ff0e96 0x15c4f944138792)) (q (w 0x1fbc18f84128883 0x1a142f882d10a8e 0x363c388431f8166 0x1104327810718f6) (w 0x1f843f982fd043e 0xb441e4831f0fde 0xc7e3f180b30542 0x1fbc3f081090fe1))) (q (q (w 0x1fdc16887e3063e 0x2cc1e482a1075e 0x42605280d7003e 0xa8605984a50fcd) (w 0x12e408f807709dd 0x5bc2ba834b0282 0x10fc558864b02d6 0x4b203bc6850906)) (q (w 0x138c0e981010106 0x91c124846f09b6 0x17c434282671562 0x83450d80148107) (w 0x50c18889ed0416 0x5d44c089d70a6e 0x13ec2f881ab0366 0x51c04141018a86))))))) (q (q (q (q (q (q (w 0x1fcc10f84090202 0x31545ea83e1151a 0x20e342854309f6 0x4061e48d710f2d) (w 0x36404181fb0fe1 0x22c44c88c870202 0x1c4438988651226 0x87c08383030e1e)) (q (w 0xb443f08a8d0fe6 0xa8403b87f70fc6 0x7c05983c907c2 0x7e08480a501ae) (w 0x1fc42eb844d1bdd 0x189c3f188330fde 0x7c2f786851082 0x1e24550401f81ae))) (q (q (w 0x1de3a9874f0dc6 0x2d22041ca9910e5 0x296168859115f6 0x7a06bc68317a1) (w 0x17bc453401f8026 0x86c10b86ee8203 0x7ee1ae830c8213 0x85e2ed85e9051d)) (q (w 0x160c14a82c90cb5 0x36429d85390bd2 0x221405484110622 0xa8625085ff10ca) (w 0x191a18fca7d03a5 0x3645f843af8bc2 0x17fc2448a228827 0x23c442e87588883)))) (q (q (q (w 0x1fa4220893088df 0x1f942a38683003e 0x110414f87fe8883 0x136e1eb89a28883) (w 0xfa2271c8f11935 0x30fa280c1b305da 0x115c179450f8d0a 0xde01b818888af)) (q (w 0x299412d85b3047d 0x1b7447884e3110a 0x138e0a786db0db2 0x138c4a980370365) (w 0x72c372870d0da6 0xac415c845705a6 0xda0e5c21f029e 0x72a01bc6e50da6))) (q (q (w 0x28c43fb41cb8942 0x1f8424481cb08af 0x72e00f87e90576 0xfa42c68c3512a5) (w 0xac415c82ed1992 0x12842808057043e 0x122422b821f029e 0x147c0e581390fc2)) (q (w 0xda0e5c01f0fd2 0xde15882b903ee 0x1a3a0fbc21f05e6 0x4dc2798c771812) (w 0x1b6c4a981b303ee 0x1a1423d846f0e22 0x87c0e587ed086e 0x1fbc3f987e9029e))))) (q (q (q (q (w 0x7c28f87e50fc6 0x31c421c41cb8882 0x7de06b85691886 0x310c0fb8c3f0e6d) (w 0x150c2f886830ad2 0x1106242834a83ef 0x2e4c3fb44e388e6 0x135c16484990942)) (q (w 0x734298450185e6 0x22f41aa80d911aa 0x160c20487f70942 0x150c28787ed1716) (w 0x7c3f484890be2 0xdf433b818686ab 0x4dc09c87e106aa 0x2194442876d0a02))) (q (q (w 0x1e9c3cd87a50e32 0x87c1d485830b76 0x7dc3f687f31716 0x1fa42f885430a1e) (w 0x10240e587e30fce 0x375c26b41cb803e 0x3241eb88ea86ab 0x1d3401584068a63)) (q (w 0x31d43f045938616 0x33c08f45978576 0x52417945ab80d6 0x4ca2d9cd4b0293) (w 0x26225cc4b90102 0xe1e0408133070e 0x64c14d87450459 0x193e61d81c0845b)))) (q (q (q (w 0x22f2100c20103a5 0x14e443288850b06 0x267426b83110eca 0x1a146ff465d8942) (w 0x14e443889848ce7 0x216c32a82c90b06 0x17fc25082a10b9a 0x70a150c88510ca)) (q (w 0x341408db902be 0x1bb20e1c0e901c6 0x366a140c2b3057e 0xa520e4c5b30392) (w 0x322d9c2dd0496 0x18c006468f819e 0x70c07480e30fae 0x17a432e828d0276))) (q (q (w 0x320c3fb80d90752 0x241c3f9822d0fda 0x2144ed8dff0ce6 0x1f9c2ff81930a96) (w 0x23120e5c4090396 0x186c31387f70942 0x143c2a5829e8ce7 0x7c3f4826b0a92)) (q (w 0x1a8c05446c98be2 0x14e465d831101ee 0x29ac06e817503f2 0x8f428f8bf10d6a) (w 0x165a351c58305a2 0x19ce00f87e90ce6 0x2dd409b85210b5d 0x192c1d782f30f52)))))) (q (q (q (q (q (w 0x32ec0f781f10c8e 0x193a0f8c51f01ee 0x26fc12d88d9028e 0x2e2c4eb8c69071e) (w 0x10240f887ef09f6 0x69432685f104d6 0x29ac35587190a96 0x37406c823d05a2)) (q (w 0x1b8c35a817517e2 0x13520f8c6730faa 0x7c4226848908ce 0x128433987d30eda) (w 0x1ea0f8c01f0fd2 0x5ec02d886914d6 0x333c4a981b30de6 0x1fbc18183e9029e))) (q (q (w 0x184c3f98543043e 0x7c43f1829f0ffe 0x12842f8823d04d6 0xb443f286c90fda) (w 0x36c34d407b8396 0x6b407b8c4f01ba 0x1a8c37f870511e2 0x258c15c86ed0fde)) (q (w 0x216c32d86230b1a 0xb44250823d118a 0x23e20bdc54b034a 0x4dc29f87ef01ee) (w 0x1fb428f83a909ae 0x29ac06c80dd0fe6 0x1e843b68bf10d6a 0x1f443e986e30d56)))) (q (q (q (w 0x9ac204817b0faa 0x1fb4250864d047a 0x3de0d287f305a2 0x333c69383a50ded) (w 0xae437787ef14b6 0x188c2c689630b16 0x8f446289170cb6 0x14fc3f7417b85a2)) (q (w 0x2fc4667813701b2 0x1c6437186ab05e6 0x1f8c10f817b0faa 0x1ec34187f301ee) (w 0x8f4135840905a2 0x1fb4250864d0fca 0x191a03dc1cb0d92 0x126436a85a509c6))) (q (q (w 0x19dc313801f0fd2 0x189c2cb87e481ef 0x7c3f4817b8cee 0x33f203dc07b0fee) (w 0x6b62ec85e10c36 0x1e20e5c3070695 0x64c15041f18332 0xfa61878c72874b)) (q (w 0x8b62a5822d04d9 0xe1418780071349 0x15bc2b489ad1952 0x1dca29fc2271b82) (w 0x6ca327c685086e 0x25f4494467384b2 0x12841688bf110ee 0x81c0c7853e8d47))))) (q (q (q (q (w 0x16742a385f10c96 0xa7c341848900f2 0x369403883e8840f 0x1c6244811f0b56) (w 0x19ca1f4ca131b69 0x81c3ff453f8dba 0x16ae26486d4840f 0x9404946738b4a)) (q (w 0x366a364c30f0052 0xaec06246d38e5e 0x312379c68d0d72 0x1cba062c68d0d72) (w 0x32ac26b8709073e 0x36d21cfc1390392 0x11341f4468d827e 0x347c09b87d70fc2))) (q (q (w 0x19742f4818d073e 0x364641870f0eca 0x2141168193074a 0xea425084090a96) (w 0x7c3f4864f0fda 0xec211408584d6 0xc6618c8057082a 0x3146c183d10821)) (q (w 0xd3e00d834e874b 0x219418c82bb0749 0xe9610f834f0942 0x1f8409b896300e1) (w 0xe7c26b8c110fae 0x1c3c3b2879b031a 0x7c3f480b3074a 0x1f8c3f983a90942)))) (q (q (q (w 0x1fa432787ed010a 0x9ac3f980b3003e 0x1c603d87f70fca 0x196c0ba8c590151) (w 0x2194442893f10b6 0x21616884a110d2 0xe7c062801b1b0d 0x21438787230eca)) (q (w 0x152c35180dd013a 0x1fb41d487f70942 0x2cc00f87e90c9e 0x6363f3823d0fe6) (w 0xc0c06e809d0111 0x1f8c10f86a3069e 0x193c3f687f7031a 0x1fcc059801f0fd2))) (q (q (w 0x1f9403d80710fce 0x32a43bb8a1480e3 0x7c431782a109ea 0x53c498848900f2) (w 0x276c3f181f70fde 0x193c3f687e50812 0x1a0c3fb807b0166 0x1c400f87e90a8e)) (q (w 0x22410389308113 0x7c3f487e500e2 0x165a038c07b0166 0x5ec038407b8c4e) (w 0x1f62038c01f0fd2 0x42a044c21f0446 0x15c34d409d85c2 0x42e085864682f7))))))))) (q (q (q (q (q (q (q (q (w 0x2b4a0c6c07d0125 0xc3c61741f18dde 0x4ac223813283ef 0x16aa103c07f070e) (w 0x2264239834b0b3e 0x2d0c1ff42a190fe 0x314a1c3c6431756 0xa34147817501b2)) (q (w 0x28ec3c18996873f 0xfa61fc8514874b 0xe1a223c5691122 0xe1e2ec85dd0c0e) (w 0xfe40e5862912f1 0x15a45c58b7d0b36 0x174419945ab81ae 0x1fda199c98304e6))) (q (q (w 0x32146dc46078542 0x1bde2f183fe8cbb 0x28ea386c4ad1765 0x13242d0473782fa) (w 0x54418085088e93 0x10544d48a3a8ea7 0x1d6618b88651226 0x7de23d8bab03ed)) (q (w 0x7da3c1c0a301a9 0x178c61747978bc6 0x2e6c3238b430f33 0xa7a3ecc0d30f53) (w 0x165a404c54904d6 0x7de2b781f70bc6 0x165e3ef89810365 0x1e5a40ac47b0fb1)))) (q (q (q (w 0x20be23d86471812 0x25e4287c5d90a1d 0x1e6241ac47b0a9a 0x11ec5cd86470a1a) (w 0x10dc23d86470a1e 0x12de25b84f08a1b 0x143e5df874915c5 0x321418f81ef0501)) (q (w 0xe6c22684530e5e 0x4e426b84d51956 0xe8423084d8863f 0x1e6610982f28e93) (w 0x2166140884b859e 0x31ca42dc05d1859 0x11be23786430166 0x1e6242fc0d10fc1))) (q (q (w 0x8a40e9479985a6 0x34a42e6838290db 0x1bde37b86468707 0x21de5498b39023d) (w 0x21e602d83010f6d 0x21fe2c3831d1125 0x135a43bc0d110ed 0x8a410348818736)) (q (w 0xa041678a8e840f 0x3562449c72f1123 0x19e4150489b81b6 0x229e03887f09147) (w 0x22de1b0835d0a29 0x1cdc3f748bd877e 0x23563f187e70fe2 0x282475c3b70695))))) (q (q (q (q (w 0xf544a048f187a2 0x19243e5826691ef 0x70610181c08f97 0x212420a8ab911e1) (w 0xc5c237874b0f0a 0x7f60fe8ba68407 0x105455c805b11e1 0x342417581b31092)) (q (w 0x1ddc36e88651226 0x128418b814f0f02 0x11be250838285d7 0xa7c48382a10aa9) (w 0x23743fb42a184d6 0x23c63f687e30fe2 0x19dc47842a18542 0x122449842a18542))) (q (q (w 0x1d4c2ab82f50406 0x12841758ba70a12 0x1fbc3fb84f7029e 0x1fca101c7e30fe2) (w 0x1d4e3fb82eb88de 0xa8403d82030fd9 0x19dc341875280f7 0x1fb43f8807b0407)) (q (w 0x7dc5cd407b8fca 0x18420fbc687086e 0x1a1421b8549070e 0x1ec23d81f70aaa) (w 0x1524404893a83ef 0x197203dc07b03ee 0x7de3b284d5089a 0x9142fa839f0eb2)))) (q (q (q (w 0x1284472893b0fce 0x1fbc3f081390c0e 0xc5c12987e30fda 0x1402150c07b0ff2) (w 0x1e343c587190eda 0x23541d4821f0272 0x1f8c3f987ed0fc2 0x155403d82ab0ff2)) (q (w 0x80c3f642a18542 0x1dca101c7f10542 0x80c03d8437102a 0x231203dc2030d0a) (w 0xc7c3b2888505fe 0x114c39842038942 0x194469383d101ea 0xc6443c8d410d2a))) (q (q (w 0x25a43d086e905e6 0xafc159871910ca 0x1d943b4876b0b1a 0x4e426b83550ee2) (w 0x87c18184a10752 0x160c24c835481eb 0x17dc3138cf11382 0xbfe3fc80708543)) (q (w 0x21218ccd930d19 0x13543b2888512de 0x4e41688203089a 0x94c3ff87e11276) (w 0x1284341854700e2 0x1a0c03d80710ff2 0x21634186070fda 0x4e426b88550541)))))) (q (q (q (q (q (w 0x1f841d4821f01ee 0x1c43fc87f30fee 0x226433984e281ef 0x1ec04280f7101a) (w 0x3d43f040f78fda 0x1f8c07ac7f30fde 0x1ec04282ff01ee 0xd9c3e540f78fda)) (q (w 0x101c2f185eb1782 0x344289860d150a 0x3d43fb42038912 0x1ec03882030fc6) (w 0x281462b40f58cee 0x1c943ce869f066e 0x1fb2150c3a90db6 0x21607b808501ea))) (q (q (w 0x10dc327881500e1 0x1ee042807b0d0a 0x2c4a042c38f0b59 0x111424640f585fa) (w 0xa6c3a2881e81ef 0x87c2db42ff8a96 0x14062a38b3a863f 0xbf44f785d511f5)) (q (w 0x10d45ec45ad829e 0x19460698a288c0f 0x1be416484990cb5 0x166c526465d8516) (w 0x1a1e3d081d88ce7 0x34fa2d5c6830b55 0x27a4195469f82ee 0x14ec148859b083e)))) (q (q (q (w 0x60468d46e98a6e 0x13c0cf42d785ae 0xc120cfc5370a6a 0x82c17443058c52) (w 0x1be617e8aae85d3 0xd2a398c5e70849 0x12c45e24745870a 0x1d662ec8a5e8ea7)) (q (w 0x1dce251858b0cb5 0x32923e5c47511ed 0x14d2404c2c1056a 0x20362f884fb0a86) (w 0x20561e48b5b0df1 0xd0a40fc5eb1795 0x17ac212445188a2 0x1a245e848558bbe))) (q (q (w 0x22662a1851890f3 0x6643ab820b107d 0x235c62b4757839a 0x16b42e88d2e91ab) (w 0x23962618a7691af 0xcda452c5691149 0xdce1b988f1862a 0x8f405c80c10009)) (q (w 0x23de05c8d60800b 0x2e4060831b0d29 0x60c18d852a91f7 0x24a61c2832c8a57) (w 0x21ba3bdc77b18ad 0x3d61d4845b01ea 0x215a4a0cb2109a5 0x1e8a2afc2f70abe))))) (q (q (q (q (w 0x12cc4d847a38b96 0x14dc5ec89ec9293 0x257e2f8854313ae 0x258e3e087510df1) (w 0x13b23d4c47b0f51 0x25d6255846d88da 0x24f2235c46b0655 0x10c43d4493d8bb2)) (q (w 0x260e07682548f53 0x26162f984350849 0x79a4c5c67703b9 0x19dc53941e78436) (w 0x157e232855e932b 0x14ec29a82090b5d 0x265e21984028413 0x1d0a4cec06f022d))) (q (q (w 0x1e8e1f588d30f46 0x125a469c67f17dd 0x36441384497886e 0xf246c0889b0822) (w 0x104622a846508b6 0x104418983750029 0x14140a8814b0ba6 0x2194394877d1b56)) (q (w 0x1d1c39e87430dc6 0x12ac5ee431385fa 0xf9c3308cee8823 0x172c57746618792) (w 0x269e31e89a38b9a 0x100a4d4c31b0f69 0x22b2288cbcb0a22 0x1362456c8b110ba)))) (q (q (q (w 0x1a6c42c49b188be 0x19ce1918672937f 0xe2e04d838b0121 0x15344e0c56b0a29) (w 0x271e10f81aa938b 0xcca4e4c21f0ef5 0x265a199c17d062e 0xac4cb49db87a6)) (q (w 0x1092015c3d3005e 0x265e2fe85350726 0x27ce1c78393084d 0x2772025c04b163d) (w 0x27ba4eec5fd0646 0x11e46fc49f789ee 0x27de0a789f693f7 0x13a2500c4ab1841))) (q (q (w 0x2262502c3b10d12 0x12fc0e5489989f6 0x284623a8400941b 0x2032509c30b1b2d) (w 0x6e627d8ccb0372 0x285637286cb0279 0x298250dc32b163d 0x268c3804a21973a)) (q (w 0xb046f84a238792 0x24742c58a27856a 0x1ef2514c2d1043e 0xc4436c842710d2) (w 0x1ee23decadd0362 0x2c52515c13b00ba 0x16d4444879d0b96 0x24046a048898ab2))))))) (q (q (q (q (q (q (w 0x265617289949203 0x5d4188890d0529 0x2882292c5270a4a 0x1e34371817d1516) (w 0x5f40d4452794c2 0xc8c58e41a985a2 0x1d5c4f6883e921b 0x2a5c5964757883e)) (q (w 0x28de00380d49443 0xc8251fc4cf05e5 0xea449c87b700ae 0x2936375871d148f) (w 0x232a529c10d00f1 0x1ea2465c6e30f0e 0x13b23d4c6850a46 0x116c41c4a59896a))) (q (q (w 0x17bc50e8b749073 0x297e05782ac943b 0x1f3a530c2410d3d 0x232e32b87d51196) (w 0xd2a532c0fd0261 0x174449943bb8776 0x14dc027846a9267 0x17c42a184fb101a)) (q (w 0x14dc027841888d7 0x27b40cf480d8a6a 0x29f607d811694eb 0x35ea339c5fd0ce5) (w 0x29fe0e5856b8ad6 0xcb249ec93d085d 0x10ba545cb4d181a 0x218a547c0ed0c02)))) (q (q (q (w 0xe241c28a9390ea 0x10cc1e98424870b 0xd242468a978be6 0x2a7e1af83bf160e) (w 0x161448988851a9d 0x17e661805e9543 0x10ba558c5cd17a5 0x2a72559c5eb050e)) (q (w 0x2a762cf84c30bf2 0x260a339c5410ce5 0xe6c2694983827e 0x151466b4ac38946) (w 0x337c1f34ad389f6 0x2b8e1948bb695af 0x180412680e70521 0x21246a1873295df))) (q (q (w 0x2b7257ac4a10b1e 0x21745484add843a 0x2f844a88bc89523 0x2bee0758ae292a3) (w 0x4b251bc00b146d 0x1f413280511b66 0x2fca028c13f01d6 0x254457b4b118c5a)) (q (w 0x2c4e1e984331756 0x2f3a275c14509d5 0xa9c1004b1585a2 0xa9e65a84008403) (w 0x335258ec20b0b5d 0xc32590c4fb0a8a 0x1b2596c02906d2 0x217445882fd0ab2))))) (q (q (q (q (w 0xf3c55c8af480db 0x142442484150602 0x21744b587871682 0x13dc25087cd0f9e) (w 0x382a59ccc61062e 0xec1e78af50602 0x21245e684151682 0x128418b8b391476)) (q (w 0x25a44b587cd10ba 0xf3e27b87cf0f0e 0x91413182830119 0x27d41058294811b) (w 0x1d6a424c5ff0332 0xf6c00584fb18ce 0x91413f826293eb 0x178c27d82ae95eb))) (q (q (w 0x14da157c3db07ae 0x29c1578af513ea 0xcaa157c4fb0bfe 0x14dc14a838f01ce) (w 0x17b4154800b0eb6 0x17fc27d8245055e 0x28d412f81de87af 0xf5c04680cb0146)) (q (w 0xabc2f682ad0552 0x23612284fb0bfe 0x5ac13380cb03bd 0x91427d819903a6) (w 0x15b458e40cb811a 0x74c12f86670a2e 0x212414a82910bda 0x23412280a3014e)))) (q (q (q (w 0x32c29b875b071e 0x99a051c5ff09f6 0x38c42440a782d6 0x23405180a703a6) (w 0x77c133408d848a 0xa644f440a382de 0x13ec2ff819d0eb6 0x28c046800d048a)) (q (w 0xd2a051c24509f6 0x17b41ea81cb1382 0xcac02682950552 0x2dbc0e982450a66) (w 0x17fc05184fb0c5e 0x5bc00640cb8b36 0x32157c19d055b 0x67415783d78e9a))) (q (q (w 0x234065853b055f 0x32e2ff80a309f6 0xf5e006816f07ad 0x23427d82af0a6d) (w 0x1462157c5ff0146 0x17b40b580a707ee 0xa544f6866705ba 0x6743ad804d1092)) (q (w 0x23412284fb07ae 0x32c15785ff0146 0xca46bc40a3855e 0x2af413340cb8bfe) (w 0x1462016c00d005a 0x234122802d055a 0xb627d80a30196 0x1faa00bc3d9002d)))))) (q (q (q (q (q (w 0x12bc651408d803e 0xd242d740a381fa 0x5ac62542ad8c66 0x1f8c18f87f2855f) (w 0xfde0778a24863f 0xb2046c08d0fd1 0x199c14a402d8a86 0x2e1400646678bda)) (q (w 0x5842d981d28e9b 0x17fc2a28d9906fa 0x179413c89e28b67 0x2d3c1ef8b8d0cce) (w 0x17fc21b867f0a86 0x134194819d09f6 0x2df213cc00d0e9a 0x72c3adc8991772))) (q (q (w 0x9e421c822d1093 0x1d340268329005a 0xb43ad4279801a 0x116c1d48a2a8e9b) (w 0x2044402880f0fb6 0x2543f489571026 0x150c5ec86770876 0xbd401684fb17aa)) (q (w 0x1d341b4836706ba 0x12402282790696 0x121c51b4049801a 0xd762f5881f07fe) (w 0xa5416e857916f9 0x17fc02481cb06ba 0x9e41a5819d005a 0x16ca024c00d009a)))) (q (q (q (w 0x58443342798396 0x199c1b3824b0a2e 0x151427d85ff0b66 0x12413c83df1982) (w 0xd2c0ce8329009a 0xda45be4049801a 0x349445a427986da 0xa563f989810fbe)) (q (w 0x1f8c14a8a7b0129 0x1a9400a42958b06 0xd7633f86c6802b 0xda61a283470995) (w 0x15a46bd87351149 0x6e62a181b88877 0x135a265c5f91291 0x151665584d5195e))) (q (q (w 0x6e22d9c301066d 0x50c25c41b98a3e 0x1436342850c8973 0xe12208c3d90821) (w 0x33c50943858986 0x1a9619189968ccf 0x95239ac4c31525 0x180c1c34255827e)) (q (w 0x180e27d895e870f 0x1ba23a6c2fd1159 0x180429245ff8bfe 0x1a04316870c8a4b) (w 0x17ec16e8a508dd3 0x36b40b28dec8bf7 0xb0455f470d89f6 0x1f34435845b0c3a))))) (q (q (q (q (w 0x1f6e1d08d488eb7 0xf9c00d82bd1929 0x2ca45ab87671162 0x6e22d83c91612) (w 0x234a3efc61d11f9 0x232a402c47d086e 0x324601480f85a2 0x20462a68be48193)) (q (w 0x1f7a409c29d0ac9 0xef458c47df9452 0x120c0a08a58877b 0x306a40fc4350d0a) (w 0x178c2ec834517fa 0x92c44a81d2914b 0x12bc23648958bd2 0x22b61c284f088db))) (q (q (w 0x13c6276835f09e1 0x22861e488a10ec1 0x278245ac5850a4d 0x2892469c8b110ba) (w 0xcac10448fd81d2 0x1dbe3b788f49293 0x112e07e84710895 0x2aaa238c1930bfd)) (q (w 0x82458f8345000e 0x1bf46cd45ff89f6 0x23d61d485668dfb 0x28724afc21d1289) (w 0x31424cbc67d0b32 0x22c43be82a109ea 0x270617e814f0e86 0x337a4f0c2990c2d)))) (q (q (q (w 0xfc41f583cb079a 0x24ae122892a93c7 0x1dc402b8719137d 0x1ed24dfc4d90f72) (w 0x27a62e88b411a72 0xd0c16a86c51939 0xb562ea83cb079a 0x126c1a18a5b1361)) (q (w 0x1602362cd45093e 0x55a0f5c1eb06da 0x1b0c5a041578942 0x1c021b6c5590746) (w 0x472361c56108ca 0x8bc436411d8402 0x1c0624c82388403 0x269a296c60b0a59))) (q (q (w 0x1c6458a486d92c6 0xd2424649638faa 0x23240ab448d868a 0x153459d41578f32) (w 0x17544548a809193 0x26da199c3330ba6 0x1d9c3ed48a992c6 0x1d6e3c8875a92c7)) (q (w 0x9ac17f841f1889 0x131c57542ff8c9a 0x258e55289628f23 0x221e1cd8315110d) (w 0x267a4d8c49915d5 0x10437a499f80de 0x74c210808a93eb 0x10bc29986748117)))))))) (q (q (q (q (q (q (q (w 0x19d616a86bc8a67 0x17441398b0f0a51 0x1a62139c5d5078e 0xed41dd4529859e) (w 0x13ae23e84ea8777 0x1bea509c3491621 0xe4469640b7816e 0x28763da86bc8df7)) (q (w 0x2dba514c3010a09 0x25d22a0c4fb0a82 0x18b433749758862 0x30dc13445f78bee) (w 0x12c2174a2b943e 0xf5c1948be314a3 0x17f627d85fd07a6 0x7b223ac475135d))) (q (q (w 0x2b0c4f149af828e 0xcdc4d585ba94b3 0x29ee571800c9357 0x1f924e6c9ff1399) (w 0x90c53049ff9416 0x29861e788529417 0x21ea549c4bd1425 0x16640dc487b819e)) (q (w 0x20e62508838957f 0x1602225c4af0895 0xc1c2bf4581839a 0x150c27d88990a2e) (w 0x226412f811e95c7 0x30142bf836b06ce 0x2c26129829e95eb 0x171a21dc43b11b1)))) (q (q (q (w 0x5bc62045c7901a 0x26242bf830d0a2e 0x7340cd832b068a 0x13ec0cf85370a6a) (w 0x13602681328337 0x11c221dc5ab0875 0x150c317829b112a 0xb44bb447189f6)) (q (w 0xdac5be45ab8fea 0x13ec2c980f10616 0x268400680f18a86 0x8b21b5c4fb0be2) (w 0x18342fb422d9906 0x203617288ab0982 0x19ba2bfc57f1881 0x106c20b828f0c1a))) (q (q (w 0x22c21082dd0bd6 0x150c27d85f106fa 0x20341ec853285bb 0x26c31681210872) (w 0xd2c2d782e50982 0x13342f88395117a 0x4862a184fb16ea 0x25220bc389077d)) (q (w 0x13ec5ba84170242 0x22a090c4cd0a86 0xbfc3ab408b86fa 0x64c6588c45045a) (w 0xbfe2a184fb0536 0x31e21becb590ead 0x105e31f8ba90836 0x2e3455e851712ce))))) (q (q (q (q (w 0x133450384390196 0xbfc01686530012 0x108627d85430b56 0x10845be8577082d) (w 0x8241a283931566 0x2e3421c837d0a76 0x2dd426685f1140e 0xbfc2d5854309f6)) (q (w 0x1db46af864686fb 0x119a20bc5b90f4a 0xea420b81371b92 0x28f4044c1210112) (w 0x155c2bb80270046 0x2dd42c18b7d1132 0x16ac17f802d0ca6 0x222011c4fb0a86))) (q (q (w 0x145c4b38557046a 0x8c55e80250052 0x194c30685e307b6 0xd144f98393085e) (w 0x14ec10481990506 0x16ac5ba85830be2 0x32c1be802d05fe 0x42a011c54309f6)) (q (w 0x183420e8135088a 0xd2c00b827d0d4e 0x7341068c410aea 0xc8c5ac89ed163a) (w 0x13ec5ba85f10046 0xb417f85ab0a86 0x15dc580402386fa 0x234011810105ba)))) (q (q (q (w 0x27ca011c5ab0a86 0x8c3f940278506 0x164c00640238fce 0x310431f86411342) (w 0xf4c35285af039a 0xbfc21981dd0196 0x17c427d8543005a 0x42e03887ea8113)) (q (w 0x222090c02d0b56 0x2dd401181211316 0x1f9c2d5854309f6 0x8c341843a8047) (w 0x2ea2011c7e70b56 0x32c55e824d07b6 0x32c2044c54309f6 0x1c4a4412188e2))) (q (q (w 0x26240f48171068a 0x13ec2f88b7d1132 0x10d43f642358a86 0x13ec065806884fb) (w 0xc121bec5430fea 0xd2c3f683058d0a 0xdf41918b7d0aea 0x198c141842686fb)) (q (w 0x14ec16e8bd5140e 0x13ec2a185f10a6a 0x9f40138a0685bb 0x14ec29a82dd0412) (w 0x2df444c81e906fa 0x9e2a184fb0be2 0xb7600b8a010d15 0x18ca1bec3090695)))))) (q (q (q (q (q (w 0x17b462081cf131e 0x3418683db06ce 0x9ec16e81cb06fa 0xb40658bd5140e) (w 0x2d3c29b80ed004e 0x150c2f885350646 0x27b2065c27d09f6 0x2240e687590cbe)) (q (w 0x150c27d85171882 0xd2a044cbd5005a 0x27cc04483670d4e 0x9c07680cb04fa) (w 0x9e3f380230be2 0xdac2f680af0269 0x9ec13f8393072a 0x180c2d782ad170a))) (q (q (w 0x2260e681cf13da 0x13ec2f886850afe 0x2f540168543140e 0x20ac038868a815f) (w 0x2be1b380ae8197 0x1a1405780891881 0x2f5427d85f10196 0x26ec0168543140e)) (q (w 0x5344eb408997aa 0x22650380890506 0xd1c1ef808b0469 0x150c27d898901e2) (w 0x2df40f481710012 0x20aa045c899005a 0x2aaa057c0710d0a 0x17b41b583df0012)))) (q (q (q (w 0xd242bf81cf0c66 0x67413d832b068a 0x22429b8535169e 0x2f5450380af0116) (w 0xb42a184fb0be2 0x2e3427381328113 0x22e13d8287050a 0x73c1ef86330bda)) (q (w 0xe34186857f0012 0x8d41a283490722 0x14d4016843719fe 0x17c42a18537033a) (w 0x73c31940af89f6 0xd241fa857f1752 0x17c44d28235068a 0x9ec21c854309f6))) (q (q (w 0x147c057868b07c6 0x14d4016808909fe 0x17c42a18537033a 0xe3c67f40af89f6) (w 0xf7c0458ba88197 0x2aac0e78009055a 0xd241c983950afe 0x14ec1048199068a)) (q (w 0xb42a184fb0be2 0xd9c2bf4009886e 0x244f681cd1882 0xb42a184fb046a) (w 0x2604480af0fda 0x1c55583470091 0x2d3c1a080cb0016 0x12621b854309f6))))) (q (q (q (q (w 0x1a2045c4ad0bed 0x243f68049170a 0x8c3fa80270112 0xb4013810b0fce) (w 0xfa454640098fce 0x1a0c2b480d711b2 0x8e2d5854309f6 0x9e31884431751)) (q (w 0x263f380230011 0x1f9c004812105fd 0x1d8c20f822c8013 0x199414680238bd2) (w 0x64c14d85f119da 0x1262a5826d18da 0x17c414680230515 0x152c63681930536))) (q (q (w 0xe4c0c986f08047 0x8c10589ed163a 0x1a2a044c29b0092 0x78c2be40af8216) (w 0x2bc0fa826107f6 0x36e2065c4390d16 0x1d8c2f4826103c6 0x8c024820b13da)) (q (w 0x2562090c54b0536 0x5362a5826d0d0a 0x9b414d80cb0242 0x178458e834518da) (w 0x82c4f687630bd2 0x152c00480490046 0x27d40e240898112 0x30c40c98089037e)))) (q (q (q (w 0x82c4f687630bd2 0xa6c2a580490046 0x98c0a680ae8093 0x38c0e18d950042) (w 0x31b4011841f04da 0xb942f8854b0536 0x12447f883f10e2 0x152c14d81930046)) (q (w 0x16fc6ce40238fce 0x2bc40e44049853a 0x169419187348113 0x32e1dc84f2815f) (w 0x1f346038b31144d 0x1b44e9874b0f3a 0x129447e88e28243 0x25dc3f38299048a))) (q (q (w 0x64e49687e4829b 0x6663f5891100d1 0xf242ac81210fed 0xd740c980b30332) (w 0x1fa415e87e51276 0x1f5a090c7e7029a 0x4843f7414d8442 0x51c4b041218012)) (q (w 0x1bac3ca8c8f0356 0x1e7418f85bd06ee 0x6663f1821f0db6 0x36ac059814705f5) (w 0x6fe17e885d00da 0x66460383031a15 0x119422a81bf0f3a 0x15643f1821f13a6))))))) (w 0x1fbc3f589770792 0x48421b84350fd2 0x1f9c01180090a3e 0x243))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,127006949040225),(2,767548819398283230912360652806),(4,15504023606),(9,11342110805),(10,38387896201704660860977207),(11,9335160511064878801074),(13,309514329740850469240180047900),(15,16979255381),(17,131956898865206),(19,8523427207879213932722),(21,118211795525765),(22,127008962437301),(24,5111761501465224958596606862622853),(26,10920688686960707035143),(27,3763419547503643910153),(36,99517144998022),(37,609136625549358428175966994583),(38,8191250689517230866567),(40,549710364511184976220754346119),(42,99516339626118),(47,1475820599486753849348),(51,77682782100701645718757512),(52,12282019965),(54,15385147569556373020692),(56,139103724535895),(57,6383294111765882896517),(58,224851335888900),(59,12654930343813439741990),(60,1153060609002799278),(61,1139536064345866327),(65,945894393560868001294238335014),(66,1080995317645107374),(67,15385071001765033975876),(68,792320012706817202465853055008),(69,9445881510652964200638),(70,16980295892),(71,13134536697924198768681),(75,1139545960756215992),(78,1130504123529347222),(79,38388006882171852031696951),(80,243207025469734916),(81,8302021207809422663822),(82,4685936917164583174191),(83,1031423832416952468),(84,12618144956902162448454),(86,100067639189659),(87,9445881510652360188111),(88,118209647976595),(91,210467337800197687965095346180),(95,12101573072442370629639),(98,3099179116718851145732),(99,92914571714612),(100,990910679572783251),(101,77379554481080115515359377),(107,139104396042456),(111,4169419077552741957661),(120,76171182113334441092489349),(121,1153056760107704445),(122,4612194980717128302677),(123,9298167940976408625307),(127,9445818464106941382829),(128,140204712984792),(130,3394583760616229994504),(131,1441185968840482837),(132,224857711657009),(133,139103724814516),(134,139103053660317),(136,62870636581021727692275848),(137,995412076687171719),(142,66497967532272464440828044),(144,8855477610597955018806),(164,14906410425564644417568),(166,648580475996635177),(171,38388006895679899450023968),(173,14315123789751604518916),(189,1823980390281453572),(194,17531416839961858464342022),(195,77380661434359820076826781),(198,7674566190327542120583),(201,101167351889972),(205,343045504485543991795495103969040855908520),(207,609138438975003871658447847592),(212,4685981958111276490793),(214,115461677083684206663426110),(218,34155733378734739530481672),(219,508960090381336593),(220,130857387729022),(222,12416524340),(224,72241877799447149084442760),(228,14906410433264648364064),(229,1031444175731146949),(235,4685936921012873895977),(236,7464233777429770628539699872514124),(237,74659729681894428019957924),(238,140753059373269),(239,8560320698774942154901),(240,1148555360443424943),(243,202317723713581),(245,138554371768461),(248,33854018585804027250196524),(250,828761848916811924),(251,8356986658478052610923979837521952),(253,116562259910788),(254,34156139364759487774007332),(256,132503634845841),(257,77682819043730490698145949),(259,42207877481547381159018757182532493448),(260,628947897750361596845895565510),(263,7010555477762455486575),(267,1022421581367271574),(281,139102919516317),(283,633901471333153050184327495884),(284,38387896215219308503482400),(287,945882303675396962261567692846),(296,8707655931444088512657),(298,8191178622027387027601),(299,12581143367518601535526),(306,779215654804922503),(313,7261870235288784176542525006733350),(315,123709890871453),(316,127008962617485),(320,27112357917),(325,855785096552431766),(329,1589797059492626440),(330,39881687884476586251552676431021219910),(336,566270737003108190863321081952349697998889),(337,1396149973305188390),(339,990909030103941206),(341,140753059111093),(343,8449626711987857039533),(355,4575053767648745979932),(362,6287861439897037760062185282134060),(363,38387896273771052065546287),(364,16576921686),(367,17114325164),(372,1144045709810942134),(373,1080933736470290519),(380,1603343596529541197),(381,100617461989524),(386,16980386011),(393,56660878901339589143614491954914975785),(396,72846304018435995461648529),(408,3320765255823988793390),(409,3800421130838347161622),(410,38085258954455229361668140),(412,12101519022650443743240),(416,140203236565199),(417,224306412503116),(423,4169401036213244305413),(424,34156213174251582665654304),(426,34156213124710336557350944),(427,7220817623877866079342033702862884),(428,1040432131183337622),(429,140753059504344),(433,27203967239140393892331529),(436,1144037465621446861),(438,4612194980717195272240),(439,76774980719648480066453646),(441,13209345994085242626116),(442,180326282944580),(444,3800484193329906098198),(446,1031444175261311109),(448,140754468946013),(449,572019281996005463),(450,9445881502405955821775),(451,9335165015764084891833),(453,7637744768020833730696),(463,4989943235330579381096770515484759),(466,31133566489221897969254408),(471,140754468757724),(477,132505782591633),(478,72846082454832482526281868),(482,1842006886103572524),(487,115759333264102050753159255),(491,70126147164364877029589126),(494,1333091880732508167),(502,1477234009259409416),(507,8523364137141049639047),(517,101167016476724),(520,9076811514592278274183),(521,1396198906136027189),(524,833265998501306502),(529,4169401048307872350216),(531,999917878962077846),(534,37783433377477284535599152),(542,8818584118607547416748),(543,140754468692125),(544,1139532216391082190),(547,626470506219354899282011005112),(548,1148538315932745878),(549,1126023616599310493),(552,15053106167432971141196),(555,16980344958),(563,10469777441),(565,633897239723808981262551138464),(566,9445746396066469290144),(567,572019281996030039),(570,986405427121201300),(571,139103322169528),(581,9445872513899338244253),(582,1135030266232471759),(584,1135030266232471708),(585,623994625845600194305648066696),(587,140202833780920),(596,4649011904371877331020),(603,77380661308242536427020448),(604,1013423728363749521),(613,1148541614467752086),(621,7859114702455671259283),(625,139103053717710),(629,68010268680586249578455185),(632,9445746397715736666272),(636,224307217989731),(640,140203907670232),(646,139103590686933),(647,1153061708514320556),(648,8597155632980245651604),(649,1139527816062607517),(656,8818584112558756855958),(657,1139534415213011077),(658,7261637493191042687327402715832418),(659,38387453520386983515840553),(660,1751934893556162604),(661,1612349146650828807),(662,631424986976117399559396073606),(663,4726373431238916359465472586301590),(664,1139529467276009619),(668,1071984270166769830),(670,140203907653816),(671,15975119085003753037832),(672,1085494519158710445),(674,871547570167862391244243435552),(676,139103322153144),(687,14021056788619625930829),(689,33853944789819433645621292),(690,127008090030249),(691,30528956037008634526974032),(693,1085494519158907076),(701,3514697),(704,1135037413527748783),(715,1333197440761012260),(720,1153061708514443439),(726,3726683702385613021204),(729,1477236208484007941),(735,101167217746067),(739,42540285934638844825996185863988912310),(747,3800484193329906098217),(765,9445881516150320717996),(766,345766766337638051919249331661254302171282),(767,345768760463607747572173942747472864919720),(771,140203303641303),(783,1711436585126027349),(786,140754468700379),(791,8892375605650314944687),(807,139103322153108),(808,8449568153646822473861),(812,123324527485173324740878398),(814,7748415323678461416582051009650798),(816,3800443658184346435652),(819,69218862224589580804358277),(824,1153061708313116862),(825,1085494519158989007),(826,462835529173429087160429353253624609169452),(835,8620331124837915842704693195817036),(838,990887586070429841),(839,959353042293112966),(840,216055242866692),(841,2951794330158475034632),(842,218254266122244),(843,114860497536637747409420373),(844,213858904293420),(845,222652312633348),(846,3318039),(847,17531453724441157293981700),(848,74355948497810652302508182),(849,4685909891718528278550),(851,1108005919353659542),(852,99515802632220),(853,3547445),(854,1531279404817883156),(855,140204713058519),(856,828762948898103429),(857,9408965508355497320620),(858,1396185707164639270),(859,2695479),(861,140754468577477),(862,1531279404817883218),(863,3252503),(864,7748456756011550802067),(865,4612235513112969232461),(866,123323420671532149682921504),(867,140751985369269),(868,68916446482411162749247630),(870,1477234008655208465),(872,37783101282035265012547652),(873,405366852517535790),(874,140204713033950),(878,3547433),(879,17114833005),(880,70126220933327874010955926),(881,3547447),(882,216057927548972),(883,213861052039244),(884,1148550411634614491),(885,216060075294796),(886,222105241501740),(887,224854020571180),(889,3099291706709535408132),(890,100615448477828),(891,9445872497405791477956),(892,1603340847884836949),(893,15436669071),(894,14905478173844239196201),(896,67402300466002785743650848),(899,1040433780048076967),(900,12987079838376621506589),(902,70126220964851420994281604),(908,3547457),(909,1657393389933207569),(911,3252551),(912,179771359150084),(915,132506788348004),(916,3481929),(917,4706086072895540253909463344054357),(919,222657145061452),(920,9076820523440800456902),(921,217709342736460),(923,13208332683068834242601),(924,1139543212245549240),(925,1878068121400131634),(927,9445881522749001294014),(928,9408839379524223475862),(930,119860794851527),(932,1585320400316006429),(934,1878056576125411364),(936,3449189),(937,77379554463065167384281233),(938,1896082519909613618),(941,8195041780333374415806306290671692),(942,4990064567963310287404147288637574),(943,1531279404482338836),(944,1540287703248683030),(950,3514721),(951,30528513261094473681895444),(953,14093884491595690663998),(954,9408924968811891458255),(956,119311373705301),(957,4169459609947844509728),(958,3481957),(961,810733704968315012),(963,3449191),(964,3481959),(967,29319882602901320300142598),(968,1148550411634532449),(969,8818399452329718177942),(971,76473819383094722090934476),(972,1441221702901375008),(976,3481969),(977,309517654545131344502293037076),(980,1139536065151557845),(981,1153060608667197597),(982,1720444882952609847),(983,1153061709319880919),(984,101167217918085),(985,15385147566807594008612),(986,3136320334185749331972),(987,1477242806694608904),(988,3579082725450399875080),(990,302206635342652659244911572934223169110024),(991,881516073455075025397207441476),(994,127558449823870),(996,9076816018191838306482),(997,140202431127709),(1004,5192923325111779774727307115536533),(1005,1585320400853245984),(1007,7707630123940714529717895234437161),(1020,1153060607123431581),(1023,139104396042424),(1026,140202833780893),(1027,633901773084934034738583503005),(1028,4686035996908288835630),(1029,17114833119),(1031,4686022494356817502246),(1032,132506520920279),(1033,127008090005673),(1034,3984960646214528458837),(1039,139103322169501),(1047,77380587534781988810170577),(1048,1724940787072729168),(1049,140204712976609),(1050,9445872508951536083157),(1051,102266125279367),(1052,38388006895679902000087060),(1056,9445881522749001474273),(1057,141295700902000),(1060,571997517196758420643420373124),(1061,1441182120482775072),(1062,828761848849604741),(1063,9076653869361651949718),(1064,828761848581169285),(1065,1720444885033271358),(1066,999917878962077875),(1067,114860497212369227316109380),(1068,14906410393677397753885),(1069,162730472669201),(1070,3416421),(1071,117110136283164),(1072,108313439240333),(1073,9408812373322977894598),(1074,3383639),(1075,77077581330138582339649705),(1076,3383607),(1077,3416445),(1078,4612172463818771497045),(1079,1873550777609060432),(1081,14093884496544566927422),(1082,1153061708313116883),(1083,68916889244792532868792477),(1084,132506655138008),(1085,117108525670534),(1086,15385147574503101579341),(1087,13208377720165559361615),(1088,1585320401457242144),(1089,126037305911851280644087876),(1090,3383679),(1091,3800466178930859606048),(1092,37783101322569310590861380),(1093,9335097462319832735908),(1094,140204713017564),(1095,8744711522236567945300),(1096,14906410425564174483485),(1097,792315780617812745033412247581),(1099,101167352160420),(1100,127008962543780),(1101,1787976884513071108),(1102,3137889),(1103,314473646385412920766806753312),(1104,3800421139085556629524),(1105,140204713058517),(1106,9261301474976778084557),(1107,139100301344855),(1108,38388006895679899986894865),(1110,633902377437149884406499500192),(1111,1148519072331612310),(1112,3416405),(1113,15237582624166085640230),(1114,38387564200851425773150249),(1115,1044961022799651021),(1116,222105577119788),(1117,3449173),(1118,72544109497576526230200526),(1119,9408695262688423854230),(1120,1031425482020004013),(1121,140754603188460),(1122,1720444884831944759),(1123,1040449722765156487),(1124,140203907653848),(1125,38387896273771049448300582),(1126,628947897750361596845895303334),(1127,135802035544212),(1128,140751918506168),(1129,1878056575655247892),(1130,34156213151733582917926950),(1131,12544240880417660805140),(1133,3320765255823988736044),(1134,4685936918815998140457),(1135,940942028867029695485570678852),(1136,117110337872019),(1137,117110136283270),(1138,140202699579596),(1139,1873550777474744352),(1140,175934678630432),(1141,1085491219885859022),(1142,121510330744989),(1143,105015844151461),(1144,1477237307995709508),(1145,1153060609002676381),(1146,34155881083317010591031378),(1147,1787975784867209222),(1148,7464206539423253271344979938164740),(1149,14647178712021012488213),(1150,1040432681274720391),(1152,1589832798117167145),(1153,29319845709414273399390228),(1154,3514709),(1155,140204712984760),(1156,138544975421525),(1157,1153056760107802793),(1158,9076838534540707905743),(1159,140754468700269),(1160,1013428125940752519),(1161,3383655),(1162,2941285),(1163,1720444883154198590),(1164,950360688727212182),(1165,34156139337732942207516704),(1166,38388006967750141495722032),(1167,38387564232372776082063408),(1168,619044376919506660841263349906),(1169,139104999973021),(1170,8043753310768959438996),(1171,38388006967746290587664416),(1172,126457864577158),(1173,7932928714644005372054),(1174,101167352160404),(1175,34155881083315910609518624),(1176,1278005),(1177,1715930838434734148),(1178,1607847196626788393),(1179,1278077),(1180,1477236208819634246),(1181,12415582260),(1182,549711876443429940326498017430),(1183,1396185707164614694),(1184,29319919527918515213860884),(1185,1474589),(1186,2287612460464636952584),(1187,29319587432472643843104788),(1189,34155733486841473364394004),(1190,3984951637365066612804),(1191,17248952444),(1192,999917329071644804),(1193,10920981453922841731110),(1194,31133566403654604560826376),(1195,2064437),(1196,2064564),(1197,12282404997),(1198,1333156202632519718),(1199,2287580933617575141384),(1200,12282405028),(1201,4612140935321771155488),(1202,104465887043734),(1204,3449161),(1205,3449175),(1206,1724930340168548422),(1207,1720444882952634419),(1208,3579082725450534092808),(1209,31133418946813199999303688),(1210,9445746396066402181280),(1211,1474685),(1212,9445872513900143747292),(1213,9445881522749001547998),(1214,3137847),(1215,38387896201690914952200230),(1216,9664012297),(1217,8191322743263783526545),(1218,1013431976379171014),(1219,113263389155483),(1221,1148557008771408085),(1222,9445881522749001547966),(1224,3449129),(1225,1661854653530554376),(1226,140204712845495),(1227,9408924972660920139873),(1228,101166076821556),(1229,62870636653085369849487502),(1230,6383294111765882896529),(1231,72845455256526777952116878),(1233,554002134573219925),(1235,14020088505353087189077),(1236,31132976175410886998548484),(1237,61151141045592451034640000539163131952),(1238,9335137999664684073136),(1239,1062946280693661733),(1240,1148550411633565791),(1241,34155954870293305429254226),(1242,1720444885033271351),(1243,14093884498192760496183),(1244,127557778972856),(1246,972895731307806868),(1247,16118755628666600966558469719752589316),(1248,56663333365056991424378066031832596521),(1249,9445818464106941358256),(1250,1085493419445952708),(1251,1333127614860410916),(1252,4169459609947844452384),(1253,8892267488468502978696),(1254,115465624213973144219402310),(1255,13245334264205454065726),(1256,1153056759638302904),(1257,4612194980716792684626),(1258,132506655137976),(1259,127008962560166),(1260,8117346603139205333137),(1261,118211795779732),(1262,8523409190731657134287),(1263,9076811514592278274246),(1264,1108013066178977973),(1265,12544200348022692020230),(1266,33249260460539738727956502),(1267,77380144799411771631329440),(1268,881451090629678867382509314054),(1269,42540407589477549259031706479166587036),(1270,1144046262788087982),(1271,30528992813381748808515604),(1272,15237474527328594223145),(1275,31133566403653505653219348),(1276,34156213174254881468710950),(1277,77380144799408472895103136),(1278,34156213174254881670037540),(1279,138001058529332),(1281,77380144799408473029337248),(1282,8892344075504718643407),(1283,127008962707640),(1284,8781474434586324025489),(1285,2029371555881054167044),(1286,8449613206687674122437),(1287,1148557009308385452),(1288,8080646798916378140820),(1289,77380661402831324217852123),(1290,29016359700253424830611472),(1291,819750800968704151),(1292,1153060609606951141),(1293,4990047236500344315688310736748678),(1294,841829755485587614735003598852),(1295,124806919266468),(1296,1040453574210543748),(1297,4612172462718655848533),(1298,8523224525002509566087),(1300,1603340847750594565),(1301,70126147123832480584868004),(1302,9076626847213997645974),(1303,4685968442362444513312),(1304,17114833116),(1305,1612349146651205670),(1306,8523251547150365401238),(1307,98966516703367),(1308,7748766889280406320438368174661726),(1309,1612345298226176038),(1311,11806353108571011924016),(1312,6494006103054195196039),(1313,116558702747783),(1314,104465887043719),(1315,446504633733264354895377291546293881569321),(1316,16107307089),(1317,1139534415213011092),(1318,3657476037138576169212561065801181156451319849),(1319,1720444885033402430),(1320,40878466961410820929307094526620778664),(1321,9445872508949992161437),(1322,1130533264211607716),(1323,9445881518899099713708),(1324,871612551037484851478153822214),(1325,1837530776884428881),(1326,139104060407987),(1327,9076816015442857910427),(1328,314474552710833743065242067006),(1329,1148517422460141725),(1330,8191340761509778399374),(1331,37480722248671019093557292),(1332,4685909893919564873760),(1333,1396163717401862163),(1334,1531277205727518788),(1335,1026918033095172228),(1336,479138676634410564464328488649847199858720),(1337,1153061709319692478),(1338,42207978933214922353554030614650667176),(1339,1148540514956067020),(1340,99517748903973),(1341,69823436044574056038678660),(1342,842261101785809036),(1343,72846304058987637320040653),(1344,13208332681418425950249),(1345,8117540287063797440669),(1346,9335025395928627847325),(1347,17114833101),(1348,13208440776058035019846),(1349,631423777459952433327488295118),(1350,139104396026068),(1351,999917328870719671),(1352,15385147569556507369540),(1353,77380661402831324217827543),(1354,9408965508355497582782),(1355,122060220833990),(1356,1612356293946564646),(1357,13134568224769045602309),(1358,1148557009375387855),(1359,76171182081805395745759441),(1360,15237582624166085443646),(1361,118209782145156),(1362,1878069770868924493),(1363,1612345298024325127),(1364,140204712845487),(1365,623994323909329235074583462020),(1366,1135029716073300092),(1367,1603340847884836932),(1368,1720444884026548279),(1369,74357129229051205103542439),(1370,210015244501051),(1371,15385048483766427336781),(1372,1612345298225651719),(1373,9445872500154973225117),(1374,108312969494662),(1375,1148550411634647166),(1376,972895727079120967),(1377,1585336894333091919),(1378,14093884496543492988990),(1379,210015244632123),(1380,623989487689483388551901184148),(1381,9408979013654204031144),(1382,8892262985418631422092),(1383,1085494518219399313),(1384,33853944789827131569438764),(1385,1040457422433755271),(1386,222105241526313),(1387,841827035328706507723679875078),(1388,1531274456948449348),(1389,1932097572630560800),(1390,31133566412661803815411720),(1391,1531339877957410884),(1392,9445881518900375175340),(1393,76171182113334440890826916),(1394,886432171481282684980134993958),(1395,633901773749088905377800224966),(1396,8412688192243149996164),(1397,1148550411634589793),(1398,2941239),(1399,968375087236694163),(1400,1824027674583752780),(1401,1783495277937418316),(1402,41875550232383128934166716083548192925),(1403,120960709206164),(1404,1148550411701641429),(1405,1040450275608510599),(1406,139104395829405),(1407,1148536114828992690),(1408,17114833132),(1409,15385733114473745129540),(1410,13577366650332836921392),(1411,1080987069898653895),(1412,101717040758837),(1413,1130504673687797908),(1414,14462706768234515324934),(1417,122060556394709),(1418,11806488217656794357777),(1419,564555368375268550273622294676),(1421,1711436585126035547),(1422,1144046262788145343),(1424,1139537714687090857),(1425,226503556464672),(1426,38387195049768031000723464),(1427,140752992010409),(1428,29319919527918515347783700),(1429,1080995317645164735),(1430,14228693133),(1431,38387896273767753061204000),(1433,77078319244940828349309135),(1434,9445881521099734130863),(1435,959367887847833757),(1438,37783101282034714451288105),(1439,12987985061900917964832),(1440,1603350193599430733),(1442,812187196989031197201966596102),(1444,1396172513025081391),(1445,7674638256168252850309),(1446,1148538315999994054),(1447,1148548762434330850),(1448,131407076188294),(1454,1139545961829957816),(1455,609136020532996765652402487430),(1456,1612350795918622799),(1457,14093884491596093440062),(1458,34156213124709237045723168),(1459,30528956027997586645581844),(1460,9445818463007429484711),(1461,62870636653085369849487496),(1463,8892375604550803300525),(1465,140203907670200),(1466,1071984270166999137),(1467,1062977070912282788),(1468,1153056760712175800),(1469,1837521980522930254),(1470,129757876101316),(1471,2064540),(1472,12282159236),(1473,9076770979996407218326),(1477,130857387728993),(1478,140752992379064),(1479,37480832969667857997201445),(1480,33249260510085932839911446),(1481,140204712902846),(1483,1035925232349929606),(1488,8449437547608159789189),(1489,7969961830873688367239),(1492,1126026915805282482),(1493,990910679573217413),(1496,9445881505701805949078),(1498,9445881516150522241214),(1502,1153061708313141311),(1507,9076770979996205965462),(1508,122060220833942),(1509,972894631594926228),(1511,1441205211233591313),(1512,140753663484120),(1513,1720444884832075831),(1514,140752992379096),(1516,140203303641304),(1517,9445881507353825247377),(1518,9076798002144061571207),(1519,999917878962151559),(1520,122060220833927),(1521,5152341178370962201361577613508743),(1522,132506722246871),(1523,9335137996365948010660),(1524,9076770979996205637767),(1525,1607847196761096272),(1526,34156213174253781957345348),(1528,1396185707164639254),(1529,633902378359595187678180262094),(1530,77380661420845722727334094),(1532,1616862088905768998),(1533,986407079945396372),(1534,1130525566757953671),(1535,15385134050509878386741),(1536,77380661308244735987212496),(1539,1657394489444892719),(1541,8191178622027588354190),(1542,9076798003793396162695),(1543,140754603188317),(1544,1657386792661942313),(1546,9335083949870944788649),(1547,38387453493361538668937248),(1548,72845344589573134576918664),(1550,9076622340864584368191),(1553,7932955736241568268438),(1554,140204712853688),(1555,126035018141776923609833493),(1556,1139545961830088888),(1557,1148553161084829880),(1564,9408924944619749482641),(1566,886464203846024866999950450725),(1567,1153056760108163285),(1571,959367338091905181),(1572,1842018980395655174),(1574,131957436235919),(1576,1603336999258464292),(1577,3800484194429417340950),(1578,9335097462319832539309),(1579,1657386792662081584),(1581,12416639028),(1582,140202833797304),(1583,140203303641272),(1585,12544348973408069525524),(1586,193520556802065),(1589,140203907670242),(1595,9445746396616225054880),(1596,1040432681274671254),(1598,238716070226083844),(1599,13245334269153927553118),(1600,13134545706772720951337),(1602,1153060609002799277),(1603,1540278906819895303),(1605,1396146123604934675),(1608,1918587496001439842308),(1610,26296165952668867930267652),(1611,77380144799411770892746909),(1612,1657386790648406055),(1615,999917878961578119),(1619,123709689569425),(1622,1139543212446908631),(1625,1139543211373158584),(1626,14564368470),(1628,1157541660789178452),(1630,1085495065894158390),(1631,14563328084),(1636,38387564232374426289029168),(1638,1477234009930588228),(1639,11363649242107862130708),(1640,1153060608667254963),(1643,8560329705974398263431),(1644,1918587497101152796676),(1645,1783478785128718412),(1647,3320796782121629925382),(1650,314465485176778209904411656236),(1651,4686035998007800537143),(1653,14093884498193834369086),(1657,13577366650333441073200),(1659,56494056017969720086927536568496480277),(1660,76774980796214072717869191),(1666,13577375657532226019376),(1667,27447959598),(1668,15237582618667923464254),(1670,13134545706773861802025),(1673,135802035544228),(1675,33249260523574189116170278),(1676,15237506057474727665705),(1680,13245334270803194994789),(1681,1396214294936739878),(1683,34156176249234388490338350),(1685,4686036006804967432262),(1687,1531279404348096532),(1688,14093884496543895789647),(1689,1531292598890307652),(1690,1531292599561445461),(1691,1540300898462031959),(1693,9076653869361651925031),(1694,1585329197751713884),(1696,1657386792527724585),(1701,222109872152620),(1704,115465624213973144219205694),(1705,116561924366483),(1706,886420685468218481171663208511),(1709,1531274456545263621),(1710,15385413319317783281749),(1714,250091091644622525645348741157),(1715,1657386791655301168),(1716,1878056575789867028),(1717,8301958159064376705164),(1719,15053106165233746616398),(1722,1148541615004565708),(1726,1333091880732368901),(1727,7305658333200229924999),(1728,1783494178157273166),(1730,140204713058533),(1733,855785096552456327),(1738,74356280539203979342659716),(1741,27112415278),(1743,1603338098971279396),(1744,77380661375799826956157078),(1745,98966516178965),(1749,13134644792563807584292),(1750,1040457421158785193),(1751,1148519072331612183),(1752,6494042131851214160008),(1755,125906363785385),(1756,12819292332),(1757,77380661420849020725223623),(1759,13577312601638340788271),(1760,74357830281905344559308966),(1761,14093884496544566591535),(1767,1860056473280561207),(1770,1108011416911544489),(1772,1013429776953229457),(1773,123710025187532),(1775,4685909891720541560854),(1777,222855504344242878904793227270),(1778,1148544913740521641),(1779,8892375605650314879073),(1780,108202661326193491427246103),(1784,37782363340203724858834988),(1789,15100813340),(1791,140752992002217),(1792,4686036006804967432279),(1793,4612194980717128228946)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2753252 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5143a98dd909e5 0x2174487850a8333 0x120c0cc85970db6 0x10d4182814f05fa) (w 0x1f8c3f787e90fc2 0x8c00487e5011a 0x66609087f50d0a 0x201c3fd801f0ff9)) (q (w 0x240cc829908ee 0x1fd434287e70046 0x11dc04641998242 0x1f9c0cc89430532) (w 0x1faa0ccc1210fea 0x1fd40cc807b0f52 0x48601180090242 0x256c2df88fd0019))) (q (q (w 0x1fca0ccc2450532 0x2a8c53d41218242 0x12242988bab037f 0x6fc126852e8387) (w 0x1c43fa41c59546 0xa643f287eb057a 0xdc0d941cf8fce 0x1c4436d82f312a6)) (q (w 0x2bda01bc21f029e 0x1f843f481b38912 0x2cc05a80b903c7 0x2ec06081e2816b) (w 0x2bcc51741e38166 0x2c043fb8d4b0b1a 0x142a0f4c5570ab6 0xae46cd81e905fa)))) (q (q (q (w 0x53c34d86950de6 0x1fd40f180b5043e 0xbf43f441e9857a 0x2cc110c2f513b6) (w 0x53c02b81b4845b 0x8b411ac7ef043e 0x147c01b885d03d2 0x1fbc14c87e5039e)) (q (w 0x1f9c3f187f30012 0x1d343e6422d8046 0x1fdc3468dc3089a 0xbb46cd8b0103de) (w 0x2cc0a7869b018a 0xaf43fa81e3016a 0x1f8c3f980090fde 0xa643f281cf0046))) (q (q (w 0x4ec3eb84670272 0x3162e587e7045a 0x315a110c2210fdd 0x1e744a9818903f2) (w 0x14243c0885d0dba 0x8d434d80c50dae 0x87c0a7851f0442 0x1fd40f180b50166)) (q (w 0x1fcc00487ef057a 0x1f940e780230fc6 0x10ba05ac7e70532 0x1a340868323098a) (w 0x3162f485e706b2 0x155c11089350a15 0x53c0e780b3016a 0x1f8c3f980090fde))))) (q (q (q (q (w 0x1f9c14c87e50046 0x6264e088d6816b 0x78e3f785f10fd2 0x102465a83d30385) (w 0x2d449881e30387 0x1f8c15e821f0fea 0x1f943f980230012 0x2d60e787e70532)) (q (w 0x1f8a0e7c5a50cd5 0x67448c41e38046 0x24ca0cec1bf001a 0x116c4d38e0305fa) (w 0x7a20dfc7ef0ab2 0xbf44a341e980ae 0x119c05988e30fd2 0xea44968a250fc2))) (q (q (w 0x9143f780ed0332 0x6240f481b483f3 0x87c0a785f105fa 0x2eac5e3844083d3) (w 0x21740f487e907a6 0x147c15e80370fea 0x1fbc0fc87e503c6 0x1a9c3f980b50012)) (q (w 0xde2f887e701da 0x6760ce83db0389 0x314226874d0541 0x62405980c58d1a) (w 0x70c3eb87e905fa 0x67401b84670276 0x87c15e87f50c2e 0x1f943f7814f0be2)))) (q (q (q (w 0x1fcc0f1800903f2 0x1f9c0768c79039a 0x3144c04037816a 0x6240da80b31b46) (w 0x3b43f2814f043e 0x32fc0df87f505fa 0x3b463c81cd006e 0x242f881f90fde)) (q (w 0x102405a87f30fce 0x1ec3f5403783c6 0x8c01b89570fd2 0x2343fa40c58012) (w 0x3141f087ef167a 0x31600487f3006e 0x6262d685d10edd 0x1f8a0cec74d10dd))) (q (q (w 0x135a062c023018a 0xea42ac84a11202 0x1ec3f787f50fee 0x70c0cc84668387) (w 0x1fa20ccc7eb0fc6 0x10e4363868b003e 0x6663f281990fd6 0x98c0a380b30f45)) (q (w 0xf242ac824512c2 0x70e3fa87ef08b6 0x9143f48b37126d 0x2b2c3fa8acb0386) (w 0x3143f281990fd6 0x8c00480b5006e 0x1fb43f981210fce 0xce43f740238242)))))) (q (q (q (q (q (w 0x255c5f2808c806f 0xaac2f88c3f0fca 0x8c2a387ed0d12 0x12842b340b58fce) (w 0x1c7c5a240c58792 0x128c57980570e52 0xf9c2b381050e86 0x31430e82fd0d86)) (q (w 0x15c4f440c588b6 0xbf4394877d067e 0x6662c085c48243 0x70e29c81bb1385) (w 0x4320e2cdff0fcd 0x1b343eb8319159e 0x2cc6d1877f0af6 0x1f9427a85ad011e))) (q (q (w 0x53c0c4408f85fa 0x294c6d1418985fa 0x2dd4317859b0312 0x2d43f187ef011e) (w 0x1f9c15587e5038a 0x1fa400480230a8e 0x8c5e884330fea 0x151c155810a8013)) (q (w 0x243fa87e70046 0x1f9c15589768013 0x2600480230a8e 0x14e2047c8ed1755) (w 0x2cda085c59b0646 0xfdc03441c5848a 0x1f9c4bb8299048a 0x253c00441e38fd6)))) (q (q (q (w 0x78e0f180098046 0x10e20f4c2bd0011 0x185c05a84cd038a 0x151c2f887e70532) (w 0x7a43f289370046 0x260f184090012 0x45a011c21f19e5 0x1a141ad40b581ee)) (q (w 0xf3402d89be81ef 0x4e422e80df0f72 0x9403341178752 0x242c3868dad182a) (w 0x19e2a184fb0be2 0x71619184c5152d 0x156442e886b11bd 0xf4c21983fe83c7))) (q (q (w 0x23e0478ae883d3 0x7d413185e91bc9 0xd2a0fcc29d01a2 0x7e43f04221869a) (w 0x1fa415e87e50586 0x17c434580f283f3 0x152c31a85b1099a 0x8b60b28a2a81e7)) (q (w 0x10dc3f681f901e5 0x1a3a079c7e90aca 0x2bec0fcc1b30a62 0xf4c15d87e1046b) (w 0x1fa403887eb197e 0x131c51042618fca 0x1f94130895684db 0x17a46e04261853a))))) (q (q (q (q (w 0x3440fa8263031e 0x3cc16187f30fc2 0x17c415e87e50fd2 0xd5a079c2610a96) (w 0x13d450f8917028e 0x1d945ba885d110a 0x160c2c6858b0ece 0x119c1598c1709ae)) (q (w 0x12843f783a90fc2 0x8b43f9820305a2 0x1a0c03887f70fda 0x1fd43f58677086e) (w 0x244dc8b270aca 0x1fa407982610a96 0x33e424c801480e3 0x9ac29d8dc10622))) (q (q (w 0x1fac0098070802b 0xe44588a1c8027 0x1d9c2ad858b00b2 0x24bc48d8b650f72) (w 0x4ec17e83a918ca 0xec00240598446 0x2fc435a825b000b 0x8f416886e30d56)) (q (w 0x377c67b8c6281e7 0x26dc3e682bd1162 0x1c020fac45b0792 0x6543eb86e10276) (w 0x3419488c701d6 0xb0c3f080b110a2 0x1fca116c61d05a2 0x8b43fb8b73037e)))) (q (q (q (w 0x1fb414e800908b6 0xf840338813086a 0x6fe03880130a96 0x4401c86911619) (w 0x1ee448183cd0946 0x119c06f892f0472 0x147c46380490fc2 0xb441d482fd0812)) (q (w 0x1fdc02c87d70012 0x1fd43ff87f3120e 0x19c3f7829d037e 0x204c21a87ed07c2) (w 0x8b6009854b00e2 0x14c024832900a1 0x23d408287e10932 0x1f5c11685cd01be))) (q (q (w 0x241c3fb82fd00b2 0x204c21a87ed0752 0x6fc3fa87ff0fe6 0xf8403387ef053a) (w 0x146009854b00e2 0x51c2ab8beb18a1 0x13d450f85830c92 0x65466b85390bc2)) (q (w 0x11743f080490652 0x1fcc1d48051089a 0x1fbc0df87f50ffe 0xa7421a80670fda) (w 0x1c41f0854b1026 0x25f45f840498026 0x10ac24c80d90cb6 0x196a028c2d1084a))))))) (q (q (q (q (q (q (w 0x17843244059899e 0x23e2033c557089a 0x5541e68939007a 0x25a43d08bf10d6a) (w 0x1f4437180f317fe 0x2f4c3ea87cd0f9e 0x69428f86490c36 0x1f52082c3a9089a)) (q (w 0x140c5e9819581e6 0x160c32481050c36 0x22343fb806716ea 0x24204854b0aae) (w 0x1f94226845b0fea 0x19e009804900e2 0x16d42e58dcf0f35 0xf45f8410597da))) (q (q (w 0x25343c083210dc6 0x1bac27a871d0a0a 0x4142c1858b16ea 0x19c1d480090a3e) (w 0x1f94204854b05fa 0x1fdc22784590092 0x1c422d87f51462 0xd2a01ec013089a)) (q (w 0x63c08580678466 0x1a0c32580790ade 0x6b20dfc0130a96 0x222c3248147032a) (w 0x19c27d82d10aea 0x19e20485af031e 0x1c3c3ea80590391 0x5d435a88690dc6)))) (q (q (q (w 0xdc4191872f13ae 0x1fbc5c5858300ce 0xb440df87f3007a 0x1fd43f08a310fee) (w 0x116c22e8459089e 0x1f9400980710a96 0xf622680090092 0x4c21a80f712b1)) (q (w 0x12401e87ed0a96 0x9c4002826e807b 0x1663718005847a 0x155c2ac8b770fdd) (w 0x63e024897680cf 0x12f400b82a51725 0x22341b28b7c832b 0x219c0ca834b0aea))) (q (q (w 0x4c2a585f10682 0x2ea20cacb2109f6 0xf9a0e4c62b049e 0x3cc3a387d51562) (w 0x72438385370b06 0x51c17a8abd07b6 0x17c42ba888b16fa 0x1f94204854b0012)) (q (w 0x13ec01e80710092 0x1fdc590801315a6 0x8b60c787f5032a 0x2b405584990269) (w 0xd2c3ea80170cb6 0x8342d4858301e6 0x1c1c0e985370416 0x59c00683db0392))))) (q (q (q (q (w 0x152c13585f1028e 0x13ec3f2840900e2 0xb44590801315a6 0x5e00481950fee) (w 0x1c1c0e981c10a6d 0x160c5c587ec8157 0x1f842e68bd31246 0x22c415d87d507ce)) (q (w 0x5d435a86ff0dc6 0x2ac0e8862b119a 0xbd46a9800d004a 0x1fdc11680171132) (w 0x13ec5698b21032a 0x4c1f0854b0be2 0x2402487e500e2 0x5e0c787f5007a))) (q (q (w 0x1b52055c43501ed 0x28c408684c30b4a 0x1fd402487e51262 0x1ab2056c013031e) (w 0x1c9437188b1000a 0x3ce1d489390e5a 0x134c4a080590ee1 0x5d4370405985fa)) (q (w 0x3de5f886b501b2 0x5543db80390f69 0x1d3439486bd05f2 0x1bfc38188b110ba) (w 0x16424c84a301ee 0xbf41d480f30622 0x2b43fb82d10812 0x1c42d880170fde)))) (q (q (q (w 0xf400480490fca 0x63c3fa80ab0fda 0x1f5a00bc54b0026 0x1c141da876d18ca) (w 0x5d40dd86b5135a 0x1f94004810b0b36 0x17c4614803d0092 0x2ac3f680170fe6)) (q (w 0x152c009818f0fea 0x24c408681be807b 0x1fd402487e5007a 0xf600b87f3031e) (w 0x107425e81c30695 0x1fdc2cc8aeb153a 0x30a434180d7007a 0x2ac3f680170fe6))) (q (q (w 0x152c2f8818f0fea 0x138423540138026 0x2413585f10b8e 0x2f545c6854309f6) (w 0x2f543ec829e802f 0x1a1423d864f0a92 0xf621b800904d6 0xaf43f280d1126d)) (q (w 0x11f40a088768093 0xaf43f282c30fc2 0x257457140598026 0x67c29b81cd02ea) (w 0x22144c886570b06 0x9ac2f8870f0e26 0x1c6004854309f6 0x21845f183b309d5)))))) (q (q (q (q (q (w 0x17ac0e580a7064e 0x47c20383d717f6 0x344064811b0802 0xb0c09b87e108fa) (w 0xb4430e807105e6 0x281c5ec829f0fee 0x1fd402c84fb0a86 0x21e43f9821f007a)) (q (w 0x2413585f1086e 0x2aaa01ec0130fc6 0x2cb40b7825f1ad6 0x150c27d8b7d0a2e) (w 0x2bd40e68a7480b3 0x9ac2f885ff00b2 0x1c62a184fb0012 0x2ae50385b10026))) (q (q (w 0x132056c2c31bf5 0x27b4105820d09ba 0x1c40cd8b8d0eba 0x2b405584350bfe) (w 0x2413585f10c9a 0x13ec3f6803d0026 0xaf43f285b10a86 0x1363fa82c30fc2)) (q (w 0x504531857900b1 0x1c555854318be 0x6e430385a70eba 0x1f943f0804d0fee) (w 0x9ac2f882bd0586 0x13ec3f6803d0012 0x1fd400985b10a86 0x12bc1548920809b)))) (q (q (q (w 0x285c023812d0256 0x2c00a824714be 0x5c2ce875d03a6 0x150416187e10282) (w 0x1fac3fb829f0c3a 0x1a245f28c6b13aa 0x13ec2a1804d0fe6 0x4c004826b0be2)) (q (w 0x1fd43f6803d0fd2 0x18ec54d8c90802b 0x29ac35e875f190e 0x1b8c458885d12d6) (w 0xf243ea87cd0f9e 0x179c225834a802f 0x8dc0cf83b10bc2 0x12644048c9703de))) (q (q (w 0x5c5e988530b06 0xb4430e86c30282 0xaf43f787e304d6 0xf243fa82c30fc2) (w 0x3fc0f5811c802f 0x270c24084df0b82 0xd2c336866b076e 0x166459986e90bc2)) (q (w 0x1a242a385f118d6 0x13400b87f6809b 0x1f845f288790fd6 0x4c00485f10586) (w 0x543fa803d0fd2 0x5e3f686890a8e 0x13616882cf0669 0xc4c27984350fd5))))) (q (q (q (q (w 0x1ed44e98d2f089a 0x9d402d805719b2 0x19fc19a81770362 0x1564004851f0fee) (w 0xddc1cc80130fc6 0x301c50a40598746 0x1c6c524814500b2 0x1bfc16187e1057a)) (q (w 0xddc02682f30db6 0x1e7401185591a82 0x543f782c1056a 0x147c004803d0fd2) (w 0x5c3f9821f0fea 0x1fb400987e30e22 0x24742c687de809b 0xda02cc21f05a2))) (q (q (w 0x1b8c4b4826f034e 0xdec6a087a70f3e 0x4f41794071873a 0x21a43d0870f0e36) (w 0x1b2c0bb826f0e06 0x147c03886eb066a 0xb0c15a82c1043e 0x78c2328dab0c3e)) (q (w 0x16417e85050ba6 0x4c3f1800910d6 0x1fbc00b87f30ab2 0xf43f487f5002a) (w 0x2ef4026885d0fda 0x1643fb867f0b06 0x5c3f9804d10d6 0x1fa43fa80150fde)))) (q (q (q (w 0x2400987e3007a 0xee40a640718fda 0x12ec0a0834b09de 0xb3c0458df106e2) (w 0x1b2045c44d0592 0x9c4137803b19b2 0x8c3d386e30116 0x14140a885d300e2)) (q (w 0x19fc17e81e31b56 0x217443580590fee 0xb0415a87e1009a 0x1fcc15e85590586) (w 0x1fd400a87ef002e 0x1fa400987e30012 0x9d200ac7ed007a 0xfba00bc2711416))) (q (q (w 0x21a4458870f020e 0xafc00b40238dfe 0x109c1e380d90046 0x11fc1a5832313ba) (w 0xda00bc21f089a 0x1c4c4c289690622 0x191c17989810bc6 0x13a409b81430732)) (q (w 0x1f84007801709da 0x2425a8abb1442 0x21e43f9821f060a 0x1fbc17e80130fc6) (w 0x1fa4342843517aa 0x1fdc168803d011a 0x243f680151066 0x563df87e4801f)))))))) (q (q (q (q (q (q (q (w 0x269c1bf81210f85 0xbf407a8e031112 0x5e1d4845b0ab2 0x1134231885f054d) (w 0x672011c7eb07a6 0x43419184250932 0x3c1d485f1089a 0x1f843e58848806f)) (q (w 0x10e450d80070586 0x281c5c6868b0b4a 0x13342f88253053e 0x16c4004826b0c6a) (w 0x2e2c2a184fb0026 0x1f2c1a5403b801e 0x226428b8579061a 0x16942d38a6302d6))) (q (q (w 0x1f8444289b70fee 0x315c00382c30f36 0x2413585f10eba 0x4c3f1821f0fd6) (w 0x2e2c2c1854309f6 0xee01d87e5001e 0x23a01ec3d51421 0x17a42f58b4f0b4a)) (q (w 0x4fc2268876809b 0x1660a385970f66 0x3442d8804d04ce 0xaf43f280170fd2) (w 0x1e9c36e879d126e 0x4c3f183a91a82 0x1363f78559001e 0x166068805904d1)))) (q (q (q (w 0xbcc36282c10789 0x12640e7406d843e 0x10b4269834b0c36 0x21dc038c44d090e) (w 0x17c402680590c1a 0xaf43f2821f0b62 0x1db43d386dd0f3a 0x15641d48d410f4a)) (q (w 0x5c3f489370f96 0x3c00987e30fde 0x21dc3058070809b 0x87c2d885f100b2) (w 0x1b743ce82bd0fca 0x35043d2876d0f4e 0x24dc3e585590752 0x1f8c3f780170fd2))) (q (q (w 0x4dc026800f0026 0xad44db87f700da 0x1e9438c88850eda 0xea46a087a70f36) (w 0x3c01d87ef0ab2 0x1fac00980090fc6 0x100c30682628077 0x8dc36485e90bce)) (q (w 0x166c1da808116ea 0x21dc23a84870696 0x119c2a3801301a2 0x136007813b0fae) (w 0x1f9202cc45b1445 0x1643f482bd009a 0x13fc3f9800f0c6a 0x6c4d887f680b3))))) (q (q (q (q (w 0xb0c004800f03ea 0xad43b685448037 0x12840ab82c10fa6 0x4a458b406d936e) (w 0x4c27f807181a2 0x265c14f85e9126e 0x1fdc5b98c6b15d6 0x16400d87e900da)) (q (w 0x2413587e3001e 0x6e3f985470026 0x166454813f0fad 0x3c5758125132d) (w 0xec3f9806d8a8e 0x16602c89368117 0x6c04580ab8fee 0x4c00487e3001e))) (q (q (w 0x2aa00dc03b0fd6 0x243f1800f00da 0x8e2036c7f30026 0x134250861d0c76) (w 0xb4415e87e50fe6 0x24007806d0c6a 0x22e0fa87e8809b 0x2400782c3009a)) (q (w 0x1fdc3bc8500809b 0x1fac27f801b009a 0x2ae007803b0fe6 0x1f8405580710fd1) (w 0x265c14f85e90586 0x1fdc5b98c6b15d6 0x13fc00d806d009a 0x4c004826b001e)))) (q (q (q (w 0xec3f985470fd6 0x11d453f834a8037 0x166c3f180d100b2 0x31ac3fb82c30fc2) (w 0x2e2c009800909f6 0x3c161808b001e 0x13ec63587f70012 0x6c3f782bd0fca)) (q (w 0x6e3f5803b0fe6 0xb2416889970fed 0xee2a3800f0012 0x150c03386971131) (w 0x315c3ce886b1162 0x1f8c10f8b8b0b06 0x3c3f4845b0026 0xca407586e0809b))) (q (q (w 0x5bc0d5800d02ea 0x134c24c804d028e 0xea42a187e908b6 0x1e943b687a70dba) (w 0x87c5c5858318ae 0x4c3f1801b001e 0x17f4078826c809b 0x9ac2a1804d196a)) (q (w 0x102431a80130012 0xbd40f1404d8036 0x3441e984030f3a 0x1fa465f8d410046) (w 0x10242ac8017126e 0x2c449b40178752 0x6c00b87ef009a 0x4c3f187f3001e)))))) (q (q (q (q (q (w 0x8c3f4401792ee 0x116c441402388b6 0xad43cc81f0809b 0xc841e6872080b3) (w 0xcdc062805700b6 0xb0402c84d1067e 0x18744298657158a 0x1663e6872505fa)) (q (w 0x164033c7910fed 0x1f8c01d85b10a3e 0x6c20480170026 0x2b0c3fb4059801e) (w 0x1c1463586e70eda 0x30c13785e90d72 0x17541e6869f04ce 0x51c00c82c30166))) (q (q (w 0x1af469a82b50582 0x22c43a68aa50d5a 0x94c01d800900b2 0x5c01180130fc6) (w 0x66007801b0812 0x1afc121803501c1 0x5dc579826f04ea 0xb040f885610426)) (q (w 0x214c32b8ac50c7a 0x16c4004851f0c3a 0x21a400987e30076 0x1c4c4c8870f110a) (w 0x8c388886b056a 0x3c00d8409002e 0x5c00c8067006b 0x285a00cc00f0036)))) (q (q (q (w 0x2f1c5f484190332 0xd2c2cd810b076a 0x1f5c0688bcb007a 0xd41618bcf0fc2) (w 0x140430b83d30fee 0x1f8c00c8cbf0fd2 0x24009826b0be2 0x6c204800f0c6a)) (q (w 0x13fc00b803b0a8e 0x2b64397401992ee 0xbd43f4875b1586 0x1db41a6856b14fe) (w 0x1f343e9834b1162 0x74c32b82470f92 0x2dbc2c1859d0046 0x13ec5c586730fca))) (q (q (w 0x17c430e87ef057a 0x16c400d8409001e 0x6400b803b0a8e 0x1fdc55f87ee8037) (w 0x5e00b80190036 0x2d3425e8c0d0a59 0x91c013834a8033 0x315432381d3150e)) (q (w 0x19dc48385a7053e 0x150c5c583410c4e 0x9ac3f787f509f6 0x5c00780130012) (w 0x106c09f836e8037 0x123c2d483950726 0x110c1f9834b011a 0x111420f81348047))))) (q (q (q (q (w 0xd2c104808d097e 0x22642d4820d07f2 0x91c12e82e903a6 0x6dc3eb80231752) (w 0xb4426685f1089a 0x28643f98c5517aa 0x2e34135829f09f6 0x1fdc2a180170fea)) (q (w 0x3c5c580090026 0x8e00b87f50c8e 0x8c314862b0879 0xa7c62a800f1716) (w 0x4c004826b171a 0x13ec2a180170fea 0x15d435d8b7c8047 0x8e00b87f50046))) (q (q (w 0xbd40da80530529 0x22f40a3820d0622 0x9e42d7820916fa 0x17c41a285751116) (w 0x2e2c2a184fb099a 0x1a0c3f9821f001e 0x1f8c00b87f50046 0x4dc4e440278026)) (q (w 0xd61c7804b0a42 0x4dc233849914c9 0x87c1d489c9123e 0xd242d78b1d041a) (w 0x1f8c34187f305a2 0x160c00480130fee 0x1fd4011800f1716 0xd41a5404b802e)))) (q (q (q (w 0x1a0c3f980270096 0x150c5c585830046 0x1f8c3f787f509f6 0x4c007826b0be2) (w 0x6c3fb82d1002e 0x5ec37e401b8012 0x6240da80b90182 0xe9c6b24023829e)) (q (w 0x349c2e585bd0a0e 0x1e8448b88c50f5a 0x16342c5888510ba 0x28bc38787110e2a) (w 0x9e168821f05e6 0x3502011c2fd0045 0x2c0458185570f3a 0x1c6451f8d5c806b))) (q (q (w 0x1c7c523872d0e4a 0x87c17e84a315e6 0xb5427a873a8097 0x1b8c4b487a11356) (w 0x1f343e787d102ea 0x188c55a897f0faa 0x16342c582c70482 0x15742ad804b1992)) (q (w 0xb4417e81170fca 0x12e28f83a9043e 0x25a453684591499 0x1e7c2c588b11aba) (w 0x12c6a081050f3a 0xea43f282fd0a3e 0x2dd427a85048097 0x4143ce858310ba))))))) (q (q (q (q (q (q (w 0x4c3f180091a82 0x3c1d4801b05fa 0xc8c2628a5080b3 0x191408685e10bc6) (w 0x183c02c85570c96 0x23413585f10c1a 0xd43fb81170fc2 0x5c3fa87e905fa)) (q (w 0x4c1d487e30036 0x19d202cc00f0012 0x128c26786e31162 0x315c66487a70f3a) (w 0x157410f82d11392 0x178c48640678ab6 0x1b63258645021a 0x2bec01b805514f1))) (q (q (w 0x17842f485e70c92 0x160c036860b16ea 0x2342f8855700ce 0xea401a87f7003e) (w 0xbf408b87e100b2 0x1f8c007801b0fd2 0x5c3fa80090026 0x133c2e588c4806f)) (q (w 0x21c44282f30a0a 0x1e743cd871910ba 0x12c01b8d410f4e 0xea401a87f705a2) (w 0x1f8c00485f1043e 0x6c17e800f0026 0x5c3fa87e9003e 0x2c543eb40358fca)))) (q (q (q (w 0x11340438711159e 0xc8c54e8ae70fee 0x4c3f180090be2 0x1fa417e800f011a) (w 0x1fd434185470036 0xacc46d4037802e 0x119c15f87db0f32 0x2dd41d7810d0fc2)) (q (w 0x268c56186570b06 0x1fa400d80130fc6 0x5c3fa86830a8e 0x245c3b38711006e) (w 0x12e007803b0f9a 0x2b9c32380010359 0x17c43e6804b089a 0x1fd4341803b0a8e))) (q (q (w 0x1e2000c00f002e 0x141422684f51bce 0xbf4007885d010e 0x1a0c2a3801b0fd2) (w 0x5c3fa80350fe6 0x2a1c53b8aea8097 0x3c01b80010fee 0x12c00b87f5011a)) (q (w 0xf02000c0350fe6 0x1784114864306be 0x2dd42e085c30216 0x151c266859d16d2) (w 0x2cfc33a40378d06 0x1b8c45889690eda 0x1f3c3e98467069a 0x4341a587d50f9a))))) (q (q (q (q (w 0x160c2cd81d50cae 0x18a43158b7503a6 0x11343fb85e10c36 0xdc03c8b010c8a) (w 0xec34180010aae 0x2401a87f30a8e 0x6c17e800f011a 0x5c3fa87e9003e)) (q (w 0x1fcc10f80228003 0x4129829f0ffe 0x24007826b0fd2 0x4c3f180170fea) (w 0x8d423340018036 0x3c5898499004e 0x1fac1e987e30012 0x1ec65a80d70fe6))) (q (q (w 0x4c00d84ff0002 0x263fb80170fea 0x11cc24281c50695 0x403d87eb0012) (w 0x1fd4009801b09fe 0x641a54009802e 0x189c33b8a87015e 0x1fac0048c251316)) (q (w 0x1fd4000807b196a 0x13fc00b80130be2 0xb9c09840018036 0x2674531400980fe) (w 0x51406540098012 0x46403583c2801f 0x162c60b4013930e 0x662ea893e802f)))) (q (q (q (w 0x1ed200dc8b113c5 0x31dc6ba402385f2 0x2fca013c00f09da 0xe244f540359b76) (w 0x284c5f9866b068a 0xf6c0728428806f 0x15740a989fc8077 0x5f44e3404b8436)) (q (w 0x19e165852880b3 0x3a036c5f313bd 0x8045a5400f8902 0x1f543c68d5080e3) (w 0x22e501834a810f 0x284a055c1cb07fd 0x2b600085ef095a 0x7a2057c15513dd))) (q (q (w 0x2cba061c4e30396 0xe3c4bd40c58b9a 0x32e2fc84c310c6 0x24a206bc7b10fc9) (w 0x1bc4cd8091008a 0x3443f240e58df6 0x3c62638ae081a3 0x1f92079c49f1101)) (q (w 0x178c0f040f592ca 0xd2425e8a8a81ef 0x41612487e481ff 0x1f92083c95b0fc9) (w 0x5743f2410b82d2 0x46642687e4822f 0x1f9208dc84f0fc9 0x99c3f2411d84c6)))))) (q (q (q (q (q (w 0x35612980d48243 0x1f92066c0cd0fc9 0x58c3f240d381a6 0x4a614b87e4824b) (w 0x1f92098c2450fc9 0x5943f24135848e 0x5060b587e4827b 0x5c20a6c16f0fc9)) (q (w 0x225c3f2415584a6 0x5764b087e482af 0x1f920b1c6b10fc9 0xaac3f2416585f6) (w 0x5a651687e482cf 0x1f920b5ca1f0fc9 0x2c43f2416f950a 0x5c644187e48163))) (q (q (w 0x1f920bbc8e30fc9 0x24443f2417b948a 0x15602a87e4831f 0x1f920cac8c10fc9) (w 0x311c3f241999742 0x67661c87e48337 0x1f920cfc7f90fc9 0x28d43f241a79a26)) (q (w 0x6d61298da2835b 0x1f920dbc6a90fc9 0x16fc3f241b994c6 0x6fe6db87e48377) (w 0x1f920e0c8cf0fc9 0x144c3f241c383b6 0x72612988a6838b 0x1e0a0e7c6c70fc9)))) (q (q (q (w 0x80c3f241d184a6 0x78e47087e483b7 0x1f920f5c2af0fc9 0x29c3f241f196de) (w 0x7d61298a36814f 0x1f92101c6510fc9 0x24ac3f2402d805a 0x82e58587e48413)) (q (w 0x1f92106c9e10fc9 0x1343f242139456 0x2600487e4809b 0x208a10dca830fc9) (w 0xe1c30c422d8002 0x1c6404442358c22 0x88c1d6891e8113 0x8b400f882c846f))) (q (q (w 0x9164ec81b88483 0x91e21883d30155 0x92634f83dd0d35 0x2a02127c21d1649) (w 0x94e489826f0ba6 0x22b200fc01f0fe9 0xb4445a425d8966 0x98610f8d0484bf)) (q (w 0x232c2e78bf91531 0x232c3c48a9884c7 0xb4435a85850e06 0x9a60be880e84cf) (w 0x9b62ac845b10d9 0x1af4443831b0045 0x367a011c2fd125e 0x41426d42798efa))))) (q (q (q (q (w 0x9ee12180e0820b 0x147213ec2151b7d 0x16f213fc56d0282 0x1a045da428394ce) (w 0xa1e01c8074850b 0x30a085c10b0241 0x17d410640c38196 0x61601f8184841b)) (q (w 0x10d403684110659 0x22943a2406d8be6 0xa362f1842509d2 0x1b6000834900d9) (w 0x2d214ac6fb0265 0x2d62488b2d06ca 0xa5e581844d11cd 0xa6622e81391295))) (q (q (w 0x1bb214ec1b50fd1 0x152404642498492 0x12ec3fb429f837a 0x72424c87f30706) (w 0x8d42a9882f09d2 0x1fac23d8685086e 0x1e5a0e4c08d053e 0x11ec37b86470d76)) (q (w 0xb3c1658248846b 0x1fac03d808c8493 0x161411b407b8392 0x8de63f8a888393) (w 0x1d0a078c5f901e1 0x9e635682fd04f2 0x3214fcce7003d 0x4c40dd82a181ae)))) (q (q (q (w 0xa9e0948d8b054b 0x3bc0cb82e11845 0x244c4428082832f 0x844de40838b0a) (w 0x6fe0df87e28043 0xa1a154c05d12bd 0xa1e19f83370022 0xcdc00880391921)) (q (w 0x11743f04011867e 0x2d605a811e8073 0xaae458886b10ad 0x1e9a156c37d0061) (w 0x87c60883550112 0x3160628b288113 0x3d2157c8310cad 0xcea159c17b0dea))) (q (q (w 0x71c3f1403f807e 0x4f609e87e2838f 0x5215fcaed1501 0x215200ac8bb0ea2) (w 0x20c3cd42c7865a 0x6745b581b88597 0xadc05b42d59396 0x37543f140b7858a)) (q (w 0xb160be8692856f 0x125a16ec7991a0d 0x119c3f642e998b6 0x43c1dc818c85f3) (w 0x10c25c812b0696 0x17742ec844b0512 0x4ec3f6410f80fa 0x2904537815c8513))))))))) (q (q (q (q (q (q (q (q (w 0x6dc0ca806f04ca 0x64c1488db9019a 0x4dc09885f501ea 0xbee14487d70206) (w 0xbec152c0e90549 0xee413b801285f7 0x1ac5a583bd0766 0x4e006807f019a)) (q (w 0x1fac0d58d690db5 0x51c10e87ef031e 0x36e40ae87e3032a 0x6dc0ba87e90322) (w 0x64c14880b301a2 0x4c43eb85f501ea 0x57615282fb0206 0x36e408c81bb0019))) (q (q (w 0x2e5c3608012831f 0xa2c15385dd0346 0x1540c7811b035a 0xa2c08781c08027) (w 0x29bc205410f8236 0x36e40ca82651336 0x1f40518ca7021e 0xa940ae8013000e)) (q (w 0x4e09b813105f6 0x64c521854916fd 0x1fd2051c01305f2 0x1fa2087c47700d2) (w 0x5a40bb81a3018e 0x17d409881930522 0x38c150411b8002 0x4c408787eb0236)))) (q (q (q (w 0x316c00980a305f2 0x28e3408c008027 0x352087c6011839 0x35620183ff0912) (w 0x2f7a056c67f0159 0xa243eb411b898a 0x63e2ef8ab282bb 0x1b020d5c5f91525)) (q (w 0x20e400f41ad81c6 0x3fe2fc80fe836f 0x67a0e0c00117e9 0x27c00f41db83b6) (w 0x99633d8840813f 0x9a144c59105ad 0x18142964027828a 0x2609f80088543))) (q (q (w 0xa32122c13f0489 0x18dc613428d8bb2 0x31c27b83790df2 0x1e243948c3d0fc6) (w 0x21746cf88a10e9e 0x7c1e487610e96 0x154c3f140c785fa 0x8ae11587e2854b)) (q (w 0x1f8a0afc15f0fc5 0x15443f14117822e 0xb5e2a787e2854f 0x1f8a14dc29b0fc5) (w 0x89c3f142318462 0x89611287e2844f 0x1f8a031c0630fc5 0x4943f1406180c2))))) (q (q (q (q (w 0x4a609487e2824b 0x1f8a0c5c18b0fc5 0x6443f1416182c2 0x6f60de87e28323) (w 0x68a0d0c1a50341 0x6940b941a3834a 0x5560d2815482e7 0x19217dc1a50aa9)) (q (w 0x6945844065834a 0x28ec48a8c50834b 0x17bc61542ff89ee 0xc1634489d08607) (w 0x42e2f280cd0215 0x48c16f812700e5 0x7840dc4073819a 0x49e06681190416))) (q (q (w 0x1b6c02b803f035d 0x1e2c4e6403f8e4a 0xc0ac43138fa6 0x1a7434c80e10d9e) (w 0x96c6cd82b10572 0x9bc00282710306 0xe35586e3047a 0x2f92070c67911e5)) (q (w 0x1b41a54159854a 0x10d434484f11406 0x9c6067895084b7 0xc662438307080d) (w 0x71a061c3d30185 0x2d7c5c141c78462 0x2f2c0fa832c863f 0xc2c4de4321868a)))) (q (q (q (w 0x12640ba8ae48617 0x244c4428a390cba 0xa5421343238b0a 0x2d8c5608aa0852b) (w 0x1b640d84327910a 0x36545d1800c8653 0x34c01581648657 0x12644e78a888057)) (q (w 0x17cc5c18bc90622 0xc8c1648b2282cb 0x316c00980ed01ea 0x32cc0d282a4865b) (w 0x45457b4335995a 0x44604c80950222 0xd9c03c8cd1032d 0x1c06a830f06ca))) (q (q (w 0x32b42a683d30016 0xf4c18f40d58d06 0x1160228b82822b 0x112010c0250041) (w 0x8140d140418082 0x9340738aef051e 0x39e1528302808b 0x3e407d88370019)) (q (w 0x299a07cc12f0266 0x355455040fb8746 0xa8a097c5851226 0x65e10c8ad51172) (w 0x71a102c2a51851 0x164452741c780c6 0x5f4133421985a6 0x367c1b98b8e849b)))))) (q (q (q (q (q (w 0x1be2151c4f70df2 0x60c4f1430390ba 0xbe0178154863f 0x15e40b6830914a9) (w 0x19bc316834a82ab 0x27ec1a5416d850a 0xa162188a0312ea 0x7b2184c46d1bb5)) (q (w 0xce60b0806f0456 0x5862bb81610a2d 0x4a40c880ef0411 0x42608483428253) (w 0x178c5fe8b510849 0x6462fc866f0ce2 0x2d219fc0130fcd 0xbd459683f10166))) (q (q (w 0xd2a05ac45b1162 0x15c42fd43418102 0x4341a5864b097a 0x3860708679153a) (w 0xefa19cc5770671 0x26c1c581ed06c2 0x7c3f5409b80de 0xaaa1a3c2bd03db)) (q (w 0x1aca155c55705ea 0xb8e0e682e30f26 0x22fc54a8085031d 0x2fa042c2e30516) (w 0x179404240bf8636 0x324466c8c8a810b 0x5ac0ef40b7816e 0x356a171c245031f)))) (q (q (q (w 0x92612483499afa 0x2626080fd0011 0x56a0aac1550019 0xb9440e406780ce) (w 0x17e4340816c82b7 0x384400416d8966 0x8ac4cd40e19076 0x19ac040838905be)) (q (w 0x321abcbf30cde 0xa3a031c06100c6 0xd2a042c5f9010a 0x3b4042435986e2) (w 0xd6e0728a8e810b 0x1fa21aec2bb1005 0xd0404c40398072 0xd2a04cc13f1832))) (q (q (w 0x306404c8341876a 0xbb432d40998462 0x8ec087896e8463 0x267c2628c0a821f) (w 0x4fc07683b50102 0x133c16e8b7a86bf 0xd8c19e43618946 0x337c56f4337866e)) (q (w 0x15c0bf81ae867b 0xc6c19e842e82ff 0x1134518433d8622 0x2ab404243638fee) (w 0xa6c40e884702b6 0x116c1b1881d0002 0x1dec2c68330810b 0x162c1a8415b8212))))) (q (q (q (q (w 0x155c6a588db15e2 0x62c0e9864903aa 0xa3c14585e50496 0x92e16982cd0592) (w 0x56a00bc4a3002d 0x116422780170562 0xbc466440178752 0xb3600087f082b7)) (q (w 0x133c166858502b5 0x1e6c62b4017802e 0x5d416688b30b0a 0x92c14584cf05de) (w 0x113c22680170592 0x3b41d4860108b2 0x1fcc14d826b010a 0x1bc16f80f8810b))) (q (q (w 0xb443f340f980d6 0x1fcc0428363002e 0x23cc1ac88da802f 0x4fc04c40858572) (w 0xac4312808482b7 0x5c341807903de 0x5e226844f08b2 0x128c1cd858f182d)) (q (w 0x168c45b834a810b 0x7be2e485c30bc2 0x1a0c1528cbf0c21 0x92e2f980170812) (w 0x1fa2135ca311051 0xa6c1454017802e 0x59416482d10fce 0x2fa418387ef01d6)))) (q (q (q (w 0x1fc41e985f30866 0x84408842d38002 0x247c37d8b070fae 0x1f9c16880510392) (w 0xc3c15389b90536 0x1fc42c283a905a6 0x12641e98001099a 0x10621985f30082)) (q (w 0x2eac0fc87f308ae 0xf4c58981e90866 0x5e226824b002e 0xa9465640398072) (w 0x7440fa811480a3 0xf4c2198af71756 0x42f980390223 0x5e4ab844d002e))) (q (q (w 0x1a8201cc2a70c25 0x131450641c99b72 0x1e8415c828283a3 0x30420fac21f0e2a) (w 0x1c540fa87a10b0e 0x3b406a811483eb 0x2f9c0178514822b 0xbe2b489790bc2)) (q (w 0x11340598af70fd1 0x27dc2e782368423 0x6945d183110fde 0x10cc00082fb1372) (w 0x1fcc17a849903a2 0x2c4c0f48af710f6 0x1fa422687f508ae 0x17cc0008110846f))))))) (q (q (q (q (q (q (w 0xaec3fd4111889a 0x84411b81118222 0x8de16682bd002e 0x2dea125c3630fe9) (w 0x25a44e68287062a 0x1e7c2678913110a 0xea413080890f36 0x16141f280b908b2)) (q (w 0x682141c7f30496 0x8fc66741ff83fe 0x1e9c3cd86ab110a 0x2bc452d891f1822) (w 0x1bbc372870b043e 0x12c68b81790dda 0x8fe10f85850562 0x2241b088850461))) (q (q (w 0xea413081f50f36 0x113c22c823f0b0a 0x8dc3f9824b0506 0x22616682bd002e) (w 0x211a0fac26b104d 0x23cc2f68c230cd2 0x20f2118c9f70476 0x13f4187823101c2)) (q (w 0x15340d280ef17d2 0x234417a80b3001a 0x2bdc5d580c903ba 0xf4c58981e90866) (w 0x17cc000884303ea 0x43a070c1030b62 0x3bc5f48777110a 0x3440e89f71902)))) (q (q (q (w 0x3240eb849905ea 0x2c4c0f484331756 0x3262f9882707a6 0x40e0fc80d50669) (w 0x1fa206ac0d503f1 0x3242048cbf0206 0x224108844d01c2 0x3261668017057a)) (q (w 0x20ec58981d103d1 0x352070c44d104e 0x1ce441040d58866 0x40e19a81a50866) (w 0x25e45b480ed0139 0x354410888f0a9a 0x38434180790206 0x5c15e80890b62))) (q (q (w 0x32b204ec0c9089a 0x27408840c98a9a 0x1a0c2a6802e813b 0x1a0c03c81cd0fde) (w 0x1e3a017c7f5089a 0x244c2bd803f06e6 0x32043bb877f10ba 0x13dc0a7818907ca)) (q (w 0xb34044809d005e 0x23aa00bc017057a 0xa340e0402f80da 0x2b425984e9070a) (w 0x104c193403f8cfe 0x1fb2044c2d110d2 0xa343234017802e 0x5e40f8016813b))))) (q (q (q (q (w 0x17cc000800b0089 0x12fc1ad89828017 0x255a022c13f07b2 0x401f4017802e) (w 0x62c0e4403f886a 0x35610b828b02c2 0xfc2748a05005d 0xbe21a867f0966)) (q (w 0x3fa00bc0171261 0x1dd41db834b0dd2 0x15a40f7403f8146 0x24a404940a392f2) (w 0x8946d840e18df6 0x43e2c282ae8207 0xc4a088c9090fd1 0x28a0b0c8b3030a))) (q (q (w 0x7cc0b040a38c52 0x1d943b686230aba 0x227c1a88355182e 0x91a0b0c58509ae) (w 0x2d9a0c2c4ab0962 0xbdc568418b8752 0xfac1f8863d0796 0x2aa0e4c8b110d6)) (q (w 0xf4c5e386a709c6 0x191c06584e28157 0xe845388aae8197 0x240c443877d0ece) (w 0xbf40a987431162 0x23c20a9c2790d5a 0x227456141dd8736 0x1418f41ef9a62)))) (q (q (q (w 0x7ce16886b5010a 0xc6c18a853f0035 0x31944b887710ece 0x1741d5821d0276) (w 0x40c53e81d28037 0x8ac0af809a8207 0x1a1a04dc06b0206 0xbdc3b584a3093a)) (q (w 0x762062c0c505fa 0xf2c3f8858516c2 0x244c3d083eb0ba2 0x1d9c3b2876b1162) (w 0xea448184d905ee 0xa743f487f30316 0x40e1ae82f90fda 0x3520afc4330fd1))) (q (q (w 0x3566dc829b01da 0x1f5c0f983390fce 0x1d9c11186e31162 0x102426c8b650ee2) (w 0x1fc42c283a90be6 0x29620c5c2a70002 0x60400187470ee2 0xe16882670306)) (q (w 0x35615385f301a9 0x60406080b918f9 0x1f9c13380030306 0x62c0ae833901aa) (w 0x1fc421a84090fde 0x2e402f40038002 0x1ee4111831b0182 0xea45b2892f1206)))))) (q (q (q (q (q (w 0x3264377405f85fa 0x1e841a18a33158e 0x128c24e8913110a 0x1ab44a0873d0e86) (w 0x35617e85850752 0x1f540438af30cb1 0x60c37188f71892 0x21e1688267000a)) (q (w 0x18c019809b0019 0xf1c0f781ad0f6a 0x4ba031c4350b9a 0x23d439e8af311f6) (w 0xa6c07680630d7a 0x2cc06080870fce 0x17c09b815d01aa 0x13dc0258bed0ab6))) (q (q (w 0x1fc42c2800305fa 0x10d400084090752 0x1fb400b815f0fe6 0x18d408187f7086a) (w 0x10d42198001002e 0x5e44c9400392ae 0x240a02fc27d042a 0x18e1d484d9018a)) (q (w 0x1dcc05f82f70f69 0xd241f883eb05da 0x1b74458888512d2 0x1e9c3ce879b0f3e) (w 0x18d4031821f04c2 0x1fa400087f10b0a 0x127419e833680c7 0x1db456184d30932)))) (q (q (q (w 0x1e9407688b112d2 0x9843f3879d0f3e 0x18c05c83a9049a 0x10cc3f485f300c7) (w 0x1fcc4ab80010fe2 0xc3fb84350fda 0x2d243694003802e 0x17441e587e716c2)) (q (w 0xe41f5829b0baa 0x1fbc37188b11226 0xbdc3b887670eca 0x19dc48184d905fa) (w 0x43f885f3002e 0x26e4ab87f30752 0xbe40ae84c706ad 0x17cc00086270cee))) (q (q (w 0x3164ab80bf826e 0x14ac34d409b8136 0x1f9c16485830292 0x239414d873f12f6) (w 0x115c2458039021a 0x1fc432685f30fde 0x19dc31387f30002 0x22c442e89130046)) (q (w 0x1dc43b387650e32 0x43f8801709b2 0x8e4ab87f30752 0xa7405c80c1018a) (w 0x10cc2048cbf0136 0x10d43f68003086a 0x40e36f891a818b 0xbe4097caa9030d))))) (q (q (q (q (w 0x17cc0c487ef0206 0x40e10f83a90cee 0x160c38c88e91319 0x52626c8b650ee2) (w 0x31341c481e51335 0x1ebc46182df1656 0xa740a4813714e6 0x87c00d87d70206)) (q (w 0x1fc43f98cbf0752 0x10cc2f984090cee 0x1fb44ab8001086a 0x5c21a8003018a) (w 0x16ec17884d88007 0x1f9c04487650f36 0xc2f982b70536 0x1fcc3fb83a90b0a))) (q (q (w 0x6e00b80010fe2 0x9c4067804107fd 0xc0d981f90912 0x10649883d30fe6) (w 0x77456c84990679 0x1cf43b284d31272 0xa6c07683230e46 0x35405c80870fce)) (q (w 0x1fa417e8bed0ab6 0x1fbc27b804b0082 0xc2f984090036 0x1fcc3fb83a90b0a) (w 0x255c00b80010fe2 0x189c1e980ca8037 0x30401181b48083 0x1043f4809b0172)))) (q (q (q (w 0x13340018677017e 0x3200dc9570036 0x19dc06140238236 0x3b4055404181fe) (w 0x1fc42f9824d0fce 0x1fda025c7f30002 0x12e000804b0082 0x244c19382c90a49)) (q (w 0x1614130879b01da 0x40427b87f7034a 0x12c17d87ef0c2e 0x1fcc00087f10be6) (w 0x121c190404b92ae 0x1fc2043c34b03d2 0x1fa43f9800100c6 0x692025c5f30096))) (q (q (w 0x12c3fb8c25132a 0xc00b801b12ae 0x11ec0c289508037 0x120c498404b8a46) (w 0x1b434284b5013a 0x4001801b0fda 0xec006400392ae 0x18e18080ae8037)) (q (w 0x146219805112ad 0x22615e8a8d0fe9 0x744043409b80a2 0x2f245c186a7178e) (w 0x10cc4dc81a501da 0x15342f9800107a6 0x1141178254810f 0x21c0444045897e)))))))) (q (q (q (q (q (q (w 0x127446d40878136 0x14c1f682a28113 0x1ca43be8099122e 0x4dc0ae8913110a) (w 0x1ab40a9873d0e86 0x26617e84cd0b62 0x1437f82590e99 0xb4449882330132)) (q (w 0x18d4102829b0fce 0x1443f485f30812 0x164ab80010fe2 0x1fbc00281590fd9) (w 0xcd2002c0870fee 0xc2f98001022a 0x1cca028c9570866 0x3b41af80450442))) (q (q (w 0x77453681b511ee 0x1fa417e87f104f2 0x3c0a2808a808b 0x10d403686891262) (w 0x5fc3eb80450fda 0x1b742bd890510b6 0x34343f387810efe 0x53c02887e903ae)) (q (w 0x143f887f70fde 0xc0008017010e 0x28c40868930800b 0xc0028957153a) (w 0x164b686548007 0x3e02e83ab12e5 0x1d2438480f30685 0x4e4387876505ba)))) (q (q (q (w 0x1161708206802f 0x3602007c13b001d 0xc5c16240519136 0xf9c69b8cde810f) (w 0xc5c1e4825700ee 0x417587f08117 0x122423784568133 0x1fb449887eb059a)) (q (w 0x209a04dc7f50006 0x1fac00f809b011a 0x8d204dc7f30006 0x1fd421b86850a1a) (w 0xc04d87f5011a 0x12dc13b409b857a 0x9e0a28027194e 0x2762fa829b0c25))) (q (q (w 0xd2a051c0a312f1 0x27ec236830913ce 0x72c4e240ab886e 0x1a0c3d540af8696) (w 0x1205cc09b0ad2 0x16253858f063a 0x2de42ed84470c31 0x1a6c2ab8a288183)) (q (w 0x1fbc27b8d9b0f56 0x122403c82270146 0x255c04d82a50fc2 0x342406d80dd0eee) (w 0xb4435180a50576 0x2743f384a1047a 0xb3404d82a50fee 0x26a04ec0030fd6))))) (q (q (q (q (w 0x1fa404e82bd129e 0x28e05c8930813b 0xf4405080bb00c5 0x2a420a8ab90baa) (w 0x128400b88651226 0xc3f588dd062e 0x5e00087f109ee 0x314c5c88175041d)) (q (w 0x2822031c4f7062e 0xd2c1d285a302ea 0x4ac1b4805301fa 0x18c06c8255008a) (w 0x734170822900fe 0x1f84244813f00f2 0x1a0c05187ef002e 0x23743f384cd0136))) (q (q (w 0x43f8800f0fae 0x255c00187eb0942 0x3e3fb809d0fd2 0x3c4ab88a30135) (w 0x1a2441a400f8fd2 0x26c3448235002f 0xaf43f687f5086e 0xd1a007c7e9001e)) (q (w 0x1ea001c00f0006 0x2204397400f802e 0x4e43a4870915e2 0x18e22f8450808b) (w 0x1e637788db1636 0x984168817d0595 0xc0de82b680ff 0x102465a85f30137)))) (q (q (q (w 0x286069830a813b 0x28e16885851391 0x1f9a020c0010081 0x1fc423380a3065a) (w 0x296001821f0002 0x2943f6804b1495 0x3243f980410fee 0xf4c2048cb502de)) (q (w 0x106001809d0fea 0x302025c3fd04fd 0xc15381bd0d06 0x241c3f687f705d6) (w 0x1fc40de82a70a92 0x24ea052c0030002 0x5c06087ed11ba 0x43f886830a9a))) (q (q (w 0x1fac04c8003014a 0x1043fa850d0fda 0x2666078148802f 0x36143f9821f0752) (w 0x17bc33b819f08ce 0x2943f680170fee 0x1fd428680410fd6 0x6f401c40178006)) (q (w 0x161413440398006 0x29600181048083 0x2a6001814d0ccd 0xeac02e821d010d) (w 0x2ee43482528173 0x7c2060cb071afd 0xc05040c38bd2 0xc06880a68143)))))) (q (w 0x12645f0801a814f 0x2a0200dc5f310a6 0x3642e98b830622 0x1b8c3c3827504de) (w 0x5f400d87d50f9e 0x26e449d87f105a2 0x6e00185f30002 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,231),(1,53),(2,4686022490507453284431),(4,9408825852231861542964),(5,968375087236538409),(7,1139543211977130197),(8,99134868993724749696901138),(9,12281348129),(10,127246231371172991356928052),(11,15369674876),(12,1396185709043703846),(13,574469468155734928520656166953),(15,8322211925),(16,972895731307323525),(17,972895730904744068),(19,77380661308243636475109521),(21,968391030155026484),(22,127008962437172),(23,140202833838295),(24,5111761501465224958596606862622853),(26,633902378359595187678180262087),(27,2854842515301932198114110859174158771685064860),(28,140753999011880),(29,1108007568621101203),(30,986407079945412756),(31,9408924968811891458263),(32,4686022496006084943913),(34,1824151371655159837),(36,14295408765),(37,596757225082677124981224284212),(38,1032497607963850357529677168692),(40,309513120556767426531526107140),(42,86321663098932),(44,10920981455022487576612),(47,4169428075403597389832),(48,79723788034088),(49,1837537373954220110),(50,75325540171817),(51,30225470027845586531950596),(52,12282019965),(54,15101288663),(56,72845455315073572302602373),(57,9408699751442496397364),(58,224851335888900),(59,12654930343813439741990),(60,7707625167042032255436523909267500),(61,139103523578070),(63,4685981958111477817385),(65,15237582624166085378086),(66,4685936918815461326880),(67,31133049948863736691630088),(68,314466089934844941142948429868),(69,172880558072479581026598910402003596361734),(70,16980295892),(71,68916741670855888661094548),(75,1139545960756215992),(76,5192928284428497570140344858050592),(77,135255299915816),(78,125908511531048),(79,4685896383670572982327),(80,1031443076353794181),(81,38387564200849226280017952),(82,959353042360238227),(83,1031441424602996893),(84,8449568138800999235717),(85,1153054010859233440),(86,140203840512219),(87,8892362092102117138638),(88,118208037281844),(90,69291121002170078033085543527498915925),(91,51510120348332377861028435017060106244),(92,3800466176180469702673),(93,124825391219775708923764774),(95,77078356133920977220599841),(96,4868332965187901846236954239238279),(97,8892375604547649118260),(99,463926292795531286),(102,86321663090740),(104,117108525670452),(107,101167016222772),(111,4169419077552741957661),(112,69520577152638178315796614),(114,69520577224711166858862737),(115,140203907285032),(120,1153061708514386092),(121,1585320400987480096),(122,104465886789684),(123,1148553159071359151),(124,77077212075463599038013581),(125,307043285919019038964047265836),(127,1148544363515281623),(131,12282011700),(132,4169369527510876241969),(133,1130498624762978356),(134,139103053660317),(135,38387896287284599861149758),(136,138552692973661),(137,995412076687171719),(139,95118829191208),(140,828757449729155124),(141,118761685901447),(142,101167016345652),(144,97867541938228),(146,90718635196456),(147,631423776611231038910478983220),(148,968374534258720808),(151,77380661434359820077162653),(152,12282388532),(154,12550823988),(158,125905154768936),(160,125905692565556),(166,125905155432500),(170,9261296962028415631494),(171,101167352021044),(173,8892312514568165326888),(174,15033565217),(176,21103786600416929169931181785941868576),(177,828762947287294004),(178,4381532852986488014811211315847230),(179,140753059110964),(180,9076626847213594787892),(181,124806919127092),(182,9408924968811555815614),(183,9335025395928627650612),(184,126037305551558362182221876),(185,1026915284114505769),(187,117107988676660),(189,104465886666804),(198,7674566190327542120583),(199,70126147101298538186973236),(200,77380661330763833635692734),(201,101167351889972),(202,1031425482019938356),(203,14906365357681660993574),(204,8449437545957482864692),(205,959367336950997044),(206,9408924942419383951412),(208,1035927981531652137),(209,1035923583015108649),(211,135802035404852),(212,4685981958111276490793),(213,9445881515601102069975),(219,4685909891720541372436),(220,1148513574035103796),(221,101165607051316),(222,12415565864),(223,125906362728488),(224,9445881521099331322062),(225,74659729681894428019818548),(226,1139527816062410804),(227,72846340749784110129520680),(228,69288544883580419532259125757909237780),(231,140751985369140),(237,9335133490566223077428),(239,8560320698774942154901),(240,1148555360443424943),(241,117110337593396),(243,202317723713581),(244,120960709206212),(245,8449626711987856973876),(246,14362312789),(247,4686022490508124454991),(248,8892375604550803234868),(251,8356986658478052610923979837521952),(253,116562259910788),(254,34156139364759487774007332),(255,1035927981732978729),(256,132503634845841),(257,8449568153646620778548),(258,1139545961829695528),(260,7932928714642998607924),(261,1130504672546816052),(262,127557845835828),(265,70126147123832480584728628),(268,1720444885033345071),(269,8117540287063797243956),(278,14227914836),(284,38387896215219308503482400),(288,1139537163924963430),(290,77077138351537698848776244),(292,56498193641908264719571547557837742098),(295,38387195049764182105923592),(296,8707655931444088512657),(299,12581143367518601535526),(301,1085491220154343584),(302,77380661308242536896782496),(303,4685981958111746252841),(305,4685968447310246895654),(306,1148557009711046881),(308,4686022494356817502249),(310,4612194981816908390485),(313,7261870235288784176542525006733350),(315,123709890871453),(316,3800484193329771479060),(317,10256777044790457065478),(319,8892375604548789968948),(320,27112357917),(322,9445818456958974992544),(324,4686022490508392587311),(329,1589797059492626440),(330,69521425955105634350530710),(331,5172640913387932573432697735118880),(332,4169401056556021424148),(333,12416639016),(335,572010484829167671),(336,77078245421930236987515014),(338,16175145000),(339,15638241320),(340,279245719435739153),(341,15385652018895737552981),(342,41875550220003123672669302643074596997),(345,104465886642228),(351,11474338738489728098345),(355,69521425955105635424428166),(358,102),(362,631422265490741918531276832820),(363,132506789388328),(364,16576921686),(367,17114325164),(369,347126566516451552226332029501004892479540),(372,1148541614333288500),(380,15033663521),(381,1080992019110461481),(383,3800484190580992426020),(385,1878060425154437205),(386,1108018014585528504),(396,8449581680390233628820),(404,1855509437507485704),(405,4990007617582904154594447344156804),(409,3800421130838347161622),(415,3624304673),(416,1085487370991141009),(417,224306412503116),(420,102769615554113014088409093),(423,4169401036213244305413),(438,4612194980717195272240),(442,180326282944580),(446,1031444175261311109),(448,140754468946013),(453,7637744768020833730696),(463,4989943235330579381096770515484759),(477,132505782591633),(487,115759333264102050753159255),(517,101167016476724),(529,4169401048307872350216),(531,999917878962077846),(543,140754468692125),(548,1148538315932745878),(563,10469777441),(567,572019281996030039),(571,139103322169528),(582,1135030266232471759),(585,623994625845600194305648066696),(587,140202833780920),(596,4649011904371877331020),(604,1013423728363749521),(613,1148541614467752086),(625,139103053717710),(636,224307217989731),(647,1153061708514320556),(648,8597155632980245651604),(659,38387453520386983515840553),(670,140203907653816),(687,14021056788619625930829),(689,33853944789819433645621292),(701,3514697),(720,1153061708514443439),(729,1477236208484007941),(747,3800484193329906098217),(771,140203303641303),(816,3800443658184346435652),(824,1153061708313116862),(845,222652312633348),(846,3318039),(847,17531453724441157293981700),(855,140204713058519),(859,2695479),(861,140754468577477),(862,1531279404817883218),(865,4612235513112969232461),(870,1477234008655208465),(872,37783101282035265012547652),(874,140204713033950),(878,3547433),(881,3547447),(882,216057927548972),(886,222105241501740),(887,224854020571180),(892,1603340847884836949),(908,3547457),(915,132506788348004),(917,4706086072895540253909463344054357),(919,222657145061452),(920,9076820523440800456902),(923,13208332683068834242601),(928,9408839379524223475862),(934,1878056576125411364),(938,1896082519909613618),(943,1531279404482338836),(950,3514721),(958,3481957),(964,3481959),(990,302206635342652659244911572934223169110024),(994,127558449823870),(997,140202431127709),(1026,140202833780893),(1028,4686035996908288835630),(1029,17114833119),(1032,132506520920279),(1034,3984960646214528458837),(1061,1441182120482775072),(1065,1720444885033271358),(1068,14906410393677397753885),(1070,3416421),(1073,9408812373322977894598),(1076,3383607),(1077,3416445),(1081,14093884496544566927422),(1082,1153061708313116883),(1086,15385147574503101579341),(1087,13208377720165559361615),(1090,3383679),(1091,3800466178930859606048),(1096,14906410425564174483485),(1097,792315780617812745033412247581),(1101,1787976884513071108),(1105,140204713058517),(1111,1148519072331612310),(1112,3416405),(1115,1044961022799651021),(1117,3449173),(1121,140754603188460),(1124,140203907653848),(1125,38387896273771049448300582),(1129,1878056575655247892),(1130,34156213151733582917926950),(1133,3320765255823988736044),(1134,4685936918815998140457),(1138,140202699579596),(1142,121510330744989),(1143,105015844151461),(1153,29319845709414273399390228),(1154,3514709),(1155,140204712984760),(1161,3383655),(1163,1720444883154198590),(1165,34156139337732942207516704),(1170,8043753310768959438996),(1171,38388006967746290587664416),(1175,34155881083315910609518624),(1179,1278077),(1181,12415582260),(1182,549711876443429940326498017430),(1183,1396185707164614694),(1186,2287612460464636952584),(1194,31133566403654604560826376),(1198,1333156202632519718),(1201,4612140935321771155488),(1204,3449161),(1215,38387896201690914952200230),(1216,9664012297),(1221,1148557008771408085),(1228,101166076821556),(1231,72845455256526777952116878),(1235,14020088505353087189077),(1236,31132976175410886998548484),(1239,1062946280693661733),(1241,34155954870293305429254226),(1242,1720444885033271351),(1244,127557778972856),(1261,118211795779732),(1265,12544200348022692020230),(1266,33249260460539738727956502),(1272,15237474527328594223145),(1276,34156213174254881468710950),(1279,138001058529332),(1287,1148557009308385452),(1305,1612349146651205670),(1313,116558702747783),(1322,1130533264211607716),(1323,9445881518899099713708),(1326,139104060407987),(1328,314474552710833743065242067006),(1332,4685909893919564873760),(1342,842261101785809036),(1344,13208332681418425950249),(1350,139104396026068),(1352,15385147569556507369540),(1355,122060220833990),(1359,76171182081805395745759441),(1361,118209782145156),(1363,1612345298024325127),(1371,15385048483766427336781),(1379,210015244632123),(1380,623989487689483388551901184148),(1382,8892262985418631422092),(1387,841827035328706507723679875078),(1389,1932097572630560800),(1390,31133566412661803815411720),(1396,8412688192243149996164),(1400,1824027674583752780),(1403,120960709206164),(1404,1148550411701641429),(1406,139104395829405),(1407,1148536114828992690),(1410,13577366650332836921392),(1434,9445881521099734130863),(1440,1603350193599430733),(1454,1139545961829957816),(1468,1153056760712175800),(1471,2064540),(1472,12282159236),(1493,990910679573217413),(1496,9445881505701805949078),(1507,9076770979996205965462),(1517,9445881507353825247377),(1518,9076798002144061571207),(1520,122060220833927),(1526,34156213174253781957345348),(1534,1130525566757953671),(1544,1657386792661942313),(1548,72845344589573134576918664),(1554,140204712853688),(1567,1153056760108163285),(1576,1603336999258464292),(1579,1657386792662081584),(1581,12416639028),(1582,140202833797304),(1586,193520556802065),(1602,1153060609002799277),(1610,26296165952668867930267652),(1615,999917878961578119),(1619,123709689569425),(1626,14564368470),(1628,1157541660789178452),(1630,1085495065894158390),(1631,14563328084),(1638,1477234009930588228),(1645,1783478785128718412),(1650,314465485176778209904411656236),(1653,14093884498193834369086),(1668,15237582618667923464254),(1676,15237506057474727665705),(1680,13245334270803194994789),(1681,1396214294936739878),(1685,4686036006804967432262),(1689,1531292598890307652),(1690,1531292599561445461),(1693,9076653869361651925031),(1694,1585329197751713884),(1715,1657386791655301168),(1719,15053106165233746616398),(1727,7305658333200229924999),(1744,77380661375799826956157078),(1751,1148519072331612183),(1756,12819292332),(1777,222855504344242878904793227270),(1780,108202661326193491427246103),(1792,4686036006804967432279)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2753252 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x23945f080b10019 0xc05080d10632 0x5c2a6801a818b 0x1fca00dc09d0142) (w 0x2863f387f10082 0x400b861d0036 0x23243fb401b813a 0x1fdc0628936813b)) (q (w 0x32fc3f5801b002e 0x8c476401b87c2 0xc1e9821b0162 0x6f40d3809a8047) (w 0x29a062c003027a 0x29e001854d0186 0x143c59a85e1015d 0x19f43e580a70372))) (q (q (w 0x4f410940a78006 0xc06281bd054e 0x446e87f0815f 0x1f5c4c0824e8187) (w 0x1fc405581370286 0x406187ed0d12 0x282062c0af0036 0x5c30e80af0002)) (q (w 0x7fc06040c5818a 0x407c838b0126 0x306040813f0992 0x32064c3170665) (w 0x29402980a90182 0x1fcc3fb87d70846 0x34418c803d0696 0x2e418b84cd02fa)))) (q (q (q (w 0x31404e80c901b2 0x24dc001801b015e 0x4dc4a2403d802e 0x1fdc4028936813b) (w 0x31400b803d0fda 0x24da01ec0010fe2 0x3143fb85ef014e 0x27c43b240a7802e)) (q (w 0x3041a540cb9a7a 0x18c0658cdb069a 0x3443e580a5001a 0x1f84054889b00ea) (w 0xb0c029805b0b0e 0x1fcc10f842311aa 0x36406e80db014e 0x5f405c80c90fae))) (q (q (w 0x1fc43fb87ed062e 0x6c00b803d086e 0xc06280af0002 0x7419d401b8fce) (w 0x1c8c36c805b035e 0xf600181be803b 0x22bc071817b0019 0xc62d813105ca)) (q (w 0x64c0258db880b7 0x15341068b8101ea 0x6c62d81310406 0xb24159404b8006) (w 0x43f887f7124e 0x1fcc10f80030026 0x12c62d81310406 0xc00d803d002e))))) (q (q (q (q (w 0x316c098820300b6 0x1bfa00bc0030036 0x17a449f851b016a 0x18f42ab81210476) (w 0x187422d84cd002e 0x2a9c56b401b8006 0x245c2e985d50486 0x221445d893f04ea)) (q (w 0x1eec3e086e31226 0x4201ec2d10f8e 0x17541e6893f0d6e 0xbdc30e81c910fa) (w 0x9ec13a40118006 0xcc00886ff127e 0x53434e83a1001a 0x18f400d86ed0ac6))) (q (q (w 0x164401e82b50582 0x13fc0be81ef04d2 0x187416882c308b6 0x216200dc0030fea) (w 0xaa2019c139008a 0xa4c632404b8276 0x378a031c05d043a 0x198424f849b00ae)) (q (w 0xf244d980870192 0x15e1d4801f08b6 0x2964cc816b0e55 0x29e001813f05a9) (w 0x145a052c0030149 0x1fa2054c5190556 0x5c54640af802e 0x29205ac7f50fe6)))) (q (q (q (w 0x1fa430e813d037a 0x18d400b81110a9a 0xbc44ae40a58006 0x44481851d0db6) (w 0xbdc05980cd061a 0x158c00d834d06a6 0x18f409f80b10aae 0x16443eb82b50582)) (q (w 0x232c031803d0fc2 0xb44052817d0586 0xa7c30e87eb03de 0x1fc43f3854d09fe) (w 0x1fa431a81110002 0x4600180b5002e 0x2a409086ff1a45 0x6e00b81df0006))) (q (q (w 0x6740a0856d04a1 0x44403187d701e2 0x1fc40be8635002e 0x10e40de89370006) (w 0x1fdc464853d0cfa 0x133400b87e70022 0x1fcc00180b50002 0x5c0c789988023)) (q (w 0x4f40de82a70006 0x28c3f840a58006 0xb440be80828147 0x405180a48153) (w 0x19dc04c40a38022 0x87c2f987f70752 0x7c3f580a3014a 0x26600880af0fea)))))) (q (q (q (q (q (w 0xf3402c84f90ea9 0x92403386ef0486 0xd2415a8639059e 0x1c6436e88b105e6) (w 0x246c3b887670ed2 0xb0410f83a909b2 0x264052800308b6 0x166057801109fe)) (q (w 0x1fc3fb8677025d 0x17cc3f88467014a 0x43fa801f0fd6 0x19e02c80af0022) (w 0xd2c2f388b70319 0x3ac08d8bdd01f2 0x3dc1224099898e 0xdf4070848d10c6))) (q (q (w 0x340a6803100d6 0x2c400b809900aa 0x146204cc00301fe 0x53401283110e62) (w 0x14c64f80650846 0x131c2d884cd0132 0x178401a40258006 0x684164801b1afe)) (q (w 0x36845d881330282 0x16c400080eb00fa 0xc263845b0022 0xdf4246811e8037) (w 0x340a6803100d6 0x133400b801b00aa 0x6ac0588635026e 0xc00885b10002)))) (q (q (q (w 0x278c1a780b68037 0x1b6c36c88b110d2 0x6c402f83150636 0x87c1d4845b0846) (w 0x6a018c00302fa 0x4dc00080250c1a 0x119c0ae80a50c6a 0x70200dc4cd0022)) (q (w 0x96263811b17fa 0x340708073084d 0x64416f806f004a 0x400d860f0c16) (w 0x57409b80110b62 0x133426384670162 0x2a7c171401b8006 0x24404982e711de))) (q (q (w 0x1f43a080f90266 0xc263801701d6 0x53409382ac80bf 0x17c02a800d0012) (w 0xb7a02fc0030162 0x179c04981fb03d6 0x1f407c82950696 0x1c075811b17ba)) (q (w 0x407f84c7002e 0x49c16340658006 0x194006814d0332 0xc26380b10002) (w 0x35fc2f2803480cb 0x2ec40a081a10816 0x16c400080eb1b42 0xd600184c70022))))) (q (q (q (q (w 0x534093820b0381 0x182401a8055001a 0x14c00d805f00ca 0x1fdc05884c70062) (w 0x15c03f87eb05b2 0x574052821f02fa 0x19c31a87f108ce 0x42668059026e)) (q (w 0xc05780110b62 0xc20540118fce 0xc600181188037 0x266201ac0030239) (w 0xc06840578006 0x17e001813080b3 0x502032c0030269 0xc0c940678006))) (q (q (w 0x1fe001815680e7 0x24ea048c00301e9 0xc0b140998006 0x2d600181068147) (w 0x5a205bc00302cd 0xc0b740c18006 0x2c600180b0818b 0x27fa065c00302e1)) (q (w 0xc0bd40cd8006 0x34600180d6819f 0x662069c0030329 0xc0cd40d58006) (w 0x386001819c81af 0x6ea07ac0031929 0xc0e140f78006 0x40e00181ce8203)))) (q (q (q (w 0x78a082c00303b5 0xc0f841078006 0x4660018176822b 0x822016c0030059) (w 0xc10d411d8006 0x48600181c4823f 0x316a026c0030099 0xc02a412b8006)) (q (w 0x4be001827e80ab 0x4f2098c0030379 0xc00a41338006 0x4960018124802b) (w 0xba2009c0030025 0xc08b41358006 0x49e0018126822f 0xaa094c0030251))) (q (q (w 0xc085402b8006 0x4ee001833e8217 0x232001c0030011 0x4400b87ed1022) (w 0xe2004c7f30fea 0x1fb434481310202 0x4400b813305ae 0x2ee0be80ba8073)) (q (w 0x40600888110fd9 0x2ec045801d00a1 0x5f430e800505a2 0x36c06e83170792) (w 0xdd46b740058192 0x103c69983e700ea 0x1dc12b857b003a 0x2a04164878b1226))))))) (q (q (q (q (q (q (w 0xbd42f084f50cde 0x168452b812f022a 0xf240be85ef0976 0x37418b86890a9a) (w 0x1fda028c0c901b6 0x4043f58051000a 0x2bc00880390fda 0x1fb2004c7f30012)) (q (w 0x2416640398022 0x146091816c8013 0x1de2f984350135 0x3ea004c0090fcd) (w 0x16dc31081e71ace 0x6a4020879b1822 0x22e10f80a90b0a 0xe204dc13108ed))) (q (q (w 0x13fc045407780ee 0x43f880770012 0x187402087f08153 0x403b80090152) (w 0x1fd404582408083 0x104052800109fe 0x282020c0170012 0x29430e80010b62)) (q (w 0x1fb2020c0410012 0x4c415380110f8a 0xeb404340778082 0x1043fb405d80ba) (w 0x260404e825c8083 0x9e10f802704ee 0xb7c01b81550929 0x9c13280250076)))) (q (q (q (w 0x6443f882c902fa 0x19fc056802f0966 0x242d880170082 0x10d42f9800100ee) (w 0x2ec19440258072 0x12e404982c900a6 0x5f413b80f90102 0x702013c1430976)) (q (w 0xd142bc836514aa 0x13bc0338027092a 0x1f5c0a18ca71b42 0x36425d821f00ba) (w 0x1fc404683170192 0x1fac020867f015a 0x16c400880170fda 0x9400080770012))) (q (q (w 0xeec04a40098fce 0x240698db88023 0x4ac07680258122 0x2cc01a40278012) (w 0x240958024806f 0x9e01387ea804b 0x2402f8037036d 0x35416187fa806f)) (q (w 0x32e407480e3001a 0x5c4128b79004a 0x2409585f500be 0x1a2401b87ec802f) (w 0x4ac2fa801316f2 0x1fcc01380170012 0x4ac29e87f6802f 0x16a01bc0170012))))) (q (q (q (q (w 0xdc4228039816a 0x279200bc009002e 0xc5c06c82c91a76 0x1fc40128585124e) (w 0x29410f802d00be 0x7c09583c90bea 0x4c0138017015e 0xe43fb40138012)) (q (w 0x56a004c0130012 0x1f4030812d01fa 0x32009c13f01d6 0x1ca00bc10701a2) (w 0x9614d81290232 0x17343b38ab70e5d 0x29a411c84d50502 0x62013c45d05a2))) (q (q (w 0x1dc43b38ab70dc6 0x9c140804515e2 0x149c0be80850b22 0x1a7c4bf401985a2) (w 0xad40a885d5079a 0x1f34458874d07ce 0x187417e82d1136a 0xb61ec893c804f)) (q (w 0xa3c00680311b71 0x180402f80ed0162 0x32018c1290536 0x15a01bc0f70146) (w 0x41c08c800d024a 0x3409281c68073 0x26d43eb84990026 0x1d9c3e687e718ca)))) (q (q (q (w 0xbf402680310162 0x32fc3f787f50222 0x4c42f986171372 0xd2009c009054a) (w 0x8e416480cf00aa 0x1faa01dc05f0c3a 0x1fca009cb7f0026 0x32fc3f787f104da)) (q (w 0x18543fa80090002 0x582020c1310be6 0x1043f540458752 0x4e32680130d16) (w 0x26d43e6863b0605 0x4e00987ec8083 0x462026c0090fdd 0xe202dcaf701d6))) (q (q (w 0x59402d84e30236 0x81400087f10fe6 0xb442f981310866 0x4c45f0803880b7) (w 0x206c02288188073 0x814000846700b6 0x126409881210be6 0x9402687eb0072)) (q (w 0x1f32012c0130fd6 0x21cc059814711a6 0x297430d80cd0036 0x245c08440398c92) (w 0x1e7c3e78c57158e 0x1134086801506e2 0x2fb42ab855b0072 0xbf41d4858505a2)))))) (q (q (q (q (q (w 0x13dc3f487f30fce 0x17cc1028031009a 0x9400987eb0262 0x26a200ac0010fe2) (w 0x24bc44380bd0ab6 0x37c22e829917da 0x119c3f487e105fa 0x13dc3f985850752)) (q (w 0x13409885f3040a 0x5400987eb004a 0x4e3f680010fe2 0xf4c219805915d1) (w 0xaa43eb40158012 0x124c168817d02ba 0x43f887f30fce 0xac01080290026))) (q (q (w 0x47c00a89db011e 0x10cc1e98059018a 0xac19540158012 0x8621985f300be) (w 0x7a45d586bb061d 0x96004843307a6 0x21a43b6870f0065 0x2f1c06c82750e0a)) (q (w 0xb440be802509c6 0x2643f887e10d06 0xf4c2f980010fe6 0x2d7417d40258866) (w 0x545bf80251372 0x10cc2f980130002 0xafc13a40158012 0x10a421280d90622)))) (q (q (q (w 0x1584044402582fa 0xb044d382b5004e 0x164408887f5007a 0x1fbc0be82630b1e) (w 0x1c2013c00905a2 0x154006806b14fa 0x2041cb8325027e 0xd2c1da80b1098a)) (q (w 0x98c2c18afd087e 0xb440be804b0fae 0x1a0c00980010fe2 0x1f842338018801b) (w 0x1fbc3f88027001a 0x4ac3f387e90fe6 0x2400a80130002 0x1fc400680268053))) (q (q (w 0x3600987e90002 0x267c089802d0021 0x1f5c1cc820100de 0x68c021804f008e) (w 0x1b3426c82db1b72 0x24408e80730182 0x3b439287670932 0x4443fa80cb0076)) (q (w 0x1fa43f782fd0be6 0x3212008c0090002 0x51c0b98279089a 0x1cc051807f0166) (w 0x4ec3f380110d06 0x1fcc3f787f1001a 0xa400980010fd2 0x68a006c009002a))))) (q (q (q (q (w 0x47403980c11486 0x643f3801181da 0x1fa43f787f10fc2 0xa4006800908ce) (w 0x542f980130002 0x97c3f8400d8fda 0x400ac0090fde 0x9e00680130033)) (q (w 0x5d4041877718a1 0x33c0a3811d0592 0x28c01b801b1546 0x17c00580210fd2) (w 0x1fbc3f887e709ee 0x4c00080270132 0x4200dc009001a 0x43f3800b0042))) (q (q (w 0x6404c801b0be6 0x2e3f58013001a 0x1352006c2c914c1 0xbe468487650702) (w 0x1a0c2ec82d10fe2 0x2c00084a1040a 0x1fd43f981310242 0x2c20481ed0fd2)) (q (w 0x4c41528cbc8023 0x1fc2008c0110fe6 0x12844da87ef079e 0x4400480010016) (w 0x17d4006839e8027 0x1fbc3f887e700be 0x4c400084a1001b 0x4c008800b0012)))) (q (q (q (w 0xb2468481f68023 0x4ec02f85f5073e 0x1a0c46e80990fce 0x1fd43f987ef0fe2) (w 0x4008800b0942 0x30c00540138012 0x6404c800c8033 0x4008800b0942)) (q (w 0x15a006c0090026 0x11bc0054011822e 0x1fb400087f1001a 0x5d46f488528017) (w 0x36404882910592 0x244c2fa812b00be 0xa9430c400d910a 0x8743de40138262))) (q (q (w 0x96c0a187d71302 0x43f8817d096a 0x1a2400981030fce 0x40c3f382d1086a) (w 0x1fac3f98689086a 0x1ea00cc04d0016 0x10404f401b8012 0x202400c801f009a)) (q (w 0x6400f861d0512 0xf2430e86c3009a 0x1fc43f487e7003e 0x10dc0008019009a) (w 0x1a2415280b70026 0x86467240138016 0x2d04160893f136a 0x1fd4371885d0fa2)))))))) (q (q (q (q (q (q (w 0x3c3c687850f12 0x1f9c27b873702fa 0x64204804d0fe2 0x3e009800b0002) (w 0x24fc5a08ce51369 0x1b8c42e87d10582 0xa243c687850f12 0x8b427b873702fa)) (q (w 0x86026861d0032 0x6401080050fe1 0x1fd43f380130002 0x1024005800f0036) (w 0x3d43af40058032 0x1e1423481511162 0x1cdc06385d705fe 0x1cf4059875e801f))) (q (q (w 0x13dc063800d00e6 0x4ac000804d0fe2 0xc143f48019003e 0x142fa800b0256) (w 0x17c0678016800b 0x143f9400d8256 0x1f341978a90800b 0x15646958ceb021e)) (q (w 0x5404d87f50c3a 0x1fbc3f387f105a2 0x2c3f58001000a 0x3bc03440138012) (w 0x348451981750522 0x1fd43f787f10b0a 0x4c02f812b012e 0x43f585f3086a)))) (q (q (q (w 0x4e00480050016 0x2c009840900f5 0x3804002400b8012 0x2c3fa804d0026) (w 0x2e3fb8005859a 0xc043b489691999 0x2244449869b01e6 0x118406d80dd0272)) (q (w 0x16cc03a401388a6 0x3cc26b8343081a 0x1c4c38b89690eda 0xea423084530026) (w 0x4e06d80dd0272 0x4c40738011141d 0x19dc32383fb0012 0x460988627184a))) (q (q (w 0x2ba456481271249 0xf4c4dc80ff0a22 0x17bc00087eb197e 0x23b200ac0090fd2) (w 0x1940e9840503c2 0x15c01a81170bd6 0xbd42f78131019a 0xc5c16186d10fc2)) (q (w 0x43f884f7002a 0x1fb400887f50fde 0x2c07387f30fd2 0x1fd402480090262) (w 0x125c00587e90022 0x4600581310fd2 0xea405f82970c8d 0x189c33b87ed05fa))))) (q (q (q (q (w 0x1fcc0f687f518ba 0x243f7813101ce 0x157c2548814802f 0x1f0c3f5887f1a6a) (w 0x1df462e8913120a 0x1be43f687770efe 0x4400b855904da 0x39c3f887ef0fe6)) (q (w 0x1409880010016 0xb9400640118012 0x29c60c8340801b 0x1f2c00bc13f01c2) (w 0x6e42580108033 0x42c00382a1152d 0x3c40118af9098e 0x228c3f58cb5002a))) (q (q (w 0x6c2003c67d00b2 0x7434d8053032e 0x36c00c86e30dba 0x1f5c3c6891301ba) (w 0x2e439b83170192 0x43f8817d000e 0x443f787ed0fce 0x228c3fa89370012)) (q (w 0x1fa4005800d0016 0x11e402840078fe6 0x32d4265803f050a 0x2b72006c6810fd6) (w 0x2ac0a187d71302 0x1f9c00087f1062e 0x1a043f4800d0fde 0x2400880070016)))) (q (q (q (w 0x2c09a87e8801b 0x30fa003c007001a 0x42f7867f05f6 0x1fca006c0110012) (w 0x202c36a4007800e 0x1e2c0098ada802b 0x441d487370192 0x1fbc3f882f90fc2)) (q (w 0x241c3f687eb0132 0x41417d800b1316 0x1c2d887f50002 0x1e2009c0110012) (w 0x21ac2c38589056a 0x1e741b689f90296 0x2c1427b817d03fa 0x1fbc3f387f10ab2))) (q (q (w 0x2400883a9043e 0x51c06b89368033 0x642ac83a903fa 0x43f787ed0fe2) (w 0x2400880070026 0x3400540138fd2 0x4c00385b10fd2 0x1af2006c3e1000f)) (q (w 0x21a448988b104e6 0x1c0be870f0e22 0x346439e40138022 0x236c3ca8d350b2a) (w 0x221c15a801b0dca 0x1400882fd12c6 0x26bc4aa401b800e 0x5c1a580530ae6)))))) (q (q (q (q (w 0x4fc070806f159a 0x3ac02a40178022 0x39400b80030892 0x119c078813f01c2) (w 0x4c07881d50036 0xbf40be80630fae 0x1fc43fa87e70222 0x442d887ed0fde)) (q (w 0x4004800d000e 0xe263867d0be6 0x3602f812b15fd 0xe00586af0006) (w 0x19c443a82c90049 0x155c5f640138022 0x5433b85831186 0xea400c84f70fea))) (q (q (w 0x1fbc3f987f105fa 0x1fb400480070002 0x2c00680030016 0xaa45ed87dc8007) (w 0x19fc40b872702fa 0x24da006c0110012 0x4c2cf834b0902 0xb3404c84b309ee)) (q (w 0x4ac30385f3001a 0x139409b806d18ba 0x644164802f04b6 0x10d433f84b30002) (w 0x2c00186af0fea 0xc303800105f6 0xe00480110016 0x5f400740098fd6)))) (q (q (w 0x240268011000e 0x1fc4003800303da 0x17c6d740038002 0x2643f387f7018e) (w 0x1c004804d0006 0x87f1000a 0x0 0x0)) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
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
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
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
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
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
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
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
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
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
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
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
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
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
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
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
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h28 h30 h32 h36 h44 h52 h58 h59 h64 h76 h79 h100 h122 h188
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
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
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3920 u12 12) u76 76)
  have u81 := (R (R Z3921 u12 12) u76 76)
  have u33 := (R (R Z3926 u12 12) u76 76)
  have u97 := (R (R Z3927 u12 12) u76 76)
  have u53 := (R (R Z3934 u12 12) u76 76)
  have u117 := (R (R Z3935 u12 12) u76 76)
  have u124 := (R (R (R Z3937 u12 12) u60 60) u76 76)
  have good : Claims4 f s2753252 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3953,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u85 Z1157 85),(R Z2166 u122 122),(R u121 Z3041 121)⟩,⟨(R u79 Z335 79),Z1373,Z2370,Z3298⟩,⟨(R Z669 u69 69),(R u36 Z1728 36),Z2547,Z3575⟩,⟨Z954,(R u37 Z1974 37),(R Z2804 u117 117),Z3783⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4116,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1201,Z2207,(R u57 Z3117 57)⟩,⟨(R u1 Z421 1),(R u30 (R u21 Z1449 21) 30),Z2388,Z3328⟩,⟨(R u79 Z755 79),(R Z1791 u33 33),Z2607,Z3651⟩,⟨(R Z984 u81 81),(R u36 Z2022 36),Z2841,Z3829⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4153,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u57 Z1248 57),(R u101 Z2304 101),Z3198⟩,⟨Z479,(R u32 (R u30 Z1515 30) 32),(R u79 Z2424 79),Z3427⟩,⟨(R u79 Z807 79),(R u37 Z1873 37),Z2674,Z3710⟩,⟨Z1038,(R Z2059 u100 100),Z2906,Z3876⟩⟩,⟨⟨Z173,(R (R Z1336 u94 94) u122 122),Z2344,Z3241⟩,⟨(R (R Z534 u12 12) u15 15),(R u79 Z1596 79),Z2472,Z3514⟩,⟨Z922,(R u101 Z1934 101),Z2770,Z3752⟩,⟨(R u30 (R u21 Z1085 21) 30),Z2117,(R u121 Z2939 121),(R (R Z3918 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4027,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1168 85),Z2170,(R u124 Z3095 124)⟩,⟨Z358,Z1385,Z2374,(R u124 Z3307 124)⟩,⟨Z684,Z1757,(R (R Z2565 u52 52) u58 58),Z3602⟩,⟨(R Z962 u17 17),(R u101 Z1987 101),Z2813,Z3789⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4123,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1218,Z2219,(R u121 Z3137 121)⟩,⟨(R u65 Z443 65),(R u85 Z1488 85),(R Z2406 u15 15),Z3337⟩,⟨(R u79 Z766 79),Z1811,(R (R Z2618 u52 52) u59 59),Z3656⟩,⟨(R Z1010 u28 28),(R u36 Z2028 36),Z2851,Z3833⟩⟩,⟨⟨(R u65 Z127 65),(R u121 Z1271 121),(R u101 Z2320 101),(R (R Z3209 u94 94) u122 122)⟩,⟨Z492,Z1553,(R u79 Z2428 79),Z3469⟩,⟨Z894,(R u101 Z1895 101),Z2680,Z3716⟩,⟨(R u21 Z1044 21),(R u57 Z2067 57),Z2911,Z3880⟩⟩,⟨⟨(R Z272 u5 5),(R (R Z1340 u94 94) u122 122),Z2348,Z3253⟩,⟨(R u79 Z555 79),(R Z1601 u96 96),Z2482,Z3521⟩,⟨Z926,(R u101 Z1938 101),Z2790,Z3760⟩,⟨(R u85 Z1109 85),(R Z2139 u44 44),(R u121 Z2943 121),(R (R Z3929 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4046,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1182,(R (R Z2193 u44 44) u59 59),(R u124 (R Z3099 u122 122) 124)⟩,⟨Z400,Z1391,Z2378,Z3319⟩,⟨Z708,Z1765,Z2583,Z3615⟩,⟨Z970,(R u101 Z1997 101),Z2824,Z3816⟩⟩,⟨⟨⟨Z87,Z4132,Z87,Z87⟩,Z1227,Z2250,(R u121 Z3150 121)⟩,⟨Z455,(R u32 (R u30 Z1501 30) 32),Z2413,Z3372⟩,⟨(R u79 Z774 79),(R u36 Z1822 36),Z2636,Z3663⟩,⟨(R (R Z1014 u28 28) u52 52),Z2045,Z2859,Z3854⟩⟩,⟨⟨Z139,(R Z1282 u81 81),Z2332,Z3226⟩,⟨Z504,(R u32 Z1560 32),Z2444,Z3491⟩,⟨Z899,(R u37 Z1907 37),(R u124 Z2688 124),Z3722⟩,⟨(R u85 Z1066 85),(R u57 Z2080 57),(R u57 Z2926 57),Z3884⟩⟩,⟨⟨Z288,(R (R Z1364 u28 28) u59 59),Z2359,Z3261⟩,⟨(R Z562 u76 76),(R u32 (R u30 Z1620 30) 32),Z2486,Z3540⟩,⟨(R Z930 u81 81),Z1958,Z2794,Z3764⟩,⟨(R u21 Z1130 21),(R (R Z2143 u44 44) u58 58),(R u124 (R u121 Z3027 121) 124),(R (R Z3933 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4058,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u32 Z1193 32),Z2198,(R u124 (R Z3104 u122 122) 124)⟩,⟨Z404,(R u124 Z1424 124),Z2382,Z3323⟩,⟨Z719,(R u36 Z1774 36),(R Z2591 u122 122),Z3619⟩,⟨Z980,Z2011,Z2837,Z3825⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4144,(R u1 Z92 1),(R u1 Z92 1)⟩,(R Z1233 u96 96),(R (R Z2271 u76 76) u100 100),(R u30 Z3167 30)⟩,⟨Z469,(R u32 (R u30 Z1511 30) 32),(R u79 Z2417 79),Z3412⟩,⟨(R u32 Z793 32),(R (R u36 Z1840 36) u44 44),Z2643,Z3670⟩,⟨Z1018,Z2052,(R Z2883 u64 64),Z3871⟩⟩,⟨⟨(R u36 Z154 36),(R u30 Z1305 30),Z2340,(R (R Z3234 u59 59) u64 64)⟩,⟨Z512,(R Z1579 u15 15),(R (R Z2461 u44 44) u64 64),Z3508⟩,⟨(R Z906 u17 17),(R u37 Z1913 37),Z2764,Z3737⟩,⟨(R u21 Z1080 21),(R u121 Z2102 121),(R u121 Z2935 121),Z3900⟩⟩,⟨⟨(R Z298 u69 69),Z1368,Z2366,Z3292⟩,⟨(R u79 Z645 79),(R u36 Z1724 36),(R (R (R Z2511 u17 17) u33 33) u53 53),Z3569⟩,⟨Z943,(R u37 Z1969 37),Z2798,Z3776⟩,⟨(R u21 Z1142 21),Z2154,(R u121 Z3037 121),Z3943⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3960,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u85 Z1159 85),(R Z2167 u122 122),(R u124 Z3085 124)⟩,⟨(R u79 Z343 79),Z1375,Z2371,(R u124 Z3301 124)⟩,⟨Z671,Z1729,Z2548,Z3577⟩,⟨Z956,Z1983,Z2806,Z3784⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4117,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u32 Z1202 32),Z2214,(R u57 Z3118 57)⟩,⟨(R u65 Z434 65),(R u30 (R u21 Z1452 21) 30),Z2390,Z3331⟩,⟨(R u79 Z756 79),Z1808,Z2613,Z3652⟩,⟨(R Z985 u81 81),(R u36 Z2023 36),Z2842,Z3830⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4163,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u57 Z1251 57),(R u101 Z2307 101),(R Z3205 u122 122)⟩,⟨(R Z480 u12 12),(R u32 (R u30 Z1516 30) 32),Z2425,Z3428⟩,⟨(R u79 Z812 79),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R u124 Z2675 124),Z3712⟩,⟨Z1039,(R Z2060 u100 100),Z2907,Z3877⟩⟩,⟨⟨Z179,(R (R Z1337 u94 94) u122 122),Z2345,Z3245⟩,⟨(R u79 Z550 79),Z1597,Z2474,Z3515⟩,⟨Z923,(R u101 Z1935 101),(R Z2776 u53 53),Z3756⟩,⟨(R u85 Z1103 85),Z2122,(R u121 Z2940 121),(R (R Z3922 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4030,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1170 85),Z2183,(R u124 Z3096 124)⟩,⟨Z379,Z1388,Z2375,(R Z3314 u96 96)⟩,⟨(R u30 Z687 30),Z1758,(R (R Z2567 u52 52) u58 58),Z3608⟩,⟨Z967,(R u101 Z1988 101),Z2814,Z3791⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4124,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1220,Z2220,(R u121 Z3138 121)⟩,⟨(R u65 Z446 65),(R u85 Z1490 85),Z2409,Z3339⟩,⟨(R u79 Z771 79),(R (R Z1813 u97 97) u100 100),(R (R Z2619 u52 52) u59 59),Z3658⟩,⟨(R (R Z1011 u28 28) u52 52),(R u36 Z2029 36),Z2852,Z3835⟩⟩,⟨⟨(R u65 Z128 65),(R u121 Z1274 121),Z2325,(R (R Z3210 u94 94) u122 122)⟩,⟨Z495,(R u32 Z1554 32),Z2429,Z3470⟩,⟨Z896,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R u124 Z2682 124),Z3718⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u57 Z2070 57),(R u57 Z2923 57),Z3881⟩⟩,⟨⟨Z284,Z1341,Z2353,Z3258⟩,⟨(R u79 Z556 79),(R u32 (R u30 Z1608 30) 32),Z2483,Z3522⟩,⟨Z927,(R u101 Z1939 101),Z2791,Z3761⟩,⟨(R u85 Z1112 85),(R (R Z2140 u44 44) u58 58),(R u121 Z2944 121),(R (R Z3930 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4048,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u32 Z1187 32),(R (R Z2194 u44 44) u59 59),(R u124 (R Z3100 u122 122) 124)⟩,⟨Z401,Z1392,Z2379,Z3320⟩,⟨Z710,(R u36 Z1770 36),Z2586,Z3616⟩,⟨Z971,(R u101 Z1998 101),(R Z2829 u53 53),Z3817⟩⟩,⟨⟨⟨Z88,Z4133,Z88,Z88⟩,(R Z1229 u96 96),(R u124 Z2252 124),(R Z3155 u117 117)⟩,⟨Z459,(R u32 (R u30 Z1503 30) 32),Z2414,Z3385⟩,⟨(R u79 Z775 79),(R u36 Z1825 36),Z2639,Z3665⟩,⟨(R (R Z1015 u28 28) u52 52),Z2046,Z2862,Z3861⟩⟩,⟨⟨Z141,Z1288,Z2333,Z3231⟩,⟨Z505,(R u32 Z1562 32),(R (R Z2456 u44 44) u64 64),Z3500⟩,⟨Z901,(R u37 Z1908 37),(R u124 Z2691 124),Z3724⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u121 Z2093 121),(R u57 Z2927 57),Z3885⟩⟩,⟨⟨Z290,(R (R Z1365 u28 28) u59 59),Z2361,Z3262⟩,⟨Z618,(R (R u32 (R Z1631 u28 28) 32) u64 64),Z2487,Z3563⟩,⟨(R Z932 u81 81),(R u37 Z1959 37),Z2795,Z3769⟩,⟨(R u21 Z1131 21),Z2144,(R u124 (R u121 Z3028 121) 124),(R (R Z3936 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4061,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u32 Z1197 32),Z2200,Z3105⟩,⟨Z405,(R u124 Z1429 124),Z2383,Z3325⟩,⟨(R Z720 u94 94),(R u36 Z1775 36),(R Z2592 u122 122),Z3620⟩,⟨Z981,(R u36 Z2016 36),Z2838,Z3826⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4146,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1235,Z2276,(R u30 Z3178 30)⟩,⟨Z476,(R u32 (R u30 Z1512 30) 32),(R u79 Z2418 79),Z3415⟩,⟨(R u32 Z797 32),(R (R (R u36 Z1842 36) u44 44) u52 52),Z2644,Z3680⟩,⟨Z1020,Z2053,(R (R Z2884 u52 52) u64 64),Z3873⟩⟩,⟨⟨(R u36 Z157 36),(R (R Z1312 u28 28) u58 58),Z2341,(R (R Z3236 u59 59) u64 64)⟩,⟨Z528,(R u79 Z1591 79),Z2462,Z3509⟩,⟨(R Z908 u17 17),(R u37 Z1915 37),Z2765,Z3739⟩,⟨(R u30 (R u21 Z1081 21) 30),(R u121 Z2106 121),(R u121 Z2936 121),Z3901⟩⟩,⟨⟨(R (R Z322 u5 5) u15 15),Z1369,Z2367,Z3293⟩,⟨(R u79 Z647 79),(R u36 Z1725 36),(R u121 Z2516 121),Z3570⟩,⟨Z944,(R u37 Z1970 37),Z2799,Z3778⟩,⟨(R u21 Z1144 21),Z2156,(R u121 Z3038 121),Z3950⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z4017,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,(R u85 Z1166 85),(R Z2168 u122 122),(R u124 Z3087 124)⟩,⟨(R u79 Z346 79),Z1378,Z2372,(R u124 Z3302 124)⟩,⟨(R u30 Z677 30),Z1732,(R (R Z2562 u52 52) u58 58),Z3578⟩,⟨(R Z957 u17 17),(R u101 Z1985 101),Z2811,Z3786⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4120,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1214,Z2217,(R Z3129 u53 53)⟩,⟨(R u65 Z437 65),(R u85 Z1484 85),Z2394,Z3333⟩,⟨(R u79 Z760 79),Z1809,(R (R Z2615 u52 52) u59 59),Z3653⟩,⟨Z989,(R u36 Z2024 36),Z2849,Z3831⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4164,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u121 Z1265 121),(R u101 Z2311 101),(R (R Z3206 u94 94) u122 122)⟩,⟨(R Z481 u12 12),(R u30 Z1520 30),(R u79 Z2426 79),Z3430⟩,⟨Z818,(R u101 Z1889 101),Z2677,Z3713⟩,⟨Z1040,(R Z2062 u100 100),Z2908,Z3878⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),(R Z1338 u122 122),Z2346,Z3246⟩,⟨(R u79 Z551 79),(R u79 Z1598 79),Z2476,Z3517⟩,⟨Z924,(R u101 Z1936 101),(R Z2777 u53 53),Z3758⟩,⟨(R u85 Z1106 85),Z2135,(R u121 Z2941 121),(R (R Z3923 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z4033,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,(R u85 Z1171 85),Z2188,(R u124 Z3097 124)⟩,⟨Z388,Z1389,Z2376,Z3317⟩,⟨Z698,(R (R Z1760 u97 97) u100 100),Z2579,Z3610⟩,⟨Z968,(R u101 Z1995 101),Z2815,Z3792⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4126,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1221,Z2221,(R u121 Z3143 121)⟩,⟨(R u65 Z449 65),(R u85 Z1493 85),Z2411,Z3341⟩,⟨(R u79 Z772 79),(R (R Z1814 u97 97) u100 100),Z2626,Z3660⟩,⟨(R Z1012 u52 52),(R u36 Z2030 36),(R Z2855 u117 117),Z3837⟩⟩,⟨⟨(R u65 Z129 65),(R u121 Z1277 121),Z2329,Z3211⟩,⟨Z502,(R u32 Z1557 32),Z2435,Z3471⟩,⟨Z897,Z1905,(R u124 Z2684 124),Z3719⟩,⟨(R u85 Z1060 85),(R u57 Z2074 57),(R u57 Z2924 57),Z3882⟩⟩,⟨⟨Z286,Z1353,Z2356,Z3259⟩,⟨(R u79 Z557 79),(R u32 (R u30 Z1609 30) 32),Z2484,Z3524⟩,⟨Z928,(R u101 Z1941 101),Z2792,Z3762⟩,⟨(R Z1128 u94 94),(R (R Z2141 u44 44) u58 58),(R (R u121 Z2945 121) u122 122),(R (R Z3931 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4056,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1189,(R (R Z2195 u44 44) u59 59),(R u124 (R Z3101 u122 122) 124)⟩,⟨Z402,Z1393,Z2380,Z3321⟩,⟨Z712,(R u36 Z1771 36),(R Z2588 u122 122),Z3617⟩,⟨Z972,(R u101 Z2000 101),(R Z2830 u53 53),Z3820⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4134,(R u1 Z90 1),(R u1 Z90 1)⟩,(R Z1230 u96 96),(R u124 Z2255 124),Z3158⟩,⟨Z465,(R u32 (R u30 Z1504 30) 32),(R u79 Z2415 79),Z3394⟩,⟨(R u79 Z776 79),(R u36 Z1831 36),Z2641,Z3666⟩,⟨Z1016,Z2047,(R (R Z2880 u52 52) u64 64),Z3866⟩⟩,⟨⟨(R u36 Z148 36),(R u30 Z1294 30),Z2335,(R (R Z3232 u59 59) u64 64)⟩,⟨(R Z506 u76 76),Z1566,(R (R Z2458 u44 44) u64 64),Z3501⟩,⟨Z903,(R u37 Z1910 37),(R Z2696 u100 100),Z3733⟩,⟨Z1076,(R u121 Z2096 121),(R u57 Z2928 57),Z3886⟩⟩,⟨⟨Z292,(R (R Z1366 u28 28) u59 59),Z2362,Z3263⟩,⟨Z625,Z1712,Z2488,Z3564⟩,⟨Z936,(R u37 Z1960 37),Z2796,Z3774⟩,⟨(R u21 Z1133 21),Z2145,(R u124 (R u121 Z3029 121) 124),(R (R Z3938 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4063,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u32 Z1199 32),Z2201,(R u57 Z3106 57)⟩,⟨(R u1 Z408 1),(R u124 Z1435 124),Z2385,Z3326⟩,⟨(R Z721 u94 94),Z1782,(R Z2593 u122 122),Z3644⟩,⟨Z982,(R u36 Z2017 36),Z2839,Z3827⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4147,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u57 Z1239 57),(R u37 Z2278 37),(R (R Z3179 u58 58) u64 64)⟩,⟨Z477,(R u32 (R u30 Z1513 30) 32),Z2420,Z3424⟩,⟨(R (R Z799 u12 12) u15 15),(R (R (R u36 Z1843 36) u44 44) u52 52),Z2645,Z3707⟩,⟨Z1023,Z2057,(R (R Z2885 u52 52) u64 64),Z3874⟩⟩,⟨⟨(R u36 Z160 36),Z1316,Z2342,(R Z3237 u59 59)⟩,⟨Z532,Z1592,Z2467,Z3510⟩,⟨Z920,(R u101 Z1932 101),Z2766,Z3742⟩,⟨(R u21 Z1082 21),(R u121 Z2109 121),(R u121 Z2937 121),Z3910⟩⟩,⟨⟨(R u79 Z331 79),Z1370,Z2368,(R u124 Z3295 124)⟩,⟨(R u79 Z648 79),(R u36 Z1726 36),(R (R (R Z2537 u81 81) u97 97) u117 117),Z3572⟩,⟨Z945,(R u37 Z1971 37),(R Z2802 u117 117),Z3780⟩,⟨Z1154,Z2158,(R u121 Z3039 121),Z3951⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4026,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1167 85),(R Z2169 u122 122),(R u124 Z3088 124)⟩,⟨(R Z349 u69 69),Z1381,Z2373,Z3304⟩,⟨(R u30 Z683 30),Z1755,(R (R Z2563 u52 52) u58 58),Z3579⟩,⟨(R Z959 u17 17),(R u101 Z1986 101),Z2812,Z3787⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4122,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1215,Z2218,(R u121 Z3132 121)⟩,⟨(R u65 Z441 65),(R u85 Z1487 85),Z2399,Z3335⟩,⟨(R u79 Z762 79),Z1810,(R (R Z2616 u52 52) u59 59),Z3654⟩,⟨Z992,Z2025,Z2850,Z3832⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4167,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u121 Z1268 121),(R u101 Z2317 101),(R (R Z3207 u94 94) u122 122)⟩,⟨Z491,(R u30 Z1525 30),(R u79 Z2427 79),Z3447⟩,⟨Z883,(R u101 Z1891 101),(R u124 Z2678 124),Z3715⟩,⟨Z1041,Z2064,Z2910,Z3879⟩⟩,⟨⟨Z247,(R (R Z1339 u94 94) u122 122),Z2347,Z3252⟩,⟨Z554,(R u79 Z1599 79),Z2480,Z3519⟩,⟨Z925,(R u101 Z1937 101),(R Z2778 u53 53),Z3759⟩,⟨(R u85 Z1108 85),(R (R Z2138 u44 44) u58 58),(R u121 Z2942 121),(R (R Z3924 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨Z35,Z4041,Z35,Z35⟩,Z1180,(R (R Z2191 u44 44) u59 59),(R u124 Z3098 124)⟩,⟨Z389,Z1390,Z2377,Z3318⟩,⟨Z702,(R (R Z1761 u97 97) u100 100),Z2580,Z3614⟩,⟨Z969,(R u101 Z1996 101),Z2823,Z3810⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4129,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1224,Z2222,(R u121 Z3144 121)⟩,⟨(R u65 Z450 65),(R Z1496 u94 94),(R u79 Z2412 79),Z3351⟩,⟨(R u79 Z773 79),(R u36 Z1819 36),Z2630,Z3661⟩,⟨(R (R Z1013 u28 28) u52 52),Z2031,(R Z2856 u117 117),Z3840⟩⟩,⟨⟨(R u65 Z130 65),(R u121 Z1280 121),Z2330,Z3225⟩,⟨Z503,(R u32 Z1558 32),Z2439,Z3488⟩,⟨Z898,(R u37 Z1906 37),Z2686,Z3721⟩,⟨(R u85 Z1062 85),(R u57 Z2076 57),(R u57 Z2925 57),Z3883⟩⟩,⟨⟨Z287,(R (R Z1363 u28 28) u59 59),Z2358,Z3260⟩,⟨Z558,(R u32 Z1614 32),Z2485,Z3525⟩,⟨Z929,Z1957,Z2793,Z3763⟩,⟨Z1129,(R Z2142 u58 58),(R u124 (R u121 Z3026 121) 124),(R (R Z3932 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z4057,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u32 Z1191 32),Z2197,(R u124 (R Z3102 u122 122) 124)⟩,⟨Z403,Z1422,Z2381,Z3322⟩,⟨(R Z718 u94 94),(R u36 Z1773 36),(R Z2589 u122 122),Z3618⟩,⟨Z979,Z2009,(R Z2832 u53 53),Z3823⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4141,(R u1 Z91 1),(R u1 Z91 1)⟩,(R Z1232 u96 96),(R u124 Z2261 124),Z3166⟩,⟨Z466,(R u30 Z1510 30),Z2416,Z3395⟩,⟨Z777,(R (R (R u36 Z1839 36) u44 44) u52 52),Z2642,Z3668⟩,⟨Z1017,Z2051,(R (R Z2881 u52 52) u64 64),Z3868⟩⟩,⟨⟨(R u36 Z151 36),Z1296,Z2336,(R (R Z3233 u59 59) u64 64)⟩,⟨(R Z507 u76 76),Z1571,(R (R Z2460 u44 44) u64 64),Z3505⟩,⟨(R Z904 u17 17),(R u37 Z1911 37),Z2753,Z3735⟩,⟨(R u30 (R u21 Z1078 21) 30),(R u121 Z2100 121),(R (R (R u57 Z2929 57) u58 58) u59 59),(R (R Z3895 u12 12) u76 76)⟩⟩,⟨⟨(R Z296 u69 69),(R Z1367 u59 59),Z2365,(R u124 Z3291 124)⟩,⟨(R (R Z639 u5 5) u15 15),(R u36 Z1723 36),(R u57 Z2490 57),Z3568⟩,⟨Z941,(R u37 Z1961 37),Z2797,Z3775⟩,⟨(R u21 Z1140 21),Z2152,(R u121 Z3036 121),(R (R Z3939 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z4064,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u32 Z1200 32),Z2205,(R u57 Z3111 57)⟩,⟨(R u1 Z411 1),(R (R Z1441 u76 76) u96 96),Z2387,Z3327⟩,⟨(R Z723 u94 94),Z1785,Z2594,Z3645⟩,⟨(R Z983 u81 81),Z2019,Z2840,Z3828⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4150,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u57 Z1242 57),Z2299,Z3186⟩,⟨Z478,(R u32 (R u30 Z1514 30) 32),(R u79 Z2421 79),Z3425⟩,⟨(R u79 Z805 79),(R (R (R u36 Z1844 36) u44 44) u52 52),Z2646,Z3708⟩,⟨Z1037,(R Z2058 u100 100),Z2900,Z3875⟩⟩,⟨⟨(R Z162 u12 12),Z1328,Z2343,Z3239⟩,⟨(R (R Z533 u12 12) u15 15),(R u79 Z1595 79),Z2468,Z3512⟩,⟨Z921,(R u101 Z1933 101),Z2767,Z3746⟩,⟨(R u21 Z1083 21),(R Z2112 u97 97),(R u121 Z2938 121),Z3914⟩⟩,⟨⟨(R u79 Z334 79),Z1372,Z2369,(R u124 Z3296 124)⟩,⟨Z651,(R u36 Z1727 36),Z2541,Z3574⟩,⟨Z946,(R u37 Z1972 37),(R Z2803 u117 117),Z3782⟩,⟨(R u85 Z1156 85),(R Z2164 u122 122),(R u121 Z3040 121),Z3952⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
