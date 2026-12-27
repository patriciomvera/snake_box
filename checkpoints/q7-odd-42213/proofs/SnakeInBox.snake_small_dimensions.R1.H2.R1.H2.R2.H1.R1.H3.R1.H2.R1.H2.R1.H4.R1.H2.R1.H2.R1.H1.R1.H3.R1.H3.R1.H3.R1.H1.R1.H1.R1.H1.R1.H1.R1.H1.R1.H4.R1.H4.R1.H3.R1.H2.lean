import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H3_R1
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
private def s2722622 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 9664225296) (lf 57349) (lf 57349)) (lf 1351843) (lf 827461) (lf 2056427)) (node (node (lf 9887797121271134789636) (lf 16644333688) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 7315267629) (lf 100949364644900102929432590) (lf 2056315)) (node (node (lf 810733704834072708) (lf 17047249022) (lf 810733704834072708) (lf 810733704834072708)) (lf 12282388627) (lf 123709622509721) (lf 3490073)) (node (lf 33537050976269) (lf 106115557073053) (lf 1144037465621479630) (lf 3473751))) (node (node (node (lf 1409392645) (lf 117657945423896) (lf 1409392645) (lf 1409392645)) (lf 125906229502117) (lf 127008023044231) (lf 16040911055)) (node (node (lf 95667176464518) (lf 100067638165556) (lf 95667176464518) (lf 95667176464518)) (lf 3288719399) (lf 6510223437) (lf 208914457788476)) (node (node (lf 5838921751) (lf 15772450916) (lf 5838921751) (lf 5838921751)) (lf 1098977826827436180) (lf 14967070875) (lf 3162411)) (node (lf 6375858209) (lf 69823216705591) (lf 8302034753247350751392) (lf 3424613))) (node (node (node (lf 4764803079) (lf 117658213859356) (lf 4764803079) (lf 4764803079)) (lf 127005875314855) (lf 1794253) (lf 130857723101360)) (node (node (lf 10134659219) (lf 123157516910646) (lf 10134659219) (lf 10134659219)) (lf 16040583343) (lf 5839151123) (lf 141304358969537)) (node (lf 13745439023113) (lf 855784546461073558) (lf 6241755165) (lf 3424567)) (node (lf 2214797329) (lf 1144019871287656622) (lf 1099008066820260004) (lf 3391859))) (node (node (node (lf 1677795335) (lf 548899) (lf 1677795335) (lf 1677795335)) (lf 385069) (lf 7315496973) (lf 2056371)) (node (node (lf 1677893637) (lf 139650862661696) (lf 1677893637) (lf 1677893637)) (lf 12953460909) (lf 1540282755446259734) (lf 3350935)) (node (lf 972861642219094152) (lf 4094124085) (lf 8523620447) (lf 3490121)) (node (lf 88521223381137) (lf 1153027620231151792) (lf 127008761233574) (lf 3506557)))) (node (node (node (node (lf 1204357) (lf 126453501706256) (lf 1204357) (lf 1204357)) (lf 1351717) (lf 112163408068740) (lf 13429720636300764741676)) (node (node (lf 112710479126669) (lf 12215189558) (lf 112710479126669) (lf 112710479126669)) (lf 7315234829) (lf 14027448463) (lf 8523833435)) (node (node (lf 47830433718291) (lf 14362173526) (lf 47830433718291) (lf 47830433718291)) (lf 1387141674136125476) (lf 123159866687640) (lf 3440925)) (node (lf 103914654638235) (lf 851282596235411612) (lf 1585320401457348640) (lf 3318163))) (node (node (node (lf 4630683653) (lf 10201423896) (lf 4630683653) (lf 4630683653)) (lf 8412526040113757855906) (lf 581701) (lf 140203773452495)) (node (node (lf 44531361898505) (lf 117659824472116) (lf 44531361898505) (lf 44531361898505)) (lf 4228243495) (lf 123709085573265) (lf 1720444884831944766)) (node (node (lf 100615582834823) (lf 15772467302) (lf 100615582834823) (lf 100615582834823)) (lf 34638307680295) (lf 1810525) (lf 3326251)) (node (lf 6375858191) (lf 8523341879) (lf 9445746396616225063072) (lf 3211625))) (node (node (node (lf 9597689991) (lf 10469859356) (lf 9597689991) (lf 9597689991)) (lf 127005875298439) (lf 1925327) (lf 1007699)) (node (node (lf 14161207443) (lf 15772074038) (lf 14161207443) (lf 14161207443)) (lf 35737416605713) (lf 981902380672499858) (lf 17249018081)) (node (lf 1261021641035644936) (lf 94905178124558541550665754) (lf 123160135155868) (lf 3178813)) (node (lf 6509830161) (lf 11806208975238779502624) (lf 1099008066820014244) (lf 3375481))) (node (node (node (lf 92918464454791) (lf 14362001443) (lf 92918464454791) (lf 92918464454791)) (lf 1433773) (lf 14832738501) (lf 1126034062429536434)) (node (node (lf 3557007381) (lf 15033983072) (lf 3557007381) (lf 3557007381)) (lf 11879653521) (lf 119311441748119) (lf 3547567)) (node (lf 1946378259) (lf 4362575925) (lf 69825364418639) (lf 3293515)) (node (lf 123705863938193) (lf 1153027620096835744) (lf 843877) (lf 3408255)))) (node (node (node (node (lf 1335431) (lf 10200834072) (lf 1335431) (lf 1335431)) (lf 10773348923200854310916) (lf 6912860231) (lf 1067481769849749676)) (node (node (lf 112711552966797) (lf 14362673238) (lf 112711552966797) (lf 112711552966797)) (lf 15906250925) (lf 16040845519) (lf 16846119099)) (node (node (lf 30238247673863) (lf 125359358771296) (lf 30238247673863) (lf 30238247673863)) (lf 1387141674136010772) (lf 6376087635) (lf 3522847)) (node (lf 8117414157133615939732) (lf 69823350956091) (lf 123710025179345) (lf 3490145))) (node (node (node (lf 13221568645) (lf 10469269532) (lf 13221568645) (lf 13221568645)) (lf 30239724199943) (lf 581641) (lf 16040960177)) (node (node (lf 6493974569610265067656) (lf 12080472116) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 11879702695) (lf 14027432081) (lf 140203773386943)) (node (node (lf 118209782145159) (lf 16644923512) (lf 118209782145159) (lf 118209782145159)) (lf 1396149973036613654) (lf 6241869853) (lf 3309873)) (node (lf 10551960982613844508686) (lf 106115691372719) (lf 1876069) (lf 3309933))) (node (node (node (lf 10134610055) (lf 1376291) (lf 10134610055) (lf 10134610055)) (lf 97318121824421) (lf 1679437) (lf 679987)) (node (node (lf 29138736029715) (lf 13087801408) (lf 29138736029715) (lf 29138736029715)) (lf 97318524493969) (lf 186923151409172) (lf 1157564758855778496)) (node (lf 119307280507017) (lf 12819325083) (lf 53332690034775) (lf 3440961)) (node (lf 53328528777241) (lf 1441187619047604256) (lf 7449927719) (lf 3506553))) (node (node (node (lf 92919001325701) (lf 15301640227) (lf 92919001325701) (lf 92919001325701)) (lf 1532079) (lf 15906480269) (lf 2039929)) (node (node (lf 99516071190675) (lf 15436636262) (lf 99516071190675) (lf 99516071190675)) (lf 3959857203) (lf 118211661586583) (lf 3211535)) (node (lf 120407060603027) (lf 4094074909) (lf 123710025195735) (lf 3391829)) (node (lf 123708011454617) (lf 680003) (lf 1925227) (lf 83572547584016)))) (node (node (node (node (lf 873787397950718084) (lf 100065759117336) (lf 873787397950718084) (lf 873787397950718084)) (lf 99517145063557) (lf 56630687883271) (lf 61029808201775)) (node (node (lf 3154255887) (lf 1376363) (lf 3154255887) (lf 3154255887)) (lf 15906349229) (lf 1712209) (lf 208915397443676)) (node (node (lf 5838659603) (lf 136354475212896) (lf 5838659603) (lf 5838659603)) (lf 134702322458773) (lf 14832853203) (lf 3309861)) (node (lf 2214813719) (lf 4362592303) (lf 141302345474257) (lf 3228003))) (node (node (node (lf 13221798021) (lf 100066027552796) (lf 13221798021) (lf 13221798021)) (lf 100617059377319) (lf 647235) (lf 17248919729)) (node (node (lf 7674638256168252850312) (lf 105565330604086) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 12819226791) (lf 712787) (lf 1153061708313116862)) (node (lf 963870386017198214) (lf 104465887019174) (lf 6510321741) (lf 3506485)) (node (lf 2214830105) (lf 140200551833775) (lf 7315693605) (lf 3309935))) (node (node (node (lf 13355901063) (lf 12214255651) (lf 13355901063) (lf 13355901063)) (lf 96768366002340) (lf 5436448781) (lf 2007251)) (node (node (lf 3556941843) (lf 126456722931776) (lf 3556941843) (lf 3556941843)) (lf 106114751766697) (lf 1761367) (lf 3227907)) (node (lf 119307817394313) (lf 9224227824150620029082) (lf 69825498701911) (lf 3375433)) (node (lf 35736342700049) (lf 141300197744829) (lf 127008828350631) (lf 3375485))) (node (node (node (lf 756688309476966532) (lf 1925155) (lf 756688309476966532) (lf 756688309476966532)) (lf 1417261) (lf 6376005711) (lf 17181909236)) (node (node (lf 99516071190661) (lf 1925315) (lf 99516071190661) (lf 99516071190661)) (lf 12282405043) (lf 972895731106496662) (lf 3375385)) (node (lf 119859250954395) (lf 106115557187741) (lf 140202833862863) (lf 3539285)) (node (lf 303139) (lf 1728707) (lf 1007723) (lf 11275468816))))) (node (node (node (node (node (lf 548871) (lf 13087408144) (lf 548871) (lf 548871)) (lf 1368227) (lf 565253) (lf 1941613)) (node (node (lf 86321394720901) (lf 17046683683) (lf 86321394720901) (lf 86321394720901)) (lf 4094009381) (lf 14027448519) (lf 1040507)) (node (node (lf 1237015) (lf 123159664394326) (lf 1237015) (lf 1237015)) (lf 12550824083) (lf 136903762043033) (lf 3522841)) (node (lf 85837127663781805736280084) (lf 103915996946589) (lf 1843297) (lf 3490135))) (node (node (node (lf 2483134469) (lf 123155503644696) (lf 2483134469) (lf 2483134469)) (lf 125905692565637) (lf 963883583311200390) (lf 16040911023)) (node (node (lf 113261375774854) (lf 105565196386356) (lf 113261375774854) (lf 113261375774854)) (lf 4228259887) (lf 53331750395921) (lf 2089087)) (node (node (lf 47832446984199) (lf 136354743648356) (lf 47832446984199) (lf 47832446984199)) (lf 9002857884217955877012) (lf 14698569883) (lf 3195179)) (node (lf 4228079639) (lf 8523341883) (lf 9445746397716005191840) (lf 3457381))) (node (node (node (lf 2617434119) (lf 123155772080156) (lf 2617434119) (lf 2617434119)) (lf 127004935774343) (lf 1925325) (lf 1153052362329948336)) (node (node (lf 10403094675) (lf 125356540198966) (lf 10403094675) (lf 10403094675)) (lf 16040452239) (lf 14698602707) (lf 17249067233)) (node (lf 18143619751945) (lf 1531963) (lf 123709890977949) (lf 3506487)) (node (lf 4362346521) (lf 1144019321196298414) (lf 1062975421309026468) (lf 3506547))) (node (node (node (lf 1677795333) (lf 1597475) (lf 1677795333) (lf 1677795333)) (lf 483375) (lf 14027432133) (lf 1859795)) (node (node (lf 3556974613) (lf 14362001475) (lf 3556974613) (lf 3556974613)) (lf 11879686289) (lf 12617996332616565440534) (lf 3416479)) (node (lf 972865490711134344) (lf 4094124061) (lf 69825364451415) (lf 3162443)) (node (lf 106113677893785) (lf 1153027620231151776) (lf 130857387475110) (lf 3539325)))) (node (node (node (node (lf 1335429) (lf 136349106503696) (lf 1335429) (lf 1335429)) (lf 55528894341157) (lf 125357547602052) (lf 15906676941)) (node (node (lf 112711552868493) (lf 12886278208) (lf 112711552868493) (lf 112711552868493)) (lf 11879686309) (lf 14966972615) (lf 8523833403)) (node (node (lf 1677910023) (lf 15772336214) (lf 1677910023) (lf 1677910023)) (lf 1387141674136125460) (lf 136354006220952) (lf 3522845)) (node (lf 88521223348365) (lf 1564735) (lf 12986944728738600452128) (lf 3375457))) (node (node (node (lf 4630814725) (lf 15771828248) (lf 4630814725) (lf 4630814725)) (lf 8412490009117514285188) (lf 4765294601) (lf 140203773452463)) (node (node (lf 44533509398537) (lf 123157382692916) (lf 44533509398537) (lf 44533509398537)) (lf 7449468967) (lf 14027448465) (lf 1720444884026638398)) (node (node (lf 118207768879239) (lf 136354877866086) (lf 118207768879239) (lf 118207768879239)) (lf 1396149973036711974) (lf 6510321755) (lf 3178801)) (node (lf 10551816850932691550222) (lf 8523341871) (lf 106993846205060452603936802) (lf 3228009))) (node (node (node (lf 10134560903) (lf 15771861020) (lf 10134560903) (lf 10134560903)) (lf 6715398561535624495238) (lf 1794243) (lf 1007667)) (node (node (lf 14161240211) (lf 136351656640566) (lf 14161240211) (lf 14161240211)) (lf 1369129474381430828) (lf 6241689621) (lf 17249018049)) (node (lf 1261025489527685128) (lf 12819341499) (lf 121510666272924) (lf 3309885)) (node (lf 6510092321) (lf 1441187619047702576) (lf 1892455) (lf 3408249))) (node (node (node (lf 92919001325703) (lf 14362632278) (lf 92919001325703) (lf 92919001325703)) (lf 1417379) (lf 15906480325) (lf 16712114405)) (node (node (lf 3556941829) (lf 15301640259) (lf 3556941829) (lf 3556941829)) (lf 12953460881) (lf 122610110881991) (lf 3383707)) (node (lf 3959660571) (lf 4362575917) (lf 6376054863) (lf 3342667)) (node (lf 123708011454621) (lf 1597507) (lf 991335) (lf 3441023)))) (node (node (node (node (lf 1597575) (lf 10939990040) (lf 1597575) (lf 1597575)) (lf 99517413531813) (lf 6912925767) (lf 1957999)) (node (node (lf 918828891648401540) (lf 15033761888) (lf 918828891648401540) (lf 918828891648401540)) (lf 12684992677) (lf 14966972559) (lf 1144052309766652090)) (node (node (lf 47830433718279) (lf 126458870415456) (lf 47830433718279) (lf 47830433718279)) (lf 103915996995749) (lf 6376087579) (lf 3178789)) (node (lf 8117414157133615939724) (lf 35738356211759) (lf 141302345490649) (lf 3514795))) (node (node (node (lf 13221601413) (lf 10940022812) (lf 13221601413) (lf 13221601413)) (lf 56628540203047) (lf 663621) (lf 17248936145)) (node (node (lf 7674566190327676371080) (lf 15772057652) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 12819243183) (lf 15101206673) (lf 1153061709118554334)) (node (node (lf 819738705199775878) (lf 17046683755) (lf 819738705199775878) (lf 819738705199775878)) (lf 11437260579116744491030) (lf 6510321741) (lf 3375413)) (node (lf 10551960982613844475918) (lf 140200686117047) (lf 7315693667) (lf 3342701))) (node (node (node (lf 11208351879) (lf 1376419) (lf 11208351879) (lf 11208351879)) (lf 92919941079177) (lf 5436448837) (lf 1666398938913718322)) (node (node (lf 1677893651) (lf 117660629778496) (lf 1677893651) (lf 1677893651)) (lf 11879702697) (lf 186922480205844) (lf 3162371)) (node (lf 88520954912905) (lf 16845889723) (lf 69825498701915) (lf 3506497)) (node (lf 35736342732817) (lf 1441187618913386528) (lf 6912794663) (lf 3539321))) (node (node (node (lf 92919001391241) (lf 15302156388) (lf 92919001391241) (lf 92919001391241)) (lf 1925295) (lf 8707854109071898083468) (lf 3080313)) (node (node (lf 99516339626131) (lf 876611) (lf 99516339626131) (lf 99516339626131)) (lf 3557187603) (lf 122609976533143) (lf 3457297)) (node (lf 120409073885339) (lf 4094009373) (lf 140202833862875) (lf 3424597)) (node (lf 123708011454609) (lf 811075) (lf 893035) (lf 85771570872336)))) (node (node (node (node (lf 1409359877) (lf 105563317338136) (lf 1409359877) (lf 1409359877)) (lf 125906229469349) (lf 127008023109831) (lf 69826438094895)) (node (node (lf 5301739535) (lf 1925288) (lf 5301739535) (lf 5301739535)) (lf 15906218125) (lf 6510223439) (lf 208915397443644)) (node (node (lf 47832446984211) (lf 139653010145376) (lf 47832446984211) (lf 47832446984211)) (lf 846776247694688404) (lf 16846135515) (lf 3211559)) (node (lf 4228128795) (lf 69823350956079) (lf 123709890896033) (lf 3309923))) (node (node (node (lf 1105927) (lf 105563585773596) (lf 1105927) (lf 1105927)) (lf 96218610196615) (lf 12175328519692063703106) (lf 17248690353)) (node (node (lf 7674638256168252833928) (lf 12214362166) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 11745419407) (lf 745555) (lf 1148555359906676926)) (node (lf 963870385950048390) (lf 104465887019158) (lf 6510321693) (lf 3522869)) (node (lf 2214830097) (lf 864796144299327662) (lf 59930162274341) (lf 3342703))) (node (node (node (lf 13356032135) (lf 12215148598) (lf 13356032135) (lf 13356032135)) (lf 92919873962120) (lf 7315497029) (lf 2007219)) (node (node (lf 29139004497941) (lf 12885778496) (lf 29139004497941) (lf 29139004497941)) (lf 97318390276241) (lf 1540282755446358086) (lf 3252619)) (node (lf 720660063086346376) (lf 1548349) (lf 6510338135) (lf 3408201)) (node (lf 53328528744465) (lf 106115557105825) (lf 131407143297191) (lf 3391869))) (node (node (node (lf 24740957921293) (lf 1335403) (lf 24740957921293) (lf 24740957921293)) (lf 3288703013) (lf 7449747535) (lf 140754200461528)) (node (node (lf 99516339626117) (lf 16643981379) (lf 99516339626117) (lf 99516339626117)) (lf 12550840499) (lf 999917878962077846) (lf 3408153)) (node (lf 119859250946194) (lf 103916399665309) (lf 140202699612375) (lf 3359063)) (node (lf 319523) (lf 1859779) (lf 1941739) (lf 98965710602256))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 117657408552976) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1466531) (lf 6778626117) (lf 7315693645)) (node (node (lf 112709673787525) (lf 17046986878) (lf 112709673787525) (lf 112709673787525)) (lf 7315234853) (lf 14966989007) (lf 1007707)) (node (node (lf 1677910035) (lf 125358687682646) (lf 1677910035) (lf 1677910035)) (lf 1482805) (lf 136904298930329) (lf 3244315)) (node (lf 85837127663781805736230924) (lf 864795044787683500) (lf 1585320401457348688) (lf 3539287))) (node (node (node (lf 4630618117) (lf 125354526933016) (lf 4630618117) (lf 4630618117)) (lf 125906229436549) (lf 1035941177349128326) (lf 17114718415)) (node (node (lf 1187857) (lf 12080144436) (lf 1187857) (lf 1187857)) (lf 3288719375) (lf 6510223377) (lf 1720444884832075870)) (node (node (lf 100615582834835) (lf 139653278580836) (lf 100615582834835) (lf 100615582834835)) (lf 1098981675319459988) (lf 16846119067) (lf 3244331)) (node (lf 6375563287) (lf 4228309039) (lf 9445746397716005126304) (lf 3359079))) (node (node (node (lf 4764917767) (lf 125354795368476) (lf 4764917767) (lf 4764917767)) (lf 127005875364007) (lf 1695939) (lf 140753461969072)) (node (node (lf 14161191059) (lf 126456051843126) (lf 14161191059) (lf 14161191059)) (lf 1450033) (lf 14430134419) (lf 17249067201)) (node (lf 10330320810210796666888) (lf 4228358203) (lf 123709890863261) (lf 3522871)) (node (lf 6509830169) (lf 1581121) (lf 1099004218327990436) (lf 3539315))) (node (node (node (lf 1677860873) (lf 1335363) (lf 1677860873) (lf 1677860873)) (lf 876591) (lf 14832771277) (lf 1859763)) (node (node (lf 29139004465157) (lf 14362894422) (lf 29139004465157) (lf 29139004465157)) (lf 106114751733905) (lf 122610110882003) (lf 3449251)) (node (lf 972865490711117960) (lf 35738221977645) (lf 6376087639) (lf 3195211)) (node (lf 123705863938201) (lf 9445602264933595480224) (lf 1071983720075411622) (lf 3359103)))) (node (node (node (node (lf 1597573) (lf 139647641436176) (lf 1597573) (lf 1597573)) (lf 55528894275589) (lf 1630279) (lf 15906676909)) (node (node (lf 95118293049477) (lf 1376323) (lf 95118293049477) (lf 95118293049477)) (lf 12685025453) (lf 16040714439) (lf 17114816731)) (node (node (lf 3691192343) (lf 136353804124246) (lf 3691192343) (lf 3691192343)) (lf 1387137825643986964) (lf 1794139) (lf 3440927)) (node (lf 6936696433977169445004) (lf 35738356244535) (lf 1585320401457250336) (lf 3408225))) (node (node (node (lf 10000343173) (lf 136349643374616) (lf 10000343173) (lf 10000343173)) (lf 8412526040113556504708) (lf 663623) (lf 9372022478413690945710)) (node (node (lf 82209907356971112272592904) (lf 125356405981236) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (lf 7449600047) (lf 15101206733) (lf 14093884496544365527102)) (node (node (lf 118209782161559) (lf 139653412798566) (lf 118209782161559) (lf 118209782161559)) (lf 1396149973036711958) (lf 6510321755) (lf 3211569)) (node (lf 10551960966120767406094) (lf 106115691405495) (lf 15504023779) (lf 3178861))) (node (node (node (lf 11208302727) (lf 136349911810076) (lf 11208302727) (lf 11208302727)) (lf 8486285992611741450374) (lf 1925339) (lf 811091)) (node (node (lf 7748434236364146507923) (lf 139650191573046) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1369121227842879504) (lf 186923151409220) (lf 141303956119745)) (node (lf 1261025489527668744) (lf 12685107355) (lf 123160135041180) (lf 3375425)) (node (lf 18143888220177) (lf 1441187619047702560) (lf 6913024039) (lf 3424633))) (node (node (node (lf 84122371432581) (lf 15033172003) (lf 84122371432581) (lf 84122371432581)) (lf 1532077) (lf 13758931085) (lf 16712114357)) (node (node (lf 83417800140907063963435012) (lf 15302418532) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 1466419) (lf 122610110881943) (lf 3178765)) (node (lf 10404369013426366930962) (lf 4362575901) (lf 8523604055) (lf 3359055)) (node (lf 106113677861009) (lf 565315) (lf 991333) (lf 3506559)))) (node (node (node (node (lf 1335443) (lf 11275534360) (lf 1335443) (lf 1335443)) (lf 95119098552453) (lf 5839052807) (lf 69826438291535)) (node (node (lf 1171471) (lf 15302197348) (lf 1171471) (lf 1171471)) (lf 15906218149) (lf 16040714383) (lf 8255283261)) (node (node (lf 47832447000599) (lf 15033262176) (lf 47832447000599) (lf 47832447000599)) (lf 99517816152213) (lf 104576584825608357357961242) (lf 3195173)) (node (lf 8117414155484147122316) (lf 4362592311) (lf 123710025179297) (lf 3539297))) (node (node (node (lf 11074183301) (lf 11275567132) (lf 11074183301) (lf 11074183301)) (lf 56628540137479) (lf 663561) (lf 17248936113)) (node (node (lf 7674638247921714299016) (lf 136351522422836) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 11879702671) (lf 1008921229322190992) (lf 1153061709118554302)) (node (node (lf 963853893275631750) (lf 17047576702) (lf 963853893275631750) (lf 963853893275631750)) (lf 105015642841255) (lf 794717) (lf 3391797)) (node (lf 10551960982613441822734) (lf 140200686117039) (lf 6778806309) (lf 3211631))) (node (node (node (lf 13355835527) (lf 12080021539) (lf 13355835527) (lf 13355835527)) (lf 97318121824393) (lf 6241787981) (lf 2056437)) (node (node (lf 29139004465171) (lf 123158187999296) (lf 29139004465171) (lf 29139004465171)) (lf 106114751783057) (lf 1531274456344330260) (lf 3187075)) (node (lf 119307817394325) (lf 12550824091) (lf 6510338139) (lf 3522881)) (node (lf 53328528777233) (lf 106115691421873) (lf 61029808365639) (lf 3187075))) (node (node (node (lf 684626317392527492) (lf 15435874339) (lf 684626317392527492) (lf 684626317392527492)) (lf 1925307) (lf 1695823) (lf 141303956283609)) (node (node (lf 86321931657349) (lf 1925187) (lf 86321931657349) (lf 86321931657349)) (lf 3959873587) (lf 999917878962176198) (lf 3522833)) (node (lf 102265051635858) (lf 95507501207548606221221916) (lf 123710025162959) (lf 3473749)) (node (lf 1008894837687255184) (lf 1614019) (lf 909419) (lf 9663963152)))) (node (node (node (node (lf 2483101701) (lf 10201096216) (lf 2483101701) (lf 2483101701)) (lf 125905424130181) (lf 118211393151111) (lf 13503516619794991923246)) (node (node (lf 9961593105863934074886) (lf 16644374648) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 8707709976289488437388) (lf 5436465169) (lf 208915397312572)) (node (node (lf 3691175943) (lf 126459138850916) (lf 3691175943) (lf 3691175943)) (lf 1098981675319574692) (lf 14832853147) (lf 3227943)) (node (lf 4228128791) (lf 8523358271) (lf 123709622460577) (lf 3342691))) (node (node (node (lf 1543577607) (lf 10469531676) (lf 1543577607) (lf 1543577607)) (lf 127005338443943) (lf 1695949) (lf 140753462198480)) (node (node (lf 1543675923) (lf 13087719478) (lf 1543675923) (lf 1543675923)) (lf 16040452263) (lf 679955) (lf 17249067257)) (node (lf 1253401) (lf 100617260679318) (lf 761933) (lf 3359031)) (node (lf 4362346525) (lf 1144019871287689398) (lf 13134568224772871192612) (lf 3482023))) (node (node (node (lf 7305658333200028598407) (lf 12885426211) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 96768366002312) (lf 5167947789) (lf 2056419)) (node (node (lf 1946361877) (lf 15772155968) (lf 1946361877) (lf 1946361877)) (lf 11879686313) (lf 1540282755446358038) (lf 3293443)) (node (lf 7969714099905612644488) (lf 35738222026805) (lf 69825498701903) (lf 3424585)) (node (lf 53330676293657) (lf 141300197728417) (lf 130857387704518) (lf 3416479))) (node (node (node (lf 42333143965709) (lf 1925283) (lf 42333143965709) (lf 42333143965709)) (lf 4094042157) (lf 7449731143) (lf 16712106200)) (node (node (lf 702645114753925252) (lf 16644595832) (lf 702645114753925252) (lf 702645114753925252)) (lf 12148170899) (lf 999917328870719638) (lf 3424537)) (node (lf 1286173) (lf 106115557138605) (lf 140202699579599) (lf 3408215)) (node (lf 417827) (lf 1613893) (lf 1958123) (lf 100065222246416))))) (node (node (node (node (node (lf 1106053) (lf 123154966773776) (lf 1106053) (lf 1106053)) (lf 1859747) (lf 125907840311429) (lf 7315693613)) (node (node (lf 95118293082253) (lf 12080971828) (lf 95118293082253) (lf 95118293082253)) (lf 7315365933) (lf 16040730831) (lf 1007675)) (node (node (lf 30238247673875) (lf 126458199326806) (lf 30238247673875) (lf 30238247673875)) (lf 33538661834773) (lf 136354476007638) (lf 3391773)) (node (lf 88521223397525) (lf 864795044787617948) (lf 12986944728738600452128) (lf 3391835))) (node (node (node (lf 2483200005) (lf 126454038577176) (lf 2483200005) (lf 2483200005)) (lf 6641602578041397330052) (lf 1035945575395639430) (lf 17114718383)) (node (node (lf 26939175854089) (lf 13087703092) (lf 26939175854089) (lf 26939175854089)) (lf 7449485359) (lf 15101206735) (lf 1720444884832075838)) (node (node (lf 118207768879251) (lf 15435915366) (lf 118207768879251) (lf 118207768879251)) (lf 1499191) (lf 9224371956933029675162) (lf 3309867)) (node (lf 6375858199) (lf 69823216672815) (lf 9445746397715736690848) (lf 3457383))) (node (node (node (lf 4765048839) (lf 126454307012636) (lf 4765048839) (lf 4765048839)) (lf 127005338427527) (lf 1794255) (lf 140753327751344)) (node (node (lf 10403111059) (lf 12214689846) (lf 10403111059) (lf 10403111059)) (lf 35737416622097) (lf 14698569875) (lf 141304358772929)) (node (lf 1261025489527685140) (lf 4094124083) (lf 123160135155916) (lf 3359035)) (node (lf 4362346513) (lf 35738356260897) (lf 9003074083391570215076) (lf 3252619))) (node (node (node (lf 84122371432583) (lf 1597603) (lf 84122371432583) (lf 84122371432583)) (lf 10994736881380318609442) (lf 15906513101) (lf 1728691)) (node (node (lf 1946329093) (lf 15033172035) (lf 1946329093) (lf 1946329093)) (lf 12953460905) (lf 119311441748167) (lf 3514795)) (node (lf 1269787) (lf 35738221977629) (lf 8523604059) (lf 3244363)) (node (lf 106113677893777) (lf 1153027620231053472) (lf 8121016421) (lf 3383707)))) (node (node (node (node (lf 1204359) (lf 85772107743256) (lf 1204359) (lf 1204359)) (lf 10773132750418740527108) (lf 5839118407) (lf 15906480301)) (node (node (lf 112710479093893) (lf 1597608) (lf 112710479093893) (lf 112710479093893)) (lf 11879686285) (lf 13893165199) (lf 17114816699)) (node (node (lf 5838675991) (lf 139652339056726) (lf 5838675991) (lf 5838675991)) (lf 11363464594523139899412) (lf 6376104027) (lf 3490079)) (node (lf 8117288054694580748428) (lf 4362592315) (lf 1585320401323032608) (lf 3440993))) (node (node (node (lf 11074084997) (lf 139648178307096) (lf 11074084997) (lf 11074084997)) (lf 1368103) (lf 5436399625) (lf 17248936173)) (node (node (lf 82209907429036952849072136) (lf 126455917625396) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 7449468943) (lf 123709085556881) (lf 141304358887615)) (node (node (lf 118209782145171) (lf 16643981419) (lf 118209782145171) (lf 118209782145171)) (lf 1396146124410372118) (lf 761947) (lf 3244337)) (node (lf 10551960982613844508694) (lf 140200686117051) (lf 8634112179769926238370) (lf 3244397))) (node (node (node (lf 13355786375) (lf 139648446742556) (lf 13355786375) (lf 13355786375)) (lf 8486322024707295297670) (lf 1053962173398220994) (lf 811059)) (node (node (lf 1220629) (lf 12885450816) (lf 1220629) (lf 1220629)) (lf 106114751783081) (lf 1531274456344330260) (lf 17248821441)) (node (lf 88520954929289) (lf 16845873339) (lf 1826911) (lf 3408193)) (node (lf 35736342732825) (lf 11806208975238779502624) (lf 7449927751) (lf 3449251))) (node (node (node (lf 92918464454789) (lf 15033720928) (lf 92918464454789) (lf 92918464454789)) (lf 1925293) (lf 15906611405) (lf 16443547829)) (node (node (lf 86321931657363) (lf 15435874371) (lf 86321931657363) (lf 86321931657363)) (lf 3691421747) (lf 119311441649815) (lf 3244301)) (node (lf 102814874558611) (lf 4094074925) (lf 8523604047) (lf 3375445)) (node (lf 123705863905425) (lf 581699) (lf 197920146899044) (lf 3539327)))) (node (node (node (node (lf 1597587) (lf 98966247473176) (lf 1597587) (lf 1597587)) (lf 125905692598437) (lf 56630687948871) (lf 69826438291503)) (node (node (lf 1140973575) (lf 15436415078) (lf 1140973575) (lf 1140973575)) (lf 12684992653) (lf 8781650092566125265038) (lf 7315628093)) (node (node (lf 3691175955) (lf 15772418144) (lf 3691175955) (lf 3691175955)) (lf 103915996881045) (lf 14967087323) (lf 3227941)) (node (lf 8117414157133615890572) (lf 69823350956087) (lf 123709890961617) (lf 3195235))) (node (node (node (lf 13221666949) (lf 98966515908636) (lf 13221666949) (lf 13221666949)) (lf 10847144907794593103878) (lf 1477224662940811272) (lf 17248919761)) (node (node (lf 7674638256168252850316) (lf 139650057355316) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 16040468655) (lf 1728595) (lf 1153061709118423230)) (node (node (lf 963870386017198226) (lf 139654620758136) (lf 963870386017198226) (lf 963870386017198226)) (lf 105015642742935) (lf 6510321693) (lf 3424565)) (node (lf 1318945) (lf 140200551866551) (lf 7315693637) (lf 3244399))) (node (node (node (lf 11208417415) (lf 12080930868) (lf 11208417415) (lf 11208417415)) (lf 792726454291169416) (lf 7315529805) (lf 2007267)) (node (node (lf 1946329107) (lf 125357211287616) (lf 1946329107) (lf 1946329107)) (lf 12953460911) (lf 186923151294484) (lf 3195139)) (node (lf 119307280490633) (lf 16845856923) (lf 53332690001999) (lf 3547567)) (node (lf 53330676293661) (lf 106115691421857) (lf 13208364209366475784230) (lf 3219847))) (node (node (node (lf 756683911430455428) (lf 15436374118) (lf 756683911430455428) (lf 756683911430455428)) (lf 1053944579064430754) (lf 5436465223) (lf 140754200461528)) (node (node (lf 99516339658901) (lf 1597547) (lf 99516339658901) (lf 99516339658901)) (lf 3691405331) (lf 999917878962176150) (lf 3178773)) (node (lf 119857237680274) (lf 106115557187765) (lf 140202833862871) (lf 3490133)) (node (lf 1335331) (lf 1630403) (lf 876643) (lf 10939924496)))) (node (node (node (node (lf 4630585349) (lf 13087473688) (lf 4630585349) (lf 4630585349)) (lf 99517413499013) (lf 127007486173319) (lf 17114718439)) (node (node (lf 113809185431687) (lf 17047027838) (lf 113809185431687) (lf 113809185431687)) (lf 1433647) (lf 53331750412305) (lf 1711434935858593852)) (node (node (lf 5838659591) (lf 15301697636) (lf 5838659591) (lf 5838659591)) (lf 1098981675319574676) (lf 14967070931) (lf 3309863)) (node (lf 6375612439) (lf 4228341815) (lf 9445746397716005191888) (lf 3391845))) (node (node (node (lf 2617319431) (lf 13087506460) (lf 2617319431) (lf 2617319431)) (lf 100616656707719) (lf 1679555) (lf 140753462198448)) (node (node (lf 3422740499) (lf 117659958689846) (lf 3422740499) (lf 3422740499)) (lf 12819226767) (lf 6107619411) (lf 141304358969569)) (node (lf 18143619768341) (lf 104465886920854) (lf 761885) (lf 3408183)) (node (lf 6509830173) (lf 1144019871287689390) (lf 1099008066820260036) (lf 3359091))) (node (node (node (lf 1122313) (lf 12886237248) (lf 1122313) (lf 1122313)) (lf 96768365985928) (lf 7315628109) (lf 2056403)) (node (node (lf 29138736029701) (lf 136352327729216) (lf 29138736029701) (lf 29138736029701)) (lf 106114751766673) (lf 1540278906820018198) (lf 3326211)) (node (lf 972865490711134356) (lf 4362575931) (lf 6510338127) (lf 3457353)) (node (lf 53330676293649) (lf 869299194305052832) (lf 130857387704486) (lf 3441021))) (node (node (node (lf 9887797121270329483268) (lf 16643981347) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 3288702989) (lf 7449862223) (lf 17181909208)) (node (node (lf 810731505810817156) (lf 17046683715) (lf 810731505810817156) (lf 810731505810817156)) (lf 12550856883) (lf 136904298930391) (lf 3473689)) (node (lf 51129237069845) (lf 106115557138589) (lf 1008928926708973774) (lf 3424599)) (node (lf 811043) (lf 630853) (lf 1925347) (lf 105562780467216))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x24e60de83950799 0x136a49dc41309b5 0x1e3a49ec4170aae 0xc9249fc6fd0f9e) (w 0xcea18dc31b0cb6 0x86418d494185f2 0x1aa24a2c0fb1287 0x25261d489478d06)) (q (w 0x13324a5c4b909b9 0x9da4a6c6990c92 0x1aa24a7c3af076a 0x1f743cf49518c92) (w 0x1bac3bd84e08f3f 0x24a4a9c14b0df2 0x156c270495588da 0xbbc071830a92af))) (q (q (w 0x256e1bf831e92b3 0x1dea4aec57d09e9 0x1f9c39e495f8fce 0xcb44b1c6f912c3) (w 0x259e177814712cb 0x15844a4496981c6 0x25b63ee87da92d7 0x25c634c896f8f1a)) (q (w 0x181429c89738b12 0x170c32b85c892eb 0x1b5438982108b87 0x177a2e4c0050da6) (w 0x4540a349778cca 0x25ee32f86b292f3 0x63c0cb834d02f5 0x25fe4af86f892fb)))) (q (q (q (w 0x192c196498189ba 0x1fac3a189838d52 0x1dfc3c186e50dce 0x261e32884dc930b) (w 0x4844c4c2ef0659 0x263625c84d09317 0x263e07880f90031 0x1f644c8c7e70fc9)) (q (w 0x1a0c2b6869d0d52 0x265609084de9327 0x261426e49978972 0x266625c81210ada) (w 0x255a4cdc0db0615 0x1f743834957821e 0x1f943f387c88e0f 0x1dba4cfc673133b))) (q (q (w 0x268e3bd89a18fce 0x269625c84db099e 0x1efe37587bf0ca5 0x1d924d3c7dd0e9d) (w 0x1f9c3c547658fae 0x16344d5c7e51353 0x26be4d184d2935b 0x168a4d8c4b909b6)) (q (w 0x1afc33f49b38d8e 0x26de3e78736936b 0x1dc24dcc9610e65 0x26f63c689bb8fba) (w 0x133e25c8587099e 0xc324dfc78b0b0d 0x19ca4e0c6e30e6a 0x1e3c4e1c6e50f9a))))) (q (q (q (q (w 0x26a64d4877a938b 0x1e342c749c78b0e 0x1cf419549c98dc6 0x27264e487709397) (w 0x1aaa4e6c9a909b5 0x1e2c4e7c6eb0fca 0x274e3c9879093a3 0x269c39a49d58ea6)) (q (w 0x1a924ecc3c913af 0x1f3c3b949db8d06 0x277e32486a493bb 0x272a4f0c21b0b89) (w 0x26b435449cb8dd6 0x27963e5867293c7 0x27a63b889e78dc6 0x27b625c89eb89a6))) (q (q (w 0x9da4f7c6830d4d 0x804109821b1242 0x27ce1cb86a893e3 0x1f9c3a649f58d06) (w 0x27e64e1875093ef 0x179c48849fb87a2 0x27fe3f387d893fb 0x9da500c9610e99)) (q (w 0xb6413b4a038426 0x279e4f38734940b 0x28261778a07861a 0xc32505c2e707d1) (w 0xe2c1e84a0d85de 0x2846173863e941f 0x10ec39387890ed1 0x8fc19e4a1384ce)))) (q (q (q (w 0x285e3368886942b 0xf8250cc2fd063d 0x84c18d4a1b85ce 0x287e1c5833a943b) (w 0x2886372877309ad 0x1ca613386e10e51 0xcea511c65909f1 0x254426d4a258766)) (q (w 0x28a632d833c944f 0x9da515c2f9063d 0x1f7439a4a2d8516 0x220447e8018945f) (w 0x28c63c9873891fb 0x15642c64a338eee 0x28de2908580946b 0xcfa51cc2410bc5))) (q (q (w 0xedc13b4a3b8472 0x27de4fb87e4947b 0x1dda4e4c9c909ad 0x7c44514a3f8f26) (w 0x7c44694a419156 0xb9c12f4a439206 0x96a523c21b148b 0x1f32524c2010406)) (q (w 0x29363a88a4b8f9e 0x1aa2527c7e70f49 0x199c19e4a518d12 0x295632884d294a7) (w 0x972393c72704cd 0x1b3c3224a578486 0x131c0b8852694b3 0xb64109825e94b7)))))) (q (q (q (q (q (w 0x297e17383e694bb 0x29860f180f702c9 0x18fa531c53b0309 0x49400c4a65852a) (w 0x299e48088cd0252 0xcba534ca010799 0x1f7a535c6eb0e7a 0x1f3c3ef49b7936e)) (q (w 0x29be4db869c94db 0x243a538c53b0d39 0x29ce34e86830d7a 0x190253ac2411121) (w 0x25843ec4a778c22 0x1a0c1cb869d0656 0x29ee35e882e94f3 0xf3253ec3970655))) (q (q (w 0x14d434e4a7f8e9a 0xae415883de9503 0x3d407780189507 0xe5c534832a950b) (w 0x269e4d387da950f 0xda453c4a89879a 0x2a3607a81649517 0x136a547c6910cd1)) (q (w 0x1d943da4a918ab6 0x289a3b2c61d0876 0x1b9437387eb0f06 0x156419587410e86) (w 0x1f3c3bf4a27872e 0x136c54ac7eb1527 0x289c325865113e6 0x1f3c3a04a278ab2)))) (q (q (q (w 0xcac54cc7eb152f 0x1f1c36c4a9b8d52 0x2a7e0028725153b 0x2a8637587e512d5) (w 0x10ec0028a9d0ecd 0xcec1a98692953b 0x1a4a551c3010cd2 0xbf433480cd06ae)) (q (w 0x25c64b88584954b 0x2a9e37187db0d39 0x163c554c96f0d39 0x280e50183209557) (w 0x2ab640c82411029 0xc82557c2ef0611 0x1a0c53d4ab185f2 0x156426d4a7b8d3a))) (q (q (w 0x206c360882f1567 0x1dec3ef8a7b06d2 0x1dbc3b986eb0dca 0x209429a8401099a) (w 0x12e4336866b102e 0x103426c85090cfa 0xe5c1e84a7b8b06 0x2ade1ad831e956b)) (q (w 0x28a55cc2ef0655 0x26ac3544abb8576 0x72c2b089e2957b 0x1b8436f49e3873a) (w 0x1b8617e80cc8dbf 0xff420089e11049 0x170431c825e93c3 0x2a2c4174abf8436))))) (q (q (q (q (w 0xbbc36586bd1036 0x2722560c8171517 0x12c406787f103be 0x9dc348844f154a) (w 0x80c12882130c82 0xbf433485351056 0x19a41a7831c9587 0x97c16e827705f6)) (q (w 0x1f7c0678a20958b 0x180c3488699154a 0x9dc17e8ac30cd2 0x2b1410c82130032) (w 0x1a0c33e84e709de 0x2a2c40d882f102e 0x80c1fb86cb0d7a 0x14d4415805b045e))) (q (q (w 0xc945604a219032 0x1924067869d06b6 0x1dc43ed84cd09ae 0x94c21b875b0dc6) (w 0x8bc2068a2100be 0x2b023adc8190a6a 0x27845604a218cda 0x14d41178a210eb6)) (q (w 0x1944195475b9032 0x2a843ec49e1899a 0x180c545c6991443 0xba441786410d06) (w 0x126425287f10d7a 0x90411e88190eb6 0x208420d85d90bb6 0xbfc334475b8a6a)))) (q (q (q (w 0x1a9a348c4c30d22 0x1d0437287eb0c3a 0x1d0654d832b0aba 0x15843f689d30b09) (w 0x1d6c40a4aa592d6 0x1dec548475b94f6 0x1e4c3c14a7b8dd6 0x136c560c7431523)) (q (w 0x28660798a189587 0x251a563c2ff04ed 0x1fac2c4869d078e 0x1bac372878b0fb2) (w 0x12e426d877b0efe 0x1a621e3c5350d06 0xe5c55c4ac98d06 0x14dc07484d09597))) (q (q (w 0xbbc1d4832a959b 0x2b463368678959f 0x1a72569c75b0cf1 0xea454d4ad58d06) (w 0x163a56bc6830ac2 0x29e4556496f92de 0x13343288369045e 0x1a743ef86e50ee6)) (q (w 0x206256cc68306d2 0x1f9440a824112d6 0x2b6e41787d90dd6 0x9dc56ec3ad07c5) (w 0xac417382e10496 0x1a641ad86030c7e 0x2b6c41582030d3a 0x1a0c3ad85db00b6))))))) (q (q (q (q (q (q (w 0x14d42008ad91036 0x19b440b866b104a 0x18f256dc82f15a6 0x163c34c84990c06) (w 0x1b8c372878d0fbe 0x2ab256fc7710ee6 0x79c3f884a5154a 0x2b7c26b80e9101e)) (q (w 0x2b6440d8adb036e 0x209429a86830802 0x2b4c336866b102e 0x2ab63ad85db105e) (w 0x1acc56cc4eb0cfd 0x1f6434e4adb8caa 0x2b8656d867895bf 0x2ae2571c4b91042))) (q (q (w 0x136c3c186e70e86 0x2b6c4104ae58716 0x1034120881915ca 0x19b440b8ae3045e) (w 0x195435986b50a9e 0x176c3ad8aad15a6 0x16244ea83cc8eb7 0x1d6e3ad8814955b)) (q (w 0x235a4e6c9cd0b11 0x26f42c44ad38802 0x2b8e1fb842295b7 0x16c56c8ae58916) (w 0x2b9e25c84da95b3 0xf32574ca890d39 0x2bae18589d793ae 0x1f64375873d1571)))) (q (q (q (w 0x120c307844e95db 0x2bbe1fb86450c7e 0x2b6435986550cf1 0x2aa42c44ad98bb6) (w 0x1914148863c9553 0x2bce4d4858895e3 0x184257acac109c1 0x9da57bc63d15e2)) (q (w 0x269c34d4af98d1e 0x7741b48a8695f7 0x2b041974afd85de 0x1d863c9876095ff) (w 0x18fa381c6e90e05 0xbbc56b4b018c06 0x2c1620084d69607 0x2ad2583c6031421))) (q (q (w 0x100421b4b0983ba 0xba424c87fb00ca 0x288434c86030c7a 0x2c2e3418535081a) (w 0x176c5858b011515 0x19b412088a10a6a 0x10042664a8b8d06 0x1d763ae8a8a9617)) (q (w 0x2c0445182c51611 0x1d443ef8699160e 0x37441b4a8b8d06 0x2a2c372875c9613) (w 0x176c33688a1116e 0x1d7633c82410a6a 0x22b4545c66b0cf1 0x27743ef475d8eba))))) (q (q (q (q (w 0x1a64587c4d7161b 0x17042e2860307fa 0x1a7432484d09623 0x1b9c3ef87771627) (w 0x1dde39b87390dca 0x2c56470836912b2 0x230c3f08a3f1609 0x14d41b48afd0d3a)) (q (w 0x230a57ec68301c6 0x10041084b17960a 0x1436986d50e26 0xac58b832f0222) (w 0xc2c186836f03f2 0x13441f68651097a 0x1cf439b877309ae 0x1f643ef86eb0dca))) (q (q (w 0x1b640024b1781c6 0x8bc5814b198db6 0x2c6c50888b89637 0x2bf458b86990c06) (w 0x14d42ed822f0d06 0xd6c4ac4a118482 0x1b941c5873707c2 0x272a39bc7df15da)) (q (w 0x13441f0876f0716 0x1a64350864906b6 0xbbc07185350e6e 0x176c11782e7160e) (w 0x1d745088241119a 0x2c5433c866b15a2 0x19e43358a11119a 0x904568875d01c6)))) (q (q (q (w 0x1dcc26847378a6a 0xc2c3ef86510dca 0x16fa3aec7770d3a 0x1cdc44f49cb8cd6) (w 0x2aca508c75b15b2 0x2bb625c84d11346 0x2bf6186865109a1 0x12643fc81db0b1d)) (q (w 0x222c31f863d05d6 0x1a7434c83690c06 0x1b8c372878d0fbe 0x100426b87710ee6) (w 0x2252583c0e30a6a 0x28443418b071516 0x1d6c56c87370bb6 0x2c1e24c8aa49423))) (q (q (w 0x18fc32284670c21 0x1cdc50b8678962b 0x1cde508875b15b2 0x1b9439e877313c1) (w 0x27863ec87df0dd6 0x190401c84630811 0x130c5474a118b82 0x182c13b844f151f)) (q (w 0x22b258bc5fb0c1a 0xda43ae4b1d8802 0x14d44438b1f81c6 0x2c8e39487ba9643) (w 0x2a1c3a0836b06be 0x214444c8889072e 0x180c32047418d06 0x163c34c8b258932)))))) (q (q (q (q (q (w 0x1b943c687df164f 0x14d43b887730dc6 0x133432887409653 0x1e2c3ec8b268e83) (w 0x1f5c36b4b2b8a6a 0x17d430e80050f6a 0x1a9c0fe81110aba 0x2cb6195833113e6)) (q (w 0x1a62597c4011185 0x10ec3ed8b3188b6 0x1b6c3a787670dc6 0x186c36c855307a2) (w 0x1a9c3548265054e 0x3843f28b2d000a 0x2ca459584d10dd6 0xfb40ee85350d06))) (q (q (w 0x7f419881070222 0x2ada132c32b0ca2 0x1a74336861b819e 0x1dc43ed8b1d09a2) (w 0x1d3c12886e30b86 0xac431c83d10496 0xbb43288265058a 0x77411782030656)) (q (w 0x1a0c29a8b1f07fa 0xb141e84265864e 0x1b6e3a68b2b0db3 0x1b543d684010c11) (w 0x154c2ae843b0ec6 0x16241b585f308b6 0x1f6c3c8869d0d32 0x1d3c3a986e30dce)))) (q (q (q (w 0xfb429a868307a2 0x1f6c3c88b26956f 0x1d3c3a986e30dce 0x3cc41a46e78a6a) (w 0xc7c18e80350032 0x904593c66d05f2 0x2cb61018b1d165e 0x2c9c00c8a191071)) (q (w 0x2c9e335821b044a 0x2cce4508241110d 0x2cb433585c5164e 0x1b9c1e6835b06da) (w 0x1cf41328ab7058a 0x80c2e586db0dd6 0x14d458f83fd03ba 0x2b1c19d42658d06))) (q (q (w 0x2222373c203048a 0x13bc37388a10436 0x183433e85c50bf6 0xff42ec866b1396) (w 0x2504277867c956f 0x2adc58e8b2f0cda 0x2c7c132838b072e 0x17642ed805b07ee)) (q (w 0x2c5a132c5350d06 0x80c12286e7066a 0x228255bc5fb0c1a 0x9dc26b82fb01c6) (w 0x18e43068b171652 0x2842563c8c90a6a 0x2b1c4e585c104a2 0x2b1e3358203047a))))) (q (q (q (q (w 0x28463358a111395 0x176c1fb8ac71111 0x2b1e20d86830bb2 0x284415882510495) (w 0x278434c86030b82 0x80c1fb8ac7072e 0x17642ed805b045e 0x19ac0ee85350d06)) (q (w 0x11042218aa29423 0x170401c80190812 0x139c5088ab71396 0xfdc335867d09de) (w 0x106c2ec805b0406 0x102a508c2650d46 0x28ac4434aa38072 0x1b8c3ed869d06b6))) (q (q (w 0x1264071858f0f1a 0x14d4594864109ae 0x18041a98276956f 0x8a417c86691282) (w 0x2b1e06784d68453 0x2ade29a8b29156e 0xc72114c28b0451 0x12943fd4b1785f2)) (q (w 0x1b943ef869d06d2 0x14d44e484d70ee6 0x2c9c0718886964f 0x774171828d162e) (w 0x2c9e1a9866885c7 0x80c13b86e705fe 0x8a4171889b048a 0x19d427784e7156e)))) (q (q (q (w 0x7742ec85db0406 0x1d12114c2450482 0x1a0c59042e38dd2 0xb143a783d0956f) (w 0x13343b88b290dc6 0x1bac39e832b0ca2 0x90445083970db6 0x7742ed822f156e)) (q (w 0x1a0c29a8b1f04ca 0x94412a8ac4956f 0xbf400c42558406 0x2c8618f8945158b) (w 0x1b8c3ed869d06b6 0x3742c788390f1a 0x190426b8499019e 0x80c46482551652))) (q (q (w 0x94459442558a6a 0xbb4328831d099a 0x1a7439e835b0656 0xe5c36d89e10dd6) (w 0x1a0c117823d04aa 0x1d0212ac1dd0a6a 0x92c14f82b11652 0x19f4273822904aa)) (q (w 0x172c1fb8ab70cda 0x176c02d822f0406 0x77429a86830bb2 0x9da114ca1104ca) (w 0xe0c1bd8255847a 0x16f410483251112 0x1b6e10188c31072 0x25043348353077d)))))))) (q (q (q (q (q (q (q (w 0x13bc36d824505f2 0x2ccc2ec866d0cfa 0x37439e87a114fa 0x12dc3268651019e) (w 0x133426b86eb0dca 0x1a645948b2b0fbe 0x8a42fd86030c72 0x7741328a11163e)) (q (w 0x1d6c2ed822f078a 0x14d434186a30e6e 0x99636588a28453 0x90436dc6cb1115) (w 0x1cf636588b88dcb 0x1cea3a0c0e31419 0x2a7c13346e98dd2 0x99458d873c8e77))) (q (q (w 0x1b9611487370dca 0x2c5a3d0c6030d31 0x11ac20449e18442 0x2afc2e085c50062) (w 0x22e2508c66d0436 0x284436d4a9f92d6 0x8a439b85d907ee 0x1af444f4ab78dca)) (q (w 0x28461fb8a111637 0x192c594c7770615 0x2c7c1b480e31657 0x2cb64458887163f) (w 0x2382599c89f0d82 0x14d458f8b358d7a 0x2ce635e88b6966f 0x2adc50886cb166e)))) (q (q (q (w 0x284639b875b0bb2 0x1b9455bc6cb1669 0x14d43ad8305163e 0x1c941334b358e6e) (w 0x2cde58684d08e4b 0x2cee26886490d31 0x1b8c37d84350299 0x100426b89c90ee2)) (q (w 0x77435e8925167b 0x2a7a59fc535156e 0x1dbc37587e50482 0x1b2c56984d71116) (w 0x6dc0a64a9f8a6a 0x1d9e3b3843a9683 0x2a7a5a1c37704ed 0x1cdc3ad8b3f0452))) (q (q (w 0xdec13b4a119422 0x8f45908a9f8706 0x1b2c46e883b0db6 0xfdc11486e50cda) (w 0x33c39b805b0406 0x8a63ad8a1101ba 0xc9418f82191589 0x1b9635e8934864b)) (q (w 0x1b9454f86bd109d 0x19841a78a028dcb 0x1b941924a038c02 0x16c10183f7047a) (w 0x192434e46e58cda 0x1f6c590c4cd158b 0x2c6a59fc6e30ee2 0x2ce406e80cf0dca))))) (q (q (q (q (w 0x1cdc59a8a110452 0x2b4445b42298eb6 0x284608681468dcb 0x2c6e39a87dd0df5) (w 0x1e259ac035063d 0xa4c18f4079805e 0x2d1e071830c968b 0x2d2608683a912d1)) (q (w 0x2c223afc7bd0ebd 0x192c4f94b0981c6 0x1b8c3b884d69697 0x2d3e03287f8969b) (w 0x134a5a8c93f0b1d 0x4341984b5387fa 0x7740e8883a96ab 0x2d6632586a896af))) (q (q (w 0x1bea5adc9630295 0x2d7e2698b5d9376 0x125b0c5330999 0x186a369c6d50da6) (w 0xea45aa461b85da 0x2d8e29b84d08dab 0x19a2541ca830495 0x257c3994b658192)) (q (w 0x2da64bf84de96cf 0x25e625c811512f2 0x137a5b5c5370b11 0x4541778aff95fe) (w 0x38c5768b3296db 0xf1a599c66d0a6a 0x40c27043c78ab2 0x10345998a1696df)))) (q (q (q (w 0x285e12088910482 0x2c7c599c6cb11a5 0x2dc633685351152 0x2bb445c86c11199) (w 0x14d40718b1f16da 0x289c59c4b738972 0x2dc45b988a104ca 0x8bc206866d142e)) (q (w 0x289e1c58940942f 0x273257cc60115f1 0x51a59cc4b90a6a 0x13425b8c4d116ba) (w 0x7f45a34b7396ba 0x4341974b4783f2 0x160c284867c96eb 0x1d6c1148737142e))) (q (q (w 0x1cde3ed8a728453 0x1dbc375877b09bd 0x90444546eb89a2 0x285e120889e8eb7) (w 0x1d4437ec7cf0df9 0x2dde1e8814714e7 0x2aca5bcc3950661 0x2aca579c55915e6)) (q (w 0x14dc41c4b7b8972 0x2dfe177832e96fb 0x243a5c0c3fd086d 0x194426f4b838ab6) (w 0x641128a76970b 0x19b418f831b05fa 0x29ce539814a94ef 0xe5c5744b8787a6)))))) (q (q (q (q (q (w 0x1f6c34c4b898d06 0x196c19d4b8b8dc6 0x2e3e06f814c971b 0x2ae2592c2c51649) (w 0x16c5714a6994d2 0x2e4e04380b69723 0x1a725cac55b0b19 0x1f6c5cbc30b0c96)) (q (w 0xf32371c6e30e6a 0xda453447358e9e 0x1c04518830a94d3 0x26a42c64a31828e) (w 0x9b43084b9989c2 0x180435e86410d26 0x1d6e3ad88b88d27 0xefa5cdc06d0165))) (q (q (w 0x140c33e4b9d82de 0x2e8603980b8973f 0x2ae24ccc3a91331 0x1e0c4cb4ba3872a) (w 0x48457f4ba58f26 0x238257fc40d045e 0x3a45944ba78d96 0x2e8c5d34b2986e2)) (q (w 0x13343b887dd0e7e 0x192434189250802 0x2a143f94ba98a6a 0x40c0b1815f00e6) (w 0xdc436d81b70392 0x1d1454085890666 0x1f9c3ab87d90f16 0x25ac1d487e50fde)))) (q (q (q (w 0xfdc101822f0ac2 0x2adc177867500b6 0x8bc3358ba90a6a 0xe540e587348e8b) (w 0xda434e87db0fba 0x8bc29a8ba90e8a 0x2aa239ac66b0452 0x1cf43a2c3690396)) (q (w 0x233434185350ac2 0x275c18447358e6a 0x2a063bb830e8e7b 0x2ade1b881bf1551) (w 0x1dc44a88ad30999 0x1e343c987dd0fda 0x6dc0f185890f22 0x2a161c58a8502be))) (q (q (w 0x2adc54286cb1075 0xfdc5c685350e8a 0x158434186750cd6 0x22441e386da8ceb) (w 0x227c2068675025a 0x16c10187350482 0x140c44846758452 0x18740ff8b228db7)) (q (w 0xc1c23d82ad0ca6 0x251c2f9828706c2 0x1a6434e85850d4a 0x1f643c587eb0f86) (w 0x1e0c3f387cf0f26 0x2dec576877b0efe 0x1cd629a86830972 0xd561ab83550cd1))))) (q (q (q (q (w 0x22fa3a2c5590e69 0x172c1178b030e6a 0x16123c1c561081a 0x172c39a4a858942) (w 0x9044488561081a 0x19d41148b9f0f06 0x243c25c8afe8e6b 0x136a3c1c8cd05de)) (q (w 0x72c4e64aff9526 0x285c3c14b038ab6 0x19d439a867d0a06 0xaec05846758452) (w 0x1cd60418b9a8577 0x137a3c1c3711075 0x192426d4b239582 0x2e365c6867c9737))) (q (q (w 0x19f25d4c1cb0b11 0x1af433a4bab8cd6 0x2eb6336867c8ceb 0x1fb43b889510999) (w 0x1e443c687930fba 0x15841ce81cb0b12 0x14d433e866b163a 0x9942818bad116e)) (q (w 0x8a42818bad0d7a 0x156c59c47918cea 0x1e44454840d0396 0x99633a82650cea) (w 0x272c17c8a8315a5 0x180c1fe8325063e 0x1a7434c84cd06b6 0x6dc3f387d90ede)))) (q (q (q (w 0x1a0c5598af30ef6 0x263c20684b9174e 0x19b41fb805b0406 0xdf45a146758a6a) (w 0x176433a8b329507 0x19d63c8822904ca 0x19d2579c293070d 0xac453b46758d7a)) (q (w 0xbe400c824b043e 0xc9418d831f05fa 0x224210fc66d0406 0x1f3c3b984cd0972) (w 0x1a842e287df07fa 0xc4c32086030c22 0x894349431386b6 0xc8400c84c90cd2))) (q (q (w 0x2332192c66d131e 0x22fa264c3c7132e 0x1fa4264890f12d6 0x1a843ed87dd0efa) (w 0x8ac4e586bd0c06 0xc8419280090812 0xac411e82450626 0x19b42ec840d04d2)) (q (w 0x87c29a835b088e 0x112421e84830cea 0x80c4c787910846 0x16c2ed82650452) (w 0xba45d0431387ee 0x13262b08588864b 0x21043ee81d70f1a 0x1af429a890f0e6e))))))) (q (q (q (q (q (q (w 0x75c2ad89cc8bb3 0x176425c83c7109e 0xc4c54f85350d7a 0x120c33a821f06b6) (w 0x263c2118449087a 0x1034101879104ca 0x8a42ed805b07ee 0x99629d8ab6843f)) (q (w 0x120c57b43138d06 0x140c2118449087a 0xfdc33c867f0cd6 0x87c11485db00b6) (w 0x8a62458422843f 0x108e3a283c71145 0x246c2ecc5050cfd 0x195411486b28ceb))) (q (q (w 0x19d41fb867915c2 0x12e45b6422980b6 0x1a4e4dc830a8ceb 0x1cde1e88a010661) (w 0x19fc27f8675121d 0x246c46686e5081a 0x8a456c822f105e 0x2b6450b85db043e)) (q (w 0x19d6364891a8453 0x1702372c229043e 0x2eb23c8c5c508d6 0x120c2d047db8a0a) (w 0x26e658684cc931f 0x285e1b681cf07a5 0x1b9253bc53f1651 0x1aa2114c2290d7a)))) (q (q (q (w 0x1a72372c56d073a 0x14fc55bc98d161a 0x18fa56cc37101d2 0x2d52233c64508ce) (w 0xe5c570c10d16b6 0x104c2b684e09653 0xf8c16a8a829667 0x37441c4b3987ce)) (q (w 0x2d5629f898c9687 0xb7c4a74b5b81ba 0x19ea5b6c3e307d2 0x14fc2684ba189fe) (w 0x2ec65ae8144975f 0xefa5d9c6c90cf1 0x17825dac26904da 0x2ec42694bb78b5a))) (q (q (w 0x2e825dcc1b901ba 0xe1a5d0c66d0d9a 0xd407d8b170696 0x2ef62ba84f49777) (w 0x2cd617c8b35162d 0x2efe09784c509f1 0xc6a5e0c12f11f9 0x65a5e1c3e90516)) (q (w 0x165427c4bc583d6 0x1a0c49b4bc789fa 0x13425e4c6c70d3a 0x9da5e5c94b1346) (w 0x171a5e6c3790702 0x150c0bd45c787fa 0xfa4147818d032e 0x2dcc0a2428f83d6))))) (q (q (q (q (w 0x1e964ff87a4979f 0x14fc4ffcb370d39 0x2f4606e8b378d06 0xcf25e9c1eb07d1) (w 0x284a5eac05900b6 0x177a5ebc6150c2e 0x1340b14bd98b5a 0x12e420986ea97b7)) (q (w 0x59401783208dd7 0x15b44a44bdd81f2 0x2f8616b83e697bf 0xf9c1f483b11799) (w 0x9dc5e68adc97c7 0x2b765f182e105ae 0x1f925f2cb0d0d3d 0x1ef43d347e59342))) (q (q (w 0x12e458e84d28f4f 0x129c2ba85a69343 0x15c42a185a297cf 0x25c04c873a97d3) (w 0x6bc0d9816b02d2 0x268c26640978376 0x2fae20685e48367 0x57a3d1c7bd0f45)) (q (w 0x19fa5f6c163005a 0xd2c5794bef8d92 0xf9a579c321063e 0xb8413b4bf18562) (w 0xf8c1f483ad0762 0x2fd6122833897e7 0x1f743ef87711641 0x2c863e687cb0f9e)))) (q (q (q (w 0x1a743e6ca6d0f99 0x2fde367863e94db 0x9da5fcc95f0f91 0xecc19c4bfb875a) (w 0xb4017831a97fb 0x28b61598a2c97ff 0x33c07b8baf1099 0x300e02785e09803)) (q (w 0x1ad2602c7e90d4d 0x199418e4c078cba 0x19941904c098cae 0xadc35a4c0b8cae) (w 0x303e1d48992981b 0x1baa36fc6df0009 0x15dc27d4c118242 0xd6c1c583e29827))) (q (q (w 0x305e16b8a82982b 0x2a0a60cc2490679 0x306e1f483e70762 0x60a60ec34b077d) (w 0x1df438484db034a 0x1dc43b987dd0f9e 0x1dc61dc8a3c8e13 0x1a823b9c271070d)) (q (w 0x8941904a3d8a7e 0x5fc0d74c1f8cde 0x1dbc38684d3099a 0x1dec3bf87e70f9e) (w 0x5fe25c840109ba 0xcf23bdc2bd0671 0x1dfe17c89410572 0xc823e7c941183a)))))) (q (q (q (q (q (w 0x15dc27b4b45968a 0x1fb454884e2983b 0x1d563ab87549843 0x2ea611c7711281) (w 0x2a5426e4c258966 0x1a0c613c56d0dca 0xbe43e7831e9853 0x30ae1d989408f9f)) (q (w 0x19ea616caf90d69 0x135a617c66d0d9a 0x12e45e84bb19762 0x30c6062866897a3) (w 0x4de09c800f026d 0x4e6007800701f9 0x2be2619c0570671 0x3a45d742b7856e))) (q (q (w 0x9a41388388986b 0x30e633086b4986f 0x2f2a61dc5ad0bb9 0x15b457f4bcb8972) (w 0x1d5c3884aff8fd6 0x30f634186e48e23 0x20e261fc39d13f5 0x189c57c4c4186da)) (q (w 0x1ada621c6b90d6e 0x192c340832d0716 0x306c60b8bf2988b 0xdf417083e8982f) (w 0xbe417e813a9837 0x31262b68946988f 0x2aea4aac03312a9 0x17f43164abb80a6)))) (q (q (q (w 0x10961fb84248c5b 0x10222d7c3fb0b5d 0xfd4205440987ea 0x92e101824a8817) (w 0x932127c203049d 0xfdc213424d8406 0x18462fd8610884f 0x89a115c2010455)) (q (w 0x80411642278402 0x2a8e1fa8aa2845b 0x28b2558c66d1561 0x3dc4ad4a2d8402) (w 0x18262f9860892b7 0x83a11bc1fb046d 0x17d430e420f83f2 0x16ae2fb85aa8c3b))) (q (q (w 0x299a108c1f90421 0x78439a4a67910a 0x2cce0878b328e6b 0x2bba625c12116f1) (w 0x1954501426f84de 0x2bbe0e18b289407 0x2f5a594c6cd1791 0x19b455f4bc98bea)) (q (w 0xa3e136828e957f 0x122e4c1f90b91 0x1b5c00246dd8dba 0x1b5e3908266800b) (w 0xd22133c72304cd 0x1d8c21d43498e8e 0x1c8e3b4843a8e43 0x120221dc76b0875))))) (q (q (q (q (w 0x1e1c28a44818eda 0x1d1e3cc85aa8a2b 0x16aa3b1c79d0b55 0x1e6c2d547698f2e) (w 0x1dae3e086528b57 0x194a3b6c7c50ca5 0x1f9c1a446538f86 0x12063f384808693)) (q (w 0x1daa28ac7dd0a29 0x1ef4379476b8fba 0x1c063c987008de7 0x1c2a387c7930e1d) (w 0x1d5c37a470b8eae 0x1b5e3ea86d68deb 0x1c52390c7d50e41 0x1f5c00247158fae))) (q (q (w 0x99e3eb8266800b 0x1c5a3abc7d70ed1 0x1f1c38e47178f8e 0x1da63e387aa8e3b) (w 0x1b723a3c7c70e8d 0x1e2439146dd8f12 0x1e1e47c80188e47 0x62222c4450031)) (q (w 0xfd400c43f987f2 0x1e26431801887eb 0x623c9c8f70031 0xfdc00c43eb87d6) (w 0xfee1fd801887ef 0x6221fc43f0031 0x223c00c444b8896 0x1e6647680188f2f)))) (q (q (q (w 0x623cdc8d10031 0x239400c479d9202 0x1ef645e80188f57 0x623e0c8f10031) (w 0x23a400c47c3903e 0x1f1e45380188f8b 0x623eac8030031 0x5c2274019907e)) (q (w 0x1f5e433844e802f 0x113a006c00d089d 0x21f43eb40138026 0x1e1e43e8786889f) (w 0x1e222d7c2070b5d 0x21ec3c9478983ee 0xfae43283ea8f27 0x2cd21fdc20707f5))) (q (q (w 0x7fc3b147d78cda 0x16ae0ff85aa8ec7 0x1d1a3abc1ff0ead 0x214c3cb474783fe) (w 0x1e6643987988f2f 0x1e723cdc85f0f35 0x21ac3d5479d910a 0x1ef642d87bc8f57)) (q (w 0x1f0a3e0c8770f81 0x21bc3e247c39026 0x1f1e42b87c68f8b 0x623eac7f70fa9) (w 0x1b9c19f40199066 0xa3e1c0828e8dcf 0x1cee17982f10e75 0x34009801711f9))))))))) (q (q (q (q (q (q (q (q (w 0x4941fa47dd9262 0x49447e47e78252 0x48419647f78252 0x9042f04803872a) (w 0x1fbc171832c903f 0xbbc1d48bdf107f 0x18341c348638242 0xc6c19085c105f6)) (q (w 0x219e10d866f1816 0xdc461a87090dd5 0x14fc20984b901d2 0x182c256863c8e13) (w 0x15cc2bc801290fb 0x96c145822c911f 0x86c17e8320914f 0x23463b8833a917b))) (q (q (w 0x23963398a4d0799 0xeea474c61f0c7d 0x105458c48ed8582 0x23c626e84e10982) (w 0x233247bc4011249 0x200a47cc39d072a 0x17b4492490185de 0x2cd62f688c2949b)) (q (w 0x2f5e1b4836d106d 0x2f7e2bc84a70b3d 0x25da626c5ed1159 0x1a4c4c54c4f8c3e) (w 0x314e1ca8c5185de 0x31561b689f91271 0x315e09481250f8d 0x177c306823d15f1)))) (q (q (q (w 0x16b430f88e90d6a 0x316e12085de98b3 0xada62ec5ad0c3e 0xed41f342b7851a) (w 0xb5416f8bfa98bf 0xc725fdc3e907c6 0x12ec54e4c61806a 0x37426b4a9d897a)) (q (w 0x14dc06e89c898c7 0x319e5ae84d698cb 0x14dc06e8c69829a 0x26ec52a830a98d7) (w 0x2cac3ae4a55945e 0xb7c16a82768ebb 0x2cae0838b1885ab 0x13e2528c55314a1))) (q (q (w 0x15542c44c6d8cbe 0xea4086898298df 0x24c416a880a98e3 0x26ac2c44c739102) (w 0x14ac2a98a5118eb 0x31e617b832c98ef 0x33c2694c7b820e 0x14ac2a9858898fb)) (q (w 0x14ae2958c6e98ff 0x31be0698105028d 0x26ec4c8895109a1 0x32062c4878d0f16) (w 0xcb2641c57b0fb9 0x25842688c858ca2 0x51c37d86f91376 0x15843554c87821a))))) (q (q (q (q (w 0x40c4c14c898752 0x260e27a84f90a9e 0x3400980170f35 0x323604180ba9917) (w 0x1e72647c64b0655 0x324649a800d0026 0x2caa649c3a30d51 0x4341964b2b8222)) (q (w 0x325e38881ae992b 0x1a6a64cc5350b1d 0xdd264dc5f30bf2 0x17e434c47498e92) (w 0x327e343869c993b 0x4c45e0436386c6 0xa8c15386a69783 0xfc41f684cc9943))) (q (q (w 0xa8c15386aa9947 0xa846478ca0994b 0x1b5c3954c8f8546 0xf841be8c42994f) (w 0xa8c15083309953 0x32762f98c9c9957 0x327a656c27d0d41 0x1c0c3e94caf86be)) (q (w 0x1cbe58c872e9963 0x6c2659c61f0c89 0x17d435241b182da 0xd6c1e64cb58bf2) (w 0xe461c883cc996f 0xf3265cc03907e9 0x6c265dc35f071e 0x4c3cc41b1854a)))) (q (q (q (w 0x32b2152c00d002e 0x187c35d4cad8502 0x32fe30f85e2997b 0x13ea65cc2011971) (w 0x23746454cc18206 0x330e34086ba9917 0xf42662c7b70c39 0x115c4a64cc78732)) (q (w 0x1ec43044cc988a6 0x1eec30e4ccb8e46 0xe461af8390999b 0x333e31182450bbd) (w 0x5c00680130f55 0x269c1c84cd19216 0xd6c56a4cd3995e 0x335e32e86ba99ab))) (q (q (w 0xf3266cc4bb0999 0x27266dc6fd0ea2 0x2d2c196409d8de2 0x310a378c9611322) (w 0x30b25a5c6c5129e 0x1b1417082d7129e 0x33764c886a8985b 0x258e0a589630da9)) (q (w 0x258a66fc4990b0d 0xe2c1f04963821a 0x338e54c896a99c3 0x1a62544ca8915a9) (w 0x26ec4b684cd0b6e 0x31d663a894699cb 0x13bc673c6230bc5 0x40c5394ce98cfa)))))) (q (q (q (q (q (w 0x33b63418aa899d7 0x19742ef4cef8ac2 0x1af430f86b319e3 0x1acc32e85dc99e7) (w 0x1af4679861f043e 0x14ec1b68ae899e7 0x2bee57d83cc95d3 0x33d62ae85530e45)) (q (w 0x154e2ae85530ecd 0x33de29b80dd1901 0x324649a80171921 0x1622570c39515c1) (w 0x123435d49d593aa 0x33ee29a858899f3 0x33f617082d704ed 0x33fe10282010639))) (q (q (w 0x1782680c1e707d1 0xc6a681c4fd0cc6 0xbac1f44d0586fe 0x1d344b0832c9a0f) (w 0x1bc61cb86f09a13 0x17842ee82bd0495 0x16be2ff85ae9a17 0x34362c489bd09a1)) (q (w 0x1a9a630cc61063d 0x274c2c44d0f9322 0x344e26283f89a23 0x34562c489ab0d49) (w 0x1ad268bc62515ed 0x1af433b4d198c4e 0x34764d589469a37 0x2eba663c2c7198d)))) (q (q (q (w 0x27142c44d1f81ba 0x348e4e2858e9a43 0x10bc0a54d258932 0x349e1ca832c885f) (w 0x10144a64d29821a 0x10164b689bb0c0a 0xcaa653cca70599 0xce2695c3930466)) (q (w 0xf4a696c2390772 0x157c2c64d2f8592 0x34ce117825c9a63 0x1a8269ac2390671) (w 0x15ec27a4d378c06 0x34ee0d385889a73 0x2de269ec9e91945 0x8a42ef4b79821a))) (q (q (w 0x1a6a69fc6a30bba 0x12342124d4186d2 0x122c2798ae29a87 0x31c0bd4d4580b2) (w 0x3526281867a9a8f 0x15262a684410a91 0x19fa2a6c7ad0c11 0x12942c64d4b8d96)) (q (w 0xe5c1e64d4d83b6 0x354607b831e9a9f 0xf026a9c76b0fd1 0x19ea1dec3bd04e2) (w 0x14405143c18d7e 0xdf45e140518926 0x57a5e1c6c7129e 0x1fb43534d55825a))))) (q (q (q (q (w 0x18344a74d579522 0x356e31f83e71ab3 0x300a616c61f1859 0x182c3234c03809a) (w 0x356e30f8d5a9abb 0x1fe26afc6c10cf5 0x257c26e4d61894a 0x1340b04d638f16)) (q (w 0x358c2c44d65867a 0x359e20989cc9ac7 0x13da6b4c4a51731 0x15841894d6b825a) (w 0x1a0c55387e88627 0x14ec1b88d6d928e 0x117622e81849adf 0x30d41b886491551))) (q (q (w 0x14d42c4878d1376 0x35ce03681649ae3 0x3a4640c5371901 0x35de4af894a9aeb) (w 0x35e60968a5309f1 0x1e5a6bdc6bd0cfd 0x253c1f14d7d80da 0x156c4a54d7f9836)) (q (w 0x360e090894a9b03 0x5926c2c5eb112d 0x358a6c3c15f0096 0x1a826c4caa90c92) (w 0x6cc49d496f92de 0x8842e041b38802 0x3d43cb4d8b8c1a 0x87c2ef4d8d81de)))) (q (q (q (w 0x16b42e04d8f8bba 0x364e20983c69b23 0x16126cac6bd0cf1 0x2cfc3c58d978866) (w 0x12e449d877d12be 0x1b40ad4d998a6a 0x16b44e54d9b81ea 0x1dee160877a9b3b)) (q (w 0x25026cfc0f30f2d 0x318a619c2f91866 0x104c2704c638802 0x18ac61c8bfc9b43) (w 0x13b419d4da3848a 0x1622276c3b30d6e 0x16b46c74abd957a 0x369e284867e9b4b))) (q (q (w 0x2be26d4c7170ecd 0x1dc435c86b70ef6 0x36b60b381829b57 0x1be23e6c7cd0d31) (w 0xeb45164daf9aee 0x2a443f689469b63 0x36c66d88b169b67 0x367a6dac0fb183d)) (q (w 0x12fc6b14d9f81f6 0xf4a6dbc52d0aa2 0x36e61b58cad995a 0x1a0c6ddc99f0d4d) (w 0x143c28884d09b7b 0x7ec0fe832a8a23 0x370608a84de9b7f 0x10dc6e1c0651001))))))) (q (q (q (q (q (q (w 0xfb41f784990966 0x7a46e1814a9b8b 0x2fe43394dc3836e 0xfc41f78dc11b8f) (w 0x372e4f484cc9b93 0xfb41f880e313d5 0xf8c1a88a2c9b9b 0x282c4464dcf87d2)) (q (w 0x14d447386cf03d6 0x134c06e883d06fe 0x19cc3e589bb1946 0x373445283ed07e2) (w 0x1b1c34188fe9ba3 0x25843e44dd38b46 0xcb46ebc6731bab 0x376e177830a9bb3))) (q (q (w 0x31aa6eec6cd0b45 0x319c0a34c6b83a2 0x3740e8853718cf 0x31c09e81329bbf) (w 0x3786291852109ee 0x1afc6f1ca8911fd 0x379435b8de29bcb 0x37726f1c39506da)) (q (w 0x6f46f14ddd83e2 0x5f429f817506a2 0x168a6f1c5210a4a 0x20f40f28de58d92) (w 0x378e6ee88cf1bc6 0x6ba6f3c51d0a42 0x15843f787110752 0x1c45464de992d6)))) (q (q (q (w 0x6fc099883d1bd7 0x37b606381b707d6 0x163a6f7c0c70265 0xb944004df183a2) (w 0x37ce02f806504ba 0x6bc0a586fd0e19 0x4341d48561038a 0x13f4212821f1be6)) (q (w 0x140c473881d1bde 0x111c0b388bb09fe 0x1c3644685210a46 0x239c6f6cded1bd1) (w 0x3784081881d1bba 0x59c45d870d09ee 0x223428e85210a46 0x13dc0818dec8e1b))) (q (q (w 0x148429181670a06 0x37a26f6c8bb111a 0x20740ee8de9821a 0x1c3446781671bda) (w 0x13fc6f0470d9176 0x20726f6c70d11ce 0x13dc0638ded1bce 0x22ec38688e709fe)) (q (w 0x35ea386c5210a46 0x1c3447f8de78a06 0x37b46f0881c9bdb 0x37ce38181469bc3) (w 0x111c6faccf30849 0x239c38688ff0a42 0x13f2386cde109fe 0x148c6f6870d1bde))))) (q (q (q (q (w 0x14d4651470d8a42 0x37b63be89bb1bc3 0x238c1f783f11b82 0x37e606d81469bef) (w 0x10dc24c86c90b49 0x134a6fdc3ed07de 0xfb40db8dfb0286 0x1e043af877d1376)) (q (w 0x50e1f783f11b82 0xdfc1768d29119d 0xfac10c89450642 0x51c06e883d02e2) (w 0x50c63e866d111a 0x45428e852107da 0x26ec3c2870305c6 0xfbc1f88dc10efa))) (q (q (w 0x38c2694dfb91ce 0x37dc6fd88a51bfb 0xfbc6e0877d1376 0x37de47183ed07e2) (w 0x135a6fdc39507a1 0xfaa6ffc0dd0a6e 0x257c4ca40c38186 0xfc41f78de10ede)) (q (w 0x1b24701c8e71c03 0x22ec38688e30cf6 0x238c2828e029c0b 0x22ec3868df7103a) (w 0x1c3470088e29c07 0x380c7024e079176 0x20f40748c529c0b 0x1474290852514b6)))) (q (q (q (w 0x19b445283691bc6 0x239c6ee88cf1c0a 0x37dc40e8e031c0e 0x238c28e85211176) (w 0x15b4610470d8e1a 0xfc41f78121187a 0xdb44dc8ad49843 0xfbc6e049b98a7e)) (q (w 0x14fc6514ddd87e2 0x37de519830a9bc7 0x3782701c6270d71 0x17b44754e0593d2) (w 0x3826452866f1c0f 0x382e2ad81bf1ac5 0x1f243394e0d8242 0xfc46e987bf1c1f))) (q (q (w 0x257c4cb4dd387e6 0xfbc33987c91c23 0x140470ac8e31c27 0x239c0f882ef1ba6) (w 0x147438688fb1c0a 0x23aa6e9c8bb0a42 0x17b402f888d148e 0x291e1f683ef086e)) (q (w 0x238c5238e110eb1 0x16942d184990a02 0x7c428e852107de 0x239c6e988a50d9e) (w 0x22ec38688fb1c0a 0x291e6e088e28eb3 0x20743868dd111f5 0x43462247598eb2)))))) (q (q (q (q (q (w 0x239a622c68311fe 0xfbc4ca4dd39c0a 0x12cc2d2499587e2 0x40c28084f69c23) (w 0xe54401832d11c6 0xe5c3df8a7e9c2f 0x6dc36188ff0d06 0xfcc1f885a10b3e)) (q (w 0x23b253fc36905de 0x149435b86b306a2 0x1dac34188ff0a42 0xfcc17786730f96) (w 0x2072476c3f11176 0x1b0c4764e179c2e 0x1f2c3b5868311fe 0xfcc1f882ef0ce6))) (q (q (w 0x1c3447d87591176 0x385e6948e1691db 0xfbc280899711c5 0x23ec4768e089c33) (w 0x38645ee48ed8e1a 0xfac17682ef114a 0x257c0b881e51c2e 0x1f4c3e4883d05c6)) (q (w 0x1484291867318aa 0x99c053809c97bb 0x32ac0a581ab06d6 0x1c0c38883cd1976) (w 0x27ec3e9875505c6 0x23cc43084390ce6 0x4340e183950006 0x22ec5ee881d0007)))) (q (q (q (w 0x23ec3ac88cf02ce 0x23ba04ec8ed0e1a 0x14fc54440a78bd6 0x59c001443986da) (w 0x374a3acc81d0007 0x27638688fb013a 0x40c386cdc709bd 0xc6a476c3f107de)) (q (w 0x187c3594bdd8436 0x325e64b87849c13 0xbbc1b487bf15bd 0x23fa56fc3f307e2) (w 0x385e2a78577128e 0x25f24c7c575131d 0x5dc006808f811e 0x263c4bec8f507d6))) (q (q (w 0x15dc60e84f5018e 0x31c70b84f69c33 0x26444c1898f12fa 0x19cc3e987c905c6) (w 0xe542808e1911fe 0x79462a883c9307 0x5da4c1c983131f 0x129c2d04e1783ca)) (q (w 0x131470b897d0aea 0x27aa4bec5011306 0xfc44be8983819e 0x325c271497d87da) (w 0x137a64bc3f107de 0x223270cc3f107de 0x26544714e1b80e2 0x2744678dd312fa))))) (q (q (q (q (w 0x34f24becdc71176 0x9442ef4d3d8a52 0x18942bc86b89c3b 0x26544d18ca29c3f) (w 0x5c00683ea9c43 0x34f44be4e23894e 0x3896074830a92fb 0x19ca45ec66f1179)) (q (w 0x386c0b24e278fa2 0x38ae0f181769c53 0x10dc24c86cf0b49 0x40c2a7815b00be) (w 0x141c26f84db03e2 0xfb41f883ef11c6 0x1d843e4895f0ce2 0x37844734e2d8fa2))) (q (q (w 0x38b4718c5011c5f 0xfb41f884d3019e 0x328a716c7cb1376 0x78c473883d0a6e) (w 0x386c1f54e3383e2 0x38b40af8165018e 0x1f2c4dd8d3d1c66 0x1f2c4dd8c7d12fa)) (q (w 0x25f633983ed07e2 0xc6a70dc4ad1c45 0xdfc0bc4dcf9b9e 0x373e47a8dcf069a) (w 0x319a711c21b1119 0x20f408680dd0a7e 0x1b3c6e781b703d6 0x20741f68e0511ce)))) (q (q (q (w 0x260c45d809d12fa 0xcb2716c3ed07e2 0x2e2719c10d0716 0x223440082e703ce) (w 0x254054805f0932 0x7140d6814b0b1a 0x1b14622854f021a 0x1c0c171868311fe)) (q (w 0x1f444e987d30e22 0x1b1c2bb8c448153 0x1a0c47f80a911ce 0x1f4c3e582e30ed6) (w 0x59c1f983f10ce6 0xc2a054cdc911c6 0x20f406d837113ce 0x38b445282ef0152))) (q (q (w 0x2a645d897d103a 0x25f40548759119d 0x3744f540a99176 0x2dea0d6c3ed07e2) (w 0x1334471876f12be 0xfb41f883ef0a06 0x27ae1a8817a92fb 0x51a254c4a90b4d)) (q (w 0x122c27c497f92fe 0x25fc26f4c4589ee 0x25e6071897892ff 0x97a6e4c2ef1929) (w 0xbbc3df4e2d858a 0x2b4435988a50d02 0x12346f0876f0d7a 0xfcc1f8857d09fa)))))))) (q (q (q (q (q (q (q (w 0xc7c63080c29c6b 0x1a74452835b0cda 0x1efc3f082ed05de 0xfc46f0876f147e) (w 0x23fc341853507e6 0x25ac47f40c39c6a 0x19b46304e3592ba 0xbb4177835b114a)) (q (w 0xfc434187bf0d3a 0x140c0994e3787e6 0x2a447d80c3018e 0x1aea099c8e71176) (w 0x2740bd835706a2 0x38dc47f4e39818e 0x38d46a2848d1c72 0x28fc4c887e10266))) (q (q (w 0x31c1f58de10ede 0x239c29a88bb0186 0x3182061c0a911f6 0xbbc34e88a506b6) (w 0x1dbc51f87bf0fc2 0xf32099c6831bc2 0x38d61b48d099a12 0x15f435e89eb0d6d)) (q (w 0x23fa4f5c4c50cbe 0x13141fc89eb0266 0x219406186590cce 0x27445d83f307e2) (w 0x239c29a80a911f6 0x1af435b40c391c6 0x13f2099c35706a2 0x5ec6a380cb1bea)))) (q (q (q (w 0x238c4b588ff0266 0x239c6f0876f1322 0x140c360867e8197 0x27ae0e285888267) (w 0x2ea44678133103a 0x26ec3c685350b02 0x32c2a788e71bc2 0x19b418f40cb91c6)) (q (w 0x22ec06180ca8267 0x30e05488fb013a 0x23ac065c66b1b29 0x38040614d478bd2) (w 0x386a061c8bb11ce 0xd4435b4df591ea 0x37d453f435786ae 0x29fe3418adf0a52))) (q (q (w 0x19fa700c50517dd 0x38de2828e1b8d9a 0x238c1ca8ac31315 0x153c1f883ef0aee) (w 0x1a0c6a989f49587 0xfc42a78ac311fe 0xf9a561c2ef07e6 0x380447d4d538716)) (q (w 0x291a71cc0c30152 0x291e1f883ef09fe 0xb8c71dc3a91b91 0xfc4177876d1c7b) (w 0x19da71fc68307e6 0x33c6e74e41948e 0x233c33f859509a6 0x2a444dd87ed13ea))))) (q (q (q (q (w 0x22943368e410efa 0xfc42a786c91c7e 0x7ac2d24dcf87da 0x378c651883d0a52) (w 0x194a71fc6cd1bea 0x1a0c1f983f105de 0x27d471f88ce9c83 0x2a443f6877d1376)) (q (w 0x13fc2b688e29c7f 0x38fe6e78e3f17de 0x27471f8a471759 0x23ec0618e39103a) (w 0x233a721c8bb0152 0x390c4528a7f1c36 0x22ec6e78e3f148e 0x30c05488fb013a))) (q (q (w 0x307204ece39103a 0x26bc6ee4a479bde 0x19640718a4711c6 0x22ec1f683f10cee) (w 0x23fc35f8e39103a 0x2a447d80c3013a 0x377407189ae948f 0xfb41f884ff11c6)) (q (w 0x22ec4528a4714ff 0x23ec0618e39103a 0x1afc5684a478152 0x30c04e88ff148e) (w 0x13da04ec0a911f6 0x13ea054c4f500b2 0x72c1e840c3883a 0x2562523c395083b)))) (q (q (q (w 0x17a44754dcf86d2 0xd6c18e821b1bdf 0x1efc34e88a505da 0x1af447f86831c82) (w 0x14d41f983f10cf2 0x1dbc4468a3f0fc2 0x19ac6f74e399bc2 0x37be27f88e71c72)) (q (w 0x23fc1b486c1119d 0x28fc3748e4112b2 0xfc407184d30ef2 0x196433e4e3f87da) (w 0x39166f780a91c87 0xe540d7870f0e85 0x239c0ee810d1a52 0x2b0e2a782ef1586))) (q (q (w 0x19f427f8e3911cd 0x2b0e56188a50cda 0x5840b181870201 0x4ac2818bad00d6) (w 0x59c4468ac3103a 0x4067228007001e 0x58c32c804f09f1 0x4ac2818e2b0cfa)) (q (w 0x38fc4524ac3801e 0x37bc33f867d0cda 0x4044678ac3103a 0x27445d8e450a42) (w 0x2b0e121888c8203 0x14d467287e912d5 0x19da672c68307e2 0x38e627f8def8d92)))))) (q (q (q (q (q (w 0x23fc71c8ce511cd 0x2edc65f865711d6 0x23bc2108ac30bc2 0x40604e88bb0202) (w 0xeea561c05709f1 0x1adc2d1862b03d6 0x5d4292851d0d66 0x274007835702f6)) (q (w 0xe5446743578d7e 0x4840db81eb192e 0xe540e381ae8777 0x6bc1f188ce835f) (w 0xeec2d484af1002 0xd4427187850e22 0x5dc2a28121069a 0x153c290888f02f6))) (q (q (w 0x59c1f888f507de 0x22ec1ab86bf001e 0x6be08088e3013a 0xd5e0d78cf311cd) (w 0x138e1f78ded15cd 0x6bc47383570a9e 0x138a0d7c10111c6 0x1b2447343578ab2)) (q (w 0xd5e47f83570a4b 0x19b44528ba51c81 0x6bc47f83570cee 0x40447188bb07de) (w 0x141453f881c835f 0x19b4452874511ce 0x27d4467435787de 0x172c1ab86788e8b)))) (q (q (q (w 0xfc46fe435791c6 0x187c69f488f87da 0x19e4573c65714ff 0xd5e1ab88ff174b) (w 0x2a443f686cb0e89 0xfc41f785591566 0x1d1435e88fe8e8b 0x4041ab88e30e8b)) (q (w 0xd5c29281af1176 0x6be45d8101035e 0x26ec4478ad11149 0x141440e8ddd0efa) (w 0x4a1abc8e70d92 0x16a42908485095a 0x1940a54c978b46 0x34fe2948e2099cb))) (q (q (w 0xd446108c4311fd 0x14840ba88cf04da 0x219470b81e503e2 0x14841dd817682eb) (w 0x167a1ddc1670a9e 0x1e043af83bb1b8a 0x325c0ba881d1b82 0x23d41f786c91a7e)) (q (w 0xd5c473800f07e2 0x22ec080809d11c6 0x19e433588ea82eb 0x34cc2eb43578bd2) (w 0xba403486450c26 0xfbc24c84a51002 0x26543c087a707e6 0x351c51a88fe8777))))) (q (q (q (q (w 0xb9c40088cf03be 0xf8446747a785d2 0x22941a683511596 0x8ec10d821704ee) (w 0x97412f88ff045e 0x23ac47a88651a8e 0x10dc02f87a70bd2 0xb8c3af878b0776)) (q (w 0x26543c2878112be 0x2741f683ef111a 0x23bc45d810111c6 0x5d43a28175035e) (w 0x40645d810111c6 0x5d63398aa10f91 0x5720d7c64b1bb1 0xd361f683f11306))) (q (q (w 0x23ea1ddc3710615 0x23ea3a2c1011c0a 0x1ac44647819c2a 0x265624c85848f4f) (w 0x1daa51ac65f0151 0x14040544c2185de 0x1d6429085230f02 0x2fe470c452391f6)) (q (w 0x40c09588e30ce6 0x1d643d3834c8eb3 0xc40e800f1c2e 0x3c70b815a869b) (w 0xfb44f680cf0eb2 0x20741a6850111c6 0x40447d85230006 0x1d1447388bb013a)))) (q (q (q (w 0x274001881d0f4e 0xe08088fb1176 0x40c0958e1911c5 0x238c1f689ec869b) (w 0xb3c5e645238a02 0xa3c4a783e307ce 0x23fc29f86c7107a 0x148c06789991c42)) (q (w 0x23d4432850111c6 0xa3e44681f1001e 0x26ba1ddc2ef0775 0x58c0b2834d019e) (w 0xfb41f887a7051e 0x267c4a3428f83e2 0x148e2a7834d8752 0x52c3acc7011c4d))) (q (q (w 0x328a3d3c0650f03 0x374440e4bf98a52 0x6b440e4c9791f6 0x325a0d6c83d11f6) (w 0x239c00188cf051e 0x27408088fb0e8a 0xdfc0c840039176 0x4346e1409d83d6)) (q (w 0xa3e0e183cc8203 0x6441ad8745872a 0x1f4c3aa87030202 0x31f445d80030ce6) (w 0x1f2c4dd83ed07e2 0x26ec5fc4c978ce6 0x6b43398c970f96 0x20f20d6c13d0ce2))))))) (q (q (q (q (q (q (w 0x33c06e88a5013a 0x328c269888f0a52 0x27a404ec3ed07e2 0x6b60d688cf0006) (w 0x325e47a88651ab5 0x325c699c99911fd 0x223447786cf05ce 0x7c42f685eb11d6)) (q (w 0x219a64bc50111c6 0x102407c8033031e 0x86c2e285c108d6 0xb8c4014d3f8cde) (w 0x233c6a3c6730fa6 0x207428088e3192e 0x356e45d82ef035a 0xc6ad8d3f1149))) (q (q (w 0x223445d8c971a7a 0x23ac2f588ef0b5a 0x263c0d6881d0bda 0x6b440e8c97119e) (w 0x3e420441ad9176 0x17042e2846b10ce 0x7c40f2866f0436 0x2d7c0a3498f911a)) (q (w 0x2bea5afc3ed07e2 0xe540ca81af06b6 0x7ac0f488cf12aa 0x2d7c06780dd107a) (w 0x22ec0db8003021a 0x170430686030b8a 0x263c40e888d0436 0x267c4f949558cde)))) (q (q (q (w 0x233c47f898f8d06 0x16a42a786cf0d86 0x4c6fa4b5f8b42 0x15cc69988e2992f) (w 0x12b42538c970ae2 0x325e47a85a90b46 0x17042df82250811 0x325c5af84ad0c6e)) (q (w 0x6b445d89550cde 0x18dc2d680a68c6f 0xbf426280cc8c6f 0x167a4aac12701e2) (w 0x18dc7034c978aee 0xae41f346379a7a 0xf4a699c2d304b2 0x4ac06149f993f2))) (q (q (w 0x34f671183208187 0x260a69fc5ad0b89 0x2d7a6adc3ed07e2 0x24a6e1c4ad0a8a) (w 0x64414b84b31c52 0x7940c78dc316be 0x134c29480e9107a 0x20743e589bb1946)) (q (w 0xfb41f88dcd0ce6 0x18dc6ad88a50006 0x149a0c7c8bb035a 0x1ae20d6c5730d1a) (w 0x2b7a31bc485090e 0xe5c1964adf8d06 0x1a0c3df4b5f85de 0x63c33f88fa9947))))) (q (q (q (q (w 0x2b7e56f88fe9ab7 0x63c47d86c91ab5 0x370e26180a89ab7 0x164c47f81431a9d) (w 0x37043c287550d7e 0x13fc47183ef07e2 0x19b433c8505103a 0x26ec5fc888f114a)) (q (w 0xfbc1f88dc10efa 0x141440e84ff11c6 0x33c080819106b6 0x2742698bf9119e) (w 0xc1f68de3107a 0x1df44dd87850e06 0x238c1f783f11b82 0x141440e88bb09fe))) (q (q (w 0xe0c788fb1ab6 0xc2204ec55b09c5 0x26b4355410186d2 0x1af456f88ce8287) (w 0x2eb445285350d96 0x19fc00188e71176 0x140c04e88e2831f 0x63c001809d91ce)) (q (w 0x138e04480ba831f 0x1b2c1f445938962 0x5340db81dd119e 0x22ec4ac80e306b6) (w 0xba43bc86e90e06 0x1d7c21b84a51002 0x63c40e8de10eea 0xc47383ef07da)))) (q (q (q (w 0x186c3df483d911a 0x77434183cd029a 0x1af446788ff072e 0x22943368ad10d96) (w 0x22ec1f983f1107a 0x1de438187550ede 0x239c0c7881d1bc2 0x10d42c7461b8006)) (q (w 0x1b2c46781dd0a6a 0x37844dd878d15a2 0x1d04104825e907b 0x2004174883d114a) (w 0x1ba430d805f00ca 0x20744468de10ef2 0xc47388bb031e 0x23ec0018dd2831f))) (q (q (w 0xbbc4cd4003831e 0x23cc4308ca6831f 0x200610485c28c37 0x191241ec1d70799) (w 0x1c41f548618c4a 0x156c2c4488f80d6 0x23ce21284f49177 0xf324d6c24b0bbd)) (q (w 0x130c27b4adf8396 0xcfc17f8a2c97f3 0x90412d825d067a 0x23d42f588ef111a) (w 0x23ec0968ca78006 0x22326a7c0031756 0xbc1f54d5b911e 0x1994180804d0b8a)))))) (q (q (q (q (q (w 0xc19d833f0cb6 0x3716180833c87d7 0x23bc4468241111e 0xc096888f8bd6) (w 0x223e44780029ba3 0x2eac47d8dd11a9d 0x19cc53d87c89a9f 0x238c53dc3f107de)) (q (w 0x5826e8c8e71a9e 0xfb41f888ed1306 0xf32476cd4f11c6 0xe2c0cf898386d2) (w 0x31f40af43eb87d6 0x1f4c3aa83ea9ba7 0x1f244af84db09be 0xfc46a788e307de))) (q (q (w 0xfc463e43eb91da 0xbe43378d3d07da 0x26ec00183eb114a 0x7c46e943eb8f96) (w 0x1f2c4dd83eb119e 0x19cc6e883ed07e2 0xfac0928d5a87d7 0x96a1f5c00311da)) (q (w 0x2eac47d48ed8482 0x4a46b243eb87d6 0x238c1f8870c98fb 0xc08183ef025a) (w 0x23ec2828e2e9a7b 0x137c3be89bb1a7a 0xfac08183f107de 0x34f6001812d11c6)))) (q (q (q (w 0x23d443287710dcd 0x196c2e24d4f8006 0x9046a78217067a 0x22342d680031a7a) (w 0x19e43178d8e9a7b 0x19ac2828d9d11ce 0x329a6a7c5ad07d6 0x15b426d488f911e)) (q (w 0x1f244af83f107de 0x38c44714ca78ce6 0x19cc3e589bb194e 0x23ec69e88ff07d6) (w 0x233a053c0a71a9e 0x365436588ff078e 0xd5e33583ef06ae 0x29c47d85050139))) (q (q (w 0x108c47f409d87d6 0x19fc5d686cb0d7a 0x1af45d240a787de 0x14d44be88ff07d7) (w 0x23ec2f488ef014e 0x108e04e88eb14f6 0x19f204ec09d1c0d 0x4b45c6497d8cb6)) (q (w 0x2e36281800314f7 0x238c04e8b9f11f5 0x87c2124ba58846 0x13dc27c848b17aa) (w 0xcd4281812d0cb2 0x27447d8b8d0006 0xcd65d2842311c6 0x4b419a897d0679))))) (q (q (q (q (w 0x27447d85030006 0x30f219ac42311c6 0x380447344239322 0x27447d4335866a) (w 0x90419e409d866a 0xc401b8160866b 0x1340278d7892fb 0x2e96332833c971b)) (q (w 0x1492447c88f11f5 0x102a053c67f014e 0x29c471812d12fa 0x17a40018bab013a) (w 0x23aa053cbab11d6 0x22321abc5e906ae 0x2a8c018852591da 0x23bc04e80030816))) (q (q (w 0x238c28288e706ae 0x1492551c0a70a06 0x149600180310072 0xcfc17f82c104ed) (w 0x21941208217067a 0x1704446800311ea 0x14943f3840908d6 0x2a8c3358da50b5a)) (q (w 0x238c473835711de 0x219405385030a0a 0x223c04ec09d0006 0xbe43378320814f) (w 0x4b426f88e286af 0x1f244af80a70206 0xc1f883ef0ce6 0xc8204ec09d11f6)))) (q (w 0x29e337821b01e2 0x332292c5770d65 0x131e263817182e2 0xd5a3f3c22f0bad) (w 0x129c68b48658436 0x447c6c3087a 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1491011),(2,14499438098204019703812),(6,1053962173398220933),(9,1053962173398220935),(11,1053962173398220947),(12,702641815212294172),(40,122607224676495),(60,756695457309204614),(71,544759511306622050728527675525),(75,389300641935207681905832887036390227976196),(78,1253443),(83,8449424035159406223507),(84,999917878962176135),(97,8191327264457945718919),(101,17114800357),(128,1387144422915194916),(153,1121499673456427156),(155,117659959230615),(156,85772108734599),(161,38387453493361538668937248),(184,66196437058138960729112723),(186,69827109330999),(191,30528845325002498646450198),(199,11363464595622852796441),(214,9408852908469007302810),(215,554009278781251606),(216,389329884951174371177439045442866107351058),(217,3800484194429753286738),(263,1315079681447600132),(264,1315106069726666756),(271,1121523314164293729),(275,810742502202318980),(276,1121523314164293758),(277,1026915284316102788),(278,1026919682631049348),(283,1324114368627269638),(293,819750800968704134),(294,1035923583082487942),(295,1035927981531652230),(298,70730683680981960566825122),(306,549492487161815069),(307,14499618255385133416482),(311,9445804942310728138925),(327,1441187619047702553),(338,8634103167071704154212),(347,9408970012502665863330),(349,53199193175658590463164552),(362,8633945523490613641361),(369,3547447),(393,69825498357789),(397,103366241058964),(402,7674606730971398152334),(410,1040432131183288470),(420,124826092160020613624643610),(422,69827109306423),(426,1099002567986733211),(427,1031424932129833108),(433,208913383776285),(456,1441221704109482016),(477,1387138925356883988),(478,139650863194294),(480,1148554810553540824),(483,572010484829044801),(501,17114800359),(506,887298196832829572),(507,896305396087570564),(508,950348591616016516),(509,124804368744580),(514,229254953140301),(516,13691822212),(517,15302434948),(526,1441205211435089968),(529,227057674674241),(530,126457663250566),(531,126458200121478),(535,10330541511881976389654),(540,571992890964967453),(541,15053020595190753755202),(543,923326993851793540),(546,932334193106534532),(549,986377388634980484),(551,119860593524899),(558,703177750449056501326776868884),(563,140753461944496),(576,124825649582289029129879566),(596,77379554490087314904318097),(611,8080475631340185878675),(612,1585336894333091872),(615,240188780772717483831203201044),(625,62871706577752443885592712),(630,633902378359464569542607823026),(648,186923352809492),(650,126035018123768025208995866),(657,122604070314039),(658,9445881521099197128919),(661,193520556793888),(676,15034196124),(678,1747456585514975276),(681,119688342092277903713206338),(713,7563957791726800871560),(725,1819510331262394434),(727,15436906723),(737,129757741613220),(739,9003074083391569952837),(740,30225580658762184805892100),(748,140754200305817),(772,1639370194458083372),(776,130307430383788),(781,2472124941596589654032),(782,1648378493358686254),(790,1144045712428351662),(795,1153061706366836926),(809,1927607717301207090),(826,1157564758922084448),(840,9003029041897000100023),(841,1400652473018236948),(873,14351864145614343290884),(874,1396185707164516377),(875,14352044302795457003554),(876,1441249191900200992),(877,1121515615502409814),(878,14942159955973048942596),(879,15089733908562725355524),(880,7748447747163028619411),(881,1878051626175340564),(882,1720444884831887425),(883,8634116662475879710870),(884,3547445),(885,463921344992690196),(888,15237582613718174720022),(889,3481873),(890,3547409),(894,3449113),(896,3514649),(897,3547417),(899,3416349),(900,463918593932001309),(901,3547421),(902,544983389171138582),(903,3514655),(904,3547423),(906,3219749),(907,3252517),(910,3252519),(912,14352044320389790793794),(913,14942340130748496445506),(914,14610298719827390726178),(915,14905446625006743552034),(916,15089914065743839068194),(919,11252811141231138619396),(922,7674552683927042113669),(923,19647332212727234408218646),(925,2150098842092411620113824656441348),(926,19647332235247982129479712),(928,1387138925356941337),(930,1441187618913443865),(931,1787985133870800962),(932,117268165960611931365933084),(938,3547457),(939,1769970735361318978),(940,2302073),(941,1040437078246555702),(942,50581561843732),(943,3481929),(944,3514697),(945,1837524729771876418),(946,274854729019115366590001463342),(947,14610298737421724516418),(948,3252585),(949,1878068121400131634),(950,1945622115810689074),(952,9408893424920318804130),(953,864795044049420444),(955,169880720998420),(957,131403921899695),(959,100617462079638),(960,544953148775776264),(961,864776894657568821),(963,129202415255684),(964,80273342496803),(968,1099004218328064164),(969,80273342496875),(971,92368775725188),(972,1026900988382969956),(973,864771401797632064),(974,1143994578694602878),(975,3416421),(976,208923115077724),(977,3481957),(978,3121511),(979,544953148775776273),(981,963850593599782998),(990,819735405523927094),(991,1860053722890649650),(992,1035908187637710950),(993,684627416702812184),(994,1008886589873487968),(995,810728206269186100),(998,207266130002012),(999,76775792421428668772040852),(1002,657604719426961424),(1003,1121499673590669445),(1005,136904298635417),(1006,1117012568181407864),(1010,3137877),(1011,13208620918393862373446),(1019,9150409303414520447096),(1024,129757741613093),(1025,1396163717603188786),(1039,1040455772025577641),(1054,11806353092076257116189),(1055,1724912745834758166),(1072,1153061706299728048),(1073,69824827285557),(1074,1031424932129874068),(1075,8449473576404574765204),(1086,1153052361860325581),(1095,1148546563142590671),(1107,68915413343130452315144324),(1117,1585320401323089952),(1118,1031423831812767891),(1128,77077654900915705845399702),(1138,544971293200973856),(1140,1153061708178972848),(1142,1040432130579267720),(1144,983027757818548724375484547076),(1145,69521425955105635693084806),(1147,139653278580805),(1148,139650191073343),(1150,1116972980930379896),(1152,1396163717603188789),(1180,1441187618913443869),(1181,1540287703718486098),(1182,12618036870511105556559),(1183,2892057),(1184,104465887043734),(1185,846776247090577541),(1186,846776247090651269),(1187,210015244501054),(1188,210015244501047),(1189,188022797295638),(1190,1711554782626021444),(1191,9408893426020367302818),(1192,1720444882952806462),(1193,28412966809682178847457288),(1194,968373436022988947),(1195,1540284404713701401),(1196,1387141674270367769),(1197,9002880402216092672153),(1198,9408812373322977894598),(1199,3383639),(1200,3383607),(1201,4685720713594600103944),(1202,1265545583842967574),(1203,18740379584583234373206036),(1204,2287643992258695602198),(1205,210015244525623),(1206,3416445),(1207,3984933619668022165536),(1208,4501491996077509541968),(1209,4501491996077509541920),(1210,4501460470880117825568),(1211,130857387319462),(1212,3210048751039504711705),(1213,1153061708313116883),(1214,972885831676248197),(1215,26297162157915840696205332),(1216,1265563178176757782),(1217,1441187619047645216),(1218,12655038443398636167190),(1219,1540282755446104086),(1220,1396149973036736534),(1221,1396163717401862197),(1222,186923151450132),(1223,572023679438299191),(1224,3383679),(1225,572007736049909820),(1226,1585381974309847132),(1227,188022327394359),(1228,8523538487),(1229,11363464594523139842073),(1230,3137913),(1231,3137657),(1232,12544812889799420968980),(1233,2810197),(1234,3468402264856567775252),(1235,3121473),(1236,2892119),(1237,3137889),(1238,71939609680746072730042502),(1239,188571747647508),(1240,423386198426812436),(1241,77077323035185857238147232),(1242,140204444491992),(1243,3121461),(1244,572002237216727069),(1245,3416405),(1246,2892117),(1247,15200554017583746646048),(1248,1878030185027371028),(1249,3448953),(1250,2891897),(1251,12654903335411828523040),(1252,3579082725450399875092),(1253,1121526064957112516),(1254,29319919527919614859722784),(1255,1860056472475123774),(1256,1589840494832894014),(1257,3514721),(1258,1445708813008863264),(1259,1391648023146627104),(1260,11400380605617169367072),(1261,210015244632158),(1262,3449173),(1263,1720444884026638419),(1264,9003042535651304448173),(1265,572024229395562561),(1266,3407993),(1267,2531449),(1268,2793593),(1269,1585320401457348633),(1270,66526292508692),(1271,210015244632126),(1272,6863004042621361627236),(1273,14093884496543291547703),(1274,1720444882952658999),(1275,3137857),(1276,544971293066657824),(1277,544971293200875552),(1278,1026943868463800416),(1279,549489737577496596),(1280,2629943),(1281,75867068865325044331724948),(1282,70729281728435107755532450),(1283,544964695325704212),(1284,544965795038658580),(1285,1153027620096778400),(1286,1387138925356941332),(1287,1441256888481480736),(1288,1261038134381191188),(1289,2150158270771006118241827568320546),(1290,824256599686299783),(1291,1441187618107924505),(1292,1098981675319402643),(1293,1153027620231151785),(1294,846776247359185044),(1295,100617260548159),(1296,209465488711735),(1297,1103500670391599254),(1298,1148524020133937302),(1299,100617461874751),(1300,134702456684694),(1301,1098981675453816980),(1302,1053947328648847525),(1303,3416373),(1304,18135842874288826065534996),(1305,2793781),(1306,1130525566757953671),(1307,1144037465621381275),(1308,1071983718196240553),(1309,855784546259771542),(1310,208914457526301),(1311,3514709),(1312,6641553030194527731764),(1313,7895931627206777421888),(1314,106114214822024),(1315,1441205211435032624),(1316,11342733448),(1317,3449209),(1318,139653278580857),(1319,3383655),(1320,1720444883154198590),(1321,116010759012502),(1322,1878038432035807252),(1323,1040428282288341127),(1324,1071980420332527792),(1325,9224371956933029240979),(1326,869294245496037512),(1327,1153027620230996128),(1328,7969862734086948462728),(1329,85837312131222542831747084),(1330,1153052358303129765),(1331,9371635123209427206198),(1332,2398355982999265525792),(1333,1860016886029533206),(1334,207266129870908),(1335,169882734526524),(1336,1711434935120134173),(1337,1445673074249875464),(1338,1040449173949046870),(1339,3557179421),(1340,38386789266441003673731110),(1341,9187451444437120901273),(1342,11437553318590417354790),(1343,140204444541154),(1344,3394471154680613601300),(1345,8633945525140149616802),(1346,1585320401457348685),(1347,38385793119740276106379296),(1348,4685887361626233339936),(1349,17181909221),(1350,7969714102104837128325),(1351,9003029041897000100018),(1352,3514711),(1353,3449175),(1354,3137879),(1355,3449143),(1356,3137847),(1357,38387896201690914952200230),(1358,262468376417292007190525165572),(1359,8633927506343123763357),(1360,227057674756151),(1362,572010485164671031),(1363,229256362426428),(1364,4501442454832206544928),(1365,4501442453731889610784),(1366,29319919527907518889558048),(1367,1387141674270367780),(1368,1121496924677243028),(1369,12618144956902162448454),(1370,11806488200064608370720),(1371,549489737913040916),(1372,1396149973036736550),(1373,13825794191),(1374,38387896215219308503482400),(1375,77682671420237203461447816),(1376,2810167),(1377,7969961829224420794503),(1378,208913383972924),(1379,186926976696388),(1380,208915732987996),(1381,11437553318590417379366),(1382,1531277205123276829),(1383,1396185707164639270),(1384,17181909173),(1385,125357211033664),(1386,208915732856892),(1387,572010482681397286),(1388,67076048199709),(1389,1535780805556273184),(1390,77379886400858107520745629),(1391,1441205211435089980),(1392,2398324448454615703560),(1393,117661570228358),(1394,122609909424262),(1395,140204444655847),(1396,4501442438887274446877),(1397,19647332235247982129446932),(1398,4685909894469454970900),(1399,4685765758937125298184),(1400,140753461969069),(1401,73751559406503730701631636),(1402,1400671166997774358),(1403,9445804951108767580364),(1404,1148555905367113890),(1405,4501491978483175751712),(1406,12545173129388817154068),(1407,1724948482110406726),(1408,140753461706861),(1409,3579082729299630407745),(1410,186923755470868),(1411,941322147619110967),(1412,98966515687445),(1413,186923755470930),(1414,3121493),(1415,209463139663892),(1416,73752924623181822558961684),(1417,1711554781552017428),(1418,9445804951108767318188),(1419,1098981675453816996),(1420,14647012050793696116740),(1421,2531609),(1422,125356405727284),(1423,50581897388057),(1424,207264116408380),(1425,1400667318371532822),(1426,130849199235121),(1427,9003029036947587162290),(1428,114857435503259685390876732),(1429,119988322814686348131360772),(1430,864790095776677913),(1431,125356539945014),(1432,1711434934784729157),(1433,1540300898461999129),(1434,125356540370998),(1435,572002236679561236),(1436,633896029395861152452834492561),(1437,1711554782626021396),(1438,3726679202632866930708),(1439,229254348963900),(1440,1261096408027660296),(1441,819740897712480277),(1442,1098977826827509908),(1443,169328347734041),(1444,571987392802848793),(1445,9408893441963420123298),(1446,229254348963860),(1447,92368640614409),(1448,1265564827779727392),(1449,186930197839892),(1450,186922815430676),(1451,864776896871931929),(1452,1720444882952634419),(1453,186922815430681),(1454,2793753),(1455,11437553318590417379350),(1456,1531277205123473476),(1457,1531277205123080212),(1458,9224471039420614762643),(1459,2810165),(1460,1265559329550417942),(1461,1585320401456857117),(1462,633902377769060657947357741201),(1463,1540314091997552710),(1464,3394570222325865824276),(1465,154487558389780),(1466,1396146124410372121),(1467,19647332181193240051105812),(1468,1396151622304055321),(1469,1540300898059345990),(1470,819740900598718518),(1471,1396146124611698710),(1472,1477288985042141192),(1473,1144031961552789599),(1474,1540278906014556182),(1475,19647258394216945212899336),(1476,4685887361626099081248),(1477,229256362557532),(1478,7969961814377993674887),(1479,10330415389651463372805),(1480,117661570228391),(1481,62870636653085369849487502),(1482,1585320400987488288),(1483,14020912655286051184660),(1484,29319919505397767626555414),(1485,1540298698834763846),(1486,76773873955536453938405523),(1487,136905573982361),(1488,1121520016703365301),(1489,1396151622304178214),(1490,124806852034710),(1491,1157564758922084416),(1492,1585320401457348673),(1493,16711983320),(1494,16711876789),(1495,186922479886356),(1496,27807802752459428965023752),(1497,16712106209),(1498,139650863194285),(1499,127008962560166),(1500,3025572288807624163336),(1501,604172774658087570757362294917),(1502,8302007728900404797638),(1503,972895730301067411),(1504,9150553435095270719608),(1505,5172593872878760172897590335242388),(1506,68010194790013415992754316),(1507,8302003222551192674454),(1508,2576140873485644109582156943425570),(1509,423388948346355732),(1510,8633945525139679756445),(1511,27808319261293492832469000),(1512,572004985458630681),(1513,9445746381770938777757),(1514,109413689344135),(1515,98966516015165),(1516,130857387729062),(1517,7969745628951496278151),(1518,1031427680908943508),(1519,9445881507354093748431),(1520,1153027620231045280),(1521,633896029395829624506663829661),(1522,1535794550391144508),(1523,9445746394417134690464),(1524,77379554476576516559077533),(1525,1071983720075149383),(1526,972865490711134341),(1527,16711950552),(1528,9445602264932722991264),(1529,77379886400860857709117600),(1530,1040435979809603759),(1531,1071986468787331248),(1532,999919528296767638),(1533,633896029395852146353091379345),(1534,1148524020133937318),(1535,103366240837765),(1536,102767845067539694981414994),(1537,127008760733831),(1538,1873567272162672702),(1539,1153061708313157822),(1540,124807187701924),(1541,124806717800596),(1542,9445881521095975510191),(1543,572007736049893431),(1544,463921344992960532),(1545,9408852906269715513494),(1546,1153027618216861757),(1547,77379886400858108795830432),(1548,1040432131183132807),(1549,1153027619627049120),(1550,9408852906269715611798),(1551,1031423832416747653),(1552,15385134050509878386741),(1553,77077654900917355112841366),(1554,8301827554674377588872),(1555,4686022481711024578582),(1556,572004986935320598),(1557,1148524020133961878),(1558,9408893446911222489250),(1559,1121520016770474165),(1560,9224471039420614746259),(1561,104465887043719),(1562,186922480082973),(1563,103915929854108),(1564,1153061708312854707),(1565,130857387729094),(1566,210015244443713),(1567,572023677492002848),(1568,819740898450972726),(1569,9445881505702812680354),(1570,972895731106570390),(1571,963869838073323654),(1572,210015244443710),(1573,1396163717603188774),(1574,125356406153268),(1575,140203236155558),(1576,3210012724991399206932),(1577,3210026235790281318420),(1578,66524816007197),(1579,6752319063033396625460),(1580,633902377658542324192136994978),(1581,1071983720075288745),(1582,1148544913941913769),(1583,9445881489758954578080),(1584,1098981675319574661),(1585,1531279404817424409),(1586,3579028675655385718809),(1587,3394507171931082637332),(1588,3394507171931082620936),(1589,436886549196644360),(1590,1130522268155822230),(1591,153933775577107),(1592,14094708658023879335961),(1593,9150454357554480742416),(1594,4685909895569302077472),(1595,572010485097414688),(1596,1396149973036482579),(1597,1396149973036507155),(1598,7969817696441138839687),(1599,1585336894333083680),(1600,38386973864487227930943508),(1601,77078171589914098054824056),(1602,1396161518378606614),(1603,3394480162978171920404),(1604,1720444884026662967),(1605,981897982156210240),(1606,62870636594536924620849285),(1607,14094708658021262041135),(1608,1144034165945630846),(1609,1720444884831944763),(1610,1396149973036711961),(1611,77380661308244735987212496),(1612,193520556703776),(1613,25502244924),(1614,25502244956),(1615,208913383784507),(1616,1720444884831576111),(1617,1860056471669719090),(1618,1720444882952527919),(1620,633902377326338801279115329698),(1621,1396146124343336982),(1622,114859759193963849583009824),(1623,208913383825467),(1624,3088665),(1625,1153061707843240112),(1626,210015244607582),(1627,1441255788969967648),(1628,108312969494662),(1629,175926223003680),(1630,1148555359436914878),(1631,140203236311206),(1632,999917878962077719),(1633,1148548761762906235),(1634,1783486482179801134),(1635,1441187618040840209),(1636,1711554781552189517),(1637,269902968788186869195566759980),(1638,1837529677708247086),(1639,127008761110703),(1640,981902380337037398),(1641,572007734573490208),(1642,208919893893212),(1643,1148548762098712766),(1644,186923151482948),(1645,1265547233580253216),(1646,1860056473280430142),(1647,12987449133546267705376),(1648,1153027620096835647),(1649,170982581739575),(1650,1261025489527685137),(1651,127006881996966),(1652,75264635322568359554629783),(1653,1445738495661514760),(1654,4685909895569302061088),(1655,572010485164507168),(1656,138004683088038),(1657,1148554809681100897),(1658,122408425186410819356295234),(1659,38386973864487227930943513),(1660,9408965499558397796542),(1661,193520556818464),(1662,1053948428160475298),(1663,134153036538019),(1664,9445602263833278390417),(1665,8523395679381877997718),(1666,869294244891959444),(1667,1153027620096704657),(1668,19647332235249081641074710),(1669,8523413684433464918150),(1670,3579091739247663906836),(1671,1860056473280561214),(1672,1932097572764876832),(1673,968389929234120836),(1674,38387896273767753061204000),(1676,1153061709118161071),(1677,140204444647640),(1678,194072325898302),(1679,186922479886361),(1680,544988887534764064),(1681,544988887400448032),(1682,941318849084227616),(1683,1396151622304153622),(1684,1396151622304153625),(1685,11437445232199360462895),(1686,1148518522240229545),(1687,11806208974138261110801),(1688,1585320400517718048),(1689,9445602256685983105184),(1690,855784546461147305),(1691,208923114831932),(1692,9408825884671951388870),(1693,12986944727637142274071),(1695,1099005318040944804),(1696,1711434935858372661),(1697,131407076188294),(1698,14966907031),(1699,544983388030165042),(1700,1153058410180829337),(1701,16711876801),(1702,1585320401456799761),(1704,9002857884217955819673),(1705,1153027619291398207),(1706,7969961814378463568020),(1707,1544804499364626494),(1708,77077765811091768054636706),(1710,1153047412648550576),(1711,1148554810553467073),(1712,92368641204305),(1713,29319919527919614859411478),(1715,31133418946815949248544800),(1716,29319919505392267518197777),(1717,8191327264458147291289),(1718,572008835897081916),(1719,4685909895567288737821),(1720,436900844458475549),(1721,7969714099905478402181),(1722,38386973864487229340254237),(1723,227055460081686),(1725,17114800344),(1726,6198795139783477764230),(1727,633902377769060657948632826016),(1728,188022998622230),(1729,188022797295671),(1730,15436415097),(1731,972865490711117959),(1732,29319919527919613383016470),(1733,1099004218327867565),(1734,756691059329900678),(1735,1121527164602957921),(1736,1099008066954502308),(1737,572013784035156033),(1738,17114800372),(1739,1585320401457348677),(1740,463924094242054204),(1741,5903665252851260727429),(1742,1121526065091354820),(1743,815243902068105350),(1744,1540287703718486038),(1745,77380661335251488599367855),(1746,1121527164602982497),(1747,1153058408838643864),(1748,10810269458237556883522),(1749,633902377769191259588846256290),(1750,85839452097665674579779604),(1751,154487692648470),(1752,604185468453016533304583037105),(1753,188574767759422),(1754,1031423832416821381),(1755,436899197472735254),(1756,14020966698481915109408),(1757,572024231006421054),(1758,69827109437502),(1759,170428463505443),(1760,12617964804669589348377),(1761,999919528296767623),(1762,100616455241875),(1763,2809977),(1764,1396149973036736537),(1765,66526628167748),(1766,66524950208537),(1767,1387144423049437209),(1770,3088695),(1771,2547833),(1773,1387141674270367764),(1775,436886549196644374),(1778,9187491980684071469216),(1779,140204444410009),(1780,4685909874124798509081),(1781,7969754636151019479173),(1783,136905574064344),(1784,12986944727638283100185),(1785,1950076232515371028),(1787,1535760461839351828),(1788,10330415389651731947542),(1789,1441187618577842208),(1791,1531277204183556121),(1792,16711950489),(1793,1153061707239112879),(1796,1153061709118496990),(1797,3579082729299630071830),(1798,3579082729299630284829),(1799,3375225),(1800,9445746397716004733073),(1801,66526292500535),(1805,136904298922177),(1806,8781690634856362746021),(1807,1153061707440578750),(1810,1387141674136125469),(1813,8043649699386536173714),(1814,92919739514929),(1817,1396220891536703513),(1818,19647332212729983992594454),(1819,136904298733721),(1820,136905574064343),(1821,1396185707164639257),(1822,1950128461331210265),(1825,16711876819)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2722622,get4 s2722622 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2722622 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xce2551c987065d 0x2a7c54183870696 0x329e17c831b051a 0x13ec27b84211a25) (w 0x345e2818baa9a27 0x34f610d82fb0639 0x972502c2cf1409 0x1c326a7c23d05a6)) (q (w 0x6fc56d470d8972 0x10ea56dc537159a 0x25ca6adc45f0a1e 0x89a6b2c5350d06) (w 0x16b440f42278072 0x14d43418d149af3 0x36407586de9ba3 0x376629a8b3e9ba7))) (q (q (w 0x258408a89870659 0x6e46fc4ddd92be 0x9c36f8d5a9bc3 0xc2434e830b0d36) (w 0xd401682569bc7 0x1cee39d830a9bdb 0x29c269cc4c31a71 0x1a72538c68306e2)) (q (w 0x7242c64df586de 0x141c0af4df9894a 0x4b428084fa9bfb 0xc2414286a09c0b) (w 0x381e4b68a2f06de 0x257c197804709bd 0x48c3e987c905c6 0x7e40fe81009c2b)))) (q (q (q (w 0x2fb407787889c2f 0x2a444a54e1982be 0x262c09087431c43 0xeb450288509c47) (w 0x7dc2ad8e2310b2 0xf8c1c583e910f2 0x38843294e2786b6 0x7fc0fe84b90ab2)) (q (w 0x4b456b88588ca7 0x1f3a710c1fd03f6 0x275c70b4e298cda 0x38a44ebc85506d2) (w 0x72c1ce8ad710b2 0x1a8c42e81fd03f6 0x202717c0cf0d96 0x1af4441408188c2))) (q (q (w 0x21b2717ce2f08c3 0x38be7178e318d92 0xbc1b48ab110a9 0x4943aa8789079a) (w 0x2b5c37288590fde 0x7f40fd81cb073a 0x388443486830096 0x1b2435e886d1106)) (q (w 0x385a372c6cb10ba 0xe54198873f145e 0x30f42304e2183f6 0x21a470b87331322) (w 0x40c7108859025a 0x1ce2230c6cb10ba 0x344670b85351a22 0xf341ad894310a1))))) (q (q (q (q (w 0xe5419889610e9a 0x4ac09388590f12 0x1b2c42e81fb025a 0x250e23088550206) (w 0xbe43aa8cb70265 0x2b5c61e88590fde 0x21a435e8883073a 0x21740fe81fb1286)) (q (w 0x6dc23088550d96 0x14d46b144619c62 0x250e2ad81cb0972 0x140c282886910da) (w 0x40c372846102ca 0x33c365885d1c5e 0x1b963da861c88c3 0x371c26e899f12a1))) (q (q (w 0x21c23dac56d073a 0x2b5e2f3885110ca 0x52c06781031c51 0xdb45544cb7829a) (w 0x3e460f4e218a76 0x4a409287891c53 0xd4c6184e2f85f2 0x90413b87890b5e)) (q (w 0x21e40fb8213047e 0x2142618c66d05f2 0x1dc41c1831d0426 0x21a425c8c291106) (w 0x3ec3c48c330262 0x19b417c887903ee 0x51a71fc0c10206 0x33c0818cdb99b6)))) (q (q (q (w 0x38fc418836d0386 0x37b2720cc330716 0x2eee19b8bbb051a 0x19a42d786390b85) (w 0x40c375886909d2 0xa341c3834f10ea 0x90433e867904be 0x19b417c8bbb0672)) (q (w 0xdc3eb80cf078a 0x1e2429f802d006a 0x38fc41880c11c82 0x1b24568403590a2) (w 0x1bf402f8cb6870f 0xf34516875104ba 0xce41c5834b0ee2 0xf1417c887903ee))) (q (q (w 0x16bc5b244e986b6 0x8e412087891406 0x219410c84e900ae 0x21b40ee81f710a2) (w 0x19b45a2831f070e 0xd617c80351562 0x972274cca31105 0x30cc02580571b62)) (q (w 0x1f5c18f80c10f12 0x280e33682f910f2 0x2a0c5b2c3b11a69 0xd442e88511406) (w 0xd617c887903ee 0x13fc4418bd110d1 0x43c5e74a038d7e 0x37fc219858e9777)))))) (q (q (q (q (q (w 0x1f7c3f089dd13a6 0x21b435e888315aa 0x14fc33e86791406 0x217441881cf06b6) (w 0x1dfc43c8a83153e 0x280e01a866d03ee 0x2d25e8c21b1861 0x21420c5c0b90316)) (q (w 0x1f5c18f831d17a2 0x25043bf833d1406 0xd633682f9006a 0xf023ebc6bd15a1) (w 0x1f6c4084a038a0a 0x33c4c64bd1806a 0x40c3df87cf0ede 0x14d432984b90d96))) (q (q (w 0x19f433c850310d2 0x204433681ff03fa 0x1f5c4418683006a 0x285201acbd110da) (w 0x15dc70246538262 0x30c611f878897a3 0x2194053833d01f2 0x1e22651c2f91c5e)) (q (w 0x21c265bc129024a 0x179c43a4d358bce 0x86403888ed1bdb 0x21fc6518871196e) (w 0x9046f64e05806a 0x21c417c8e05067a 0x328e01a887f1946 0x86c13b85af164d)))) (q (q (q (w 0x21e40fb83190426 0x21740e184388b5f 0x20441db83ad1106 0x34d221cc38b1946) (w 0x2c9e01a887f0cde 0x17c3398cb10299 0xa3442e825f039e 0x9dc593831d1506)) (q (w 0x3cc41885af0872 0x204443c81f7018a 0x25043bf80cf1946 0xbe419e824110ea) (w 0x31822d7c03510fe 0x10e413b828d164e 0x3ec016883104be 0x21d42d787890432))) (q (q (w 0x1dfc4a0823f0482 0xbe443c81f7067a 0x864016825a8873 0x21743da88828b5f) (w 0xc5c1098db10ee2 0x21a412d825d0632 0x16bc3c481310096 0x21fc43c81f7066e)) (q (w 0xc660608103006a 0x73c593c759028d 0x34d4173885c9a6b 0x3ec016883104be) (w 0xce402b87890432 0x10e408180c10632 0x204401a887f05f2 0x28ea18cc0cf1946))))) (q (q (q (q (w 0x43c3da44398762 0x1c0c06e81468f6b 0x2a7c41886730fa6 0x70c087887903ee) (w 0x328c408803510fe 0x8fc06381349477 0x1dc413b833906b2 0xc6c32a82131846)) (q (w 0x21e40fb8a3b063e 0x220c26c831905f2 0x204401a887f0f6a 0x1ed44418d2d1946) (w 0x204401a887f05f2 0x86412c41359946 0xce409782b30f12 0xbe432982390efe))) (q (q (w 0x86465382588f6b 0x7dc19e812f0f12 0xbe4329831910f2 0x2b5c43a47b58f6a) (w 0x4d443487b50482 0xd618c803510fe 0x250419c80c71861 0x84c13b83ad06b2)) (q (w 0xc7c18d86550432 0xbe443c81f71506 0x2d9401a885d0632 0xd617c803510ba) (w 0x214209ac24517b1 0x7bc05c4035806a 0x277c26e43198966 0x277e5c681628f6b)))) (q (q (q (w 0x21fa51dc6670641 0xe546df4ad78ce6 0x36fa5ecc7d305c6 0x84c12c4c318752) (w 0x329e1c58dbe9947 0x34b61e88a011b7d 0x35225eccbd90ce5 0x153c35c4d358cda)) (q (w 0x36fe54c86a69a93 0x7ec3418a7d072e 0x37b601a885903fa 0xc4702c46b0811) (w 0xf0627f83c09c5f 0x34b42c78b250d31 0x140c40881dd0a6a 0x184c1cb8683175a))) (q (q (w 0x274c39f896d1bda 0x1f5c4418a7d0e86 0x7ec0fe803510b2 0x1f5c71c886c8faf) (w 0x1b0433c47d78cda 0x33c5884b258cda 0x37b636586789a5b 0x1f5c42e8e3f8cda)) (q (w 0x390636686788faf 0x19e2722c1f107cd 0x12e43b54e478d7e 0x1a92724c1ff03fa) (w 0x27ca725c6830ab2 0x1a0c2ac8e490fd2 0x216433c86bd1106 0x1f5c434866d006a))))))) (q (q (q (q (q (q (w 0xe1c4368e3f10ba 0x263629a898c8faf 0x21fc01a8bd910b1 0x34f413b40358fae) (w 0x170411e860d1506 0x19bc2d6821b04b2 0x17b4438885105ce 0x1f5c43f887903ee)) (q (w 0x163a01ac03510ba 0x8f467349f3894a 0x339e090832e97b3 0x3936362861f1629) (w 0x393e33783771a79 0x21fa728c1cd0299 0xd443a87d70bd6 0x2a0c4a78be0806b))) (q (q (w 0x297a3ebcd7f1836 0x12345714be18766 0x1ac0ad4d7f8bbe 0xc043c44e538252) (w 0x394c0ad833d00e2 0x156c6b44e558482 0x32dc39a87f50392 0x123c2418e550206)) (q (w 0x1364206842715c6 0x385c42a47359ca6 0x17ac43a4cb7806a 0x31646ac88e89ad3) (w 0x22ee0e288ba9ab3 0x217461686c51ab1 0x32dc43a885110e2 0x21e40fb85eb0bda)))) (q (q (q (w 0xecc62488829ab3 0xc4c4184e538716 0x21540f881e310da 0x7142c64e57806a) (w 0x21d453f88829cb3 0x1dbc3df85e90d06 0x195c33588711616 0x12e40ff81fd0cf2)) (q (w 0x7ec6734e5b8a6a 0x389c4364ce783fa 0x21744188e3703c6 0xc2470b80e908c2) (w 0x21540fc81fd061a 0x339c39f8a2f006a 0x339c4b087c915ae 0x339e17f833888c3))) (q (q (w 0x394c44186c507c5 0x1f2472489910d06 0x20c40f186730f96 0xc2442e80e906b6) (w 0x7e40fe8cb7061a 0x118442c803510aa 0x14fc5404e2793ce 0x7e40fe837101d2)) (q (w 0x2a02724c03510aa 0xd442a81f903fa 0x21b43658e5a9503 0x394e713887f1c6e) (w 0x19fc2828e5b10d9 0x13a272dce2710fe 0x14d4585876f0d7a 0x12e471881ff03fa))))) (q (q (q (q (w 0x13a672d8e2710fe 0x273443a840d1af1 0x12e40db855b1b32 0x14d442884e910e2) (w 0x21641b4850510da 0x2174713887f08c2 0x38c601a88551ca6 0x35e443a855b1b31)) (q (w 0x33c4288e310e6a 0x21b441885351502 0x21541b485051c92 0x21c4729885d006a) (w 0x21fc230885909d2 0x21c4335867d1c4e 0x1186713887f09d2 0x134429a8e4710d9))) (q (q (w 0x38c25c8739147e 0x2d1c335803510aa 0x13a6408803510aa 0xd442a8733168d) (w 0x1a0c27488828e6b 0x7fc0fe87350f7e 0x13a623088110972 0x1e8c18786950b79)) (q (w 0x1dbc3ba86e90f7e 0x7e40fe84d30ef2 0x100401a885503fe 0x38c25c84e910e2) (w 0x1184408803510aa 0x21fc4f38b4689d3 0x2154230881109d2 0x7f45034461806a)))) (q (q (q (w 0x13a601a885503f2 0xc2234ac35b07c1 0x12142d4473593ce 0x2a061ce83cc940f) (w 0x275a519ca3309a1 0x344443649d7806a 0xe2c35b854f0aee 0x1954230886913ae)) (q (w 0x19fa688c03510aa 0x11844348d9989fe 0x21b40e58d109c4f 0x21b2688c6bd1c4e) (w 0x1f8c56a85351b32 0x11844348e170dd2 0x220c01a885506d2 0x9042124e179a22))) (q (q (w 0x1ba465b4e278916 0x14d4718c69d0fc6 0x1a0c70b86c910da 0x21541b48d111106) (w 0x1a0c7184d11806a 0x1af444183690a6a 0x38e4436803510aa 0x19e4688846110d2)) (q (w 0x12644e44d119a22 0x180c1f48647036e 0x1e8c18785bd06b6 0x2c143bc87750dd2) (w 0x204429a840101c6 0x13fc281887110da 0xb9c33c867f0cd6 0x21540ff81f903fa)))))) (q (q (q (q (q (w 0x1b2c2308869006a 0x7fe4288d1110ba 0x5923bac5350eb9 0x7fc56b47a380e2) (w 0x2b5e51787cb10e3 0x40c096832f10b1 0x118443481fd03f6 0x102270bcdd71a23)) (q (w 0x17c5a04e318072 0x7bc25985a69683 0x32de4f38cb69c8f 0x57a729c1ff10fe) (w 0x11844348d110a02 0x21541b8883103d6 0x2d1c4084d11806a 0xc24729885d1a22))) (q (q (w 0xd442a81fd03f2 0x394c505885c9a23 0x158467089469cb7 0x394c42e885105ce) (w 0xc241ad87c91322 0x2154688886d03f2 0xb8c37481fd006a 0x396c4284ce18fa6)) (q (w 0x13a40678ce09a23 0x33860ff887f10e2 0x1ba4184835b1a21 0x7e40fe86730fa6) (w 0xd442a81ff10fe 0x20c41b887349a23 0x7e40fe8d1103c6 0xd442a81ff10fe)))) (q (q (q (w 0x35a2688ce5310ba 0x338444186b50c3e 0x2dd26b4c1ff10fe 0x7ec1d988591bae) (w 0x396e0ff887f03fa 0x1f4c37486950611 0x21fc0fc81fd0ce6 0x33f401a885503fe)) (q (w 0x204472d8d690d1e 0x7dc67088831a22 0x7de729885d10f2 0x21fa34ac35b07d1) (w 0x217243cc1ff1c2e 0x356443f4cb7996e 0x1ba45a34ce183fe 0x21545a3c8710fa6))) (q (q (w 0x329c1ef4d11806a 0x214472a82e710b2 0x7fc43f85eb10ea 0xb8c374830906b6) (w 0x13a433980cf0fa6 0x7e40fe86a30da2 0xd442a81ff10fe 0x7e60fb881110f2)) (q (w 0x1b464418ad719c1 0x32da43ac1b703f2 0x7840fc88830d8a 0x21d42c784a50fea) (w 0x14d440881ff10fe 0x7dc724883110da 0x1e3c525887083ef 0x3444408850103ee))))) (q (q (q (q (w 0x20c20fbc46110d2 0x58c5c68e191c92 0x21a409681f71cae 0x2d1c40841f988c2) (w 0xd601a885503f2 0xd442c89611861 0xd60ff887f1c1e 0x7e60ff8e0f10fd)) (q (w 0xc0427b8e270679 0x1c43c484c5177e 0x29f442c8161171a 0x7ec43c81f912c2) (w 0x7dc230886903fa 0x275a0fbc03510ba 0x7dc408839d0386 0x13a401a885d019e))) (q (q (w 0xd636881ff10fe 0x21420fbcdd71745 0x27440e4035806a 0x7e61f985aa813b) (w 0x1d8a0fdc3f30e8d 0xfcc3ab41fd87e6 0xfce3618bde83ff 0x356a230cdcd0139)) (q (w 0x19bc69e44e98be6 0x101629e84048b57 0x223a368c1c7198d 0x75c57447478892) (w 0x1d8e36287d68eaf 0x33da3c4c1d118c9 0xbf4053478f83a2 0x1f5e1dc8da2814f)))) (q (q (q (w 0xc323fac53d1991 0x1b0c708430d841a 0x207608a8bca9023 0x20c64b0895f1545) (w 0x1baa428cdaf028d 0x2c345d74855822a 0x216632586510d3a 0xd4166861b0e5d)) (q (w 0x1cbe08a81488c37 0x391a152c9210549 0x137242ec5770a02 0x8fc12d48698212) (w 0x122c51b486d80d6 0x137a438c4f909ee 0x130c27e48758826 0x14f459884cc90f3))) (q (q (w 0x3b243fc96d1376 0x3b601a86d30dee 0x57a37bc0f91ae5 0x96a441c12701e2) (w 0x15845c1488f80ae 0x28de29d896e93af 0x138256bc5eb1251 0x17b448849a99352)) (q (w 0x244a598c91915d3 0x7243f94b478bd6 0x196c19a4b83837e 0x281e50385a2971b) (w 0x45408d812301d9 0x12b42a285a4977f 0x29b6536867297bf 0x34ba618c36b0d39)))))))) (q (q (q (q (q (q (q (w 0x13c27d4c6583b2 0x15b43da4ca78096 0x159426e4cb7821e 0x6bc3534cc7821e) (w 0x33863aa83ca9993 0x43c67bc1c30295 0x163422a85889a23 0x25e01a809688ab)) (q (w 0x1b4a5e4c0351791 0xd400246d3806a 0x2a7601a8a9c800b 0x2c6236fc0350dbd) (w 0xd436e4b19806a 0x1c9e01a87268dbb 0x1c92394c0350e51 0xd436b4725806a))) (q (q (w 0x99e01a82668daf 0x284a478c03511e1 0xd45954a13806a 0x1cee01a873a9657) (w 0x374a697c0351bc5 0x126c5094035806a 0xa3e1ce828e9a7b 0x9726acc36915a9)) (q (w 0x23f26adc06b047e 0x8da6b4c0ef01ea 0x251a6b9c6dd0e3e 0x1c9a6d1c39d0ac2) (w 0x1c4c1084daf8dba 0x37361ce89468e27 0x316a6e9c9770679 0x1cc12b4de38b5a)))) (q (q (q (w 0x385e11782569c23 0x190270cc0350875 0x1d541e64e278c5a 0xe746d18e478fde) (w 0xa2c3204da38396 0x1c140d84e49852a 0x6c636e8b190e4e 0x5c00680130f89)) (q (w 0x1b7c21d4e53922e 0x395e0eb8b6a9cab 0xf925e9cbcd17a5 0x262c40c4e5b83ce) (w 0x2ae272ec38b0766 0x8cc30b83a71b7e 0x131409784f69b7f 0x97401782589cbf))) (q (q (w 0x7c428085a89cc3 0x2b643258a769cc7 0x95610182549ccb 0x4b419d4e678bc6) (w 0x9c2e44e698cce 0x10922e4c3090616 0xf92735c4830c3e 0x170a736c2990522)) (q (w 0x103c26d42238446 0x10842f04e6f8ad2 0x2f40764e718486 0x3b6153861c817b) (w 0x28bc29f80e9172d 0x280449c4b9792da 0x39ce1ca832d1403 0x395273ac3671c49))))) (q (q (q (q (w 0xdc0b24e7787fe 0x2ea273cc4090062 0x4541964e7b8a6a 0x43c26e4e7d85de) (w 0x26ec57e4e7f8ada 0x2bf63e987cb0dd2 0x1702740c2e71135 0x17ec22185bf1c62)) (q (w 0x8bc2ef4e318bfe 0x3a160968b8c9d07 0x2b8a743c3711095 0x10342f14e89809e) (w 0x17fc2fe8e1c9d17 0x177c02d85dc9c3b 0x3a3e2ff85fd1d1b 0xc7c33480c50f0d))) (q (q (w 0x31862ff860118c2 0x226a748c0f71055 0x4b419e4e938482 0x3a5e5e486a69d2b) (w 0x2f2274cc1c10299 0x3a6e35389470ace 0x38c274ec0e30291 0x15fc35d4e318cd6)) (q (w 0x3a8601583109d3f 0x177a751c6cd1b31 0x3a4e2fe85ff1d26 0x3a962ff85fd0bb9) (w 0x2dba753c11509c1 0x37025b7c341081a 0x16fa754c32f0ca2 0x56a113c5c1044e)))) (q (q (q (w 0x4a45714eab81ea 0x2f6e02b8bda9d5b 0x39524d6c4211359 0x27c42e04eaf88f2) (w 0x17ec13a82731242 0x17f462d42758bfe 0x72c4fd49f18bfe 0x27c4464839718b7)) (q (w 0x17f46c78931126a 0x237448b82c50bfe 0xcaa758c89b1d02 0x1f24171899116b2) (w 0x3ad63398eb38fa6 0x22cc18d8e911095 0x2ae41ad81d703ba 0x1d5417183cb07a2))) (q (q (w 0xe2c11786730fa6 0x3ac435d8e1d0bbe 0x363c49889f11192 0x17fc2fe8601122e) (w 0x226c74088dd058a 0x3ec07987869c3b 0xd6c1b6831b1096 0x180435d838b0796)) (q (w 0x3a0446e82c50bfa 0x94644d82510486 0x3acc1e8819f0661 0x8bc1288935072e) (w 0x1d5474088dd058a 0x3702128c7d305c6 0x1f4c1718115190a 0x177a748c7c912be)))))) (q (q (q (q (q (w 0x9462ff85fd04a2 0xb14758c3690795 0x3ade3aa8e8111ba 0xe2c1cb86bb1269) (w 0x22ca75cc5fd0c02 0x19cc12887d31d6e 0x94674088dd1d72 0x2fbc75bc4ff15c5)) (q (w 0x9444988e8f0bba 0x38742ff84490bfa 0xe740e183d084a3 0x294e52984f69c3b) (w 0x94475cc9f11191 0x16c2ef42519136 0x316a75dc5ff0bfa 0xb142bb8917072a))) (q (q (w 0x316e74088dd04a2 0x316c49a83971d69 0x9442a78e8111ba 0x17f42ff85df045e) (w 0x1a0c1778a9a98b7 0x19f41cb866d1166 0x8bc62d89310452 0x23742ff85fd0bbe)) (q (w 0x944275854f1d02 0x112475d8ae31d72 0x2372114cea51136 0x1aea128ce8106d2) (w 0x316e2fe86010aee 0x245c62d839d1269 0xf2c1e9838b0396 0x1f4c3aa82c504a2)))) (q (q (q (w 0x94674088dd0ce6 0x316e740839d11b9 0x316c49a86c30d69 0x3ac42fe86010716) (w 0x19cc3e98755058a 0x1072758ce8111ba 0x19cc3e98755058a 0x3ac448b8e8111ba)) (q (w 0x316c74f8934883b 0x944758841d0716 0x113422485fd0c02 0x107617c833884a3) (w 0x9d6490866f04e9 0x9d2226c1c313f5 0x24a412888b30bce 0x180429242518452))) (q (q (w 0x17a449445258bfa 0x24c471889210452 0x1b2448b422984a2 0x180601a84e884a3) (w 0x316e038821904b5 0x226a718c535163d 0x3bc3c342298452 0x1a1429786989d03)) (q (w 0x2b0e02d8ac29d3f 0x1eea758c54f1b99 0x16c2124eb58e52 0x3aee1b489f89d73) (w 0x2e8a75ec2751135 0x9425d1c74d12c2 0x1a0c34d4ebf9c62 0x17f4114863e9d83))))) (q (q (q (q (w 0x3b163658ec38bf6 0x2372763c6bd1d85 0x17fc6c789291b26 0x2e7c48585fd1d8a) (w 0x3b2676389350cda 0x2374765c3691b45 0x22cc76389351d8a 0x3b2676182511d92)) (q (w 0x177c464822f1595 0x3b362ff85fd13e2 0x3a5a767c95f10e9 0x30cc6304e9798ee) (w 0xe2c1cb88c905f2 0x2b546dc835b1d2e 0x1d544b684051322 0x163c3ca878d0f16))) (q (q (w 0x24a466986410932 0x17f46c781dd0a6a 0x8a447a85ff0bf6 0x3b244158ec511ba) (w 0x94476389350d06 0x3b0a128cebd1d86 0x2374764882b1d7e 0x94612888b31d8a)) (q (w 0x9443368ebf1165 0x20ac76288dd1d86 0x38c52a42519d92 0x334e1ce86aa98c3) (w 0x20fa4eac9d507a5 0x4544fa8985130e 0x2c34585483f872e 0x15421249858d32)))) (q (q (q (w 0x3a5e20084d2961b 0x3b0a6a4cd490b19 0x17b413a4ebf8d8a 0x3a9a13ac2511262) (w 0x8243a04ea78ab2 0x1c92762c5fb0b86 0x2cac504830b0506 0x23d42f880630282)) (q (w 0x50617782511262 0x17b41fe8ec51241 0xe9c1d08141086e 0x177c1178ab9065e) (w 0x17f413a88b305de 0x1ba417184990bfe 0x19cc3e887610fa6 0x26b420682511262))) (q (q (w 0x3a942068ea71216 0x8a432085ff04e6 0x257c19385fb0bfa 0x3afc49a86730f92) (w 0x51a0a0c2511262 0x50456b4273820e 0x2b5a0a0c2511262 0x9d612889311d26)) (q (w 0x1b3c48b81411192 0xbc4184414191ba 0x157430a86a4886f 0x20ac0a08ec28be3) (w 0x9442f589308283 0x1f4c1718b788ec3 0x177c464822f0ce6 0x24c42ff85fd13e2))))))) (q (q (q (q (q (q (w 0x1d84494889b04a2 0x29520a0c82b0282 0xa3a415c0e30802 0x14bc66c48f586d2) (w 0x1b5c3d649ad8802 0x184002872c93e3 0x1ca2396c2cd00c6 0x44c36f4ad78556)) (q (w 0x1645714cd98212 0x3a961fe89ec9d27 0x20724c1c1dd1305 0x163a40ec53501c6) (w 0xfc75445338a66 0x1c6a020c1150082 0xe2c1e64ea784ce 0x3a9e75382369d7f))) (q (q (w 0x3122761c4b910fd 0x108c3e44ec58716 0x3b1e11783308847 0x190a764c38b1315) (w 0x17b475e4ed18966 0x2fda75ec2511262 0x245c11485fb0bfa 0x24a46eb8ecc97ef)) (q (w 0x944498889b0ec2 0x2fdc46e8ebd1166 0x112426c8ae297ef 0x24a42ff85dd1d1e) (w 0x14923b0c5fd0ec2 0x24d43b0890b0d86 0x284a292c91717ee 0x1c4755491788f6)))) (q (q (q (w 0x2fde2948190926b 0x4846ebc9871005 0xb8c747c95f0ab6 0x1022766c7d30f92) (w 0x3d47404ed38062 0x19445664e818282 0x3ac58c4ed59cea 0x17ac2ef89289daf)) (q (w 0x3af44598ab9045e 0x19cc3e982e3072a 0x17fc2fe82751192 0x282213ac2511262) (w 0x356c12f88c90412 0x8a40678e8100d6 0x17fe0a082511262 0x56c03984b50c81))) (q (q (w 0x78c75e88b30bfe 0x17ec22484430bfa 0x226c29285830452 0x3a43ae44438282) (w 0x14dc75e88b31d0e 0x9d446e84431096 0x17b449042758a4a 0x1e1c038825f043a)) (q (w 0x242c09581271136 0x24c411482750ec2 0x1e620a0c14104a2 0x276a114c0fb01e6) (w 0x9462b484db08fa 0x1a6a13ac0f30199 0x151464544438c0e 0xe2c6de44498a86))))) (q (q (q (q (w 0x17ee25c8e968a4b 0x1a6a2fec55b1125 0xe5c35345ff8d0e 0x137c21581488ec3) (w 0xc423c3c4b909a6 0x110a425c3650416 0xd7c2ff444386d6 0x100c2078e548bff)) (q (w 0x22ce12485e09137 0xeb41d8820304ed 0x23260a0833b067a 0x23762fc85f70f7d) (w 0x324a485c5f31591 0x1a2421d468b8d16 0x24860df8b6a8d13 0x7e2494c61f1875))) (q (q (w 0x14bc3b349318e46 0xd8421b4c8b8a7a 0xe3c1cc8724886f 0x324e3258698871f) (w 0x2b72490c9d31241 0x221442788cd03c6 0x226a6adc141105e 0xd244dc3ff082a)) (q (w 0x226c21d84df023e 0x226e06c84b907fe 0xce2740c11f09bd 0x1ad2743c2050406) (w 0x187c2ef4e978c3e 0x1ada76cc5ad1d7b 0x10547404edb8766 0x31e608d8c789d03)))) (q (q (q (w 0x5040f88bc307c5 0x3b762d685be9787 0x9da4a7c141129d 0x50437342778282) (w 0x2c560a08b148dcf 0x2a0a54fc141153d 0x5045e64a838282 0x2bde0a08af6979b)) (q (w 0x305a5f1c14117c5 0x5045164c178282 0x1dc60a08770945b 0x308a5f9c14117e5) (w 0x50459c4c238282 0x23460a088d09673 0x2fea006c1410019 0x5045b64bfb8282))) (q (q (w 0xb560a082d496db 0x5a009c1410025 0x5045a540178282 0x33f60a08cfc9697) (w 0x30b23b1c1410ec5 0x50456e4c2d8282 0x36ae0a08daa95bb 0x28126d8c1411b61)) (q (w 0x5047264a058282 0x2f4e0a08bd29c9b 0x952733c1411ccd 0x3b6443b41418282) (w 0x9561018873110a 0x3b7e0f181f11085 0x1f1a60bc6cf182d 0x19bc4ad4ee1801a)))))) (q (q (q (q (q (w 0x3b8e1c9872692b7 0x1ef23a4c6d70e91 0x1f02772c00d002e 0x3b9e00680170026) (w 0x3ba61bf81eb1415 0x3852775c9bb1615 0xdf44a74eed85de 0x3bc61f383e91ddf)) (q (w 0xb64541894f07c5 0x21d2778cef1059e 0x180c47449a39346 0x3b860098ee09de7) (w 0xb644a74ef5802e 0x170277bc3e307d2 0x93a77cc2170c1a 0x18342e14efb80d6))) (q (q (w 0x2a0a77fc2171dfb 0x1aca699c21b1a66 0xc8454f86610c4e 0x86c3378bdd10ce) (w 0x3400b87969e03 0x253c50283e69e07 0xf8c1d68a049e0b 0x38c40c4f0787d2)) (q (w 0xda43504f099142 0x3c3632583089e17 0xf2a787c61f15ed 0x3c4618485c904f6) (w 0x20d2789cb0b1049 0x38c4554f1586da 0x3c3434e4f179046 0x3c6e20a84de9e33)))) (q (q (q (w 0x3c7610282010641 0x2c2440780e9102d 0x3c8607188249e3f 0x178278dc1231e35) (w 0x34fa791c3390cca 0x3c9e3378f258436 0x2872794c6c71de1 0xee61dc8771153e)) (q (w 0x3bdc1bc83811e09 0x3d43e243798d8e 0xb7413b4a1d81de 0x4543c34f0585a6) (w 0x3cb60878de09e57 0x2c5a1bcc1eb06f1 0x1aca797c66f0436 0x2d0c40c4f31891a))) (q (q (w 0x3cc07d87c29687 0x1a1428a4f33901e 0x3cd6150832a8a2b 0x283a50ac2f91429) (w 0x82c1844a0f858a 0xc0419a420b86ca 0x3ce664584cc9e6f 0x3b92781c0131e05)) (q (w 0xeb413b4ee58026 0x3cf617c83349e77 0x3cfe19a8665103d 0x3d0617783690615) (w 0x10ea7a1c2a9046d 0x31fc22a8cd908ee 0x156409f80e10b1a 0x257c7954cd987de))))) (q (q (q (q (w 0x1f2c3e487031376 0x1b3c7744f2b8fa6 0x3cee1d88f3a9dd3 0x39da7a2c06b04ad) (w 0x38436f4e778806 0x1b3c56e4f4781a6 0x3d2e65083ca9e93 0x3ac7a6cb191915)) (q (w 0x134c2668f4f81b2 0x81419a88769ea3 0x1c7638e87669ea7 0x2f327aac2830421) (w 0x3c1e7838be3059e 0xdc45f24f5783c6 0x22025f2cc350a7e 0x3d6610088571562))) (q (q (w 0x20b26bfcd7f0bc1 0x17827adc84d01ba 0x14140af4f5d97aa 0xa343b84f5f83ca) (w 0x30a27b0c33904ae 0x12e46144f638206 0x252c66c84da9ecb 0x336625c8a9113a6)) (q (w 0x22ba7b3ceeb0f19 0x72c6b14f6987d6 0x3db614387489ed7 0x30a27b7cb651505) (w 0x4a407e4f71821e 0xce27b9c0c1000e 0x36cc4a54ec59d8a 0xbe47b74db38ada)))) (q (q (q (w 0x3dd61698e609edf 0x9dc16e8e8904b9 0x25dc40f82c1091a 0xcf417f8665067e) (w 0x2bfe57f8c3c9eef 0x1f727bcc6230bbd 0x26644654f7b8a86 0x3704217858e9efb)) (q (w 0x27ca217c11503ba 0x4846c049f383be 0x3dae2ad8f6a9b03 0xb9c6544f7f8242) (w 0x12cc2d44ca98d8a 0x3e0e03588fc9f03 0x268e25c89a31615 0x1e1a7c2c1c51ac5))) (q (q (w 0x4844a147879522 0x3e1e032880a9287 0x3daa7c4c1e707bd 0x38142e04f8b8206) (w 0x3dc54f831a9f1b 0x3e4630985de9f1f 0x19e455f8e2f0b81 0x86c33685ad1e4a)) (q (w 0x170401b8e04957f 0x84c13b4e058b8a 0x38be18f831b05f6 0x14d45b84f25953e) (w 0x2364360892c9f27 0x35fc003822c9f2b 0x195c12d825d0516 0x150c2a280168517))))))))) (q (q (q (q (q (q (q (q (w 0x229e453825c9f2f 0x1a9a7c2c55b1f09 0x7c2694f998556 0xfc6b94f9b8292) (w 0x30be2828c2e9f3b 0x3dea7cfc1eb1e0d 0x15e43ee4f7b8a8a 0x30247024fa18ae6)) (q (w 0x3e5c7704fa397ba 0x5047bc4ee18a86 0x9047bb4f9784ee 0x3d2e1cd8f4a9f4b) (w 0x5227d3c1c3028d 0x3eae0898fa980c2 0x1c227d6c6130bc5 0x18a45714faf837a))) (q (q (w 0x3ece4c3830a9f63 0x3ed63aa86e91e21 0x39ea7dbc2411afd 0x156c5d44fb98ab6) (w 0x2c0e2098b029753 0x6ca7ddcbd507ed 0xac412741b38972 0x3efe1ca8e229f7b)) (q (w 0x3f0629e852f1425 0x20ba4f8c9f10c11 0x3a047a84fc39332 0x15944dd8a911136) (w 0x388c39f87430ad6 0x12e462983951316 0x24da2b2c8fb06d2 0x2c641c7489b9d96)))) (q (q (q (w 0x388e2468e8898a7 0x26f626889bd0b09 0x2dc27a8c4ad0b51 0x2b044014fc5822a) (w 0x300c1454803932e 0x19e432b82411f6e 0xe544b4428b9516 0x1e345d449978386)) (q (w 0x3bda7e3cdd91583 0xfac4664fc9979a 0x2f341f44fcb918a 0x78c7e44fcd83c6) (w 0xed416783e69f93 0x80c12c4fc99f92 0x39841164fcf8402 0x1dec253862c9fa3))) (q (q (w 0x2d22316c63f0c8e 0x14fc6084fd3836e 0x3f260f18fc89823 0x395240ec55b1039) (w 0x3eb220bc419082e 0x2b6c4264419881a 0x3b8e1c68ee29cab 0x169a0dac16d0369)) (q (w 0x1be40a34fad8a0a 0x3e9e0878fa69fab 0x3efa7ebc55b1275 0x3a44274fbf8a9e) (w 0x3f6e0e485869fb3 0x3f7624584830b49 0xcf27b3cf670b09 0xfb473b4fdf8182))))) (q (q (q (q (w 0x15b40dc88509cef 0x15c2f04851821e 0x2924502825c9fc3 0x18ae31585de9493) (w 0x360a7f1cdc71295 0x2d4a7f2c4d913ae 0x4547f14b53819e 0x3f9e1738fce9fc7)) (q (w 0x3d563a08f5512b1 0xc427f4cc211161 0x86c7d14feb9636 0x9dc0a0862a9f47) (w 0x19540b985268c57 0x27dc5ac4fed8cb2 0x3fc60e788429fdf 0x2baa73ac2ef1ce9))) (q (q (w 0x15ec43c4fef9fde 0x38a617c8e2890f3 0x21727f9c66b0ced 0xfc454e485d8d86) (w 0x36c61ea8db0953b 0x2f2663c4bf198d 0x7ac7a440bd813a 0x2f863628be09e93)) (q (w 0x38ba792cf1d1e49 0x14fc42c4cff99fe 0x2f0e3638bc290b3 0x265a20bc3ef082d) (w 0x19bc7d14997821a 0x2e5e1b88b969c5f 0x3e12428c0dd10a1 0x7840b24f85821e)))) (q (q (q (w 0x3fd673b84d29f47 0x5327fbc4090b85 0x3a4a7fcc1d900ca 0x378c6bc8fa5091a) (w 0x3fee0e1882c9d27 0x24ac7fec5e91245 0x40060e781469fff 0xf32535ca6b0df1)) (q (w 0xb1470b4fef9fde 0x400e06e88349c2f 0x40160eb81dd101d 0x2052803c2b91db1) (w 0x3a441c5003a006 0x402e7ec88b6a013 0x1d32613c10f184d 0x17a4456500d9bba))) (q (q (w 0x40462f68894a01f 0x10226c1cdc71b05 0x8bc6254dc788c6 0x4056332833aa027) (w 0x18aa80bc3971111 0x24b280ccf0504de 0x244a80dc9250bce 0xe2c35549fd93fa)) (q (w 0x178c33286130682 0x137420681030bc2 0x15644af89911566 0x407e0818fa4a03b) (w 0x3c92658ccb1028d 0x1c0c217502181ee 0x274c3e4895f0fa6 0x10be25c86730fa2)))))) (q (q (q (q (q (w 0x408e41285e7104d 0x2aca766cecd0ce5 0x1c0c4af814d0856 0x19cc4f687d30f92) (w 0x2472215c4b903ba 0x2212559c5ed0bd6 0x3af610182071d7a 0x188c6a78e891ccd)) (q (w 0xbfc315427184e2 0x9043b883390cca 0x351e1778d468c57 0x13040848981028d) (w 0xc44106873a8213 0x24fc0a3473b9096 0x260631186449097 0x399e10282030679))) (q (q (w 0xd0216ac2d5016d 0x3d4c7bb502585da 0x207a7a9c2410b96 0x9da7bbcfb700b2) (w 0x3e9c46f50278566 0x3fbe1ce8feea053 0x184c2f1897716dd 0x19244a886a50716)) (q (w 0x26444af8559203a 0xfec1fb881e96df 0x40ae178830aa03b 0xe2c2f286650671) (w 0x1ed44a8840d0c26 0x257c4c884dd09c2 0x184c5f584da8bcb 0x3a425f5c6ab12a2)))) (q (q (q (w 0x332433986131d16 0x258476381151322 0x23741334cc9822a 0x8dc6b9871b0982) (w 0x740208283068a 0xcbc3978ddb0552 0x1c0c374895f1cfa 0x19cc3e987c905c6)) (q (w 0xc9c00182ef1412 0x11c270401d822a 0x136a020c123065e 0x3312023c3ef07e2) (w 0x13843da88f108fa 0x18420a89528507 0xab44a841138226 0x264414187b509ba))) (q (q (w 0x764672428392be 0x1cbe52d801687df 0x15fe21e84410afd 0x158c25fc4bf09b9) (w 0x2c6408f88f094b7 0x3a2e0928f36998b 0x3332763c0711f05 0x3cec3734ccd8e52)) (q (w 0x171e30185c69e6f 0x3e0e0a38b1b1bb5 0x1be4517895f1f65 0x36827d9c1470df6) (w 0x2022816c95f0242 0x2bd44c5502f894a 0xc7257ac3a90242 0x258474750318426))))) (q (q (q (q (w 0x9a413683c29d1f 0x3fae7f5814ca067 0x3f5281ac4a50ff9 0x15cc70448319062) (w 0x40de08a8f829fab 0x36ba57ac56d15e9 0x1a4c73e503985ea 0x40ee174825c8d27)) (q (w 0x3a3e747878b1751 0x331281ec1bf109d 0x24ca662c8f10232 0xab430e4cb5996a) (w 0x6dc1f346a58d4a 0x37c06886dea07f 0x410e2f688d6a083 0x2362822c5ed1089))) (q (q (w 0x17ac49650478bd6 0x412e2f588aea093 0x339a826c5eb104d 0x21d2827ca49075a) (w 0x13044344c85990a 0x17745c885de8983 0x2e461cb8cc890d3 0x1072664ccdd0f91)) (q (w 0x17b4439441d8482 0x414e03587c4a0a3 0x415616686d70e55 0x77e0eb81df0fe5) (w 0x368a80bd017113d 0xd74184505786ce 0x35cc38d820d04ce 0xcb4091820b046e)))) (q (q (q (w 0xb8c3748ab918f2 0xaec12b412385de 0x20c10c8f8f05a2 0x82e03981e10016) (w 0x165c15dc51d0a8d 0x2ec0cb818d08ca 0x1774137827685a3 0x1974346868f199e)) (q (w 0x1b1430f8c2d0d6a 0x317444c4c798766 0x416e0f485a4a0b3 0x288e2818a230cf9) (w 0x247a82ec3eb1265 0x231c499892720b2 0x417e6a088daa0b3 0x249c82e85ed125d))) (q (q (w 0x293c7075059a0b2 0x13c4529822f0bae 0x15dc2fb85f5081a 0x41762f5905889e3) (w 0x247a830c53514d9 0x1b042f486790cd6 0x418e4998e3111b6 0x247a832c4ff1369)) (q (w 0x2d1406780cb160a 0x1f7c2a789dd1b56 0x21ec2f98c9d12e6 0x14d433682f90bf2) (w 0x418c45881c50d7a 0x41744979065122a 0x41644998909118e 0x13c460e487b9052))))))) (q (q (q (q (q (q (w 0x41942808bd1125e 0x1e9464e44f1825a 0x103411785350bae 0x17dc2fa84fb14a6) (w 0x14d44b945d7825a 0x1e962fc85f30396 0x1e4c42481e317d9 0xc044588ac304ca)) (q (w 0x28944a0833f1cd2 0x153c3d288db0766 0x245409685f90bae 0x17ac497426589e2) (w 0x416443d82650a06 0x99648488c71266 0x22c2278c9c30fbd 0x158448a45d7a0be))) (q (q (w 0x199c2a784f70a02 0x32d23d2c12d0676 0x1e9635187a5133e 0x17e43d2838b1b75) (w 0x29ea3d2c8c70bea 0x1b2c46d487b8a06 0x25b45d688b11a82 0x17e42f986ab0fd2)) (q (w 0x21ec1c585030bea 0x153c72184f690f7 0x19fc281812d10f6 0x1e94497487b8a06) (w 0x30ea3d2c8c710f6 0x1d54147487b8c42 0x270e6a083690fc6 0x120c53dc65909e9)))) (q (q (q (w 0x13fc5f74ac38cf6 0x6840d38146983b 0x1e9441481a181c6 0x404261dc90904ca) (w 0x4c43c98db5128a 0x22c417c8a27025e 0xd6c29f88491876 0x264434d890b13b6)) (q (w 0x1f2c3e4870312da 0x17cc3398dbd0fa6 0x231c48485f50bf2 0x242460e892f04ca) (w 0x19ee336867a9217 0x17cc0e285611ac9 0x30ee0718146944f 0x20a44858a271229))) (q (q (w 0x99648482650f4a 0x1e961f0835919f9 0x3d32485c6031a81 0x10c6b94a27813a) (w 0x36ee0968340996b 0x2b8a721c45b0c11 0xcf431084ef17aa 0x92a734c5df0bc2)) (q (w 0x3d362ef85dd00b6 0x14fc18589b70d3d 0x1a7a82cc37101d2 0x28fc3c34b019602) (w 0x37dc61a47878e02 0xae45f84df781d2 0x4176054842497e3 0x417e0e181c10ffd))))) (q (q (q (q (w 0x32c2831c05b0681 0x1092658c6730382 0x12a2833c4830026 0x47458c44a98aea) (w 0x41ae1678256a0d3 0x13ec27c851f0b01 0x1aec31986b68a3f 0x53400f84d6a0db)) (q (w 0x26ec3ca870301c2 0x106c2ee506f8f1a 0xdc40c746298c52 0x24a457286b8831f) (w 0x106426d4ae58d86 0x6c0a3441993b6 0x16c76c401b8296 0x7c54e50719252))) (q (q (w 0x53426b84d1007a 0x3754655403d828e 0x36ba54ec9fb0ce6 0x6c0a582f5007e) (w 0x1c0c54e832d0662 0x19cc3e982e318f6 0x323e4cf8c8e953b 0x1d326eac66709e9)) (q (w 0x2e946014cdd99ba 0x1b9c1608dd2974b 0x28a2373c269048a 0x1b2c56e421f843e) (w 0x85412b4a2983c6 0x7ac5e683e2a0e7 0x41de568828aa0eb 0xdfc1f18db117c5)))) (q (q (q (w 0x153c4ed4db183d6 0x242c2e150798c26 0xc4418582090c96 0x118c713490b86d2) (w 0xbbc3494e27887a 0x21b4038901c8d27 0x21b6745824104b6 0x1cd2829c07120a5)) (q (w 0x15ec77a473586d2 0x3074437507b8afa 0xda46f388851b46 0x1e6c2818bad0f8e) (w 0x379e008800b002a 0x80c2f48d7f10ed 0x444408de7040e 0x11ac00584089bcf))) (q (q (w 0x41f610085c50b82 0x379c43982070cd6 0x1e5a439c8131102 0x379e008800b002a) (w 0x1ef283fc5010b4d 0x541c58dbb072a 0x80c008800b040a 0x184c6de8ebc9b77)) (q (w 0x36ec10182070bbe 0x446bf4dbb90ee 0x36ec840c2070406 0x4400588770f36) (w 0x21cc40985eb002a 0x36ee0e387d490e7 0x21ca76bc0d91dad 0x379e6f390839fce)))))) (q (q (q (q (q (w 0x1894842c42509f9 0x421e35b86b90cbe 0x1612844c4830849 0x17a43cc508b8abe) (w 0x962847ca8b211b 0x15dc83f509185ce 0x8043c8507f8d8e 0x25b459d4207840e)) (q (w 0x1e4633987cb1376 0x168a59dcb671b81 0x3dc6824b6788ca 0x3416100881310e6) (w 0x1f4a7eecfdd15c5 0x14bc34e50939c7a 0x38d61778e34a12b 0x31ec19680612071))) (q (q (w 0x1bf454b814b0036 0x34c07086dc8037 0x40e62c084fc952f 0x425e1f18a2d07d1) (w 0x3cba84cc1c51875 0x198419d509b9ede 0xf8a84ec3b31db6 0xade35c83e7056e)) (q (w 0x8da84fc5e90f81 0x26ca11bc40f0e3a 0x40642ee471d83e2 0x187c32e868d0d1e) (w 0x95a4d9c6c31c12 0x3e43d55019847e 0x4a450a50a181e2 0x49409487aa942b)))) (q (q (q (w 0x1ac03887aaa147 0x429e0688004a14b 0x2cee25c8b3b12b1 0xc3c325865113fd) (w 0x25b478c47778eee 0xdc46fb49ff945e 0x249278cc4b91bef 0x1a452b50a98bd2)) (q (w 0x14ce250853294af 0x2c2855c41b10f5 0x2a2a244c0bb0912 0x27fc3c650ad8d96) (w 0x42c630585bea15f 0x2e6239ec3690e79 0x52a5ccc5570936 0x29ae030823514d6))) (q (q (w 0x9da859c3a51ae5 0x52a85ac8c905fe 0x342a85bc0610086 0x106c5de4fe19fc2) (w 0x4063748100977b 0x42e6143828113f1 0x42ee06080c70319 0x1cd20bdc51d02f5)) (q (w 0x279c55750bd85de 0x43062b88bf8a17f 0x242a69fc66b1a7d 0x1f4c3e586e912da) (w 0x43162818baca187 0x431e325865117c9 0x431c6fb864920b1 0x73c06d8aeaa0b3))))) (q (q (q (q (w 0x11fc35350c785de 0x10c4c88a2713ea 0x34243a6802701aa 0x2e241e6873d15d6) (w 0x431c34182ef150e 0x32ca39ec36d072e 0x1fd469150c78d86 0x49c27c47f58a6a)) (q (w 0x33b62ac8cec9a47 0x145c24284651de9 0x11042a2808e8a2f 0x11064da88b6811f) (w 0x2a224dac2c30145 0xd2c1e150c9873a 0x43361b690c8a197 0x49c3e350cf8a7e))) (q (q (w 0xb0413b50d18256 0x12945a88ff8a1a7 0x341e0f38d0696a3 0x435625384ad1de9) (w 0x2f9c5ef8ee10b45 0x19de573867697bf 0x3904457866b201d 0x191414c90d295cf)) (q (w 0x3012720c34b0c8e 0xf9c1ad838b167e 0x1dba770c68307d2 0x153c5544d0f9a1e) (w 0x19e432b8d8ea1a7 0x43662ac8bcaa1af 0x436e29a84b91a19 0x3e1625c85351f09)))) (q (q (q (w 0x363a86ec6811551 0x2f341f250df980e 0x78c62f8fcca1c3 0x438e2f488ae98bf) (w 0x2a2c45685e91ed1 0x439e45a86c121cb 0xe861d083a70e91 0x19f2874c6cb21ad)) (q (w 0x43b66c790eb8cae 0x43be0db85611ba1 0x22ba770c6131dc2 0x403e83b8a8b201e) (w 0x17a44578ee121d1 0x14d485688ad163a 0x1b2c17390e7116e 0x188c58a4ee1916a))) (q (q (w 0x221a83bcbcd0702 0xa2c4434ee19dc2 0x2b9c36689991142 0x22ac87388b709b2) (w 0x22aa145c8b51dc2 0x2b9e45a8ee11d46 0xa2e573828b1151 0x3b72573c3030199)) (q (w 0x41ec27b4ee18c16 0x34e46e18424a0f7 0x125624a89b49a73 0x26d603180611631) (w 0x34926e1c073110d 0x205a692c8ab0a52 0x34964558d25038a 0x412c6268c5d110d)))))))) (q (q (q (q (q (q (q (w 0xa402280bca1cf 0x134426684db1296 0x1e343c589bb12be 0xa625c85590b0a) (w 0x221c49a8e8b2039 0x12d4825842103c2 0xa4454812d09fa 0x126442b90e7116e)) (q (w 0x5f445585170a52 0x9da014c465027a 0x3bfc07780cd0606 0x11642b84090f8e) (w 0x22844558529160d 0x111c28c8d250052 0x2f62a484650a8e 0x3d4041835b05a1))) (q (q (w 0x192c83d804514da 0xb8c198832b0206 0x8bc11e86730fa6 0x41c41c588870c76) (w 0x41b40f08e091db2 0x12d48258c4d1b86 0x228428e85170a52 0x146c28c8d250052)) (q (w 0x15242328547088e 0x2b8a014c0bd116e 0x3134022c92920e2 0x22dc01482d1a096) (w 0x11942a38447017a 0x2f63418a6c8053 0x26cc2a188b717ae 0x14a442b888721aa)))) (q (q (q (w 0xc0e014904b0a2e 0xf9c1a58eff0711 0x221c17383e91cf2 0x1945dd451b9146) (w 0x146c40b8f1f039a 0x313486a8543106e 0x165c2cc84650a52 0xa425987fb0b36)) (q (w 0xc0e18188a90972 0x18ee08181cd0f4d 0x146c6b58c551141 0x2fe441b863b102e) (w 0x313486a8bdf0a32 0x166c25987fb0606 0x145c01485990b2e 0x1b14704402988ca))) (q (q (w 0x14660e588a28607 0xe8228dc97b12b9 0x3c7c55b43a1872e 0x14a486a854317ae) (w 0xa2c45186831c02 0x1f8a2cdc029116a 0x40c0e7869d1be6 0x2fe441b8bd71e3e)) (q (w 0x380440b85290a86 0x2b0c77a463b8d06 0x145c2cd88a90c76 0xa2c45188b508ca) (w 0x16662cb85990052 0x121e24384830a35 0x22ac2cb85990881 0x438a220c029116a))))) (q (q (q (q (w 0x19e433588ad19e6 0xa445a84410a2e 0xe7468e858a8a2f 0x12644f1451b8ac2) (w 0x1a0c14588a30882 0x145e0148517116e 0x146a0d8c1b107a1 0x145c35e88b70a52)) (q (w 0x22d424c828b1146 0x21fa28bc4410052 0x1d841968bc90ca2 0x145a28dc683072e) (w 0xa2c45184410396 0x6bc66440298052 0x6be1d4810d0ce6 0x334a220c6731169))) (q (q (w 0x158472c45178ac2 0x16661ca88a08b17 0x396a0d7c561035d 0xffc5b0459b85d6) (w 0x1a9635286a88c77 0x1e9e2ae849b0b09 0x168a4aec06f1919 0xcf2014c5a70052)) (q (w 0x3b424bdc301025e 0x2ea4f1c2eb0d9e 0x27aa55bc1ed05d6 0x15d477a49eb8ac2) (w 0x76c6724ac38ae2 0x2d8613e8a9c960f 0x167a5ddc49b1a61 0x1abe35886af1cd6)))) (q (q (q (w 0x79400480f5011d 0xcc2368408811f 0x11b606f90a68067 0x1914359868f1e09) (w 0xd2c14690268d63 0x9042d78ab09793 0x35141a045af8432 0x2f7e12089770bc6)) (q (w 0x522646c22f1f21 0x75c7104cc9969e 0x3396039903a99a7 0x35fc003806b114d) (w 0x140c33c8ad10cae 0x2b8c2458cf8914f 0x4140858c5295c7 0x4140858b1898a7))) (q (q (w 0x34961a58a2a99f3 0x31469280c91281 0x3044a040c58cde 0x19a41a783531456) (w 0x19bc17c85ad018a 0x170414c8b16818b 0x16b412282770442 0x32606280150cde)) (q (w 0x91606482f91fbd 0x8842e082990645 0x1dec13b434f8cde 0x3242ef8245069e) (w 0xbe42d68015018a 0x8947028c1e818b 0xe746de40c98cde 0x16b41248f5c848b)))))) (q (q (q (q (q (w 0x40743cb424985f2 0x16b406480c50492 0x19bc6c540c585f2 0x92621088b28193) (w 0x19bc2d6907d0189 0x3cec54189e0818b 0x4a460c434f8cde 0x1dee0988c1886a7)) (q (w 0xbe45a288d10f9d 0x38740e18a728f9f 0xc241b487829167 0x27861d983de8f07) (w 0x2162539c1c7100d 0x339a42cca7701d2 0x29dc4204ce78ee2 0x34c653b884c9a4b))) (q (q (w 0x145625d852f0a29 0xa9c23f850f0ec9 0x1d541e586a90d4e 0x326c3e489910fa6) (w 0x2b543418d4108be 0x35163e5896d06d2 0x284a6bfc2ff1459 0xf3435082a308ae)) (q (w 0xa8e6dc8caf07a6 0x12a26c5c3451ed9 0x36c7284dc383e6 0x177c11e8a9e9be7) (w 0x86c7028bdd10ce 0x3af2433c5ad0cde 0x17ac43b4e218d46 0x39464a78e219c42)))) (q (q (q (w 0x17b412ac5eb04a9 0x39ae259905a9cb7 0x2be2408c1e91021 0xace8638e090566) (w 0x16242c6852d1a79 0x14cc5094d3d88aa 0xcb47a1832e9cf3 0xcd421284f89d17)) (q (w 0x13143e34ed18ca6 0x3b46478eb49e0b 0xf2c140869a81db 0xab44ed469b86d6) (w 0x2b527a1c9471d6b 0xe5c1b683cb134e 0x4545918330934f 0x4b48514b238972))) (q (q (w 0x19de35e86769ebb 0x41fa7b6c37d2061 0x4b45114f9183e2 0x3f7e33590b09447) (w 0x4272691c4c51a45 0x15f424350278d82 0xd3e1d8834e890f 0x277a1d8cbc91c81)) (q (w 0xdc442c49df8252 0x362e2f98d8a90b3 0x389a666c5f51999 0x103c5cc446b88d6) (w 0x1f3e78e87ce9733 0x9c2478c04711e1 0x11c662427184d2 0x20c608a8830808f))))) (q (q (q (q (w 0x2d42572d07115c9 0x44453541db83b6 0xa8e64e82a294d7 0x2ec05982b50145) (w 0x3cec5028ca2856b 0x3f9c120841d075a 0xecc1a7901a96a3 0x23121a7cfe716a2)) (q (w 0x3fa44634ca38bd6 0x430a2fbc5f90bee 0x2002662c6731d4a 0x132c78589ff0c06) (w 0x132e1b4896d07fa 0x86c72781412121 0x1daa0a0c5ad0192 0x1f2c1c58103204a))) (q (q (w 0x19cc3418dbd0e1a 0x17cc2eb48018972 0x341fb89288baf 0x324664880170026) (w 0x19042ef82b11e99 0x1b0c3468fd49c4f 0x131e18084c69c83 0x2a760e1836b1539)) (q (w 0x19ca752cb191e71 0x2d4c2e144238846 0x3b025a9c21b10ca 0x2d4c78ec35b0c06) (w 0x1dc46214b539e5e 0x31961b58c649e73 0x32da710ce210ee1 0x195c7924cb78c26)))) (q (q (q (w 0x177a7eac81f17b2 0xac632e8af90562 0x12b464885ed0549 0x187c7208af1094e) (w 0x9ae13586c30d46 0x12b4204803104bd 0x183477f82170c8e 0x9ac6c28ab305ba)) (q (w 0x3cbc825426b8d86 0x71c4fc835b06d2 0xb9c17488d91012 0x3b9c2568d5d058a) (w 0x4042152cd851566 0x2b9630f8bdf15ca 0x15cc57285eb0549 0x136479c8e210af2))) (q (q (w 0x9ac36186a31cb6 0x2b966c18ca2854b 0x2b940228d831669 0xa9426c854f0af2) (w 0x40448038af895cb 0x187c4d98e090d72 0x2f7e36186a31cb6 0x1e0c39989611315)) (q (w 0x262e17785430f07 0x4c648c68d0d65 0x2b9436184a7095a 0x28365198a0c9b07) (w 0x2f7c6c28d830d61 0x1a8c72d8ae50d86 0x17ac77346b184d6 0xafc17480a09467))))))) (q (q (q (q (q (q (w 0x28625384970c8a 0x1cba15fc2ef0f05 0x412c22582bf1316 0x3614104821b043a) (w 0xafe5198ca31566 0x21f40508c911465 0x136435c86b1084e 0x2f7c5598d850d86)) (q (w 0x211a050c26b15ca 0x12e46fb84278bd6 0xcc0ca449785de 0x6b43318e050b8a) (w 0xd2c1a885431fda 0x125c2d5904a835b 0x328c5598d85035a 0x2f7c3128a33054a))) (q (q (w 0x189c13b834b15ca 0x1a8c72d826b0142 0x6540f280fe835b 0x262c40880930326) (w 0xafc825800f092e 0x6b4104821b043a 0xe2c72883510696 0xa946518ab31b0a)) (q (w 0x396c3138af904ee 0x2843128a330d46 0x310c1358ae517be 0x2b9436186a31cb6) (w 0x125c825409384d6 0x142c0aa8f0103ca 0x136433885a50b3e 0xa9465186a31cb6)))) (q (q (q (w 0x1b0c2568d5d05ce 0x2f7c6c280931566 0x2832050c26b15ca 0x82410d904b01d2) (w 0x151423484270b86 0x24c30580a10a52 0x2f7c6c28ab31946 0x12e413582a515ca)) (q (w 0x2374498876a8127 0x3c9c10d8f8c8143 0x10620cac5ad0cde 0x184c40041ad8ada) (w 0xa966bc8de3081a 0x10ec73b803513d9 0x9442b182a50bee 0x192c25c84191d86))) (q (q (w 0x1f2c23082f30c9e 0x19cc3e4899112be 0x1c0ca82430076 0x136474988cc854b) (w 0x125e26c8e92857f 0x39bc20c85630e45 0x1dac4af899103f2 0x19cc3e587c91d86)) (q (w 0x125c00188c70d06 0x172c25c82bf054a 0x7e612185b10022 0x3d12152c09310c6) (w 0x2384104882f05ce 0x766628a09003a 0x1438d81211d15 0xb8c00e80eb01b2))))) (q (q (q (q (w 0xc15286730fa6 0x24c0fc832705de 0x16121803b0b96 0x1f244af89910359) (w 0x1445b801d8ce6 0x24c25c8243032a 0x226473b4005800e 0x22240628886800f)) (q (w 0x2841798006835b 0x27b426883ed0a5e 0x26ec2d8803b0b96 0x94434187cb1d86) (w 0x19cc3e4895f1322 0x10ea003c1ad0972 0x1dac2b183071936 0xd43dd81fd0d4a))) (q (q (w 0x26640d6800708c2 0x3b0c4af899104a2 0x19cc3e587c912da 0xec2e584b90d06) (w 0x1444f80050b62 0x90c00e40058126 0x12e40029011149a 0x37d430440058126)) (q (w 0xd451387b31592 0x1e34180eb01b2 0x40447748c3d11ad 0x293433987c91322) (w 0x7662685ed0126 0x29b436982870a99 0x14fc07380d71592 0x19cc3e5896d0d06)))) (q (q (q (w 0x35c00e884481af 0x1f2c761896d000e 0x257c4c882510d06 0x24c52686730f92) (w 0x17b4475891f0972 0x28405f8e76803b 0x1344214852f0e1a 0x3b0c4dd84b913da)) (q (w 0x158c35240a18bda 0x7205fc7bb0876 0x23ac05f80a11e8e 0x257c12885ed123e) (w 0x3b0c3e489910972 0x293434186730f96 0x2cd200ec0930b96 0x105478d870d203e))) (q (q (w 0x19cc3e4895f003a 0x12e426c901120a2 0x257c25c8e80803b 0x231a06bc6730f92) (w 0x2820fcc8991f6e 0x1a0c3e589ed07da 0x1f244c8895f04a2 0x2fa050c4b90ce6)) (q (w 0x6b47db80031e8e 0x13640fc80a101c6 0x257c12885ad0b96 0x3b0c25c87c91322) (w 0xa9633987cb0d06 0x168c21d86cf11b5 0x13340db8f470a52 0x153c2b187810292)))))) (q (q (q (q (q (w 0x2e447f184310852 0xa947098dc1022a 0x12e434182511d86 0x142c06b801d000a) (w 0x1f4c38184d9027a 0x26444af87cb1376 0xa9633886730f92 0x10a407080d31d49)) (q (w 0x23346e08f2b081e 0x24cc47f889f1f6e 0x1f244dd895f054a 0x12e426c86730f96) (w 0x742d680050126 0x3b2445b42a581ae 0x7c40a082e707ce 0x18c412f42bf8d9e))) (q (q (w 0x65443385c10062 0x16b43378f270436 0x65448088b6832b 0x396c33987d305c6) (w 0x233415f88e1113e 0x14417889f1f6e 0x19cc3e982e30b5a 0x1364049801d054a)) (q (w 0x3edc0ca88a0857f 0x7e40508007035a 0x172c26c88731332 0x25b404e85ad0b62) (w 0x1f244c8895f04a2 0x1f2c3418ec30972 0x50445041958ce6 0x28400381ad1f6e)))) (q (q (q (w 0x16c42e584d903f2 0x9444b6809d0b5a 0x12e43e4899112be 0x19cc3e586831d86) (w 0x1415f8999032a 0x1600e82a501ae 0x4122003c689017d 0x7604980051332)) (q (w 0x26447a48c3d11b1 0x216442388770f92 0x746518b532096 0x1f2c4b68d851376) (w 0x412425c8ab30ce6 0x1600285eb0126 0xdbc7608285155d 0x1f2c4b687d30dd2))) (q (q (w 0x24e1348772803b 0x286342850f0d39 0x2fe61e89f7051d 0x3d1a06bc6c91f01) (w 0x6560a6814b0222 0x18436f8f4704e5 0x11ca0fcc19500c6 0x4bc84242518c1e)) (q (w 0x144694273801e 0x394450d42a591be 0x54c52e82bf8d8a 0xc1e1b8899a85e7) (w 0xfb6093812b0f89 0x10661a383450659 0x21ea230c0f90635 0x16b47ef8013083e))))) (q (q (q (w 0x11ce2bb80a8883f 0x73c1cb8e470ec1 0x86c6e38e26892f 0x3b746c885ad044a) (w 0x355c6e0450f8cde 0x2a022a6c5d30ba2 0x11e44ed456399ba 0x74339447b88f6)) (q (w 0x16ae77c8276803b 0x174e1b481c711c9 0x16ae33282ff0b55 0xc2a2fbc3451999) (w 0x18c6177832d182a 0x169a344c4870b4d 0x21d2358c5a308ca 0x29ea369c4b9135e))) (q (w 0xbbc575472fa0ba 0x1e0e1208e688ee7 0x23a462c860d1ca1 0x437a3ddc2e70d8a) (w 0x161a400c6bd0c3e 0x257c3c68b7b085a 0x219e2ac876f1376 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,1491011),(2,15100485719),(3,8276168942867201505423600160178242),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,702641815212294172),(13,69952773377026010453851045877095014422),(14,572023676820955181),(20,77379554490087313092378676),(25,1613965),(26,1842008535035191302),(30,6896712543703496529115799158464532),(32,103374594981762691779411975),(34,1148544913942167758),(35,1788117074863382532),(40,122607224676495),(60,756695457309204614),(64,9887945740058838016004),(71,1013422626637553797),(73,105565801275548),(75,47522051017481406482645613344060481540),(78,548888),(80,208913585365052),(83,1031423831812808851),(84,999917878962176135),(94,69827109290044),(95,572004985794428953),(97,8191327264457945718919),(98,127008962437301),(100,125909249466541),(101,17114800357),(107,9187491979584290947217),(118,421971238930843197004938043762489885597740),(128,1950094376336506916),(132,3468379716618840866835),(137,423386195876323335),(145,589386673847065438610858665177499052711982),(153,1121499673456427156),(154,1071983720276615343),(155,117659959230615),(156,85772108734599),(160,1040457420957458601),(161,38387453493361538668937248),(184,66196437058138960729112723),(186,69827109330999),(189,121508518387858),(191,30528845325002498646450198),(197,62870636581021727692275848),(199,1387138925356883993),(202,123622995529544924586516488),(208,1261060126694350873),(214,1040457419278696500),(215,572023679639543833),(216,1961808312599591982328984910130102997335431627655092420612),(217,463926293265350743),(218,47525620721578902731620965680362438670),(237,3579082717201176887313),(239,702640713217089569),(251,544971292731154470),(252,15090697696477651927065),(253,218259904036963),(254,224307217989731),(255,216060880781411),(259,134155788198051),(261,6678482549341814923397),(263,1315079681447600132),(264,1315106069726666756),(271,75264672216047711417450593),(273,1062975419295572101),(275,73753182891143742128226472),(276,8412530535465772695652),(277,1026915284316102788),(278,1026919682631049348),(283,17614339972785211798528644899104153606),(290,69827109437505),(292,1040455773166428295),(293,819750800968704134),(294,1035923583082487942),(295,1035927981531652230),(296,8117504253867792375948),(298,89618654371940),(306,7181353014),(307,1769972931565568044),(309,140202833453177),(311,9445804942310728138925),(312,1040449175492616361),(313,69521425950599287018021011),(314,63475284052849770200481939),(315,102266259734690),(321,1022576859608056048777880059908),(325,106114952658996),(327,1441221704109490201),(337,63144820398664843545641655221726183456),(338,1117016417008877632),(344,77078282337941328869294242),(345,5192928277778631289962178324824226),(346,62871743399174749788635270),(347,633902378396380563593334374560),(349,123160135041179),(351,9408708775685590950009),(360,9408803361173906858036),(362,515041393876433066745964642444),(369,3547447),(377,5172492350612532119331772189286521),(385,1148555359436914881),(387,1387137825643929625),(390,11363649242107861958661),(393,69825498357789),(396,8301827550826086908040),(397,103366241058964),(402,7674606730971398152334),(410,1040432131183288470),(420,124826092160020613624643610),(422,69827109306423),(423,58337718276900263681835129),(425,1040432131183157383),(426,1099002567986733211),(427,1031424932129833108),(433,208913383776285),(444,9408852893622244491421),(451,16711950517),(455,1783483730917580844),(456,1441221704109482016),(464,314468808837270880602240155676),(472,1153035866635477154),(476,631407152995754114171500994708),(477,1387138925356883988),(478,139650863194294),(480,1148554810553540823),(483,572010484829044801),(501,17114800359),(502,8265109703064537825376),(503,1261043631469543441),(505,1148541614803321039),(506,887298196832829572),(507,896305396087570564),(508,950348591616016516),(509,124804368744580),(514,27985223757),(516,13691822212),(517,15302434948),(523,262474421489161483201370275844),(524,1396149423549374486),(526,1040435979809628329),(527,9187519006129992007815),(529,69827109249089),(530,126457663250566),(531,126454307168284),(533,38387859321727310981439508),(535,36573585126071831024295961),(539,169328750534692),(540,869295345141883030),(541,15053020595190753755202),(543,923326993851793540),(544,206724830494772),(545,1711434935388610605),(546,932334193106534532),(548,8302030241949530955840),(549,986377388634980484),(550,544971293200875545),(551,119860593524899),(554,1585320401457225760),(558,703177750449056501326776868884),(560,846776246755074181),(563,140753461944496),(565,9371981930071911170222),(566,14499438108649850052614),(569,9408852906269715611783),(573,210015244394575),(576,124825649582289029129879566),(579,9445881502405955821775),(580,7637744768020833730696),(586,16040190086),(587,314473646274561299195126587417),(596,77379554463065167384281233),(607,1540282755714834454),(608,1540282755445891091),(611,8080498149338322731155),(612,1585336894333091872),(613,15385615919725947559957),(615,240188780772717483831203201044),(625,62871706577752443885592712),(628,15053034108739421585474),(630,633902378359464569542607823026),(632,3121273),(647,8781713155606768435381),(648,186923352809492),(650,229254483370010),(651,1720444884026662977),(652,864790091011620897),(653,4650225376860451076710374492406353383219626006),(655,76775054659769705311027350),(657,122604070314039),(658,105011884269678),(661,193520556793888),(665,193520556679200),(676,15034196124),(678,2576168108166397734503161006448665),(681,119688342092277903713206338),(689,38387896201692564689485856),(690,74957828512114092743778357),(703,123160269340877),(709,1585336894332993561),(713,7563957791726800871560),(716,819754092590522420),(717,9445602264933595324561),(725,73752924429535288409530530),(727,9187518980838741319813),(737,129757741613220),(739,9003042556540749717573),(740,6247229765882061438279230744051718),(745,544971293200916497),(747,1711473423597650027),(748,140754200305817),(754,1022608294668062850242652594198),(760,14093884496543895789647),(763,33551454981412405991817260),(765,186923755429908),(766,123156577378391),(767,208914457567291),(768,269899643983874462139260510214),(772,1639370194458083372),(776,130307430383788),(781,143615855595693014157250052100),(782,1648378493358686254),(788,1148544913740849359),(789,9408879909722651959458),(790,633902075611559384113489526960),(792,6288309625574591244827885333299220),(795,1153061706366836926),(797,186923486953549),(809,968374537145360519),(826,1157564758922084448),(827,140204444541144),(829,140754200232117),(836,633902377437149884406499500192),(837,210015244501051),(840,9003029041897000100023),(841,26296424243129542303227924),(842,1153027619291398205),(845,14020966714974589665325),(850,115465919361883271307444302),(855,631421661655291658139673813126),(856,9445746397715736666272),(872,175926222905361),(873,463918594938552340),(874,1396185707164516377),(875,1751958533056086060),(876,1441249191900200992),(877,1121515615502409814),(878,1823994134176776196),(879,1842008532686258180),(880,7748447747163028619411),(881,1878051626175340564),(882,1765472083670319150),(883,127005875363990),(884,3547445),(885,463921344992690196),(888,15237582613718174720022),(889,3481873),(890,3547409),(891,7969808679346279424133),(894,3449113),(896,3514649),(897,3547417),(899,3416349),(900,463918593932001309),(901,3547421),(902,66526292525078),(903,3514655),(904,3547423),(905,1747451633954234372),(906,3219749),(907,3252517),(910,77077323035185857238147225),(912,14352044320389790793794),(913,14942340130748496445506),(914,1783483730447679532),(915,1819512527466643500),(916,1842030525603495980),(918,163422896224259102404061036553),(919,74055192953587822306672846),(922,544971292596912164),(923,19647332212727234408218646),(925,51177428023221085793878941840464576518),(926,38387305775272318627741725),(928,1387138925356941337),(930,1441187618913443865),(931,140203035205839),(932,262462633392378466706752110620),(938,3547457),(939,549492485215731741),(940,2302073),(941,1040437078246555702),(942,50581561843732),(943,3481929),(944,14093884496544365289527),(945,1148524019999588512),(946,274854729019115366590001463342),(947,14610298737421724516418),(948,3252585),(949,1878068121400131634),(950,1945622115810689074),(952,1148522920622260386),(953,19647332235249081842401300),(954,53330340913172),(955,414364154623983636),(957,1040449723704950919),(959,100617462079638),(960,544953148775776264),(961,8523413694878892572841),(963,1932092070575652884),(964,436893148883689497),(967,4685909895567288541209),(968,66527701991444),(969,80273342496875),(971,92368775725188),(972,1026900988382969956),(973,864771401797632064),(974,1143994578694602878),(975,3416421),(976,208923115077724),(977,7969754636150751002757),(978,633900865099139614818897772698),(979,1585336894333091919),(981,963850593599782998),(986,115465033918161135642271766),(989,77077544427625092583014521),(990,819735405523927094),(991,1860053722890649650),(992,1035908187637710950),(993,684627416702812184),(994,1008886589873487968),(995,810728206269186100),(998,207266130002012),(999,9002875899716178198676),(1002,657604719426961424),(1003,9445881510650816422063),(1005,136904298635417),(1006,1117012568181407864),(1010,3137877),(1011,13208620918393862373446),(1018,14021056786419528867872),(1019,9150409303414520447096),(1024,1148554809680838753),(1025,391851654850732082),(1032,9408852909568585605265),(1038,436896996302168089),(1039,1040455772025577641),(1045,1878056573977665561),(1048,28412966742131483441569812),(1054,11806353092076257116189),(1055,4685896380920317272089),(1061,1589788262325731348),(1064,69824827072537),(1066,3800443658182332719124),(1068,434205),(1070,1148541614467260561),(1072,1153061706299728048),(1073,69824827285557),(1074,1031424932129874068),(1075,12581251468755078930464),(1076,1071983720075542734),(1078,8523220013705361375385),(1080,76775054659769705579110550),(1081,12886237208),(1082,1540287703248683030),(1084,1148538315932745878),(1086,1153052361860325581),(1087,229256362344525),(1089,7969961813278951940243),(1095,761198507113644167),(1101,9372062948129247862837),(1107,633900564269808413491684753561),(1113,4685765755087962161160),(1117,1585320401323089945),(1118,1031423831812767891),(1124,869295345343234198),(1128,9408663734191759048854),(1138,544971293200973856),(1140,1153061708178972848),(1142,1040432130579267720),(1144,14648255077280829849604),(1145,69521425955105635693084806),(1146,1441221704109432857),(1147,139653278580805),(1148,139650191073343),(1150,1116972980930379896),(1152,1396163717603188789),(1157,114859317089171247850758164),(1163,2251609936497483573855380341899308),(1168,235851754487837),(1172,140203236565190),(1178,6235720159176139391109),(1180,1441187618913443869),(1181,1540287703718486098),(1182,12618036870511105556559),(1183,2892057),(1184,104465887043734),(1185,53332152950839),(1186,846776247090651269),(1187,210015244501054),(1188,210015244501047),(1189,188022797295638),(1190,1711554782626021444),(1191,1148524020670759074),(1192,1720444882952806462),(1193,28412966809682178847457288),(1194,968373436022988947),(1195,1540284404713701401),(1196,1387141674270367769),(1197,8449478080004806123673),(1198,62870636635070971340005509),(1199,3383639),(1200,3383607),(1201,4685720713594600103944),(1202,1265545583842967574),(1203,18740379584583234373206036),(1204,2287643992258695602198),(1205,210015244525623),(1206,3416445),(1207,3984933619668022165536),(1208,4501491996077509541968),(1209,4501491996077509541920),(1210,4501460470880117825568),(1211,130857387319462),(1212,3210048751039504711705),(1213,118209782268051),(1214,972885831676248197),(1215,26297162157915840696205332),(1216,1153048512159940783),(1217,11806353092076257058841),(1218,549498534945849426),(1219,1540282755446104086),(1220,1396149973036736534),(1222,186923486994452),(1223,572023679438299191),(1224,3383679),(1225,572007736049909820),(1226,1585381974309847132),(1227,35737819324441),(1228,8523538487),(1230,3137913),(1231,3137657),(1232,12544812889799420968980),(1233,463926293131091990),(1234,3468402264856567775252),(1235,4685887361625763479581),(1236,1589822351347335190),(1237,3137889),(1238,22817841243),(1240,423386198426812436),(1241,9408879932815751585954),(1242,1787965337627672585),(1243,3121461),(1244,572002237216727069),(1245,3416405),(1246,3579091739247664300052),(1247,15200554017583746646048),(1248,1878030185027371028),(1249,4686022493254755721241),(1250,2891897),(1251,12654903335411828523040),(1252,3579082725450399875092),(1253,1121526064957112516),(1254,29319919527919614859722784),(1255,1860056472475123774),(1256,1589840494832894014),(1257,3514721),(1258,29319919527907518755242016),(1259,139652338819167),(1260,11400380605617169367072),(1261,210015244632158),(1262,3449173),(1263,7969961814378463568007),(1264,9408708775686329204896),(1265,1071986468787331217),(1266,3407993),(1267,2531449),(1268,2793593),(1269,1585336894333091865),(1271,210015244632126),(1272,32947139744644019507281964),(1273,1585320401322909713),(1274,1720444882952658999),(1276,544971293066657824),(1277,544971293200875552),(1278,1035953273654157408),(1279,1878051626175340580),(1280,1400655222267109405),(1281,1148554810553540761),(1282,869296994543542434),(1283,9445746396616225054880),(1284,544965795038658580),(1285,1153027620096778400),(1287,1441256895997812768),(1288,1261038134381191188),(1289,262470492037476332793191841836),(1290,824258248953766023),(1291,1441187618107924505),(1292,1098981675319402643),(1293,1153027620231151785),(1294,8264848494286016135264),(1295,100617260548159),(1296,209465488711735),(1297,1121514518004293785),(1298,1148524020133937302),(1300,9187347844051626074265),(1301,1098981675453816980),(1302,105015844151461),(1303,3416373),(1304,18135842874288826065534996),(1306,1130525566757953671),(1307,3984933613069609992221),(1308,1071983718196240553),(1309,1098994319703179412),(1310,208914457526301),(1311,3514709),(1312,6641553030194527731764),(1313,7895931627206777421888),(1314,106114214822024),(1315,1441205211435032624),(1316,869296994006646920),(1317,3449209),(1318,139653278580857),(1319,3383655),(1320,1720444883154198590),(1321,8191327264456335212694),(1322,1878038432035807252),(1323,1040428282288414855),(1324,1071980420332527792),(1325,1540300897656692758),(1327,1153027620230996128),(1328,7969862734086948462728),(1329,85837312131222542831747084),(1330,1153052358303129765),(1331,9371635123209427206198),(1332,2398355982999265525792),(1333,3800277004653611393031),(1334,67078330220604),(1335,169882734526524),(1336,1711437683899146269),(1337,1008885487811174433),(1338,1040449173949046870),(1339,3557179421),(1340,38386789266441003673731110),(1341,1103503968993730758),(1342,11437553318590417354790),(1343,140204444541154),(1344,1441221704109490208),(1345,869298644079460514),(1346,1585320401457348685),(1347,38385793119740276106379296),(1348,4685887361626233339936),(1349,17181909221),(1350,7969714102104837128325),(1351,9003029041897000100018),(1352,3514711),(1353,3449175),(1354,3137879),(1355,1823994134646661126),(1356,3137847),(1357,38387896201690914952200230),(1358,2454434025279855001543575337115670),(1359,851279847053607069),(1360,227057674756151),(1361,103374594981762691779313686),(1362,572010485164671031),(1363,229256362426428),(1364,4501442454832206544928),(1365,4501442453731889610784),(1366,29319919527907518889558048),(1367,1387141674270367780),(1368,1121496924677243028),(1369,15436906617),(1370,11806488200064608370720),(1371,7674714813513627435144),(1372,1396149973036736550),(1373,13825794191),(1374,38387896215219308503482400),(1375,1121523316177674409),(1376,1873550777474801729),(1377,8302039254097393516596),(1378,208913383972924),(1379,186926976696388),(1380,208915732987996),(1381,11437553318590417379366),(1382,1531277205123276829),(1383,1396185707164639270),(1384,17181909173),(1385,125357211033664),(1386,208915732856892),(1387,15089936610131060293671),(1388,67076048199709),(1389,436900846404804637),(1390,9445602261083559821469),(1391,1441205211435089980),(1392,2398324448454615703560),(1393,9408965495159814340742),(1395,7748474768760792842387),(1396,125359358943328),(1397,19647332235247982129446932),(1398,4685909894469454970900),(1399,4685765758937125298184),(1400,140753461969069),(1401,73751559406503730701631636),(1402,572004986129932341),(1403,1153052361793077452),(1404,1148555905367113890),(1405,4501491978483175751712),(1406,1697907640610619412),(1407,572004986935361601),(1408,114857398668308987412971580),(1409,3800466178931396591681),(1410,186923755470868),(1411,1261061223655587857),(1412,98966515687445),(1413,186923755470930),(1414,126457663250575),(1415,209463139663892),(1416,73752924623181822558961684),(1417,1711554781552017428),(1418,1153052361792815276),(1419,1098981675453816996),(1420,1787965337157812228),(1421,2531609),(1422,125356405727284),(1423,50581897388057),(1424,207264116408380),(1425,3210048754887929675801),(1426,140204444229813),(1427,544953148775776276),(1428,114857435503259685390876732),(1429,14647012062339038109700),(1430,864790095776677913),(1431,125356539945014),(1432,136354744500320),(1433,1540300898461999129),(1434,125356540370998),(1435,572002236679561236),(1436,77378373754332164943773841),(1437,3210048753788418170905),(1438,3726679202632866930708),(1439,229254348963900),(1440,1261096415543894036),(1441,819740904289386517),(1442,1098977826827509908),(1443,126458870571104),(1444,571987392802848793),(1445,1148539963723579554),(1446,229254348963860),(1447,92368640614409),(1448,1040437629077069993),(1450,186922815430676),(1451,864776896871931929),(1452,1720444882952634419),(1453,186922815430681),(1454,2793753),(1455,11437553318590417379350),(1456,164714279199478351238307587385444461125654),(1457,1531277205123080212),(1458,869295345343258793),(1459,77379554490087315038904480),(1460,1265559329550417942),(1461,1585320401456857117),(1462,77380661164111952100982929),(1463,124830114095222515898785879),(1464,3394570222325865824276),(1465,154487558389780),(1466,1396146124410372121),(1467,19647332181193240051105812),(1468,1396151622304055321),(1469,1540300898059345990),(1470,819740900598718518),(1471,1396146124611698710),(1472,1477288985042141192),(1473,85771571437601),(1474,1540278906014556182),(1475,19647258394216945212899336),(1476,4685887361626099081248),(1477,229256362557532),(1478,1103508914581086358),(1479,10330415389651463372805),(1481,62870636653085369849487502),(1482,1585320400987488288),(1483,27984830493),(1484,436896997912608790),(1485,1540298698834763846),(1486,76773873955536453938405523),(1487,136905573982361),(1488,1121520016703365301),(1489,1445691218205253670),(1490,8523220012055154204807),(1491,1157564758922084416),(1492,1585320401323089985),(1493,16711983320),(1494,16711876789),(1495,186922479886356),(1496,27807802752459428965023752),(1497,16712106209),(1498,139650863194285),(1499,127008962560166),(1500,3025572288807624163336),(1501,193520556695584),(1502,8523409190731657134287),(1503,215421516141055859897210675204),(1504,9150553435095270719608),(1505,631417429234187251788138356884),(1506,68010194790013415992754316),(1507,8302003222551192674454),(1508,105016045478050),(1509,423388948346355732),(1510,869298643609600157),(1511,27808319261293492832469000),(1512,9408852905718818726041),(1513,77379554359460933263442077),(1514,109413689344135),(1515,98966516015165),(1516,127006881996969),(1517,972869339471618183),(1518,1031427680908943508),(1520,1148524020133863584),(1521,77378373722804218773110941),(1522,549498533670461469),(1523,9445746394417134690464),(1524,77379554476576516559077533),(1525,7748727289405614060789395989651518),(1526,972865490711134341),(1527,16711950552),(1528,1153027619224346784),(1529,9445602263833748193440),(1530,1040435979809603759),(1531,6936696433977169444957),(1532,999919528296767638),(1533,77378373745326065200660625),(1534,1148524020133937318),(1535,103366240837765),(1536,102767845067539694981414994),(1537,127008760733831),(1538,1873567272162672702),(1539,1153061708313157822),(1540,124807187701924),(1541,124806717800596),(1542,9445881521095975510191),(1543,572007736049893431),(1544,463918594066194452),(1545,9408852906269715513494),(1547,8301904128514842706080),(1548,1040432131183132807),(1549,1153027619627049120),(1550,16711950551),(1551,1031423832416747653),(1552,15385134050509878386741),(1553,9408663735841026490518),(1554,8301827554674377588872),(1555,4686022481711024578585),(1556,572004986935320598),(1557,1148524020133961878),(1558,1148544911525945506),(1559,1121520015226871961),(1560,1711434934784630829),(1561,104465887043719),(1562,186922480082973),(1563,103915929854108),(1564,1153061708312854707),(1565,1261037034869563414),(1566,210015244443713),(1567,572023677492002848),(1568,819740898450972726),(1569,9445881505702812680354),(1570,972895731106570390),(1571,963869838073323654),(1572,210015244443710),(1573,1396163717603188774),(1574,125356406153268),(1575,140203236155558),(1576,3210012724991399206932),(1577,262463238002884740209696759812),(1578,66524816007197),(1579,6752319063033396625460),(1581,815244452427931781),(1582,1148544913941913769),(1583,77380661164105355031191705),(1584,1878038432035807257),(1585,1531279404817424409),(1586,1441187617906565137),(1587,3394507171931082637332),(1588,3394507171931082620936),(1589,436886549196644360),(1590,1130522268155822230),(1591,153933775577107),(1592,14094708658023879335961),(1593,9150454357554480742416),(1594,4685909895569302077472),(1595,572010485097414688),(1596,1148544911525994658),(1597,1396149973036507155),(1598,7969817696441138839687),(1599,1585336894333083680),(1600,38386973864487227930943508),(1601,77078171589914098054824056),(1602,103374595022295088895549462),(1603,3394480162978171920404),(1604,1720444884026662967),(1605,1783483732796751938),(1606,127008760520743),(1607,11437553349376742924335),(1609,208914457788467),(1610,1396149973036711961),(1611,77380661308244735987212496),(1612,193520556703776),(1614,25502244956),(1615,208913383784507),(1616,1720444884831576111),(1617,126456051998774),(1618,1720444882952527919),(1619,999917878961578119),(1620,77077212224100530763669666),(1621,1396146124343336982),(1622,114859759193963849583009824),(1623,208913383825467),(1624,544949300283736081),(1625,1153061707843240112),(1626,30830043577577798495256580),(1627,14094852834786821201945),(1628,108312969494662),(1629,175926223003680),(1630,1148555359436914878),(1631,140203236311206),(1632,999917878962077719),(1633,1148548761762906235),(1635,188022595969049),(1636,10330933365181262250004),(1637,269902968788186869195566759980),(1638,4095636594410358423596),(1639,127008761110703),(1640,981902380337037398),(1641,549492487161913373),(1642,208919893893212),(1643,1148548762098712766),(1644,1062190941012775684812910567445),(1645,19647332235236435579551764),(1647,12987449133546267705376),(1648,1950094376940568624),(1649,170982581739575),(1650,92919873872017),(1651,9408681751339047633058),(1652,75264635322568359554629783),(1653,1445738495661514760),(1654,4685909894469454888992),(1655,572010485164507168),(1656,138004683088038),(1657,1148554809681100897),(1658,122408425186410819356295234),(1659,1261043631469543432),(1660,1787965337627713540),(1661,193520556818464),(1662,106115355779234),(1663,9002857884217687482516),(1664,9445602263833278390417),(1665,8523395679381877997718),(1666,99516742344728),(1667,1153027620096680081),(1668,19647332235249081641074710),(1669,8523413684433464918150),(1670,3579091739247663906836),(1671,1535797300109885502),(1672,1261055728781828104),(1673,69823657410009289765077124),(1674,38387896273767753061204000),(1675,136904567349401),(1676,1153061709118161071),(1677,140204444647640),(1678,194072325898302),(1679,186922479886361),(1680,544988887534764064),(1681,972895730300821651),(1682,963856087936049202),(1683,1396151622304153622),(1684,1396151622304153625),(1685,11437445232199360462895),(1686,73752924623181824371146844),(1687,4237560835869742099448911441112741049941508102),(1688,1116978477548347442),(1689,633894518238582130567208517792),(1690,1153058408234393753),(1691,208923114831932),(1692,77077507502626044578029774),(1693,12986944727637142274071),(1694,7139670653093635900657790280368160),(1695,1121523316177797284),(1696,1711434935858372661),(1697,131407076188294),(1698,113945944431076972180258869),(1699,544983388030165045),(1700,871587168318274488559465005088),(1701,16711876801),(1702,1585320401456799761),(1703,127005338443912),(1704,9002857884217955819673),(1705,1153027619291398207),(1706,7969961814378463568020),(1708,1711437683563700277),(1709,77380624270589712572579864),(1710,1153047412648550576),(1711,1148554810553467073),(1712,92368641204305),(1713,29319919527919614859411478),(1714,572016532814282784),(1715,31133418946815949248544800),(1716,9150292209824074612856),(1717,8191327264458147291289),(1718,572008835897081916),(1719,4685909895567288737821),(1720,436900844458475549),(1721,30830043577577798159613956),(1722,38386973864487229340254237),(1723,227055460081686),(1724,1040457421293019305),(1725,17114800344),(1726,6198795139783477764230),(1727,860288146155643045),(1728,188022998622263),(1730,15436415097),(1731,972865490711117959),(1732,29319919527919613383016470),(1733,32945590051500394952376348),(1734,756691059329900678),(1735,1121527164602957921),(1737,572013784035156033),(1738,17114800372),(1739,1585320401457348677),(1740,140754200305879),(1741,5903665252851260727429),(1742,1121526065091354820),(1743,815243902068105350),(1744,1540287703718486038),(1745,69825498456124),(1746,1121527164602982497),(1747,1153058408838643864),(1748,10810269458237556883522),(1749,77380661294713593589498018),(1750,85839452097665674579779604),(1751,262463237744553761983627837444),(1752,633899052891015321642851385501),(1753,69824827342870),(1754,1031423832416821381),(1755,436899197472735254),(1756,14020966698481915109408),(1757,5387097861545668386849),(1758,69827109437502),(1759,4686022490505305563183),(1760,12617964804669589348377),(1761,77379554463065167384551569),(1762,100616455241875),(1763,14027366532),(1764,1396149973036736537),(1765,66526628167748),(1766,210015244501057),(1767,1387144423049437209),(1768,572017632325910560),(1769,1071983717189468310),(1770,999917878962077875),(1771,103374594981762692450541590),(1772,229254684508220),(1773,1387141674270367764),(1774,15237433991081979469849),(1775,436886549196644374),(1776,1261037034668236822),(1777,1071983720276615337),(1778,9187491980684071469216),(1779,1335320),(1780,4685909874124798509081),(1781,7969754636151019479173),(1782,16712106177),(1783,136905574064344),(1784,12986944727638283100185),(1785,10330415388002196004872),(1786,1711434934784532525),(1787,45083533918237),(1788,193520556818449),(1789,1441187618577842208),(1790,74961665921310322167300244),(1791,1531277204183556121),(1792,16711950489),(1793,1153061707239112879),(1794,1099004218327728277),(1795,1878051625705553965),(1796,1153061709118496990),(1797,3579082729299630071830),(1798,3579082729299630284829),(1799,3375225),(1800,6494015113553259995281),(1802,13909236889828251287559),(1803,761198506106298407),(1804,262470492037476332792856092678),(1805,136904298922177),(1806,1441221704109391897),(1807,1153061707440578750),(1809,131406002446473),(1810,1387141674136125469),(1811,71939794170728999500038312),(1812,1031424932129742981),(1813,8043649699386536173714),(1814,92919739514929),(1815,125906699329705),(1816,53330676457497),(1817,1396220891536703513),(1818,2398355982999265476630),(1819,136904298733721),(1820,136905574064343),(1821,1396185707164639257),(1822,1950128461331210265),(1823,16711688373),(1824,140203236532443),(1825,1639370194458026028),(1826,9445746381771072995481),(1827,1724914395572043808),(1828,130855843766437),(1829,1720444884026662999),(1830,9408879934463072927916),(1831,1031430430090764457),(1832,1148524020670759033),(1833,1008926177124515936),(1834,74959156740743294119198773),(1835,1585320401457127453),(1836,1585320401457250329),(1837,10939777145),(1838,767599900499239686596781842456),(1839,999917878961954963),(1840,96768366002309),(1841,77379554481079565961142425),(1842,5838905373),(1843,12282257558),(1844,8523413694878892572838),(1845,9445746397716004708497),(1846,9445800424966601416864),(1848,1040455773166313607),(1849,2398346975799809384470),(1850,1387144423049437213),(1851,3911115110478472429574),(1852,58488181990141856815126896510853546016),(1853,193520556818497),(1854,11437373172956055117849),(1855,1540300897388216345),(1856,188022327492615),(1857,130857387704359),(1858,9039945045841385169049),(1859,12752183459),(1860,117661570228361),(1861,93702598165046504173256710),(1862,130857387704455),(1863,436899747228819511),(1864,13909236883231651323929),(1865,8523427204028507168930),(1866,968374537145335961),(1867,1153061709118496958),(1868,1261021640901402632),(1869,7748194942240954458372908090081324),(1870,1261037034399776776),(1871,25502253147),(1872,11363505130768278126597),(1873,136904298913985),(1875,32040297616812779986280454),(1876,846844681832268992830538719254),(1877,5903665252851260653701),(1878,7896134314484615553175),(1879,2150170653798360943369593620054020),(1880,210021687222337),(1881,13909417040410885677094),(1882,1720444882952642607),(1883,9187491977934352736390),(1884,126457663250599),(1885,544971292596895776),(1886,15503483006),(1887,1441256888481579040),(1889,229256362385485),(1890,14094136728913582219351),(1891,9150346253019401756792),(1893,69825498456117),(1894,544988887064780855),(1895,1860043276791988246),(1896,534855084482648918173072826518),(1897,13691822217),(1898,12545173132138401669149),(1899,1787965339506745350),(1900,140203236565158),(1901,9445881521098123124919),(1902,1099008066954502340),(1903,869283249036984348),(1904,1099005318041018564),(1905,14905446628856175190060),(1906,981897982156128310),(1908,1013416031178530973),(1909,229254953140306),(1910,13909236889828251312135),(1911,9408708777335999340706),(1912,77380661164108104280064160),(1913,1153061707842977901),(1914,981897982156111924),(1915,77380661164111952570761376),(1917,69519950026403262925840521),(1918,125907236135076),(1921,119860593524904),(1922,7933050310181522538548),(1923,77378373722800370482413725),(1924,819754098428919829),(1925,1711427238203236405),(1926,1387176309222187044),(1927,9445881510653165437132),(1928,435612606965043340591911241923478046261254),(1929,12544812874406593970200),(1930,92369446248509),(1931,1008905282778824725),(1932,47832312987677),(1933,1540278906819895303),(1934,208923115626623),(1935,98966516727829),(1936,1026904284635504661),(1937,1040440378325917862),(1938,9002826355171669549204),(1939,1040457421158785193),(1940,77077322904560024413290656),(1942,1261055727976554521),(1943,1031427681043259561),(1944,9445881521098123239623),(1945,6678405983748827086872),(1946,11437260579116744581167),(1947,8523265057398753345686),(1948,9445881505702342918306),(1949,869299743725289634),(1950,1040432131384615062),(1951,1040440377856041110),(1952,1387144423049437204),(1953,210015244501039),(1955,1842008533156143110),(1956,1013416031312691357),(1957,115464222261428487545389103),(1958,8781690634856698331304),(1959,32039965665502441481871366),(1960,9445746396616225038496),(1961,1040449173949063318),(1962,93098061459255695694307332),(1963,77378373722800370482389145),(1964,824248351939559476),(1965,1116978479696379925),(1966,824242854582845526),(1967,9187491944945446731924),(1968,5172482445580949881309593787973768),(1969,680113368560451649),(1970,69824827367446),(1971,3726679203736405557328),(1972,1148554806257565748),(1973,3579082729299630366742),(1974,9002880402216092803241),(1975,7121294493398921978018),(1976,572004986935320601),(1977,824244503850426503),(1978,96218610188421),(1979,8523413693229625057431),(1980,127008761045158),(1981,9150598491985956544632),(1982,1116992771669819479),(1983,3579082729299630366775),(1985,18135916674775919785852948),(1986,6510272537),(1987,1116971880478351369),(1988,7121298999746992775313),(1989,5571353610007513546817),(1991,6678505071188846551193),(1992,9408852905719489896601),(1993,3579037663062961340436),(1994,9482747976646218530880),(1995,8523413677835724071074),(1996,14093884496541143916583),(1997,102769025213233672015216645),(1998,30830043577577798159638532),(1999,77379554359464781218594973),(2000,9408956494009484279928),(2001,7969700589106596290696),(2002,8523359632990726799510),(2003,1261055728781828116),(2004,1261021641035644935),(2005,1261055726097432583),(2006,77380439947316950446899353),(2007,463918594737479709),(2008,9408915964910768808070),(2009,232759023736076107084845989908),(2010,71946493676246669305866396131615981574),(2012,193520556761153),(2013,7342628397935618048132),(2014,1035927981732978822),(2015,1004350550021955637),(2016,32039965665502441817620524),(2017,1143997874074738712),(2018,27808503953930704642056212),(2019,3579082729298690842684),(2020,77380661164101506740494489),(2021,1121496371229933622),(2022,77378373691277921869865113),(2023,11812544675),(2024,68915413338628502156787877),(2025,725149362686435353),(2026,69822771817656272775520404),(2027,1540287703919812690),(2028,1144000075715223573),(2029,12986944728738600452113),(2030,77379554481079015601078406),(2032,8523413684433464918167),(2034,1540370717047709751),(2035,12953395363),(2037,18135842811238431282331656),(2039,38386863053417298377572372),(2040,8264843959344669401113),(2041,140754200338648),(2042,841831266569061645923993665542),(2043,1062975419832369284),(2044,1261043631469527057),(2045,1116976278525190177),(2046,136354743648359),(2047,136354878750840),(2048,10330469431197724491796),(2049,92369446961173),(2050,702645111263600673),(2052,819740897712709653),(2053,1144013271868620821),(2054,11843233081519421972505),(2055,77380439897755912190107700),(2056,15302197369),(2057,1396207699544776759),(2058,124807321936022),(2059,1144014372185055295),(2060,6752301057431852613767),(2061,1144040764491153529),(2062,69822218352273219801628804),(2064,9002826355171669549209),(2065,1035953268822319128),(2067,9408960995957830770838),(2068,84633957822841707158511636),(2069,1387141674538803220),(2070,1860043277261791287),(2071,1035907085978312785),(2073,139650796011693),(2074,819734303528853558),(2075,26296350433634148407255060),(2076,628941247846620404402334777494),(2078,1144000075715584033),(2079,1153027620231053345),(2080,15089733919008555704326),(2081,125357211459648),(2082,125354795540508),(2083,126456723087424),(2084,139653412798585),(2085,126455917781044),(2086,126454038732824),(2087,869295344739205256),(2089,8264902537481343279200),(2090,3910970979345934680080),(2091,572010483352510493),(2092,7248191517),(2095,105562780213273),(2096,67078330261564),(2097,7342659925882862485639),(2098,140204444491991),(2099,1035947775090065607),(2100,14647012062338903851012),(2101,7121231435306550722696),(2103,1589821248144351237),(2104,140203236565127),(2105,6494033129601170997381),(2106,77379554359468629844836509),(2107,633895123992782041838490239133),(2108,210022761750655),(2112,15503900835),(2113,11342733336),(2115,633902377621617324592161013894),(2116,126457864577158),(2117,1585320401323032655),(2118,1026900988382969959),(2119,9445854442319848177767),(2121,1697926882198462489),(2122,208915397304380),(2123,9445602263833949544608),(2124,1261061225534660630),(2125,8449478081104519176354),(2127,1035908187637710949),(2128,7896021699202881994838),(2130,7895967656007152246870),(2132,139653278580839),(2133,127008962699471),(2134,16711983297),(2135,1589821250023628836),(2137,252559717614778690169397624836),(2138,7121267466852751392918),(2139,1261029338288168967),(2140,544995482657988640),(2141,6936696433976968110220),(2142,544971292731154468),(2143,544968543952085028),(2144,1013430327178879126),(2145,13909876463648171794452),(2146,136903627546777),(2147,1148544913673683120),(2148,572007734573498400),(2149,1144019321397625006),(2150,572007734573269021),(2151,69823350702109),(2152,7932910683750807928884),(2153,8227797349361487675424),(2154,1013429776953016372),(2155,1153058409778307169),(2156,4685909894469454577684),(2157,436900846740176916),(2158,9260702425849270861856),(2160,633883637795466583818462560413),(2162,1153061709050970164),(2165,16711966936),(2166,1121527164602876001),(2167,88519209762913)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2722622 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x10a421989c716f5 0x156425c8867099a 0x21de3628cb290cf 0x39da43dc6591475) (w 0x135c26884bb097a 0x23fe17c833c91bb 0x41ca498c241209d 0x262e1d68f3b140a)) (q (w 0xa6e14d84710c21 0xb42238c5591e85 0x380445a85770af2 0x2bc415942d19156) (w 0x187c72086b921aa 0x22d482586c310ae 0x77464c42b39c02 0x184c34187609337))) (q (q (w 0x32fc2f189af916e 0x1df43f484df081a 0x271e338828b1146 0x16f43c2869719c1) (w 0x103c107864f09be 0x9841c98cab1d16 0x35cc38c871f0876 0x38454b8f470a7a)) (q (w 0x268426689ad01a6 0x228c45288b1163a 0x22b408a86710516 0xb8c2e588a101c3) (w 0x431c4d7420f8f0a 0x12cc17486c90c8a 0x7640ee87fb1156 0x1c0c3f6820f216e)))) (q (q (q (w 0xa2c45187851522 0x271c3cf89bb0ce2 0x83e4508115045e 0x1d843f782e301c1) (w 0x178c45b86130d06 0x137c78d840d197e 0x19c414588a3041e 0x271c3cf89bb0b96)) (q (w 0x3864508115045e 0x83e1af82f51a11 0x25844af8b850659 0x173c3f7876084c3) (w 0x15341988b2305c6 0x15361cb81150972 0x1c20a8f470f0d 0x1d0c1718ec30fde))) (q (q (w 0x38220ac6830e7e 0x1054198822f176e 0x45425c88a5081a 0x22bc41f8569072e) (w 0x22c445086830a9a 0x1056338828b1146 0x1c3b082f515ad 0x3b0c3f6869b065a)) (q (w 0x2a443a687d905c6 0x98459187850efa 0x15a42a6841509be 0x2294341883f072e) (w 0xa2c45188b10972 0x380440b81150ce2 0x38462540079142 0x228425c8a7f0b5a))))) (q (q (q (q (w 0x205c338828b1146 0x38600388b71c02 0x1c9c58c8a971f35 0xbd4194869b0e4a) (w 0x8cc2e6876b05ee 0xbde4b689bb046a 0x2de417b864b1a4d 0xb8c38180e1115e)) (q (w 0x37043c2877d0eaa 0x228c45884b9114a 0x205c08a86710516 0x3da2070c8a11c02) (w 0x1c45b80e10826 0x1e36484d9201e 0x3860878b691a21 0x1aca003c007110d))) (q (q (w 0x307445442f78caa 0x19ac71c4007800e 0x105632c872e8653 0x1c9a2a6c53f134d) (w 0x14fc5c445bd952e 0x173e4c8851a8b9b 0x193e0e585611579 0x1cbe341871f873a)) (q (w 0x1dae21e84470a8d 0x19c4145872f1145 0x1e00388ab0a6a 0xa2e2ad89a91751) (w 0x27343c68649154d 0x43923cfc55b1752 0x1e00388b70d7a 0x20fe202878d0a65)))) (q (q (q (w 0x1ecc21d86091d3d 0x269e2a78cf29343 0x25da220c0070881 0x26444af8241196e) (w 0x264476284410f92 0x221c12084410f92 0x313445a4441916e 0x3cfa4d4c5b1000e)) (q (w 0x39843e381310842 0x1f1e12082e712f6 0x9124d7c65b0b55 0x26a44568de30c26) (w 0x110445487c71146 0x221c00388b5116e 0x315c10e8c4c848b 0x205c4368007116a))) (q (q (w 0x9164438857048a 0xcd437385ab1899 0x215c4438245171a 0x21b2122c007116a) (w 0x313c19e4441842e 0x88a2d5c241048a 0xb6c14880750062 0x85c220825911da)) (q (w 0x9046bc80590c56 0x215c12285ab189a 0x37c2018c007116a 0xc444342238a76) (w 0x916019829c8063 0x1c45a80312095 0x11064e28e7a8063 0x5340a5810b1e8d)))))) (q (q (q (q (q (w 0x31bc21d8767136a 0x16ae29585331776 0x22d2145c40d0515 0x18ae45780070bd6) (w 0x14ec1b682a30b1d 0x1f1e0d383cc8dcf 0x3f5a436c10f09c1 0x115c34c48ad92be)) (q (w 0x16aa22bc5390b0a 0x75c5df45ab838a 0xe4c36b48ed8e1a 0xc455088a09353) (w 0x1c45a8e0f1156 0x263e2ac898e938f 0x205a4f6c6c514bd 0x19cc3e889d31176))) (q (q (w 0x14d400388b51156 0x1b147e448bb9156 0x27dc76688a293ef 0x221c01888a110ae) (w 0x20dc45d89c7116e 0x1c45a88ab0a76 0x22bc7798972941b 0x382c0df85eb0c92)) (q (w 0x27dc41b81210ab6 0x228442b82e70d8a 0x271c45b88870062 0x22ec4558007116a) (w 0x3a3c45148af941a 0x22ac01888a1115e 0x110445148af941a 0x215c626904b0f76)))) (q (q (q (w 0x221c00388b51156 0x16aa45dc9c7116e 0x1f443818a0d93a6 0x205c513c6730fa6) (w 0x22d445588a51162 0x215c4fb4a33800e 0x28cc4e388b7110e 0x27c78284fc9477)) (q (w 0x434445d854f091e 0x27e51988af1152 0x284c02a829f0145 0x27c77a850d10f2) (w 0x257405d90d10112 0x1cc0f082e9064a 0x126423c84a50ff6 0x32bc6dc87f50b1e))) (q (q (w 0x26ec4b689d30a6a 0x1f4c3e587d10eaa 0x20dc51d88a30ce6 0x221c45588a51162) (w 0x28cc45d89c7116e 0x1c45a88af1152 0x163c23c86e680ab 0x1d544b689d30142)) (q (w 0x1f4c3e587d106da 0x22d445d88a50ce6 0x22ac02a8537000e 0x27e173887680ab) (w 0x215c62687bb2095 0x22d44e388b7110e 0x1544518325800e 0x154192851880ab))))) (q (q (q (q (w 0x140401440559156 0x22d400288a90aee 0xc9602a86c3000e 0x1542c182d10565) (w 0x22845eb85cc8567 0x228c15988b70062 0x1540f28837036e 0x22841cb88e485a3)) (q (w 0x22d415988b70062 0x20dc0de8bd7000e 0x13ec20d904a8a33 0x3bd45618007116a) (w 0x146402a85450a86 0xaac28d8ccc906f 0x264437883310ace 0x1f241af836b05c6))) (q (q (w 0x36f453687d30f96 0x11d441b81030ce6 0x14a42a285431dea 0x22841cb8055114a) (w 0x1a0c00388b50062 0x146615988b70a32 0x1b441c885eb1999 0x1f2c4b6869b038e)) (q (w 0x11fc3e987550d06 0x19cc3e48991128e 0x12cc3fd83971b7a 0x1f244c88eb10b42) (w 0xc445080550ce6 0xacc45b8007116a 0x266445445198a32 0x22dc01888a10a32)))) (q (q (q (w 0xace45182d10566 0x22d428080051151 0xacc168c055000e 0x146601885988567) (w 0x146e3a2810d1539 0x97c2ccc04d049d 0x1fee16e821704b2 0x194408885111fe9)) (q (w 0x2ad453e8331027e 0x31ec66680ed0556 0x1d9209fc47f072e 0x98c657853d0a5e) (w 0x251c23f813f0a23 0x26ec4b689910d36 0x1f2c3e4875505c6 0x1a0c3398dbd0fa6))) (q (q (w 0x228445288b1072e 0x1c45a80311146 0x18ac2e582b3102e 0x1914162844c827f) (w 0x390430f90d50a32 0x18ac09f88b70d86 0x22d445182b3102e 0x2d2a09fc055000e)) (q (w 0x15dc09f82b384d6 0x1c45a80051152 0x113645b805510ae 0xea436a8c8d1b79) (w 0x16b433987d305c6 0x1c45a904b189a 0x113622680311142 0x237428cc1111f51))))))) (q (q (q (q (q (q (w 0x149630985248c57 0x153c018834d1141 0x22d436782d10052 0x290419288b7000e) (w 0x1542c1813f078a 0x2c32003c44d102e 0x24844204029891e 0x3c409940319206)) (q (w 0x275c63a405585fa 0xbcc18d413f921e 0x21ac09f894f0426 0x290c29d81b70716) (w 0x4fe0f18841078a 0x282c09f8e3f1219 0x1f8469b413f9436 0x189c2a780310c7e))) (q (q (w 0x14ec677890f1952 0x6dc0f88a4307ae 0x21041ad82e7078a 0x4fc4358a8306fe) (w 0xb9c6998b148063 0xc41f382c106fa 0xb9c435813f1506 0x1b2c2f6890c8063)) (q (w 0x429412f40318062 0x2414053821b027f 0x3b2018c2e70062 0x67c1c88c3f0bd6) (w 0x1d5434d82e31b7a 0x1f2c4b686830fa6 0x1f244c889470ade 0x284a076c39d0ce6)))) (q (q (q (w 0x194417a82ab10fe 0x36f4076832d0662 0x1f4c3aa869b05c6 0x15bc3e5896d0d06) (w 0x1f244c889470ace 0x245a076c39d0ce6 0x1a2c22a858d04fa 0x2a0428b8ca514a2)) (q (w 0x1f443aa899113a6 0x72c4fd87d30f92 0x1d8c00342c1873a 0xbce07483ba85a3) (w 0xc9630f85ad1e99 0x1a1a6ca83000d 0x276418543bb9c9e 0x113607482ef06ce))) (q (q (w 0x19cc3e987550a35 0x15cc2bc8cd0891f 0x146e2d680c88a2f 0x256240bc6590f9d) (w 0x1e9c46e483793ce 0x604010808090af 0x15f46414021850e 0x2b343248aaa8103)) (q (w 0x163c3c689bb06e2 0xea46b741818a6a 0x45431848878ac2 0x228629a84d08c63) (w 0x228e4dd878d13d5 0x2f2a3bac0e30ee9 0xae412748a581c6 0x22ae6718e3a9153))))) (q (q (q (q (w 0x2702457c53f1071 0x30ec7c986fb0ca2 0x156486d48b181c6 0x22de8498672916b) (w 0x22ee71d8a991291 0x29ba472c57b17f1 0xbce17983710a7e 0x7c22981111d5d)) (q (w 0x163c0a684bd0976 0x2d8c6ff8b6b028e 0x1c0c0e8853701ba 0x274c3e589bb0fa6) (w 0xf248bc6730fa2 0x14d467d87f50abe 0x1f4c38181c501c6 0x274c3e5896d1376))) (q (q (w 0x267c62449218fa2 0x267e2bb8f3892bb 0x1a237c46f0c21 0x38c57e461197fe) (w 0x271e002890e9383 0x21024ecc0e30299 0x12c19f49e7800a 0x144834a0b809a)) (q (w 0x28ee2b08c749467 0x227a0b8c30102e1 0x426c44f434f869e 0x227a520c8852036) (w 0xd3e1a78a41083a 0x22fa520c2d707c1 0x1b245454a5d9c96 0x297253ec8c114df)))) (q (q (q (w 0x20646ec8b9f0fd2 0x86c0038e3106d2 0x22e44e585c107fa 0x29fc46686cb0c5e) (w 0x29f46c786130cd6 0x29764448a8b0b5a 0x18d47e789af0f05 0x26be2d68ccf1516)) (q (w 0x29f60628e31000d 0x18bc4e583fd1f8d 0x14d42d68d8f1516 0x272e062800706d2) (w 0x363c4d78a7d1029 0x26bc4e586db0b5a 0x1b6e5d585ad1b1e 0x16224e5cf771ea5))) (q (q (w 0x38c440a4a7da15e 0x1b6e36d8a5c9503 0x222c4d7c9af1755 0x42b436d85ad1b1e) (w 0x38c4c646db94ba 0x2a7627f88929507 0x3502203c4070019 0xc0419d4aa18c96)) (q (w 0x270e34189c2954f 0x224a561c9b71a81 0x378a36dc6db14de 0x1b6e52e86db135e) (w 0x26be5f28bd31071 0x16a239dcfab0e75 0xdac39445a9895e 0x2a86550830a94bb)))))) (q (q (q (q (q (w 0x2e5256bc35b19dd 0x5ec0c64ae5836e 0x20ac3a7828e82f7 0x3a145cf4afd9046) (w 0xfac48d836915fa 0x240c0818f6495fb 0x24444378afd1f4a 0x224c1f5891b0db6)) (q (w 0x196c3c14afd9182 0x37b46a58b0d8cae 0x23044498afd11aa 0x28ac0608fba95fb) (w 0xbe431a8bc91472 0x138258ecf3d083a 0x15b420687eb1526 0x2bcc4818fd5187a))) (q (q (w 0x12c1fd80c1025e 0x40c3c18b1d04ba 0x90420e85af1e7a 0x19b433e82f910de) (w 0x1b2c46a83eb1236 0x2bf4003889315a2 0x129c57b40c19182 0x1b6c2ee8eb7087a)) (q (w 0x2ecc32b8bef0d92 0x26de4db8ad495e7 0x2fba57ec1c319b5 0x29fc44f82411cd2) (w 0x1b2433c86570cb6 0x29fc30f8c06963b 0x172c58e8fca9647 0x1b246cc8136963b)))) (q (q (q (w 0x4de0608e010182 0x20d25a9c369017d 0x3d944458f4910a2 0x42044488103102a) (w 0x2ecc27f86571eee 0x2c7409b8e0117de 0x343c2fd41378182 0x224440a889501c6)) (q (w 0x2bcc1c586830c26 0x3e9460c833b113e 0xfac73384ff0cb6 0x380436d8bef1766) (w 0x1b245688007026e 0x70c7f741378182 0xda47a5873a95e7 0x1c46380031172))) (q (q (w 0x7343fe473b8d06 0x41dc1d888390966 0x216c0db83e707d2 0x59c29f8182963b) (w 0x3b945e985271072 0x12b42cb859104e2 0x9c6173885b094e 0x191c3118603135d)) (q (w 0x9c2293c85b0c8a 0x2c74293859d0d2a 0x1c2c4c8873b05ce 0x1dbc3aa87030dd2) (w 0x1a0c25c85fb0ef2 0x307432a8659117e 0x22245f78bb31f96 0x230c2e580071e12))))) (q (q (q (q (w 0x1b2409b813d0db6 0x3043648ad10182 0x9c4700881884e3 0x3d9a060c0c1026e) (w 0x2c5209bc4b90ab2 0x10b41e3427194ca 0x1c86288bf026e 0x20e2293c5351d96)) (q (w 0x188c45f8fcd15b2 0x38fc86b8503000e 0x22e4365867f05ce 0x20647e586830a4e) (w 0x230c42d80c10b96 0x135a293c8890db6 0x165e20080e31146 0x38fc7e580070a6a))) (q (q (w 0x149c36d88c30b96 0x14d44f545fb8182 0x1a567e587e113a6 0x33c52b90351391) (w 0x19942f1831f0c6a 0x1ef41218e710842 0xd6c62089451432 0x77429a84010d3a)) (q (w 0x1c568866d0d06 0x22e434a8fcb1c62 0x230c44485270bf6 0x14242e580c10db6) (w 0x38c4003866d0cfa 0x304293813d0b06 0x20e2293c5fb1172 0x2c3433f45fb99a6)))) (q (q (q (w 0x392a34ac5270cf2 0x2384469898d0fca 0x369a39dce3101c6 0x22423f2c0c10b06) (w 0x2b543ec89911c96 0x227c451c3690a6a 0x3bac3f449af9116 0x2b6472584b9108a)) (q (w 0x2102532c6830a6a 0x227c5328ad98626 0x1b6c3f289af1452 0x1a542938ad1000e) (w 0x195c6c7861314fe 0x2d3a3f2d0810182 0x100441a8c691a0e 0x2fcc0db889501c6))) (q (q (w 0x20543ba885906b6 0x2a0444547758a6a 0x140c73482030eea 0x1c06086db0cfe) (w 0x196c34a852715a2 0x1a5633c87e50cae 0x1dd6310841b0bc5 0x3e9428490eb1eed)) (q (w 0x1f9629380c10b06 0x92431a8e6107ed 0x1a540608d8f103e 0x398240fc52712f6) (w 0x13bc80e8a390c6a 0x199433e83350ca6 0x1f944bd881f0cae 0x217c293888b0eb6)))))))) (q (q (q (q (q (q (q (w 0xcd609e86950d96 0x392c7a185f70d39 0x28fc4c887e1128e 0x261458586070ede) (w 0x156409b84b90936 0x288a09bc5350d06 0x87e5cf812d043e 0xcd440d813711a6)) (q (w 0x30436d85cb11ae 0xcd634a86cb0a4e 0x87e293821f0181 0x1a0c19c838b0c9d) (w 0x184c45145f78a6a 0xbe46c789cb000e 0x30419a85270cca 0x87c53a85268c9f))) (q (q (w 0x30429383350bee 0x22422fbc21f0c9e 0x20d2327c86b0fca 0xd6c1b6831f1b3e) (w 0x19b417c877b19de 0x149c40a8b2d03ba 0x14d419a86950d96 0xfec3c147e58182)) (q (w 0xbe42d7867d0ef6 0x149c120897b0cda 0x16bc76580068b5f 0x193c3f283350182) (w 0x3b2c19a45f78bee 0x8a43e7464f8182 0x4dc66988451ec6 0x1b6c2e583530972)))) (q (q (q (w 0x156419a86950d96 0xbe434180c10bee 0x193c003866d0a4e 0x1c336867d0a12) (w 0x160c2fb84d90c9e 0x16bc44f42298182 0x23840608e31000e 0x1a5436586bd0452)) (q (w 0x1c71880c0866b 0x1af411488e1175a 0x299a1a9c6950d96 0x227c1208fa51cc2) (w 0x20bc10f90ed0c6a 0x30475e852706a6 0xd4e34a86bd0452 0x2c2c293c9bb1581))) (q (q (w 0x87c48785350972 0x238436d89250182 0x1a5436586bd0452 0x20bc19a8508843f) (w 0x1af41148353043e 0x30606085830d2a 0x14d43658f7f11c1 0x2b4448784b90182)) (q (w 0x18c210fcad10cea 0xda447086cd03d6 0x213c3a1873912b2 0x4540718f190f0e) (w 0x8a61778505105e 0x203406681d51b59 0x1c40ab80730f3a 0xc3c1048a4502a2))))) (q (q (q (q (w 0x3f34427900b06e2 0x336003888505ce 0xda478585b90611 0x1c2c3f080cd11c2) (w 0x2c2c3bc8a3f0dd2 0x8f412186590cb6 0x2a2c4538679124a 0x246c29a82ef0972)) (q (w 0x33606080070452 0x334184c943174d 0x1c114891b0a12 0x33648780c1043e) (w 0x87e06083090cfd 0x2cec37d84310291 0x20bc415811501c6 0x3047f985d9124a))) (q (q (w 0x246c70d88e106d2 0x87c48d86c9043e 0x2eb4066890f000e 0xaec0c640cd819a) (w 0x336066889e831b 0x28bc10fc74f0e89 0x2d041f4422992b2 0xc2c104835b04be)) (q (w 0x1de438186e90e82 0x140c41780e3160a 0x42b46a58535124a 0xbbc06686cb05ce) (w 0x8f47bc42bb8182 0xaec71888e08613 0x1cc7d14335913e 0x33c3c689f3101a)))) (q (q (q (w 0x29dc3ae8dd9109e 0x2eac47b83690a6a 0x238419a882f0a06 0x30417780cd0576) (w 0x7a442742bb913e 0x2034294853f01ae 0x1bec51f8ff909ae 0xda44ac882b0e72)) (q (w 0x23dc41788e101c6 0x380427f8ea3124a 0x30415d891b0652 0x13fc5d640d7819a) (w 0xaee06b8007019a 0x1c3368b9f0199 0x38fc470433581ae 0x31a21a9c0d7000e))) (q (q (w 0x18d4067825d00be 0x108433285e3063e 0x28643ce82431ce2 0x376410f4431928a) (w 0x19b4066843106b6 0x20bc1a981dd0182 0x1c5688535066a 0xaec48d889f01ae)) (q (w 0xff479388f6819b 0x35c003889f019a 0x1c55f889e819b 0x284373421f81ae) (w 0x38fc470836d06a7 0x1f842c785890936 0x26ec51f87550f1a 0x87c4928c630ef2)))))) (q (q (q (q (q (w 0x33442781d10a6e 0xaec48d8335105e 0xc9c00180d7000e 0x154425f40cd8182) (w 0x87e1b88a3681af 0xaee11e82cf04b1 0x9a43118da51629 0x10c631785c0866b)) (q (w 0x1c044b687531959 0x83a25fc36b0df6 0xaa47ce4551871a 0x369410d84308553) (w 0xa8409144318b5a 0x177c30987608b5f 0x29e43ec822f1322 0x352a2dcc68315aa))) (q (q (w 0x266406645f78a06 0x304410862f87d6 0x3a45878a708c63 0x3f3448288410802) (w 0xb9c8568007066a 0x3344cc8e3f0d96 0x30429a863107d6 0x38dc48143359fce)) (q (w 0x266406046319042 0xcd431880cd0c9f 0x3804410433587d6 0x1fa47a581228c63) (w 0xc610876d0e9e 0xda425c82ef064e 0x2aba091c3970d06 0x48c2da85b31586)))) (q (q (q (w 0x26ca091c3690d06 0x1fa44fa45b39f7e 0x7fc6458c210ad2 0x16b43d487690b72) (w 0x1a0c09188250bde 0x206c1b485b3019a 0x172c3388e011052 0xbbc43983270006)) (q (w 0x12e40608387000e 0x240a091c3350c62 0x48e06081230c5e 0x3320ffc62f0181) (w 0x234c2b4c3eb0e5e 0x48c19a853503fe 0x208c29a85688247 0x48c8628bad09fe))) (q (q (w 0x1aac54c8b5e866b 0x13d427c854f0206 0x38e40914569872e 0x3ac1508cb48b67) (w 0xf2c5af8acb01b2 0x1fa43aa82e314aa 0x184c3b084010fde 0xc9c00185cb0bbe)) (q (w 0x153c6f245b5872e 0x8bc5438a9b036e 0x195c33588250b6a 0x14a434183970b66) (w 0x208c09184ff06d2 0xcd400382ef0a6a 0x2a435745b38182 0x196453d86b30d6e))))) (q (q (q (q (w 0x1afc1e085770caa 0x208c27f85b3019a 0x2a629481230a6a 0x16ce09184ff0ced) (w 0x3342dc86571bdd 0xbbc09184ff0b66 0x30419a800706d2 0x1d5456f45b38152)) (q (w 0x16cc41187e30b6b 0x17be19a800706d2 0x13341fe8d9d1e25 0x180c32485b50ef2) (w 0x208c2f78f0b0d3a 0x1c05483690b66 0x2a60608395066a 0x195c2d9ca7f0199))) (q (q (w 0xfb427b45ef973e 0x210c0db854f1bd6 0x29dc3418a871536 0x363c2ef822f06d2) (w 0x2e7c32c865705de 0x3042f783970a06 0x1aac08087ee8c5f 0xfdc0938d130a9e)) (q (w 0x176c12c8e610412 0x18bc30986350ad2 0x39c42f783970d92 0x2e7c33f86570cb2) (w 0x1c17780a90a06 0x21cc09180c1066a 0x12940c040a9878a 0xe2c6ec8c048203)))) (q (q (q (w 0x43bc1f483e706b6 0x33430984010d06 0x42b41f590d7104a 0x3a8c41186cb05ce) (w 0xcd605481231036 0x3ac3b390690659 0x135c4d687a701b2 0xb8c4dd840513a6)) (q (w 0x1a9c3f787e90fda 0x14d417783270006 0x184c1d484010d06 0xfac46b80cd11b6) (w 0x1c5d580c11a96 0xcd428190ed218a 0x23522b4c0a90246 0xcd42b480a91c02))) (q (q (w 0x48c19a85031a96 0x2372091c8930153 0x7f40fd80351916 0xc9c00189bb1842) (w 0x7ee0548814806b 0x7f62828b671f59 0x33343b285130691 0x3804091433588fe)) (q (w 0x2a4445412383f6 0xea40df8abc83f7 0x2a444843498ac2 0x7fe0ff85f70ad3) (w 0x176e5b68eef1671 0x2a440a81ff03f5 0x7fe4d380cc83f7 0x332099c133000d))))))) (q (q (q (q (q (q (w 0xe2c1cb85ef9002 0x18be0fd81230182 0x1a0c2ac85351579 0x15a409183eb019a) (w 0x7ec09181cb0c5e 0x18be1ad8dd88ad3 0x15a405490c51029 0xfac6d180cc8153)) (q (w 0x48c054800706d2 0x10842f140a983f6 0x7ee78a888a8247 0x15a6469836d1081) (w 0x16a2318cbad000d 0x12dc5de45a983d2 0x8942038d3e8ceb 0x1a560868cf6880f))) (q (q (w 0x14241c3c387000d 0x1aae31880a9027a 0x1aac27f8abf1125 0x18c2355c631000e) (w 0x43439b46af953a 0x144466682ab054e 0x110c4fa876108fe 0xc9c00187e30fde)) (q (w 0x3fe2153c3970d06 0x1994403831f019e 0x25143e28e7114ae 0xd6c1b688431432) (w 0x1c0c1e883cd058a 0x24542e582a70eaa 0xfac06681c3072e 0x19b405480c10d5e)))) (q (q (q (w 0x18c427f8911000e 0x1aac31884ff11aa 0x2a409e8508854f 0xa9e1c382a70c62) (w 0xe2c1cb8b230199 0x13fc46945118182 0x38fc15346ab91aa 0x38fc00342a7800e)) (q (w 0x4f426c85088d5f 0x18c415385830152 0x42ac35190388db7 0x9dc33682fb151e) (w 0x369431180070a36 0x4f428484211fc2 0xa9c2c186310152 0x1b9e2d680c1064e))) (q (q (w 0x2cc5a7905f12c5 0x30435780a9030e 0x1b9c32f8359063e 0xcc231822f00a6) (w 0x107c6018013176e 0x2a3c54f90ab0842 0x4f4284866d05f6 0x9dc2c186310152)) (q (w 0x369431180070a36 0x9d2059c5ad054e 0x139c27783f706aa 0x2a3c20380b31a16) (w 0x304193827705f6 0x1c28d85ad0cda 0x2a409e85092156 0x369431185830c62))))) (q (q (q (q (w 0x102469f40b3854e 0x2cc0058201040e 0x2ad2059c0070cda 0x1c044c887531942) (w 0x284c21d81f90df2 0x2af41b5835f0aba 0x1a0c41f8c771512 0x22640ee83970a6a)) (q (w 0xc05988951116 0xc9c35780a9054e 0x2ce15385ef0182 0x184c30383a10d4d) (w 0x1f842f186990d3a 0x28fc12184211322 0x3cc26b879b0ede 0x5f400380cf01f6))) (q (q (w 0x37a20c3c68311b6 0xfec3708167038a 0x3dd467484e70842 0x3c9411e8bd90612) (w 0x2b4c46b8535030e 0x2a406088d3157e 0x1b6c35786310cda 0x2cc40080cd000e)) (q (w 0x1bf434a4167854e 0x28641ad83cd0ea2 0x3dd402f804f07f6 0x8f45ec83091a9e) (w 0x2a40ee80070cda 0x3340608167072e 0x61e15380b31002 0x363c1fd82430245)))) (q (q (q (w 0x1be42a789ce8247 0x17c025814d1a06 0x9d6121842104ba 0x31a408389b50aa5) (w 0x20fc29a8c671ba2 0x9d43cc87930802 0x142409186130c6a 0x3c9406780fb01e6)) (q (w 0x4f41938003030e 0x2b442c186310cda 0xe5c05481dd000e 0x200406680c102ce) (w 0x10c2091c2a70166 0x1c56882a70cda 0x2ce059812302cf 0x30419386bd0779))) (q (q (w 0x1c56880b30d5e 0x33434184968167 0x369453f861303f6 0x222c05480c10b5a) (w 0x31fc0ff4123906a 0x2cac3c687670b12 0x26ec250849b00c6 0x318c3c48c6b1bbe)) (q (w 0xc09188950802 0x1abc5ab80c1064e 0x20d429b88990152 0x1c9a091c2a70166) (w 0x2af467a8cff053e 0x20fc1ad835f06d6 0x21241cb8b890d06 0x2cf406780dd1076)))))) (q (q (q (q (q (w 0x61e5ab83270006 0x21141cb86830ead 0x14d40c341ff91ae 0x59c1f580cd03fe) (w 0x1abc059866d0182 0x48c00382a70152 0x48e1ca8c868167 0xc320b3c9d10b11)) (q (w 0x37c0318b8f1636 0x14a45b98cc8830f 0x1ce43808a1083ff 0x4340a44275860e) (w 0xc1c39c870101b6 0x2a406080b305de 0xcbc1548988854f 0x135c25e801f021a))) (q (q (w 0xc2e5853f1bee 0x1ccc4b080db064e 0xbbc1838739147e 0xa9c05480c10166) (w 0xaa64258c98854f 0xc1e0a580d11369 0x8f41678fd10575 0x22ac06642bb84d2)) (q (w 0x30405480b3065f 0x714633435587d6 0x12dc0ff43bd821a 0x7fe5de8dc3140e) (w 0x7fa203c5451ea1 0x3c0c2ba841b1982 0x38c0f58be9080e 0x1b3427f80a90166)))) (q (q (q (w 0x34020ffc893106a 0x2d242d9440785ca 0x195c20388070382 0x210c5e686cb0cf2) (w 0x7fc7518fe70576 0x2a405980c1060a 0xcd43b041ffa15a 0x27d429e8f4b0886)) (q (w 0x33426b8683066b 0x19dc51f87e30a22 0x1ba43a787e90d92 0x256441587330e72) (w 0x21141b48b090802 0xc2e5883b1092 0x3041778305064e 0x101e27f80b30152))) (q (q (w 0x38d429481b70b45 0xbbc1b483970b72 0x11247e985a2883f 0x2ef427b8103083e) (w 0x107c2a788ba883f 0x37bc36486570cb2 0x13fc05980a90182 0x332203c1ff080e)) (q (w 0x101e27f84070cee 0x1d3c3f487e30669 0x20ac39986e90eba 0x1a0c1cb80e312b2) (w 0xc9c00185cb019a 0x245405480c105de 0x2cc46a83691222 0x107e1178cbe866b))))) (q (q (q (q (w 0x14447048ab909d6 0x19dc53f86bd0cba 0x2a4060882b0e7e 0xcd405983691222) (w 0xcd60ff840711aa 0xda405482290181 0xca405981ff11aa 0x7fe1538355066a)) (q (w 0x224415d82e717a5 0xa9c420886b060a 0x2a2c0ff80b30d9a 0x265c06042298d9a) (w 0x8a446980a90166 0xe5471a422983fe 0x2cc1f5832e854f 0x2a411489030182))) (q (q (w 0x26d40a540a983fe 0x33432780a88167 0x3cc420a40a987d6 0x3062bb865514f6) (w 0x2954066c3fd1215 0x7942a541ff92da 0x111c21e859f0b4e 0xaee1cb8e348453)) (q (w 0xcbe177839715d5 0xcd625c85350999 0x222a1aac38d1351 0x1afc4298add0386) (w 0x1c0c664814703d2 0x12e408784df0f0a 0xfae05488970826 0x1e415a80891e05)))) (q (q (q (w 0x15cc2c885950ff2 0x36ac1f78c330af2 0xbe45a2888b0ee2 0x19b433d8db11562) (w 0xfac06780e3000e 0x43c26f87850e06 0x104c25c88530d7e 0x1e640a80a9112e)) (q (w 0x3c0c044c5450b51 0xad627f84a917d2 0x1a1f5c5711e05 0x176c003440786fe) (w 0x42b42f48894882b 0x225a218c0a9112e 0x3e0a21ec0a90bd2 0x11260dc80db06e2))) (q (q (w 0x12a636e87191ea9 0x3dc5ff8d870f2d 0x192468a44df94c2 0x1724302876689cf) (w 0x3540728e151632 0x376c35086490d0a 0xbbc1b88e0714da 0x1f2c4b687d30dd2)) (q (w 0x29b423b8b9a81ab 0x1f244af837101aa 0x7b46b0858e88ef 0x1f444e98763036e) (w 0x245c3398007102a 0x214c44c888d10b2 0x227c29b8431113a 0x289c62f881489df))))))))) (q (q (q (q (q (q (q (q (w 0x22644468b4b05c2 0x10c444e883510a6 0x386446e42e18d8a 0x16140cc85150936) (w 0x226444685351a42 0x1f2c4dd811d08a2 0x227433987d113a6 0x1c8a0cccf030862)) (q (w 0x66c39385150936 0x14d469085851c0e 0x274c4c4839f074a 0x1f4c3e587d105c6) (w 0x1c17786730332 0x226444681e30ec6 0x1144218889d10a6 0xbac27141999e06))) (q (q (w 0x163424c8b4f03ce 0x1e043e8805f13a6 0x20540e2810d0ce6 0x15f42bd8f030332) (w 0x227441a82e10a9e 0x20dc00341998862 0x6620f3c35b06fe 0x8da0ccc89f09de)) (q (w 0x115c44c888d205a 0x2a8c1968649074a 0x10426e80d709c2 0xb8c2ad8121130e) (w 0x257c3e5896d0fa6 0x19cc3e889d30f92 0x6644488431113a 0x222463c8d848083)))) (q (q (q (w 0x35e218889d10a6 0x35a0ccc3011449 0x522020c89f0082 0x16f2031c06301be) (w 0xaca06bc233046a 0x14448857710a6 0x224c44f8431113a 0x145450940418082)) (q (w 0xeac0cd847b046f 0x16242c28457050e 0x1a0c564894714da 0x274c3e5896d0a6a) (w 0x1f244c8868b0fa2 0x1020cdc5610ce6 0x13c84442e18ac2 0xa40438b930162))) (q (q (w 0x2c62b082c08053 0x2272050c0a10545 0x1732151c8970152 0xb06445883503f6) (w 0x329a1bfc1bd0e79 0x1e5c09581630a46 0x14040f880f101f2 0xbcc4498891000e)) (q (w 0x2264446819b1332 0x138e218889d0d06 0xd8423f8fc111b9 0x2ae46ed89470556) (w 0xb8c37489bb1322 0x743e987cb0f92 0xec277c6731b7a 0x3dc07a80070f2e))))) (q (q (q (q (w 0x2274271883501de 0x33c44c888d0862 0xad43fc44e38752 0x20d40db81c70d92) (w 0x22641b4837f065e 0x2bf215ac4311116 0x6f416044f7821a 0x173a160c88b106a)) (q (w 0x1bec37c852f12c2 0x83c0a38c8706d6 0x434107c1c309ee 0x1c16080f7102a) (w 0x22344cc8891056a 0x2a444b83a9019e 0x2c6215ac4311116 0x13442698c8b003e))) (q (q (w 0x251c01f86510ade 0x264436a832d18f6 0x1f240a482e31376 0x19cc3ac87d30f96) (w 0x138c44e8815021a 0x33c44c888d0862 0xea4107401f8752 0x22740548897021a)) (q (w 0x33c44c888d091e 0xfe00f888b0752 0x224c27782b51139 0x3634003803b1d96) (w 0xb0401f881501ee 0x22341d4801f1116 0x1fe200fc0cf1132 0x71c448889310ba)))) (q (q (q (w 0xda45758c510396 0x33c07b800705de 0x1044458395113e 0x315441a403f803e) (w 0x104445889d007e 0x946d7403f803e 0x298c26a86a10512 0x26ec4b681171a56)) (q (w 0x1d3c73989610e0e 0x192c32486870e9a 0x224c01d8757107a 0x3e43368a030f2e) (w 0x2264446800701e2 0x225c1ca889f019e 0x6f40fd803f0152 0x14fc00f80411116))) (q (q (w 0x7ec0de8773106a 0x222c1ca80cf106a 0x419a107c01f0082 0x1afc6098fad03fa) (w 0x239405481e50aee 0x224a0fec5030256 0x28bc3a781fd15be 0xda4628830b1122)) (q (w 0x3dc6c6800705de 0x227c067803f041e 0x7c020888b072a 0x7f629a8c86807f) (w 0x265c003866d0781 0xa261ca848e841f 0x83c44b8c851121 0x257c144889d0152)))))) (q (q (q (q (q (w 0x22340a386f912c2 0x224c086889f1132 0xfc40a81c303fa 0x7c020888b072a) (w 0x49c6be401f819e 0x7b40af81651b0e 0x14bc0b681aa807f 0xa0405c869f012a)) (q (w 0x1c141b583c9058a 0xbd402f89b501ae 0x312c7d38c6f0c96 0x70c401839501c2) (w 0x1c0c1718755022a 0x347c4b687850e22 0x104c6e0877d1376 0x20d425981e90972))) (q (q (w 0x26ec1f78d1f0ff2 0x37043c2877d0e06 0x222c44c888d022a 0x2a444b84130862) (w 0x225204ac8910972 0x222a070c43d0196 0x38444f84311d96 0x1fb44e98cfa82db)) (q (w 0xe742b081ab928e 0x774070889f03fb 0x5b400390c5102a 0x2222070c4311116) (w 0x40c08a816d8f9e 0x26d45c7420f8862 0x10c40e5888a856b 0x3dfc081816c8583)))) (q (q (q (w 0x19b4218888b1ed6 0x5b629a84b9000e 0x105a17ac0e11122 0x156c3cf8aa90d0a) (w 0xda43ae80d901d6 0x10c4445889905ea 0x14d4054889708a2 0xb0616080e11122)) (q (w 0x10c444585271319 0x1a17ac8910a6a 0x33c17a43c181ee 0xf261b4875c85eb) (w 0xb0607082f50581 0x7ec0eb83531cad 0xf2400380f7106a 0x257c3c687e1127a))) (q (q (w 0x1dbc4dd8a3f0eaa 0x12e429a898d0ef2 0x222c0548897111a 0x33ba1a9c0cf0862) (w 0x222c41a81d70a6a 0x15f406144178862 0x105c44f88e51e06 0x3c40fd87970256)) (q (w 0xf2400380f901ee 0xd4c44885030a6a 0x33c16084311116 0xd4e4a0800681ef) (w 0xd7c3aa87110361 0x41bc25e84bb06d6 0x33ec6868aad0f2a 0x62a0d8c53503ba))))) (q (q (q (q (w 0x1de425587550db2 0x12dc26188a11e06 0x5f40d8854f09fa 0x4e45ea804d00a6) (w 0x23fc3bf824d0076 0x22344a082f90716 0x77406780a91132 0x14d459682f51116)) (q (w 0x14e08188150862 0x1fe4029801f1111 0x10c4445853503b6 0xb0407b8815019e) (w 0x12fc6658b8a803f 0x12ec200849b0df6 0x319c15481470c92 0x2264446801f1f26))) (q (q (w 0x10c444581dd019e 0x7e07b88150a6a 0x7c1ff84a11391 0x3dc40a81dd0a6a) (w 0x7e218888b019e 0x14e223857b1a71 0x2aa207bc2fd000d 0xe3a09cc6850a5a)) (q (w 0x2ab44ea8a7d04f6 0x47c76b83690396 0x14d41e484b91ed6 0x2264446855b02da) (w 0x18ea08fc4311116 0x47c448416d9376 0x3c3200fc01f01c2 0x42e41e98d4104f6)))) (q (q (q (w 0x1b1c243411f86ca 0x1f8c589418b9f22 0x68c80041b18ef2 0x60c3818755079a) (w 0x76e1b681cf0e16 0x14fc0d8870b0309 0x1074120898a84f7 0xb061c180068553)) (q (w 0x1a109c213000d 0xc8400342f5863a 0xc7618f800685fb 0x1a18fc377000d) (w 0xc8c003432186fa 0xc6e18d80068647 0x3fa1bbc945000d 0x3ec00340ff860a))) (q (q (w 0x3ce079800681f7 0x1a078c0f1000d 0x19b400340f981f2 0xe0e337800686fb) (w 0x1a10cc219000d 0xc141c442f985f2 0xc5618a80068713 0x1a17dc2fb000d)) (q (w 0x86c003437b86f6 0x88611080068437 0x8b2112c225000d 0xc141c2422d860a) (w 0xc5e18b8006870b 0x2cb21c7cb17000d 0x2a7c0034417860a 0x10f65588006883b))))))) (q (q (q (q (q (q (w 0x1a223cad1000d 0x30ac00344519836 0x123e6008006890f 0x1a255cc23000d) (w 0x307c00344e38efe 0x13de604800689df 0x30da288cc0b000d 0x311c0034515860a)) (q (w 0x149e45e80068a47 0x1a2a9ca2b000d 0x2f7400345919b3e 0x16a64aa80068b3f) (w 0x1a2d9cdb5000d 0x219400345b99a6a 0xd5e1ab80068b7b 0x1a053c0a7000d))) (q (q (w 0x220c00345c99aa2 0x176e37b80068b9f 0x1a2f1cb25000d 0x38a400345ef98b6) (w 0x18c65e180068c0b 0x1a31ac3051e2d 0x256c003464f9ede 0x19be1828f1e8cdb)) (q (w 0x1a33bcf33000d 0x3cbc003469f9e7a 0x1b6e79480068db3 0x1a370cef1000d) (w 0xee400346e7982e 0x1bde77480068773 0x1a383cf8f000d 0xc1411347199432)))) (q (q (q (w 0x1cce7178006844f 0x1a39bcf6d000d 0x1f6c003420b8416 0x1d0686280068e7b) (w 0x1a3acca15000d 0x2e8400347639a0a 0xc1618285d68ed3 0x1a0a0c141000d)) (q (w 0x426c00345d78f9e 0x1dfe5a880068edb 0x1a064c0c9000d 0x30bc00340c5818a) (w 0x143e28780068f07 0x1a3c3c8ff000d 0x1184003478990f6 0x1e4e850800688c3))) (q (q (w 0x1a018c031000d 0x4084003434f869e 0x1ea640b80068f3f 0x1a02ac055000d) (w 0x19ec003451b8a36 0x137e26f80068cf7 0x1a107c20f000d 0x43459340078552)) (q (w 0x14a154c90d117e 0x48415347cf8a02 0x24347be8936854f 0x1f961778e248fb7) (w 0xaa60dc80dd0551 0x2fd4400c5eb120d 0xbe443583d7069a 0x7c441086710552))))) (q (q (q (q (w 0x200e0f589e710b2 0x1b6440bc5ed1209 0x208433882a91122 0x7ac4f3885903e2) (w 0x11fc69742a99006 0x251c1ad8117023a 0xe2c1f489890d4e 0x1a0c3678a5f05ce)) (q (w 0xbbc6928379138e 0x238c43589090062 0x1ba417188bf0552 0x26443e5896d0fa6) (w 0x2082353c6730f92 0x19cc3e986a71c7a 0x4346584803917e 0x38cc1f282e5100a))) (q (q (w 0xd6c40189c70d8e 0xaa4177883701c6 0x19cc3e982e3117e 0x279a401c6a71042) (w 0xcb43288d1f0dee 0x26ec3e982e3117e 0x1a9c41086730f96 0x271c45f83a91006)) (q (w 0x21ac15488030db6 0x22fc3538821021a 0x67c4a346a79122 0x3c1c448419f833a) (w 0x200e7a784d28def 0x207e06e81b9164d 0x1b9c42c86f713cd 0x21ac15486a70d9e)))) (q (q (q (w 0x1a9e0328df28553 0x241c4488e931209 0x1bde43585eb0bda 0x182c32384630b85) (w 0xbbc0be8d2488c7 0x14ec06a8672907f 0x155c23b858481ab 0x1f442fc89d301aa)) (q (w 0xc29d867314da 0xc7206ac371064e 0xbec33444778cce 0xdec19145578d1e) (w 0x14442e2466985f6 0x21261af8a5c8a23 0x2042425c4650fb9 0x2a822b9c5730a86))) (q (q (w 0x20b242fca2f12da 0x3a6a432c93715e6 0x7b4168487b8d06 0x1a342bd86b29107) (w 0x229e6a286729147 0x1ea245ec6c90b71 0x1a223d4cd6b025a 0x279c42646898aee)) (q (w 0x23fe018889091ef 0x361c09280731af9 0x26c2484cdfd02ca 0x12e44de8433085a) (w 0x37ac3fc490b8a6a 0x4946b181c90faa 0x57c6c389090206 0x1f562ad84d903c6)))))) (q (q (q (q (q (w 0x109c41a8e931089 0x121c1a748339066 0x382c0df810310ce 0x14d42ad84b915b6) (w 0x20547498826869f 0x20cc3ea8813104a 0x33c1a784d90a0e 0x3e142ad85351216)) (q (w 0x17ac2f680050972 0x24447498912869f 0x13641a7886f1126 0xd3e2f585ed000a) (w 0x22243dd819b1199 0x231c651885b1182 0x141a78003166a 0x24dc09b8922869f))) (q (q (w 0x13644958c791d26 0x365c19a41379102 0x1df44af89bb0f16 0x4dc29a84b91276) (w 0x3d2209bc55b113a 0x121e09b89191102 0x12e40748b37126d 0x261c6fb47d586e2)) (q (w 0xf8c14690b50206 0x1f541d987d707ce 0x7c4440893b1256 0x1f84594876f12be) (w 0x14fc25c8c35147e 0x21341b881371232 0xadc76d47d5890e 0x153c2b689370766)))) (q (q (q (w 0x28fc3f08b290faa 0x213429f8c3506e2 0x7c444084b9090e 0x220437381371232) (w 0xade09b891903e2 0x17c7a48bb91099 0x1b4c44e892b1262 0x246444084b90802)) (q (w 0x20b4071810f026e 0x6e43844487856e 0x3e7c749884d1256 0xadc416888109b2) (w 0x246436784871246 0x3ffa09bc89d026e 0x2274440876d0efe 0x4de1a788cb026e))) (q (q (w 0x232c440876d1139 0xd3e2f4892a856f 0x1e4408611000e 0x23f4097869f069d) (w 0x193c17c8653000e 0x4dc486889d1102 0x1e15b89231196 0xb5215bc1bf0991)) (q (w 0x1f7403b84af0116 0x58c62280a31da2 0x22040f885012182 0x23241368269098a) (w 0x22e09688fd0602 0x35a442681bf1901 0xcec1c5815f019e 0x24dc04589190ac2))))) (q (q (q (q (w 0x4b447e8301144a 0x121e2b08d6e85ab 0x9a4051884b1725 0x12142498b92895f) (w 0x65c257841b09fa 0x55c03b8171010e 0x5c647e84c5025a 0xe040b88d6902b5)) (q (w 0x289449b8487109a 0x22c48c833b0716 0x9a44bd824d05aa 0x4b447e83011192) (w 0x35a44a88e5482e3 0x1dc3c5815b1322 0x5c463982df1bf2 0xcec1c588c904da))) (q (q (w 0x24dc04589190ac2 0x4b447e8301144a 0x202c68e8df882e3 0x21346b4815b00e6) (w 0xcec1c58171090e 0x24dc04589190ac2 0x4b447e8301144a 0x78c6ba884c82e3)) (q (w 0x24642b08171036e 0xcec49b838b0116 0x4b447e8301144a 0x5c618989368117) (w 0x8fc76382ff1491 0x22c007889d0ca6 0x5ee0bd81968117 0x22720cbc9351139)))) (q (q (q (w 0x93644090b50872 0xb561d986c507cd 0xa361468313126e 0x5c44f0810118e5) (w 0x6fc126826d051a 0x140448c8197109a 0x22e045812d17da 0x78c42681b70301)) (q (w 0x24640f6880b094a 0x232c486808b03e2 0x3bec12c408b826e 0x119438e410184be) (w 0x18220b8c5771f22 0xda434e8d4108be 0x9363628a40832f 0x162425085550e45))) (q (q (w 0x3804486428d8b1e 0x2a42f4890685bf 0x10e65d189388703 0x240c22fc5350e5d) (w 0x241216fc8d305be 0xd5438944658bd2 0x3ac37485b5155e 0x243c065846481d7)) (q (w 0x2a448382df06ab 0xe0448642df921a 0xe048568904890b 0x60216fc2df121a) (w 0x132c6ec438183aa 0x121e29a83c906d2 0x21ac44886c51ded 0x224447481008927)))))))) (q (q (q (q (q (q (w 0xf641ea82990526 0xc9c72883b50926 0x224448789ed05be 0xf662cf889087ab) (w 0xe541958e1713f5 0x1ac17a88bf05da 0xb8c1c1821b0db2 0x1e4c16f86730fa6)) (q (w 0xf641e08841037a 0x19ca1ecc35b1122 0x3dc18e44938162 0x13261e08164895f) (w 0x6f40ad83c11081 0x27e416f44cb836e 0x29c85284cb07b2 0x29c852821b1c5a))) (q (q (w 0x1e4c1ab813a87b3 0x29c85283d9111e 0x4fa09dc8910436 0xeec10d80a7140a) (w 0x4ec469886b1122 0x4fe37b82de814f 0xd5e45f86a307a9 0x87e24c8603043d)) (q (w 0xb9c362809f11d2 0x179c482409f8062 0x18fc10f86448777 0x210452181b70d8a) (w 0x234c01882e703c6 0x286c1ad90be843f 0x1fec0808e510412 0xb7c01882e70d8a)))) (q (q (q (w 0x78c420809f117e 0x189c1dd8357036e 0x224404f8907043e 0x6dc52181e31082) (w 0x234c16f813f06ae 0x27e30f88008063 0x1f4472889d31a91 0x19cc30684991206)) (q (w 0xb9c31f86450552 0x21ac36286e1036e 0x126472c4101902e 0x38cc35c854f0c8a) (w 0x1f4c3e882e313a6 0x240c08082ef0ce6 0x1b14173809f0552 0xc441088bf11a6))) (q (q (w 0x3b6a04fc6f71122 0x20fc45f8be10b2a 0x19546d383791082 0x1b143578d951af6) (w 0x27c486889110d6 0x2b22018c8d30062 0x164831409f89e2 0x4fe1238f788203)) (q (w 0x87e4b68d370b85 0x1ad21abc6c51a31 0x1b1c2d343798ee2 0x15643da43bb9f42) (w 0x2b21eac99112be 0x387a04dc09b093a 0x88419143d98d86 0x33d475a8a50893b))))) (q (q (q (q (w 0x1eb43d88ccb0dae 0x132e34b86090f4e 0x391a278c5610d15 0x224a2dacc3d073a) (w 0x24ea070c32901c2 0x227407088910972 0x179e5258a930ce6 0x179e2f387eb1b99)) (q (w 0x168c5f384ad07d5 0x1b3c0f885011cc6 0x1a2e2f5889c87d7 0x179e2f3888b0862) (w 0x227444688990335 0x132a34bc88b0862 0x27c22b8345050e 0x1a0c4a390610a6a))) (q (q (w 0x104220888a868b 0x7c44e44cb8bce 0x361444e44cb8996 0x222234fc5cb0652) (w 0x1a7c44946f78512 0x38c7fc469f8996 0x38c0668c608e27 0x2272066c96d06d2)) (q (w 0x22222ecc0050bb2 0x20d438ec079012a 0x26ec2ec88151a3e 0x1afc20984db0efa) (w 0x224425c8005113a 0x227c26588930d3e 0x77469044cb8bce 0x136e29a80a9113a)))) (q (q (q (w 0x25b44c889d30689 0x19cc3e587c90fa2 0x226426d888b0082 0x2a444e85b1111a) (w 0x222c367863c89b7 0x251c4ed839d0c26 0x12b433987c91322 0x15dc781889f0c16)) (q (w 0x179e00288910ae2 0x31c40e089d90359 0x1c0c4c887f9169e 0x1f4c3e484b305c6) (w 0x10436786730b4a 0x1444890ab0bce 0x227440a84db1126 0x6b626588970152))) (q (q (w 0x3344a380c5202d 0x1f2c3e486e91322 0x227435186730fa6 0x21f478145a58152) (w 0x42ac30f8e410d86 0x2a444e80051122 0x2d3c801814c8bcf 0x6b40db81f303d6)) (q (w 0x16943e9888b0e06 0x224c2f3889f0ce6 0x2a444e881509b6 0x37320d6c4cb112e) (w 0x222c33987c91322 0x2274002889107d6 0x6b426588970152 0x224c0588696835b)))))) (q (q (w 0x223444c8673035a 0x132c44b80a9113a 0xfae24389e4835b 0x179c44584411125) (w 0x22740d6889f0082 0x6b626588970152 0x187c44f90171b79 0x110630980a9113a)) (w 0x1104265c3eb0189 0x2272220c0a9113a 0x132e44580a90996 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,1491011),(2,15100485719),(3,1116998818513469492),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,702641815212294172),(13,69952773377026010453851045877095014422),(14,572023676820955181),(15,16711483489),(16,1207024627612819469),(20,69520577224711166858862737),(24,140202094542912),(25,1613965),(26,69288483996734505005521608700338806790),(30,6896712543703496529115799158464532),(31,65289927228428767869436049),(32,12953387134),(34,1148544913942167758),(35,1788117074863382532),(40,122607224676495),(41,1148544363515281623),(42,1121499671577124916),(49,1261037034399776773),(60,631424683969674035135299911767),(64,9408956492909435781240),(68,9445746394416463192209),(69,9150454339408713138229),(71,1013422626637553797),(73,105565801275548),(74,9187491976282533978137),(75,47522051017481406482645613344060481540),(77,10035384578061885341704),(78,548888),(79,69827109421148),(80,63144820406093088244263744185708281888),(83,1031441972680376372),(84,2040039),(88,113945944516667357480370241),(89,119996218070688392208891922),(94,69827109290044),(95,572004985794428953),(96,77380661398322226696749271),(97,8191327264457945718919),(98,127008962437172),(100,125909249400884),(101,17114800357),(102,15385971792057440051225),(106,4464548962834013659165),(107,2150190453584585946951140925186069),(112,136904567349416),(117,71946615454893885404532181083632271381),(118,4686017988555683930167),(120,84122639949876),(121,86321663205428),(123,12013690932),(124,84122639835188),(125,86321663090740),(127,684629066775560245),(128,896320791733747847),(132,3468379716618840866835),(137,423386195876323335),(143,940931155286197499954991570976),(145,3394493673777054031892),(153,1121499673254854708),(154,1071983720276615343),(155,136352394567734),(156,436900847008841760),(157,8449572640197643345972),(159,127008761045127),(160,1040457420957360180),(161,38387453493361538668937248),(179,38387453493361539474243616),(182,229254684622925),(184,77077323008161509956657305),(186,69827109330999),(189,56826376431345253139759244),(191,30528845325002498646450198),(192,436893147877081117),(195,3726481021159518445573),(197,77077323008161510090875033),(198,554663938278502418191620407436),(199,1387138925356883993),(202,123622995529544924586516488),(203,114861382642569566633762860),(204,1148524020133707923),(205,572023680243867714),(207,210015244001303),(208,1261060126694350873),(213,572010485298741280),(214,125908846706782),(215,572023679639543833),(216,237500686106644),(217,463926293265350743),(218,47525620721578902731620965680362438670),(237,15975294734734264049684),(239,702640713217089569),(243,7121294479101243351065),(251,544971292731154470),(252,15090697696477651927065),(253,105564391833661),(254,69825498456096),(255,126041880920534549369626644),(259,134155788198051),(261,6235706646177697013812),(263,616567890237888458622926790679),(264,1315106069726666756),(265,95119098552372),(268,92919806599220),(269,125905424130100),(271,15385615989551580020796),(272,125905692565556),(273,1585320400517308441),(274,125905155432500),(275,73753182891143741591322677),(276,77379554490087314971811993),(277,1026915284316102788),(278,1026915284114505781),(283,69288159448463031195512227043874275354),(290,8707750515283405938852),(292,1040455773166428295),(293,819750800968704134),(294,1148524020603781295),(295,1035927981531652230),(296,8117504253867792375948),(298,89618654371940),(304,15237402456538739040278),(306,7181353014),(307,1769972931565568044),(309,140202833453177),(311,9445804942310728138925),(312,1153052361792815269),(313,69521425950599287018021011),(314,16624685599770539865612308),(315,102266259734690),(317,270233571774595084),(321,1022576859608056048777880059908),(324,4464589483686459007001),(325,7342241041083630362646),(326,1002837821204430753408714555424),(327,1441221704109490201),(333,15906668685),(337,11275272294),(338,1117016417008877632),(339,391848905400557600),(340,1013427576855535702),(344,77078282337941328869294242),(345,9408852909566773706873),(346,983009018435173888415909429253),(347,1585336894333091869),(349,4685765758938131988502),(351,9408708775685590950009),(352,103915459944500),(360,1148524018724503604),(362,1148524020133920928),(367,117658012811350),(368,106114147164255),(369,3547447),(377,67073900716061),(378,1098981675118133300),(379,1153061708783010014),(380,12282388532),(381,12550823988),(382,1098976176620339252),(385,1148555359436914881),(386,1711473419705212981),(387,983009018435173888415909462037),(388,127008761045161),(390,11363649242107861958661),(393,69825498357789),(394,98417364869172),(395,103914923008052),(396,8301827550826086908040),(397,103365100077108),(398,1098981675118002228),(399,106115557187636),(400,106115557072948),(401,9002857882567748780084),(402,9408879935012090527912),(404,136904567431383),(407,38385793119740276307656724),(410,186923486994500),(418,63478344985927296082187867469459996738),(420,4686022487209253724189),(422,869298643609600052),(423,136354877866085),(425,104465886789684),(426,1121513963415986262),(427,1148555356886515887),(433,208913383776285),(443,846769649215381556),(444,77380661420844620061180066),(445,103916399468596),(446,16712114228),(447,4685950412020546707485),(448,436893147877056529),(449,16443547700),(450,864795044787617845),(451,16711950388),(452,851282595698409525),(455,1098981675453677620),(456,1441221704109482016),(464,314468808837270880602240155676),(472,1153035866635477154),(476,631407152995700067127346233396),(477,5172628535200708790346518279487608),(478,3579082718852457635860),(480,86321931657268),(483,572010484829044801),(484,50581897388052),(490,15237582622516415488022),(492,140202833731774),(501,1031390841631416373),(502,8265109703064537825376),(503,1261043631469543441),(505,1148541614803321039),(506,887298196832829572),(507,896305396087570564),(508,950348591616016516),(509,124804368744580),(514,27985223757),(515,106115556941876),(516,13691822212),(517,15302434948),(522,77380661164097658315481140),(523,864783493606318105),(524,1396149423549374486),(526,851275997957562420),(527,140203236311079),(529,69827109249089),(530,126457663250566),(531,126454307168284),(533,38387859321727310981439508),(535,36573585126071831024295961),(536,16711688360),(539,169328750534692),(540,2398346975800010784797),(541,15053020595190753755202),(542,1121496923536261172),(543,923326993851793540),(544,8818584124652444721217),(545,1711434935388610605),(546,932334193106534532),(547,17181909044),(548,247727118509875222),(549,986377388634980484),(550,19647332212729983858376733),(551,119860593524899),(552,1153027619090071604),(554,1585320401457225760),(555,14021110830164813267021),(558,703177750449056501326776868884),(559,8523620417),(560,846766900167876660),(561,1153047412446986404),(562,125358687707222),(563,140753461944496),(565,9371981930071911170222),(566,14499438108649850052614),(567,130307430523052),(568,1720444883154165807),(569,9408852906269715611783),(571,1098994320172810292),(573,210015244394575),(576,124825649582289029129879566),(578,117655798063190),(579,1878126945204969525),(580,7637744768020833730696),(583,102767844941436704445317172),(585,4686017988557764313153),(586,16040190086),(587,314473646274561299195126587417),(590,73752924452052736723288116),(596,6247229765881876970824748008259588),(597,9408663730892552978484),(599,1098981673104728116),(607,1265562077188431904),(608,1540282755445891091),(611,8080498149338322731155),(612,7969714102104837128244),(613,8523427191933879255137),(615,240188780772717483831203201044),(623,4381478376069637316917317271175220),(625,100617059221556),(627,38387453493361539474415648),(628,15053034108739421585474),(630,633902378359464569542607823026),(631,1031422181135917108),(632,210015244525627),(635,124807187562548),(647,8781713155606768435252),(648,9003042540048075620404),(650,103915594154037),(651,9408852910117939150934),(652,1261038133911388167),(653,127008962355252),(655,76775054659769705311027350),(657,963868736682508340),(658,131404458352761),(659,1031417233333706804),(661,193520556793888),(665,193520556679200),(676,15034196124),(678,571992890495336477),(680,292766415063351318),(681,1098981675453546548),(683,9408938480159858057268),(689,38387896201692564689485856),(690,74957828512114092743778357),(692,963875883843239997),(697,1148541614735728785),(703,123160269340877),(709,1585336894332993561),(712,756691059061342260),(713,7563957791726800871560),(715,4685927911617078927385),(716,1035927981531652233),(717,9445602264933595324561),(719,1031427680103465012),(724,968358592548855860),(725,12987768894067814449177),(727,4828255632155160073100154185134072239816581159),(729,1031422181739896884),(730,572004985794428960),(732,1153058408234164276),(734,1031424931324395572),(737,129757741613220),(739,9003042556540749717573),(740,9002857882567279058996),(742,4685765761687045275677),(743,7969961801733610037300),(745,544971293200916497),(747,9002875899714097807412),(748,1153045210940514391),(749,7969714099905276977204),(753,140204444229684),(754,1022608294668062850242652594198),(755,1148544913942257832),(759,761199606759465012),(760,14093884496543895789647),(763,136903627645081),(765,55011880726109111991148598),(766,123156577378391),(767,208914457567291),(768,269899643983874462139260510214),(770,1031424930250530868),(772,1639370194458083372),(776,103363288014900),(781,143615855595693014157250052100),(782,1648378493358686254),(788,1148544913740849359),(789,841883855432555728650421608468),(790,633902075611559384113489526960),(791,229260858761284),(792,631417429234187241342173872180),(794,1008889885857587221),(795,1153061706366836926),(797,186923486953549),(807,7121294493398116614196),(809,968374537145360519),(820,9002853371271070253108),(822,8449478078354129362996),(823,85772107948053),(826,8523409190731657109587),(827,5608481308422950846488),(829,140754200231988),(836,77380661308242536896782496),(837,16644374631),(840,9003029041897000100023),(841,26296424243129542303227924),(842,1261043633482833928),(845,14020966714974589665325),(850,115465919361883271307444302),(851,1261037034668236817),(853,9187455935386055524416),(855,16711688244),(856,9445746397715736666272),(872,175926222905361),(873,463918594938552340),(874,1396185707164516377),(875,1751958533056086060),(876,1031427681043161140),(877,77077322904553426873745460),(878,1823994134176776196),(879,1842008532686258180),(880,77380661164101506740518964),(881,1878051626175340564),(882,1765472083670319150),(883,8301904128513567621172),(884,3547445),(885,463921344992690196),(888,15237582613718174720022),(889,3481873),(890,3547409),(891,55012323443468227316293657),(894,3449113),(896,3514649),(897,3547417),(899,6420205617060791918644),(900,463918593932001309),(901,3547421),(902,66526292525078),(903,3514655),(904,3547423),(905,1261043633348616209),(906,3219749),(907,3252517),(908,1098981673708707892),(910,5172631011080713393960946869395481),(911,572024229395660865),(912,14352044320389790793794),(913,14942340130748496445506),(914,1783483730447679532),(915,1819512527466643500),(916,1842030525603495980),(918,163422896224259102404061036553),(919,69825498677313),(921,125906699231284),(922,544971292596912164),(923,9002880400566489784372),(925,76774685616744108386590745),(926,136904298405940),(928,136903627317300),(930,1441187618913443865),(931,140203035205839),(932,262462633392378466706752110620),(938,3547457),(939,549492485215731741),(940,824251650810110004),(941,1040437078246555702),(942,50581561843732),(943,3481929),(944,14093884496544365289527),(945,89620734181400),(946,274854729019115366590001463342),(947,14610298737421724516418),(948,1121520016703365172),(949,15034196175),(952,1148522920622260386),(953,19647332235249081842401300),(954,127008023109798),(955,414364154623983636),(957,1040449723704950919),(959,1040437629076971572),(960,544953148775776264),(961,1121520015226642484),(963,100616455241780),(964,116009483796532),(967,4685909895567288541209),(968,66527701991444),(971,92368775725188),(972,1026900988382969956),(973,864771401797632064),(974,1143994578694602878),(975,9002794827224693547060),(976,208923115077724),(977,7969754636150751002757),(978,633900865099139614818897772698),(979,1585336894333091919),(980,549710667369932775469790429236),(981,963850593599782998),(989,77077544427625092583014521),(990,819735405523927094),(991,1860053722890649650),(992,1035908187637710950),(993,684627416702812184),(994,1008886589873487968),(995,11806344084876867928087),(998,207266130002012),(999,9408875429215923265689),(1005,1144050659156738168),(1006,1117012568181407864),(1010,1387141674270367773),(1011,13208620918393862373446),(1018,14021056786419528867872),(1019,9150409303414520447096),(1025,6896281736640447368146719489826822),(1032,9408852909568585605265),(1035,125358687854678),(1038,436896996302168089),(1039,66522399842326),(1045,1878056573977665561),(1048,28412966742131483441569812),(1051,544968543952085017),(1054,11806353092076257116189),(1060,1842030526073380910),(1064,69824827072537),(1066,3800443658182332719124),(1067,871612551037525386624048988166),(1068,434205),(1070,1148541614467260561),(1071,15385070981971676930068),(1072,1153061706299728048),(1073,69824827285557),(1074,5152346103530618623606653851181076),(1076,1071983720075542734),(1078,1540282755446259737),(1080,76775054659769705579110550),(1081,12886237208),(1082,1540287703248683030),(1083,1148544912532709552),(1084,1148538315932745878),(1085,945824577209174883543120560172),(1086,1153052361860325581),(1087,229256362344525),(1089,9408708761390664523828),(1091,572010482681421853),(1101,9372062948129247862837),(1104,186923486953492),(1105,1153061708313092311),(1106,3468402264855426572310),(1107,38387859344233764246503477),(1108,1035932929870848134),(1109,572010482681421849),(1110,1860043277463117906),(1111,100066027872310),(1112,3578907060873260638230),(1113,4685765755087962161160),(1114,572010484828733460),(1115,572023676820955161),(1117,572008833413980185),(1118,1121520016703037492),(1124,869295345343234198),(1128,9408663734191759048854),(1134,12544263402265765904390),(1138,1148538315999994006),(1142,164712784243926075494101896877011099623428),(1144,14648255077280829849604),(1145,69521425955105635693084806),(1146,1441221704109432857),(1147,1117016417008582684),(1148,139650191073343),(1150,1116972980930379896),(1151,963876433397727284),(1152,1396163717603188789),(1163,36573917189971610389684249),(1168,13909390025412540014617),(1172,140203236565190),(1176,1040437629076971656),(1180,1441187618913443869),(1181,1540287703718486098),(1183,2892057),(1185,53332152950839),(1187,210015244501054),(1188,210015244501047),(1189,188022797295638),(1190,1711554782626021444),(1191,1148524020670759074),(1193,28412966809682178847457288),(1195,1540284404713701401),(1198,69827109249086),(1199,3383639),(1200,3383607),(1202,1265545583842967574),(1203,18740379584583234373206036),(1204,2287643992258695602198),(1205,210015244525623),(1206,3416445),(1207,3984933619668022165536),(1208,4501491996077509541968),(1209,4501491996077509541920),(1210,4501460470880117825568),(1211,130857387319462),(1212,3210048751039504711705),(1213,118209782268051),(1214,972885831676248197),(1215,26297162157915840696205332),(1216,1153048512159940783),(1217,11806353092076257058841),(1220,1396149973036736534),(1222,186923486994452),(1223,4686017983609290891319),(1224,3383679),(1225,572007736049909820),(1226,1585381974309847132),(1227,35737819324441),(1228,8523538487),(1229,1585320400517603353),(1230,3137913),(1231,77380661308241984993198242),(1232,1010273923920893840564498743340),(1233,463926293131091990),(1234,3468402264856567775252),(1237,3137889),(1241,9408879932815751585954),(1243,169883070070844),(1244,572002237216727069),(1245,3416405),(1247,15200554017583746646048),(1248,1697907640610619417),(1249,572016530666463257),(1250,2891897),(1251,1144038014772559993),(1252,3579082725450399875092),(1254,29319919527919614859722784),(1257,3514721),(1259,139652338819167),(1261,210015244632158),(1262,3449173),(1263,7969961814378463568007),(1265,1071986468787331217),(1268,2793593),(1269,1585336894333091865),(1271,210015244632126),(1272,32947139744644019507281964),(1273,1585320401322909713),(1274,1720444882952658999),(1275,9408708765239559299225),(1277,544971293200875552),(1278,1035953273654157408),(1279,1878051626175340580),(1280,1400655222267109405),(1284,544965795038658580),(1285,104465886683271),(1286,15828567481419085398041),(1287,1441256895997812768),(1289,262470492037476332793191841836),(1291,1441187618107924505),(1293,1153027620231151785),(1294,8264848494286016135264),(1295,100617260548159),(1296,209465488711735),(1297,1121514518004293785),(1299,544993835538202649),(1300,9187347844051626074265),(1302,105015844151461),(1303,3416373),(1304,18135842874288826065534996),(1305,1035951623715627110),(1306,1130525566757953671),(1309,572010485164523552),(1310,208914457526301),(1311,3514709),(1314,106114214822024),(1315,1441205211435032624),(1318,139653278580857),(1319,3383655),(1321,8191327264456335212694),(1322,1878038432035807252),(1324,1071980420332527792),(1325,1540300897656692758),(1327,1153027620230996128),(1332,2398355982999265525792),(1333,3800277004653611393031),(1334,67078330220604),(1335,16711983329),(1336,1711437683899146269),(1337,1008885487811174433),(1345,1531277205458821145),(1346,1585320401457348685),(1347,38385793119740276106379296),(1349,17181909221),(1350,7969714102104837128325),(1351,9003029041897000100018),(1352,3514711),(1353,3449175),(1354,3137879),(1355,1823994134646661126),(1362,572010485164671031),(1363,104465886789779),(1365,4501442453731889610784),(1369,15436906617),(1370,11806488200064608370720),(1371,7674714813513627435144),(1372,1396149973036736550),(1373,13825794191),(1374,38387896215219308503482400),(1378,208913383972924),(1379,186926976696388),(1382,1531277205123276829),(1383,1396185707164639270),(1386,208915732856892),(1387,851250155071701024),(1388,7895909094915056517173),(1390,9445602261083559821469),(1392,2398324448454615703560),(1393,9408965495159814340742),(1394,1585355586030723152),(1395,7748474768760792842387),(1396,125359358943328),(1398,4685909894469454970900),(1399,4685765758937125298184),(1400,140753461969069),(1401,38386863053417298377515028),(1402,572004986129932341),(1403,1153052361793077452),(1404,1148555905367113890),(1405,4501491978483175751712),(1407,572004986935361601),(1408,114857398668308987412971580),(1409,3800466178931396591681),(1411,1261061223655587857),(1413,186923755470930),(1416,73752924623181822558961684),(1418,1153052361792815276),(1420,1787965337157812228),(1423,50581897388057),(1424,207264116408380),(1427,544953148775776276),(1431,125356539945014),(1432,136354744500320),(1433,1540300898461999129),(1434,125356540370998),(1435,572002236679561236),(1439,229254348963900),(1441,819740904289386517),(1443,126458870571104),(1444,571987392802848793),(1445,1148539963723579554),(1446,229254348963860),(1449,572004985794371609),(1450,186922815430676),(1451,864776896871931929),(1452,1720444882952634419),(1453,186922815430681),(1454,2793753),(1456,164714279199478351238307587385444461125654),(1458,869295345343258793),(1462,77380661164111952100982929),(1463,124830114095222515898785879),(1464,3394570222325865824276),(1466,1396146124410372121),(1467,19647332181193240051105812),(1468,1396151622304055321),(1469,1540300898059345990),(1470,819740900598718518),(1471,1396146124611698710),(1472,1477288985042141192),(1473,85771571437601),(1475,19647258394216945212899336),(1476,4685887361626099081248),(1483,27984830493),(1484,436896997912608790),(1486,76773873955536453938405523),(1490,8523220012055154204807),(1493,16711983320),(1495,186922479886356),(1496,27807802752459428965023752),(1498,139650863194285),(1499,127008962560166),(1501,193520556695584),(1504,9150553435095270719608),(1506,68010194790013415992754316),(1507,8302003222551192674454),(1508,105016045478050),(1509,423388948346355732),(1510,869298643609600157),(1511,27808319261293492832469000),(1512,9408852905718818726041),(1513,77379554359460933263442077),(1516,127006881996969),(1517,972869339471618183),(1520,1148524020133863584),(1521,77378373722804218773110941),(1522,549498533670461469),(1523,9445746394417134690464),(1524,77379554476576516559077533),(1525,7748727289405614060789395989651518),(1526,972865490711134341),(1527,16711950552),(1528,1153027619224346784),(1531,6936696433977169444957),(1533,77378373745326065200660625),(1534,1148524020133937318),(1542,9445881521095975510191),(1543,572007736049893431),(1544,463918594066194452),(1550,16711950551),(1554,8301827554674377588872),(1555,4686022481711024578585),(1556,572004986935320598),(1558,1148544911525945506),(1560,1711434934784630829),(1564,1153061708312854707),(1566,210015244443713),(1569,9445881505702812680354),(1570,972895731106570390),(1573,1396163717603188774),(1577,262463238002884740209696759812),(1578,66524816007197),(1582,1148544913941913769),(1583,77380661164105355031191705),(1584,1878038432035807257),(1585,1531279404817424409),(1586,1441187617906565137),(1587,3394507171931082637332),(1588,3394507171931082620936),(1590,1130522268155822230),(1594,4685909895569302077472),(1595,572010485097414688),(1596,1148544911525994658),(1597,1396149973036507155),(1598,7969817696441138839687),(1599,1585336894333083680),(1603,3394480162978171920404),(1604,1720444884026662967),(1607,11437553349376742924335),(1609,208914457788467),(1610,1396149973036711961),(1611,77380661308244735987212496),(1612,193520556703776),(1614,25502244956),(1615,208913383784507),(1616,1720444884831576111),(1617,126456051998774),(1621,1396146124343336982),(1623,208913383825467),(1628,108312969494662),(1629,175926223003680),(1630,1148555359436914878),(1631,140203236311206),(1633,1148548761762906235),(1635,188022595969049),(1637,269902968788186869195566759980),(1638,4095636594410358423596),(1639,127008761110703),(1642,208919893893212),(1643,1148548762098712766),(1644,1062190941012775684812910567445),(1645,19647332235236435579551764),(1647,12987449133546267705376),(1650,92919873872017),(1651,9408681751339047633058),(1653,1445738495661514760),(1654,4685909894469454888992),(1655,572010485164507168),(1656,138004683088038),(1660,1787965337627713540),(1661,193520556818464),(1662,106115355779234),(1670,3579091739247663906836),(1672,1261055728781828104),(1674,38387896273767753061204000),(1675,136904567349401),(1677,140204444647640),(1680,544988887534764064),(1681,972895730300821651),(1682,963856087936049202),(1684,1396151622304153625),(1686,73752924623181824371146844),(1688,1116978477548347442),(1693,12986944727637142274071),(1694,7139670653093635900657790280368160),(1697,131407076188294),(1698,113945944431076972180258869),(1699,544983388030165045),(1701,16711876801),(1702,1585320401456799761),(1703,127005338443912),(1705,1153027619291398207),(1706,7969961814378463568020),(1708,1711437683563700277),(1709,77380624270589712572579864),(1710,1153047412648550576),(1711,1148554810553467073),(1713,29319919527919614859411478),(1714,572016532814282784),(1715,31133418946815949248544800),(1716,9150292209824074612856),(1717,8191327264458147291289),(1718,572008835897081916),(1719,4685909895567288737821),(1720,436900844458475549),(1721,30830043577577798159613956),(1723,227055460081686),(1725,17114800344),(1727,860288146155643045),(1728,188022998622263),(1730,15436415097),(1731,972865490711117959),(1732,29319919527919613383016470),(1733,32945590051500394952376348),(1734,756691059329900678),(1737,572013784035156033),(1738,17114800372),(1741,5903665252851260727429),(1744,1540287703718486038),(1745,69825498456124),(1748,10810269458237556883522),(1751,262463237744553761983627837444),(1753,69824827342870),(1755,436899197472735254),(1756,14020966698481915109408),(1757,5387097861545668386849),(1758,69827109437502),(1759,4686022490505305563183),(1760,12617964804669589348377),(1762,100616455241875),(1763,14027366532),(1764,1396149973036736537),(1765,66526628167748),(1767,1387144423049437209),(1769,1071983717189468310),(1770,999917878962077875),(1771,103374594981762692450541590),(1772,229254684508220),(1773,1387141674270367764),(1774,15237433991081979469849),(1776,1261037034668236822),(1777,1071983720276615337),(1779,1335320),(1786,1711434934784532525),(1788,193520556818449),(1789,1441187618577842208),(1790,74961665921310322167300244),(1791,1531277204183556121),(1792,16711950489),(1793,1153061707239112879),(1794,1099004218327728277),(1795,1878051625705553965),(1796,1153061709118496990),(1798,3579082729299630284829),(1800,6494015113553259995281),(1806,1441221704109391897),(1809,131406002446473),(1811,71939794170728999500038312),(1813,8043649699386536173714),(1816,53330676457497),(1819,136904298733721),(1820,136905574064343),(1821,1396185707164639257),(1824,140203236532443),(1825,1639370194458026028),(1826,9445746381771072995481),(1828,130855843766437),(1829,1720444884026662999),(1830,9408879934463072927916),(1832,1148524020670759033),(1833,1008926177124515936),(1837,10939777145),(1838,767599900499239686596781842456),(1839,999917878961954963),(1841,77379554481079565961142425),(1842,5838905373),(1843,12282257558),(1845,9445746397716004708497),(1846,9445800424966601416864),(1848,1040455773166313607),(1849,2398346975799809384470),(1850,1387144423049437213),(1851,3911115110478472429574),(1852,58488181990141856815126896510853546016),(1853,193520556818497),(1854,11437373172956055117849),(1855,1540300897388216345),(1856,188022327492615),(1857,130857387704359),(1859,12752183459),(1860,117661570228361),(1861,93702598165046504173256710),(1862,130857387704455),(1864,13909236883231651323929),(1866,968374537145335961),(1867,1153061709118496958),(1868,1261021640901402632),(1870,1261037034399776776),(1871,25502253147),(1872,11363505130768278126597),(1873,136904298913985),(1875,32040297616812779986280454),(1876,846844681832268992830538719254),(1877,5903665252851260653701),(1878,7896134314484615553175),(1881,13909417040410885677094),(1884,126457663250599),(1885,544971292596895776),(1886,15503483006),(1887,1441256888481579040),(1893,69825498456117),(1895,1860043276791988246),(1897,13691822217),(1898,12545173132138401669149),(1899,1787965339506745350),(1900,140203236565158),(1901,9445881521098123124919),(1902,1099008066954502340),(1903,869283249036984348),(1904,1099005318041018564),(1905,14905446628856175190060),(1910,13909236889828251312135),(1918,125907236135076),(1921,119860593524904),(1925,1711427238203236405),(1927,9445881510653165437132),(1928,435612606965043340591911241923478046261254),(1934,208923115626623),(1936,1026904284635504661),(1937,1040440378325917862),(1942,1261055727976554521),(1946,11437260579116744581167),(1947,8523265057398753345686),(1948,9445881505702342918306),(1949,869299743725289634),(1952,1387144423049437204),(1953,210015244501039),(1956,1013416031312691357),(1958,8781690634856698331304),(1963,77378373722800370482389145),(1964,824248351939559476),(1965,1116978479696379925),(1966,824242854582845526),(1967,9187491944945446731924),(1968,5172482445580949881309593787973768),(1970,69824827367446),(1976,572004986935320601),(1977,824244503850426503),(1980,127008761045158),(1981,9150598491985956544632),(1983,3579082729299630366775),(1985,18135916674775919785852948),(1986,6510272537),(1987,1116971880478351369),(1988,7121298999746992775313),(1989,5571353610007513546817),(1994,9482747976646218530880),(1995,8523413677835724071074),(1996,14093884496541143916583),(2000,9408956494009484279928),(2003,1261055728781828116),(2007,463918594737479709),(2008,9408915964910768808070),(2009,232759023736076107084845989908),(2010,71946493676246669305866396131615981574),(2012,193520556761153),(2014,1035927981732978822),(2016,32039965665502441817620524),(2017,1143997874074738712),(2018,27808503953930704642056212),(2019,3579082729298690842684),(2020,77380661164101506740494489),(2022,77378373691277921869865113),(2028,1144000075715223573),(2029,12986944728738600452113),(2030,77379554481079015601078406),(2034,1540370717047709751),(2037,18135842811238431282331656),(2040,8264843959344669401113),(2043,1062975419832369284),(2045,1116976278525190177),(2046,136354743648359),(2049,92369446961173),(2050,702645111263600673),(2052,819740897712709653),(2054,11843233081519421972505),(2056,15302197369),(2057,1396207699544776759),(2058,124807321936022),(2059,1144014372185055295),(2060,6752301057431852613767),(2065,1035953268822319128),(2067,9408960995957830770838),(2068,84633957822841707158511636),(2069,1387141674538803220),(2071,1035907085978312785),(2073,139650796011693),(2075,26296350433634148407255060),(2078,1144000075715584033),(2079,1153027620231053345),(2080,15089733919008555704326),(2081,125357211459648),(2082,125354795540508),(2083,126456723087424),(2084,139653412798585),(2086,126454038732824),(2089,8264902537481343279200),(2090,3910970979345934680080),(2091,572010483352510493),(2092,7248191517),(2096,67078330261564),(2098,140204444491991),(2101,7121231435306550722696),(2104,140203236565127),(2106,77379554359468629844836509),(2108,210022761750655),(2113,11342733336),(2115,633902377621617324592161013894),(2116,126457864577158),(2117,1585320401323032655),(2118,1026900988382969959),(2119,9445854442319848177767),(2122,208915397304380),(2123,9445602263833949544608),(2124,1261061225534660630),(2127,1035908187637710949),(2132,139653278580839),(2133,127008962699471),(2134,16711983297),(2137,252559717614778690169397624836),(2138,7121267466852751392918),(2139,1261029338288168967),(2141,6936696433976968110220),(2142,544971292731154468),(2144,1013430327178879126),(2145,13909876463648171794452),(2147,1148544913673683120),(2148,572007734573498400),(2149,1144019321397625006),(2150,572007734573269021),(2151,69823350702109),(2153,8227797349361487675424),(2156,4685909894469454577684),(2158,9260702425849270861856),(2160,633883637795466583818462560413)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2722622 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x27c34c8cc3113d 0x136c301850e89b7 0xae43e5896d090e 0x177c2658f4d0ce6) (w 0x6b42a7888b0882 0x14d4054889d0b5a 0x9da170c1ad05c2 0x4d62d681350d22)) (q (w 0x15bc1d487651b79 0x4d4444824b053e 0x3c0c04f850d0a7a 0x179c306860b113e) (w 0x223442988990c06 0x2a444e85cb035a 0x106c74682e11126 0x4d62d685df0bba))) (q (q (w 0x389c0628e49044d 0x16fc2e080391b8e 0x35aa01cc5ad026a 0x3d2444541358a02) (w 0x1f4c3e586e9019a 0x214c09a88150ce6 0xb8444981ad0a9e 0x227442c88350cb2)) (q (w 0x89e01c83830152 0x1aec1718acf113d 0x92c33982b90fa6 0x19541c182271112) (w 0x3a342ef822f0072 0x22742d681ad0a9e 0xea444440398152 0x227401c86131b7a)))) (q (q (q (w 0x68440a42278152 0x92e30f889e8343 0x18cc2d142b98072 0x68428081e50b42) (w 0x19cc6de87d30e06 0x153c42c88350572 0x224c054889d035a 0x68601c861305c2)) (q (w 0x89a15cc3a91b79 0xe412581a1018a 0x19c095815a8073 0x6862e384d680cf) (w 0xe444b80e10d15 0x159c2b7843a8073 0x142fe40e18e52 0x89e01c8891035a))) (q (q (w 0x111c03c8e651069 0x176440a80951112 0x7c44988910d7e 0x6c43aa87c6812b) (w 0x7ec0e7853f16e2 0x222c25c88352006 0x176440a871d102a 0x10c444881ad0d7e)) (q (w 0x89c44e801f1126 0x15b444f42278072 0x6b401c8891044e 0x7ec0ed81b08073) (w 0x400c218888b106a 0xe42948e01102a 0x180c76e8d84835b 0x1f2c4dd84d707fa))))) (q (q (q (q (w 0xe429487910ce6 0x227441a88590706 0x89403b41db835a 0x7c401f81651b0e) (w 0x21641ad81fb0636 0x400c28080cf106a 0x2274002889103b6 0x3154444403f835a)) (q (w 0x1042bb888b0f52 0x140401f80bd113e 0x21640ed80cf2006 0x224441a80390a52) (w 0xfe0d6889d000a 0xda43d480ed1111 0x14a44468899017a 0x14042ba83c50072))) (q (q (w 0x3b4194889c81db 0x15d428080c31b1a 0xe42a285431e06 0x380444e40ed807e) (w 0x1b0c34441ad800a 0xe42a285431e06 0x3b444f81e50a02 0x3b601f81ad1122)) (q (w 0x223444c80c50ded 0xf142948815082e 0x23720d6c039113a 0x33c2c881db8076) (w 0x6b46c241fb9132 0x18220d6c0ed113a 0x39dc3428e9f1862 0x26ec4b684cd07fe)))) (q (q (q (w 0x34c54b877d0f62 0x104c25c88551b82 0x1e47b8889e844f 0x12e4113888900f3) (w 0x226401d83291122 0x3c0c23a85b1111a 0xe429485450a86 0x92e0548897102a)) (q (w 0x1e625c80791029 0x8d404a90170661 0xb8c03c8889044e 0x12e410788750f0a) (w 0x16c444688991122 0x15142a18f0308ea 0x164405488970706 0xfc20b81ad0496))) (q (q (w 0x3b440a80390a52 0x1e60d68329078a 0x14a41c181fb0aa5 0x19cc3e589bb0072) (w 0x36a204ac431113a 0xac10884bb07fe 0x38c4e084d109ae 0x1d22076c7cb1376)) (q (w 0x44420c83310462 0xdd41a38c94835b 0x18ac0d68a970e96 0x3b404a88890742) (w 0x5f42d8888d1132 0x1a0c536828706b6 0xb8c01c8529013e 0x1f2c4dd87d30e06)))))) (q (q (q (q (q (w 0x10c444e80410ce6 0x3dc26f40959116 0x3b640a888b0cda 0x36fc44b86750069) (w 0x226446e8ed70e4a 0xe429485b1111a 0xd64dd868308ea 0x6b655c80431311)) (q (w 0x3b41b080350752 0x30c6c68d551112 0xb8c04a88150a02 0xa1c3e987cb0aea) (w 0x19cc448809f06b6 0x2274341800514da 0x222c218804103d6 0x150c781847500f2))) (q (q (w 0xe4294803f0a8a 0xfe0cd8040806b 0x7c44e888d1132 0x3aa020c0351126) (w 0xbbc3e987cb1c0e 0x1e61b483c90ce6 0x227402083eb1115 0x10601a8893003e)) (q (w 0x1a841fe86030b7d 0x1f2c4b683831bb2 0x14a400f889d0ce6 0x16b401a80391126) (w 0x16a43cb40958082 0x8944348e8d0a3a 0x3b842e284410a8e 0xd401c876b1126)))) (q (q (q (w 0x16b40208383102a 0xcc234818c81d7 0x2541ad80eb0a92 0x27cc3fc81e10782) (w 0x10433987d113a6 0x224c294801f113a 0x205401a80390a92 0x224c00f889d1b0a)) (q (w 0xfc4454039806a 0x227444688990072 0x289c01a8893003e 0x223444c801f113a) (w 0xf200fc0351126 0x28201ac4d708a6 0xc8a01cc47906d2 0x16ec4ff403d958e))) (q (q (w 0x14d41b48f0b1bb2 0x101c18d403f92da 0x40442f482a28083 0xc6a00fc01f112a) (w 0x73c7e2409586b6 0x28629f84b901ba 0x7a06ec537056d 0x368448640eb859e)) (q (w 0x6362b887dc81db 0x3c420fdc2190635 0x83e193800305de 0x2ae2113ce71003d) (w 0xe9c4b089911f32 0xbe41dc83388463 0xa8e2f688248497 0x16f400f42b7818a))))) (q (q (q (q (w 0xade15b904c85c3 0x1fc210bc217003d 0xa8c41643238392 0xdd62f6882c868f) (w 0x20b21d0d04d1059 0x17ac41643a7a15a 0x10660cd882c882f 0x20bc414809d215a)) (q (w 0x184c31f441b8766 0x1b3c67e860d1b7a 0x204c79d83b3105e 0x106c411838b075a) (w 0x104c4d243a7874e 0x209c60e88210ada 0x14fc200866f0152 0x204c7a486af101e))) (q (q (w 0xdd64128375104a 0x6dc0df8add101d 0x158440986cb157a 0xdd441185350832) (w 0xecc4178683074e 0xdd61c58829013a 0x2742e588a70189 0xe2c2f68825209a)) (q (w 0x7a1d3c3751036 0x1a1484a43ad8db2 0xa8c62e801e8833 0xe9e1d3882f209a) (w 0x7a146cbbb0519 0x26cc00f42418482 0xd2c1c2441b8aee 0x10c629a8790870b)))) (q (q (q (w 0x19cc220c3971a89 0x132e4cc890c88a7 0x13362ef8fb10bc1 0x1f320eac1d50b1d) (w 0x136e6e586730c92 0x137e4dd896d1299 0x14364608005117d 0x1f4c3e586e90199)) (q (w 0x7c43d140cd8ce6 0x1cc00f451d8a02 0x14047b2890c8a87 0x139e2738d0c8a8f) (w 0x19ca2a4cde3003d 0x17b448c45539642 0xc6c1ee85b90acf 0x7a2c8c0f902ca))) (q (q (w 0x24442c885a58432 0x16ee36085b88b23 0xf6c2dfc25f003d 0x5942c882250636) (w 0x414c00f43db81f2 0x7a004c00907b6 0x89457441fb83f6 0x97a1edc0f90636)) (q (w 0x7c1128071059e 0xf6c1a685ed1222 0x23fc00485031232 0x147400f40098016) (w 0x2647f80f90012 0x1f0400f81410f31 0x23f40a0c5eb0bda 0x7c42e78769044b))))))) (q (q (q (q (q (q (w 0x149c48842cf8a02 0x3c41edc5ed003e 0x23fc00482cf0f8a 0x1646109801e8a3b) (w 0x16e402a83dd0b9d 0x1f1428e89190a06 0x2647f8009059e 0x58c02ac06b003d)) (q (w 0x1476121801e859f 0x108428f90ab15d1 0x24640958b470d46 0xb0c02e451f8e82) (w 0xf741eb86b5057a 0x1e2417a8153069a 0x17633386590022 0xb0e18b805502c1))) (q (q (w 0x1e947288737003d 0x199c02e82c30d8a 0x4463684f90cb2 0x147c48d88e51c56) (w 0x1d0448c800f0256 0x1742108b4680bb 0x23fc00487411232 0x7c399891080bb)) (q (w 0x86c00f42c38bda 0x1d045a3891887af 0x195c332831c8a3f 0x7c6a7834c8b73) (w 0x1740ac851f0586 0x243a089190022 0x1540ad405d91fe 0x1d0416189188a3f)))) (q (q (q (w 0x7c035906a8587 0xb0c1a68317048e 0x2d1c09580110a3e 0x2402e87411232) (w 0xb5c1f4405d91fe 0x140416742478d9e 0x24095805d03e2 0x196423b400991fe)) (q (w 0xb0e0f182d080bb 0x10218bc13d0ec6 0x3dc17e40418782 0x353c55940f781e2) (w 0x84c10d82bf069a 0x11de00f8a450402 0x10941d7868f1d2d 0x348c4728c4502f2))) (q (q (w 0x16a416889f702b2 0x50400a8127098a 0x7c362847700d6 0x1c4522442591fe) (w 0x109600f84250432 0x411223bc2191489 0x24c43418b350692 0x97c10d8ab3149a)) (q (w 0x7c17384250a6a 0x17b43cc451f8012 0x56c093812b0b8f 0xf0420381e30b3e) (w 0x23fc00f84770a3e 0x131443885a888ef 0x160c0a781590282 0x2aca28fc07100d6))))) (q (q (q (q (w 0x84c1a885d99f2e 0xb9c18d85b907be 0x3c429385a9002a 0x179c56b8a4c8bcf) (w 0x147e07885270a3e 0x5022ecc2130bb1 0x11dc038806b0a3e 0x2421288ff003e)) (q (w 0x5bc2dc85d8884b 0x16a429384070082 0x5045c1801501e2 0x1cc038806b084a) (w 0x23fc004801f08ee 0x2e2020c0090a6a 0x19040398067092a 0x180c24c84a51016))) (q (q (w 0x14d43f484df154a 0x248c003896b0802 0xf0420381e30b3e 0x1a033c6af05ce) (w 0x213434185370692 0x23fc357893700ce 0x28b2003c0090082 0x19e1f483e305f6)) (q (w 0x202a1f1c0f1095d 0x4ac47e44258bb6 0x1c00f4477824e 0x12be17d8358800f) (w 0x16ec19088811695 0x95e12b801e89bf 0x437228fc23d003d 0xd5c0df854f0a76)))) (q (q (q (w 0xd34426894f09be 0x241ad84070642 0x23fc00385bb1102 0x286c11543578082) (w 0x5e41c1826d075e 0x5e636285a907c6 0x89e2f482271255 0x155c4a7824d04ed)) (q (w 0x89c49183830442 0x15ec272817911fa 0x7ec18d85b903c6 0x16ec44082d102aa) (w 0x8ac2c88b4a8457 0x220416881550636 0x167c00f422b8b76 0x1c11588fe89bf))) (q (q (w 0x7ea115c3570082 0x26ec24744e581f2 0x23940bc448f8f1a 0x16ec18b847711fa) (w 0x23f20bcc31b03f6 0x16ec0bc80f901e2 0x12dc247858682f3 0x123e27d84f90a9e)) (q (w 0x253c1268af90f49 0x24ac2f489230442 0xc54252848f0842 0x220c40581b70d8a) (w 0xc5c09588e502ee 0x14d41158179001e 0x2204168800906ae 0x10447f80070b76)))))) (q (q (q (q (q (w 0x5de12d801e801f 0x4ac252848f00b6 0x202c0db8153001e 0x14d411581791106) (w 0x2204168800906ae 0x10447f80070b76 0x13c02e84f88013 0x5e4095800902c2)) (q (w 0x10400383570456 0x89c491400791fe 0xb7c00f859f0b72 0x11f415682368013) (w 0x1e3414383a30346 0x358c4e68ced12ea 0x33ec6b28abd1a2a 0x14d447d892f036e))) (q (q (w 0x24dc2ac86830972 0x1954330831c801f 0xc6c10082c28083 0x17610982be809f) (w 0x211425c8e0d026d 0x4de00385350bda 0x13c09b805d1125 0x4cc18d82010c62)) (q (w 0xf82027c31d0706 0x1764a78277181a 0x1e140738711012d 0x232c0908d811796) (w 0xf8413c838b0766 0x156c4978cfd00ba 0x12443ee40978d8a 0x310c35a857f0a42)))) (q (q (q (w 0x25c13683af06b2 0x1b140f1880b109a 0x246429a82d11106 0x136409e809d0266) (w 0x8043188041000e 0x164402e40978636 0x804020805d8d8a 0x25e04b82fb0636)) (q (w 0x13c02082fb00b9 0x13e18d8201012e 0x1f6a02ec5911ca1 0x1c04bc4d9000a) (w 0x4de027813301cf 0x54e00384d90a0d 0x5e652689991669 0xf8c09283830fb6))) (q (q (w 0x54c6c3815f044a 0xbc027800709b2 0x1b2c03341538636 0x141c0b240678266) (w 0x1c26c806702a6 0x14ec1a440678636 0x4ce34188cb109a 0x3614291813f04ed)) (q (w 0x5e40b0859f0442 0x1c26c87db0a0e 0x13c18d82010b72 0x248a09fc2f905f6) (w 0x892007c919001e 0x5e463e812503f6 0x141c1c18161001e 0x19c26c813f063a))))) (q (q (q (q (w 0x1da007c007009e 0xbe463e88c90426 0x5e203bc31b005e 0x1dc003804f09be) (w 0x7b40078159029e 0x4cc49b413f80ce 0x13c09f891902a7 0x5640a7807703c6)) (q (w 0x1abc03381ed001e 0x13e4cc88c0801f 0x4da033c0071236 0x1b3c373909705f6) (w 0xc6c100800f03e2 0x1de71b80e6801f 0x2c00881411101 0x38dc03b86db002a))) (q (q (w 0x12d203bc1f1003e 0x189c23386450c6e 0x26fa073c88319fa 0x3604405895f094a) (w 0xf9c0db81ed0ab6 0xd344a782d7000e 0x246444088cb0a6a 0x4de03b800f0642)) (q (w 0x394472d80e70699 0x3c18f8321026e 0x359a073c6a300ee 0x178c07341378ab6) (w 0x4fe0908d8881cf 0x2e0c42181bb100d 0x210c29f8c0e829f 0x213a0bcc91b1182)))) (q (q (q (w 0x275c6b688cd1c1a 0x5e425c84d90a6a 0x2fc4672801e82f3 0xc7c17583e70786) (w 0x6ee0f680e7001e 0x1c1ad853519d9 0x213c29d813e83f7 0x13644eb81fb119a)) (q (w 0x19c203835b000e 0x1dc0dd814f01ce 0x5e2033c00f080e 0xea4351840706b6) (w 0x1dc00780071182 0x39c362891a81cf 0x19a073c06700ee 0x1b2c0a9413f8d8a))) (q (q (w 0x39c033800f080e 0x35dc3ec4153827e 0x362481e86830d3a 0x19c46fe85350206) (w 0x39c09f89d702a6 0x101c1ad800709b2 0x3c03383dd00ee 0x1de327801e80cf)) (q (w 0x3d641a68b65003d 0x3e03382f9001e 0x19c2de877f1565 0x7a007c00f003e) (w 0x4f46f386c70dc2 0x38dc49b406783e2 0x25a033c5eb00ce 0x379c0038e370dce)))))))) (q (q (q (q (q (q (q (w 0x19c35181f1027a 0x39e0df88b480cf 0x2bb209fc38b18e9 0x15b449d41538a6a) (w 0x210c5aa876f12be 0x3c1e080cf02a6 0x1c20980670972 0xb440aa8d5e82f3)) (q (w 0x4f46f3800f1236 0x1dba0ddc37d00ce 0x8864c681fb915a 0x3c06781790376) (w 0x8820bcc0070972 0x1c25c800f019e 0x8862f589188377 0x19e03381790376))) (q (q (w 0x97410d82431239 0x1ac03382e7148a 0x3e42f68141003e 0x25a035c00f01e2) (w 0x1c0f886e705a2 0x16120a0c06b1102 0x54e0a98559085a 0x24dc63c8d811195)) (q (w 0x1e340a0891902a6 0x2d543b789bb12be 0x2204426892b0a7e 0x3c1e080cf00d6) (w 0x1e0c035c00700ce 0x211c06780e68283 0x244c003800f0782 0x1ac05480670282)))) (q (q (q (w 0x40bc0ea880881cf 0x24b433d8155082a 0x50448980e71f2a 0x14fc5aa89bb0f1a) (w 0x1ac0548de7108e 0x3c06783c100ce 0x1e09e83c5000e 0x133c5f081ed205d)) (q (w 0x36042ad81bf118a 0x32c48e8401003e 0x1dbc4af853f0152 0x1c07484b9175e) (w 0x3c71b8912801f 0x3f2400f400f8152 0x379c007884700cf 0x3e05486c1027a))) (q (q (w 0x7c5458fc91089 0x4840d986eb01d2 0x1c09e8de70ab6 0x1ae29a800f0d82) (w 0x379c4618a291089 0x409c41c40e7827a 0x7c2a781031f92 0x379c07381b31346)) (q (w 0x39e85686c1027a 0x39c07481fb175d 0x12e4003853500d6 0x38dc460406b801e) (w 0x24ec2a790270fca 0x1dbc08186e912be 0x14fc5d786eb0ef2 0x12e4003837101d2))))) (q (q (q (q (w 0x210a007c06b001e 0x4f46f38e0100ce 0x3e035800f0d82 0x23044218f57003d) (w 0x19e09e8de71c6e 0x1a646fa847113e1 0x25b443f87ed09e2 0x6cc49d877d1522)) (q (w 0x14d425c88c5118e 0x356c51485590d06 0x4f40548de7000e 0x2112035c067001e) (w 0x213c2ac81b3215a 0x3c03580a9108e 0x19e36580670a6a 0x3a41b884b9166d))) (q (q (w 0x1ac700891a80d7 0x1ae0338007001e 0x29c449690ad2151 0x3c0548a3f0fc2) (w 0x12e40038067159a 0x12647ed406780d6 0xfa467283b1101a 0x3f340f18bf114be)) (q (w 0x1bac3c582e71fb2 0x24ec090895f003e 0x1c09e8de713ae 0x266449684b909b2) (w 0x3c29a86cb0152 0x38dc48d406b80ce 0x19a007c06b001e 0xb7a007c00f1332)))) (q (q (q (w 0x3e338800f0bee 0x19e2a284ad1cc5 0x1912035c887126d 0x187c0228c2d0906) (w 0xc0a073c6c51252 0x5062be86290cba 0xc920a9c0a90acd 0xecc0a989110f76)) (q (w 0x2a448c886f076a 0x21dc31b8e5282a7 0x1a344378c2d08ce 0x1b1430f81530d6a) (w 0xb8c4af8dd682a7 0x48433987d30f92 0x6242d441559206 0x13cc21f85b902be))) (q (q (w 0x17bc2ef842109d6 0xcc41e0822f197e 0x173a0bcc61f1312 0xf3482984eb036e) (w 0x1e7c1ad8d4f17b2 0x6261e086570b72 0x13ac383825302c1 0x6242ee83090bbe)) (q (w 0x35ca0b0c86f0782 0x83c1e5820d0542 0x5841b490bd1572 0x5e40818117023a) (w 0x1f4c3aa82e30dd2 0x315433988231086 0x239c43789150512 0x394c1ca861f0b96)))))) (q (q (q (q (q (w 0x153c0aa857b0afa 0x2a448c815311aa 0xd6c2cf8ae882ab 0x38420b0c0a91232) (w 0x824403822f058a 0x1cd42e98ab90796 0xb8c3aa82ef06d2 0x208c1ca86730fa6)) (q (w 0x5e648a88e70512 0x56a0b0c3c102c1 0x201c039820b07da 0x5841e681b7038e) (w 0x208c42181790782 0x24541ca828918aa 0x19cc3e9875511ce 0x54c46a80a91232))) (q (q (w 0x8bc75441619182 0x4542ee85df081a 0xcc4206841e82f3 0x5e466b838b1d22) (w 0x1f4c171861f022a 0x210a0c4c7c912be 0xd6c1b4836d0b92 0x2ae20ddc6650cae)) (q (w 0x9820eac2e30b5e 0xe2c65f840d0242 0x210c29f869c83f7 0x8f4195879f0c96) (w 0xf2c0ea81fb045e 0x16b41c589110376 0x239c48a865719ae 0x1d543e4861f0b96)))) (q (q (q (w 0x1f2c4b687d305c6 0x55433981891046 0x2a448c815311aa 0x55480985de82ab) (w 0x240c33987d305c6 0x2354460861f02c2 0x556054891902a6 0x24640aa8c5d15d1)) (q (w 0x283c23341558152 0x55400f41618d6a 0x62609684aa82ab 0x6ee362894f07c9) (w 0x215a0c5c5010315 0x26ec4e98d690076 0x35bc3f487ed109a 0x3c49783a912d6))) (q (q (w 0x14d400380cf0ac2 0xee003800f0116 0x10720eac47f1999 0xbe474383390472) (w 0x21c85d817a83f7 0x12ba0bdc26d0582 0x10413b87c3018e 0x7ec11c817b06ee)) (q (w 0x19dc1dc824b06a6 0x84c80c4041901e 0x1a419c877105b6 0x1fc400f8041047e) (w 0x6dc17c81bd038e 0x97a020c3c510e6 0x31e03982db0426 0x864421843d11ed))))) (q (q (q (q (w 0x2aec18c417b8416 0x1cc3e2844505d2 0x82c07c817a8417 0x12ac19c8125037a) (w 0xbe406387710312 0x1d640e583c510e6 0x23dc0a740c78082 0x3d84096833703f6)) (q (w 0x1c4230815b087a 0x6dc17c80f90432 0xdf447b85068313 0xd4c2eb815f0772) (w 0x7ec280814e83f7 0xd4c078815f0772 0xf140c48dbb024a 0x31c0de8759036e))) (q (q (w 0x7c02083c510e6 0x31e21288fc8083 0x942020c1c30081 0x208a048c091095a) (w 0x208a0a7c1cb0386 0x620c4d0051fe2 0x7ee07c80f1037a 0x141428081bd11ed)) (q (w 0x6403687f28417 0x59409281bd038e 0x8360db815f1b0e 0x7ec7b98bdb0679) (w 0x6dc17c820b041a 0x2014002880a83f7 0x1cc106c1c70417 0xf040af85011ebe)))) (q (q (q (w 0x1ce00f81b703f6 0x112c002873d0fb9 0x181409d843f088a 0x4b41e2813d10e6) (w 0x31a09dc1250252 0x3d72063c1b7038e 0x1b4106420f800a 0x54439e80c7041e)) (q (w 0x1cc0968129024a 0x4b4002881680db 0x6dc036815b0276 0x24da039c1fb0782) (w 0x40c28280730a8e 0xf04036815b02ca 0x10602081b703f6 0x29ca036c1cb0f89))) (q (q (w 0x5ec44940738396 0x3e409681bd0396 0x4a4092806d00e6 0x194c00f406d8082) (w 0xf042a1815a818f 0x6f40e580731086 0x1060db804100da 0x31a036c1c3056e)) (q (w 0x1040a740c785f2 0x1041c38ffa81f3 0x7a020c0f900da 0x73c416406d847e) (w 0x2a2c59740f9909a 0x2314366810f0da6 0x206445f80e30152 0x233209dc50509fe))))))) (q (q (q (q (q (q (w 0x2cd465180e712ba 0x232c45f838b10b6 0x15d4227413b8276 0xca420541518ae2) (w 0x73e2f587c082f7 0xfd40fdc2070811 0x645e2879a840f 0xdc4066846906b6)) (q (w 0x102407180ff14aa 0x19cc1c187cb0066 0x23f41fe813d040e 0xce1fa8de70652) (w 0x23f207fc6c3192d 0xcc3cc817b0bda 0x220433581fa8067 0xfd401987ab000a))) (q (q (w 0x2a484f40338816 0x38c17e417b8f32 0x19ac6f38b11019e 0x14d434183f5040a) (w 0x32e420580330f8a 0x38c1c141fb87f6 0x180c4dd85c109ae 0x420c339809f0f96)) (q (w 0x14d40fd88fd003e 0xcc3e283f507fa 0xce1fd8cb90816 0xcc20585b104a9) (w 0x32c44241fb87ea 0xfd40fd88810066 0x4f46f340338816 0x8162bb851683f7)))) (q (q (q (w 0x366a103c5f90609 0x14040b8420d83c2 0x83e1da824c82e3 0x42d2109c4c504e5) (w 0x1b0c4cf42199cce 0x8962f989f08437 0x37ea113c3830a21 0x17d43b2422b8386)) (q (w 0x8f62f98cca846f 0x336211fc36910bd 0xa0466542438ab2 0x93616c801e8497) (w 0x7a128c2dd003d 0xb9400f4215842a 0x96e173801e84ab 0x7a12fc2e9003d))) (q (q (w 0x1c400f426185a6 0x1be037801e80e3 0x7a034c069003d 0x8ec00f42398472) (w 0x87610e801e8477 0x7a129c253003d 0x97400f425984b2 0x38745b0828e803f)) (q (w 0x9761cb810d0386 0x9b64fd8b610799 0xe7c0d383a51a79 0xf5c2e2419d833a) (w 0x96c00f42738706 0x13f408188b0850f 0x1ef2150c3f907ee 0x1e7412086130572))))) (q (q (q (q (w 0xfec49485e10bba 0xae610b8efc856f 0x73e1fb82b7039d 0x9cc15080cb0b01) (w 0xca472987c3038a 0x82421f84450896 0x23f41fd866b0b8a 0xa8647e8d170066)) (q (w 0xa8215bc2410bc1 0x9cc3cc41cf839e 0xafe61c83388543 0xa82161c34b0711) (w 0xa861fd80330bda 0x171a169c72f0f39 0xadc3de42d7839e 0x1f04494879d1332))) (q (q (w 0x1eac2f687990bd6 0x7ec1fb83fb05ae 0x19fc35e82d285b3 0x1f1429a800f0f36) (w 0xb4e16c88fd1c02 0xf1c3ce80cb2119 0xb4c28187ab0826 0x1e6c3e08e010f8a)) (q (w 0xb6447e80a9001e 0x544735807485a7 0x96c3e282570d9e 0x1e443cd85290a6a) (w 0x182c10180e32186 0x170c30190590032 0x8042e2866b11fa 0x1f0c1fd8033039e)))) (q (q (q (w 0x19ac47e867305a6 0xcc0e782010b8a 0xfdc2ee401987f6 0x1e741fd861f1d7a) (w 0x73e00c85c682a3 0x73c47e801902f5 0x5ee1b48b888033 0x2a43e090ad2119)) (q (w 0x1f14364908e839f 0x1f040e7879b1c62 0x73e16987c30152 0x1f14100c9e91505) (w 0x1eac16987c3000a 0x73c47e42038032 0x9cc84641cf8406 0x1f040e783fb0066))) (q (q (w 0xa82019c8fd0152 0x4152101c033039e 0xb4e22182a19942 0x97c16cc1e91849) (w 0x95a16ec08305b7 0x80a172c25f0482 0xba601782e792f6 0x2362173c07105cd)) (q (w 0xbae0548827001e 0xc16128826104ed 0x7a184c5351e15 0x104c43643158482) (w 0x15d40c64317921a 0xc661208bfc831b 0x182c12d86cf0c8d 0x12405b431d895a)))))) (q (q (q (q (q (w 0x19945f540498176 0x40c19f833d0716 0x26444af82410bca 0xc2c0138210863f) (w 0x99c1b082f1086e 0x3bc10140278e2a 0x99e6aa8bed13be 0xcfa178c39d1a89)) (q (w 0x58a098c06d0262 0x69435443218a86 0xc2c0c1864b0346 0xc2e0a988d48347) (w 0xc9609481250405 0x3a520b7c16f15cd 0xe543b943318482 0x2a42f489128693))) (q (q (w 0xd6625880b486af 0xa1a1bbc25f0b7d 0xc121c3c9fd0482 0xe7e74a801f05fe) (w 0x3a54511848b1d71 0x164a1d1c0a91ad6 0x90417343af84be 0xf1e2f489108773)) (q (w 0xf2e05489131756 0xf762df8fbd02ed 0x1fb461e80cb1235 0x17a443a89111522) (w 0x2a4489810307c7 0xfb625c800f11aa 0x3c46a812107c5 0xf8e25c80a91226)))) (q (q (q (w 0x2e744c9838517ed 0xe2c065891b176a 0xcf419d88430472 0x1f1403983010e12) (w 0x244c0ac80550a86 0x19ac2eb83690152 0x23541f683e31182 0x2a9a0acc3cb001e)) (q (w 0x1b41e787c50716 0x16fc0bb81b7058a 0x175c1b4815902b6 0xfb41f188c10cd6) (w 0x2cfa0acc00f11aa 0x4642b58e771006 0x3a0443a893b0832 0x1d3c4af89bb12da))) (q (q (w 0x175c1b481590e9a 0x3c46a891511ce 0xfb425c80a91226 0x46633583e31182) (w 0x28741d68faf1085 0x5dc80a806d1792 0x4640ab8e050b7e 0x2354054891310de)) (q (w 0x23041f683cb001e 0x7a08cc66b07c6 0x55e19f833d1afe 0xbfc19f823904ed) (w 0x4620acc8d10ee2 0x2bfc48d8159042e 0x2a448984130972 0xf8c460800f11aa))))) (q (q (q (q (w 0x16fa08cc86f07da 0x4641e342ff84a2 0xf1a08cc0a91226 0x4640548913043a) (w 0x246c17f8158870b 0x244c209886f15fe 0x3c46a84b90152 0xe1408c807107da)) (q (w 0x4641f188c08233 0x5da110c2210233 0x4943e28387043a 0x90408c89190252) (w 0x19ca094c2211226 0xe1e473838585e2 0xce4081838b1b65 0x244c12082f9067a))) (q (q (w 0x93400f43cb8442 0x90443781291e6e 0xf2c1c388d51226 0x4a608c89190442) (w 0x1c410181251b89 0x904094838780aa 0x13e02782211226 0xf0442189e916a9)) (q (w 0x4a608c8919019e 0x246c0a982211225 0xd848154221809e 0x66609281988797) (w 0xf3e30f82411ba5 0x7a1f1c241168d 0x46448c83e3070e 0x42f409483da870f)))) (q (q (q (w 0x15403882090406 0x46448c801f04b2 0xe1c460822111aa 0x19cc3e982e32026) (w 0x88446a83871182 0x312a094c1191232 0x235433987d305c6 0x8bc08c89190442)) (q (w 0x3aec30289fc870f 0x1b4092820300e6 0xe1c46081590482 0x246c08c891910de) (w 0xb1411088d5009e 0x1d540398dfa870f 0x339c46086730fa6 0x88446a804f1236))) (q (q (w 0xe1c16281191232 0x944437830504be 0x9045db404f8252 0x4660ab817680e7) (w 0x4a619c8bc904b1 0x27ba0abc06f06ed 0x3cea110c39b0c2e 0x96c1f043778b22)) (q (w 0x189c45143878766 0xf6e1d981308737 0x13413b85910b7d 0x164412c423b8476) (w 0xfb6086896887c7 0xafe3138239057d 0x1761f0805d0635 0x3de2107c515041d))))))))) (q (q (q (q (q (q (q (q (w 0x94432343f58a3e 0x129c11443f78c1a 0xfe61eb85c28453 0xfee2bb847311e5) (w 0x187c8638af10561 0x10260f984148563 0x73a20ac1f107d1 0x1f3c00680170026)) (q (w 0x43820b8c1710316 0x8ec12c418b83d6 0x4c00682028477 0x4e253800d802e) (w 0x390412d887708ce 0x183c32140178c3e 0x440e7441f895a 0xe3a212c0150016))) (q (q (w 0x96c03b83e106ee 0x2fa4033800c86ef 0xfd2033c1f117ce 0x10b612d818b0b5a) (w 0x188c1fa85ad1629 0x96c22883e9069a 0x15403881ce886f 0xa4414a85be839f)) (q (w 0xa5618081ce8523 0x10f647785ab104d 0x1e221fc04f1205 0x9b203cc03f0a6a) (w 0xc9c0018395021a 0x28d46a184f48887 0x111635b86b90cbe 0x113e10887170f5d)))) (q (q (q (w 0x89c18d83fd0c5d 0xff41fc422787ae 0x33c21884d70c06 0x2acc29a83eb044e) (w 0x89e33987cb1376 0x16fc228c0710405 0x1c1c33482610476 0xf5c1c180f70782)) (q (w 0x11ce24d908a88c3 0x210a113c227208d 0x120e437846118aa 0x110a113c227168d) (w 0x1ac400644438386 0x14043e7822903ca 0x65a245c5770d86 0x20dc4134197889e))) (q (q (w 0x109c10d88c50916 0x89c42c826b0bd6 0x28ca227c369084a 0x89c227848f8bd6) (w 0x11a41398ab2889f 0x3433184ad01fe 0x14043e7822907f6 0x89c2bb844f0d86)) (q (w 0x342538860889f 0x11a636183d708c6 0x9ac72d821b1945 0x80a135c2270d46) (w 0x2e00a800b0022 0x41342f589270885 0x9ac33987d30eaa 0x411c113848f089e))))) (q (q (q (q (w 0x640e78eaa8023 0x21642134015825a 0x96c0fd8c5f000e 0x2f3200cc0110d8a) (w 0x7ee1d98387057e 0x274c64e85eb0879 0x1f2c3e8870312da 0x6429a86730fa6)) (q (w 0x1a3c67e4019968e 0x3722113c6b707ca 0x18347fb426b8716 0x2c2bb82b2857f) (w 0x2a3200cc0110032 0x73c2df42b383c6 0x328c3bb81990412 0x109c07480d506e2))) (q (q (w 0x10940278c5f0a6a 0x2d1a06ac6c504b6 0x19cc3e589bb131a 0xc406a904d01c6) (w 0x123c00c8011078a 0x4543c040d58032 0xddc0db805f1946 0xf5c1c182d10b7e)) (q (w 0xc45598e5b209a 0xf14351825b0d8a 0x4406a80070032 0x662c882fe8023) (w 0x17041fe86650079 0x180c01ec3830b86 0x23dc2b48a3c81ab 0x79426441998ce2)))) (q (q (q (w 0x25b456288a085ff 0x87a1bbc5351376 0x19cc2a987cb07fa 0x95a212c36d043f) (w 0xf7212bc3371792 0x3e2202dc17700b6 0xd6c06a425584aa 0xf9c075907481ab)) (q (w 0x43484c40eb83d6 0x17842108494866f 0x208a210cabb0bbe 0xee408c443d887e) (w 0x16b41248241025a 0x14040968a528773 0x7dc1f588c0887f 0x4476c8241045e))) (q (q (w 0x9044bb8e9483ef 0x81c03c8ae8889f 0x81e33987cb12da 0x25dc66b84f30681) (w 0x113c1d38cbf0bbe 0x7dc1038b350482 0x23020fbc0110c3e 0x9041b48e31106e)) (q (w 0x5521a0c0111db2 0x55600881f71c62 0x274c5bf819d0655 0x1f2c3e88e0705c6) (w 0xbbc33985350fa6 0x4476c822f0eb6 0x235482188db119e 0xc1418a415582aa)))))) (q (q (q (q (q (w 0xce409283b7039e 0x187c12089771ba6 0x6742f68f20833b 0x14d41e483eb166a) (w 0x2ba20fbc0110016 0x7da1a0c43d0682 0x5541a083eb040e 0x381c36f89a083ef)) (q (w 0x100c1ff811b12da 0x3bb46e5870d0f96 0x1d6c23a82ef0ce6 0x24a476c8045081a) (w 0x236c46785ed11ae 0x235429a88d30972 0x116008815503ee 0xde41028251083d))) (q (q (w 0x9042ef865d0d66 0x3f7208dc6c30c3e 0x41c4494821f0a52 0x20840f288170d86) (w 0xda485e8dcf0412 0x19cc3e98d250dd2 0xbbc005841b000a 0x106c002811b117e)) (q (w 0xa940058011008a 0x2c33880450836 0x199415b40458022 0x164266411b8632) (w 0x9041d9833f0236 0x3202cc3190cca 0x187c36288a30282 0x1a042a783028237)))) (q (q (q (w 0x25b44e986990b0a 0x14d433987cb0fa2 0x21dc31f84990c06 0x96c362861f02a6) (w 0x3a620a0c0450022 0x5a0aac7fd00ca 0x1140a081f78d8e 0xbe419840458022)) (q (w 0x180c1fe84da8283 0xf5c1c185c10b8a 0xbec17e42058b5a 0xe0c1fa8e0504ee) (w 0x2c2d6851b07ae 0x14d41028b34840f 0x4a41c742b79182 0x177c0a886570b4a))) (q (q (w 0xbe4120897b018e 0x2c351861f056e 0x27ea0a8c0450022 0x1c8c0ca8ee30156) (w 0xc9c001849f0876 0x77433987d30e06 0x324c79a40ab8946 0x1fd46dc824b0e4e)) (q (w 0x14ac523828d1776 0xc9c00181cb072a 0x26ec3e982e30eaa 0x25b465787d113a6) (w 0x17b429a86730f96 0x19cc3e5896d193a 0x81482141958a6a 0x1140ca85350497))))) (q (q (q (q (w 0x208a0cac01102a2 0x3b64241822f16f2 0x1f4c1718011008a 0x147c00f428d8ce6) (w 0xa3457442b784c2 0x5460a8819511aa 0x12e459a8f8b079d 0x11429a8205102e)) (q (w 0x27147dc41958022 0x6560a88194851b 0x10cc21488ed0b1d 0x263420183270006) (w 0x1f444e989bb066a 0x205c29a86730f96 0x1140ca8535040a 0x14d4125801102a2))) (q (q (w 0x23020cac0450022 0x2ba42d680c502f2 0x1f4c3e482e312be 0x654481843d0ce6) (w 0x11400881510c3e 0x187c233811a82a3 0x54408dc25b0d8a 0x33c4c641798022)) (q (w 0x1e341ad89bb00ba 0x180c29a858f12de 0x21dc31f81b70932 0x187c0a982d10062) (w 0xf140bc825b0d8a 0x114008800b02a2 0x6dc0c981988063 0x1f2c3aa896d02c2)))) (q (q (q (w 0x1433882a50fa6 0x1b0c256863d0c06 0xa6c1a8834b0ce6 0x18f4182846f1d2e) (w 0x12b42338af10562 0x106c1038747001a 0x2c30f8e410d86 0x7dc01880450022)) (q (w 0x10fa018c0110062 0xc141f140458aee 0x90419c83b70ee2 0x684218405d85f2) (w 0xb0424e41518a6a 0x13dc70241538706 0x64e17d8a8e82f3 0x65645c80071031))) (q (q (w 0x1a820ccc45b0449 0x14d44b68dd91c86 0x1adc346800c8343 0x7de2bb86c307b2) (w 0x662125c0071049 0x14d41848dd9195e 0x327a0ccc36912da 0x92c46b42c186c2)) (q (w 0x390443e800c8497 0x1cb2168c61f0d86 0xfd457c430380ca 0x2c30f8cbd19ae) (w 0xc66005841a8613 0x1632198c06f0169 0x4340e28781086a 0xcd633987d113a6))))))) (q (q (q (q (q (q (w 0x1e721a0c241197d 0x73a1bcc0ef01ea 0x9041cf838f92f6 0xede07a82d6873f) (w 0xde21e4c12d02b5 0x76e49980cf03b6 0x8341e480ef05ad 0x52106c00b0a86)) (q (w 0x56098833b0602 0x904036820d1011 0x17d43b08264841b 0x3bc1db42d78bf2) (w 0x95419143798016 0xc8e40d881906ea 0x233441783b91499 0xde21dbc0312092))) (q (q (w 0xde608c83c900da 0x27426c82650925 0xee482343c9876e 0xe2c51d43cfa086) (w 0xfd45e683df07b3 0x22e412d85ad03c6 0xf8e0058b351946 0xf3c0f183d90029)) (q (w 0x5629a83e3025a 0x90418a82e904b1 0xdd4826813104b6 0x5440d881907b3) (w 0x265200ac3b70792 0x1fb42a180b913a6 0x15840e489470ffa 0x16b485581b70842)))) (q (q (q (w 0xf7c1c58b351946 0x96c2d683f5179a 0x6dc59a8ca31172 0x17ac10643c98016) (w 0xde402a82e70392 0x72c29a83c9025a 0x72600a81b7076e 0x72c40d8bcd0645)) (q (w 0x413415185ad199e 0x2c00a81c91032 0x7264908672802b 0x5626c8265002a) (w 0x109c41c83b9101d 0x1ba44dd8ed5208a 0x38c433987d30f96 0x150c1c087fc841b))) (q (q (w 0x277426b85bf0866 0xdc43bb87df0412 0x2df445c825b14e2 0xb9e41c90091032) (w 0x109a191c3cf1035 0xe3c18a43798626 0xf6412d83790482 0x8341db82e70646)) (q (w 0x136413281c9002a 0xc44998078802b 0x1e600a86730f96 0x136403c82d70161) (w 0x1f244c883270006 0x5ba03cc0150ce6 0xf0c0ed81cf098a 0x40c1178473003e))))) (q (q (q (q (w 0xf7c1c589890656 0x16b429a83f5179a 0x20bc52681e304b6 0xc9c018904911c2) (w 0x26ec3e982e305de 0x19cc3e889d30f96 0x5403c81750016 0x184c7418eb280f3)) (q (w 0x26442b08c890752 0x1e2058c5ad0f92 0x19cc3e98703066e 0x2e5c4274079802a) (w 0x1e433987cb0062 0x1f2c5cb84268393 0x2c6058867283b7 0x274c05880dd2089))) (q (q (w 0x72433981db0fa2 0x283200ac01500f2 0x1e63a887530dfa 0x50a058c00b073d) (w 0x3762ae849b0c2a 0x336a0a1d057126d 0xad467c41c9860e 0x2eec3b381c9020a)) (q (w 0x1d443a986fd13a6 0x7260ee83691306 0x183410b82450b85 0x100c0cb41db84a2) (w 0x295475086de832f 0x42c08284e9145e 0xa3c66d856f0e9e 0x53c4e1839d15e6)))) (q (q (q (w 0x208c31a88e706d2 0x246c06583c6820b 0x14d40548913020a 0x244c68b83c6820b) (w 0x14d4082810b8152 0x20ac11e4105983a 0x1d3c5178311050a 0x21944e1828f0ade)) (q (w 0x1a8c41680e311f6 0x41429e852f06d2 0x8241fe8efc841b 0x17a47f58c611246) (w 0x265c465821b06d2 0x1c4c37d83191256 0x38c408880b1f0e 0x3fec0058577105a))) (q (q (w 0x2464294820d126e 0x158a106c1050a6a 0xeba122c80b038e 0x1a0c1ce82450a86) (w 0x153c2bb818d126e 0x1802122c36903ca 0x2bec2b180430ade 0xbbc1978a870576)) (q (w 0x130c0e381351196 0x1f744058683073a 0x129c25684b3126e 0x9142d185a10d86) (w 0x79428088fb06d2 0x14a429a8919041a 0x4b41334043820a 0x83629f884c826b)))))) (q (q (q (q (q (w 0xc82021c1050086 0x3904029410583de 0x3fc1f984ad001a 0x3fe29a88d480a7) (w 0x24420f7c3c71225 0x14d40f7424586ae 0x2a402180ff215a 0xa3e2f488d684cf)) (q (w 0x99c15ac5351231 0xd841d28a1284cf 0x10ec8208f8312ce 0xdbc7c142bb821a) (w 0x43421d82bb2082 0xb9e2b78a128577 0x2d22183c00b1e91 0x202c18388cb0382))) (q (q (w 0x20b4294820d1cd6 0x10c46f82670d9e 0x22ec4654321926e 0xc842a7820d060e) (w 0x10c46f882d126e 0x7041f6432184ce 0x62c40588cb0716 0x8341348e6b060e)) (q (w 0x14a419085771696 0x96c13386cf105a 0x836005804311be 0x2c5f1824d1e75) (w 0x99c60e820c8643 0xc8e0388476841b 0x5940af8127039d 0x11dc1674165841a)))) (q (q (q (w 0x14fc42680f51ad2 0xad40f8850102ca 0x10e02188df041a 0x19e28086cf00cd) (w 0x8340218e0104cd 0x3d66ae89228087 0x213406d81d104e9 0x28c198416585de)) (q (w 0x2042be80330962 0x5648438301052e 0x2d2019c00b0676 0x20402884b1010a) (w 0x12541ac87dc80a3 0x1ae434682970c4a 0x1bc0288edb1696 0x83c0fa80331782))) (q (q (w 0xb541c383db0766 0x96c18989370d8a 0x213448c81651196 0x1dea019c00b105a) (w 0x824174830f05da 0x232c120831504b2 0x29c43f186e91bb6 0xcc08d893706e2)) (q (w 0x2464416884d01b6 0xdbc392403384b6 0x6a42c3405186c2 0x7147c384a5015e) (w 0x1b5c39582cb1016 0xe9437987950b36 0xdbc37f87030716 0x51c4b3835b06c2))))) (q (q (q (q (w 0xf1449780431f06 0x24dc362810d038a 0x246441680e31156 0x85414e40858066) (w 0xc0410c8203011a 0x4c419f833b0472 0x1c0c0a28103027e 0x16341ad86030f2a)) (q (w 0x15843418cef12e2 0x7ea046c1c504b6 0x232051c00b0d8a 0x24dc4058f87094a) (w 0x4fc12a408d8146 0x2be05189370ac2 0x24dc677835b011a 0x23602181c50146))) (q (q (w 0x14401080990159 0x12945838cf90dde 0x71447d892f1f0e 0x2bc04680df1016) (w 0xd6c3ca87030dea 0x10c67789eb12e6 0x24dc3418561038a 0xcc04288cb0146)) (q (w 0x163a010c919105a 0x1d4c3ca85890072 0x1bec380870312da 0x1e3469d89828067) (w 0xda437181470e9e 0x10c47d81dd0066 0x1d9c0d380b28073 0x14cc239852b0392)))) (q (q (q (w 0x2160ee80330b12 0xe641818c530295 0x25b44c183d31b72 0x2143ca878d0eaa) (w 0xcc01c80df01a2 0x23ec497804306d2 0x8448c88df03ba 0xffc11e4021905a)) (q (w 0x134426b86990976 0x3782019c9bb12da 0x3e1c74c40398346 0x4444b240859016) (w 0x100c11384a90716 0x135c1ad84bd0802 0x28bc4dd86e309a2 0x2c07182ef0df6))) (q (q (w 0x28e005894e811b 0x1072056c00b04ed 0x2c1a640af8016 0x4c60058bcc816b) (w 0x2db209fc00b17f5 0x2c225414b8016 0x68e0058b4a82cb 0x3cea0d3c00b17a5)) (q (w 0x2c37341a98016 0x7d60058c788393 0x2f220fdc00b0761 0x2c79c420d8016) (w 0x866005821a842b 0x39a0ddc00b0375 0x2c23040e78016 0x676005819c8437)))))))) (q (q (q (q (q (q (w 0x3aa113c00b0859 0x2c0c540eb8016 0x9560058c5e8317 0x95a133c00b086d) (w 0x2c18242578016 0x8ee005823a84eb 0x102213bc00b0561 0x2c03b429d8016)) (q (w 0x4a6005812880ef 0x1720acc00b02b1 0xbbc698400b8016 0xc3458c805080bb) (w 0x1ba41188c7b0a32 0x1de43b782e30e06 0x1d74177840109ae 0xca158c68301c6))) (q (q (w 0x38ec45d873f0ade 0x23ec49786830562 0xe2c071875d06de 0x52402f82da8563) (w 0x234042810d010e 0xac449b85770376 0x38c3ae835b07ca 0x23ec021805d03d6)) (q (w 0x237c12d80210d9e 0x6e401c4085905a 0x1ba4381882d01b6 0x1f644c887e30e16) (w 0xdc402186830d3a 0x2144658307109a 0x278a01cc02111be 0xa6402480b7092a)))) (q (q (q (w 0x4fc1f381a9052e 0x12636784b303e6 0x248c0a28b5d18c5 0x7dc843831d0206) (w 0x15dc18c83db0766 0x3e1c0e68039126e 0x213406d80491016 0x10c04288cb060e)) (q (w 0x96c01086cf105a 0x10c58f402191be 0x22a010c021105a 0x46201cc021064e) (w 0x221c426408580da 0x93a046c8cb1232 0x2de12c85bf00aa 0x2044e98cdf1ab9))) (q (q (w 0xc3c0d187390a9e 0x10c05b8209042e 0x1b1446582ef0042 0x83c1b88ffd04b6) (w 0x3a446f892b037e 0x24640468937109a 0x213408d806a811b 0x232c046891911be)) (q (w 0xbb450f8b5880d7 0x237c01c806a811b 0x105481982c280d7 0x1b3c0f8825b07ce) (w 0x840358171027f 0x46c09f414991be 0x237c03580390292 0x381c6d740398042))))) (q (q (q (q (w 0x8cc3a780e50d0e 0xd243ab811d022e 0xe5473984391272 0xd9c47d892f0086) (w 0xe442681d705de 0xb1420080f480d7 0x12b425b844d09aa 0x152c1fd838b03a6)) (q (w 0x14c11484451016 0x15dc361885d0f9e 0x1ce451f837f126e 0x24bc02180e91cea) (w 0x24642808039109a 0x14e010892b00d6 0x60c37685130e41 0x1294011870b00fe))) (q (q (w 0x35c40d884a10936 0x9e40c0827b0eee 0xd9c47d892f02b2 0x24640a180e903ae) (w 0xe402988cb025a 0x8e0218021109a 0x198c4be821d0b89 0x311472f82030cb2)) (q (w 0x140409685750186 0xe740b5887a80d7 0x60c0c2807b00fa 0x1f8c3ec870b1322) (w 0xd9c47d804315aa 0x2134074880b03a6 0x1141148eb880fb 0x24dc2bb86c317a2)))) (q (q (q (w 0x24ac01c810500fa 0x140402988cb025a 0x232a022c0210046 0x8c010805d0162) (w 0x2134497837e8047 0x8405888cb0072 0x8c0228319126e 0x57c07781ce8047)) (q (w 0x73c159403982c6 0x11601c812708ee 0x14e2f889ab0f4d 0x2ec0ad808308ed) (w 0x1264252880b0a86 0x10c045803b154a 0x84011825b03c6 0x8c0f180448077))) (q (q (w 0x1b1412a40458042 0x96c01d893700bb 0xee46f80230042 0x1e3430b816d1425) (w 0xd941ae80dd0c92 0x1c7c63b858902ce 0x72c2b08da3073a 0x1fe44d803a80fb)) (q (w 0x8cc703803f0331 0xe541e68a690e9e 0x20e1b481cb05de 0x1864208855f0901) (w 0x2c2c0cc823d0132 0x192434289bb0c76 0x2aac4b7878d0f16 0xda40e584a513e6)))))) (q (q (q (w 0x21e424487dc8133 0x78401480870b26 0x94404c880b0a86 0x232c096815904f2) (w 0x8c47d80430106 0x8403f803b1256 0x11446f40299232 0xda44db8f40808b)) (q (w 0x1404021815d019e 0x11dc010802303ca 0x71c405854305ba 0x4d4465804302f6) (w 0x8428081e5008a 0x122c49b40458046 0x840118029008a 0xa602289368047))) (q (q (w 0x1d3c01f84871245 0xda40e58395079a 0x2c446589190076 0xcb2010c0230042) (w 0xa201dcfb5023a 0x8601080230632 0x8e2b081c509cd 0x1e34200836f0065)) (q (w 0xa664c89c91556 0x28bc20084bd0951 0x43437d8c6716e2 0x1b045454033866e) (w 0x7f 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,1491011),(2,15100485719),(3,12953264180),(4,614075084644440797446239076404),(5,140203236188212),(6,14631420108),(7,16711688345),(8,17114644601),(9,123709689569484),(10,118205620953141),(11,1153061707843379393),(12,11610947636),(13,69952773377026010453851045877095014422),(14,572023676820955181),(15,11812520072),(16,136353871233077),(17,4685968444013725032468),(19,118788325448923261138485292),(20,2474694159821370837000218009141268),(24,2089081),(25,16118755594000350783826561937379999748),(26,6896712543703496542627697552203796),(28,7969714102104837242933),(29,589420569120306472306324790435502061142034),(30,102767402561873950525849652),(31,140204444524737),(32,100609676443681),(33,118205553811509),(35,1788117074863382532),(36,1013416031312806033),(39,123155570753623),(40,1783483730649063470),(41,4686022490508124454991),(42,10268778631),(44,1148544912935362743),(45,1035937327917334664),(46,1148524019664003225),(49,1261037034399776773),(51,1013428126611644569),(52,9731907719),(53,8449622213886526021785),(54,12282290311),(55,9731907717),(56,10268778629),(57,127008962560183),(59,106115557154868),(60,1445713761012301849),(62,314468810313172556427494432821),(64,9408956492909435781240),(65,3800466178929919975477),(66,100615381385351),(68,9445746394416463192209),(69,9150454339408713138229),(70,14094136713517801914419),(71,1013422626637553797),(72,8302025737800416338077),(73,105565801275548),(74,90169886089268),(75,1144050659894935639),(77,10035384578061885341704),(78,548888),(79,69827109421148),(80,391848905400360985),(81,140200686117036),(83,1031441972680376372),(84,2040039),(85,20106723611852411095705426838486720529),(86,12483674284),(87,103915527053364),(88,1040449723704746037),(89,119996218070688392208891922),(90,106115557081140),(91,8486322025807276703897),(94,69827109290044),(95,572004985794428953),(96,77380661398322226696749271),(98,127008962437172),(99,118209782014004),(100,125909249400884),(101,17114800357),(102,1031390839483834393),(106,102767144014679507271655476),(107,2150190453584585946951140925186069),(112,314468810017930061361778638892),(115,1148544913942167745),(117,1153045212618539165),(118,103372308125947652242915350),(120,84122639949876),(121,86321663205428),(123,1098968479300739124),(124,9150287705672744706081),(125,86321663090740),(127,123158187974720),(128,896320791733747847),(130,1013428673683046545),(132,3468379716618840866835),(133,1121519466947223648),(137,423386195876323335),(140,100616455241864),(141,140203236450497),(143,940931155286197499954991570976),(145,3394493673777054031892),(148,851280946833703076),(152,106115557081245),(153,9150404801462549807201),(155,3800466178931396591648),(156,436900847008841760),(157,557138609800210980628679016501),(159,76775091449656916002938933),(160,1040449723704746036),(165,9445881489759759761553),(167,123155503390753),(168,841872979638681768753896366100),(169,8449410521610939695156),(170,10330996415577991618580),(171,11007041669),(172,140200014872726),(176,792359005804064220556976201760),(178,120406322233476),(183,7748474770410060284051),(186,69827109330999),(187,11141415048),(188,9003042535650029117492),(191,30528845325002498646450198),(195,3726481021159518445573),(196,1008892088639037473),(197,77379554359468629979152541),(198,9150598493086072537208),(199,1387138925356883993),(201,9003029041897000099892),(202,819690320177823768),(203,940871305784046853967046869029),(205,572023680243867714),(206,1148544910854660149),(207,210015244001303),(208,15386223922720220348460),(211,9445746381770133455005),(213,572010485298741280),(214,1396149973036736519),(215,572023679639543833),(216,237500686106644),(217,463926293265350743),(218,47525620721578902731620965680362438670),(228,1013416031312674868),(231,84122438541365),(234,4095636603756207259692),(237,15369470125),(239,702640713217089569),(243,7121294479101243351065),(247,126459139850336),(250,140203236270263),(252,15090697696477651927065),(253,140751448563901),(254,69825498456096),(255,126041880920534549369626644),(256,544988887064682521),(257,9798992004),(258,1040457416124891188),(259,15504023604),(261,1117016417008484368),(262,12819341489),(264,1315106069726666756),(265,8486502191234995904659),(266,1153061707239055532),(267,15369347237),(268,1148541614467506348),(269,125904618725428),(270,15369281669),(271,1031414482742247484),(272,1720444883556638767),(273,1585320400517308441),(274,4021840609816753848364),(275,77379775882546343673577629),(277,1441187618577842201),(278,1026915284114505781),(280,15237582629110666403887),(283,33551455035463848864268334),(284,12282355879),(285,837766298721116212),(287,1878060422603907092),(288,15503646887),(289,129661980104098593867243541),(290,136904500314208),(291,1013416031648342176),(292,1040455773166428295),(293,1026875694917255192),(294,12953460909),(296,1450157),(297,11208532105),(298,9445881489758954430617),(299,7047507517102942773384),(300,11812520100),(301,1581233),(302,792320013002005624098195431449),(303,1450129),(304,1450159),(306,7181353014),(307,1153048511153176628),(309,1396220891536728089),(310,53171574265421914771153822686472511510),(311,9445804942310728138925),(312,1153052361792815269),(313,125909249589300),(314,1523889),(315,9445881521648483180752),(317,270233571774595084),(321,1022576859608056048777880059908),(323,12953370760),(324,4464589483686459007001),(325,7342241041083630362646),(326,66526963753025),(327,125357211312192),(328,15906218120),(330,824257148368265269),(333,15906668685),(334,9445881507352281227316),(336,945824577910286261933985595408),(337,125354527105048),(338,1117016417008877632),(339,391848905400557600),(340,1013427576855535702),(347,15503581320),(348,15369535661),(349,17614096554156082120623544488285118470),(351,1031436476465053828),(352,208913383776309),(360,1148544913942257870),(361,63478344428852766693067366024891211792),(362,1148524020133920928),(363,1720444883825246273),(364,8301827553025110147208),(365,1013396237553074312),(366,1013396237553041541),(367,117658012811350),(368,125906363514932),(369,3547447),(370,1040432130243567752),(371,2576128491667399616550149602787372),(372,7932924201697455186054),(373,136896043286552),(376,13909417044809200705589),(377,67073900716061),(378,1098981675118133300),(379,1153061708783010014),(380,12282388532),(381,12550823988),(382,1098976176620339252),(383,8302007697010741805108),(385,19949084011750378711433225),(387,123708011634845),(388,1148544913472209068),(389,1148544913605656640),(394,127005875372168),(395,103372308125947652242915353),(396,140203236532439),(397,103365100077108),(398,125909182554305),(399,15238051037011849756759),(400,9445602265483015618717),(401,9150553418602596343928),(402,100615582834820),(404,136904567431383),(410,544988887534460953),(416,140203236311223),(418,63478344985927296082187867469459996738),(419,136354743910424),(423,136354877866085),(425,104465886789684),(426,1121513963415986262),(433,208913383776285),(442,869299743725125656),(443,229254684442644),(445,103916399468596),(446,16712114228),(449,16443547700),(450,4686017986356660674613),(451,1153061705292939447),(452,851282595698409525),(456,1441221704109482016),(461,1153061707037991087),(464,136354878128152),(465,75263602232839889539711129),(467,860288144343244824),(470,125906699345972),(476,1040457422433869977),(477,5172628535200708790346518279487608),(478,3579082718852457635860),(480,86321931657268),(485,169328750534676),(490,15237582622516415488022),(491,15369281588),(494,1035927980860309638),(503,1261043631469543441),(506,15503999151),(507,140752857989293),(508,129757741613108),(514,27985223757),(515,106115556941876),(517,15302434948),(522,9445746381770938777753),(523,136349643235352),(524,25502113852),(528,1040455773166616719),(529,69827109249089),(530,8449347442624491429917),(531,126454307168284),(533,38387859321727310981439508),(535,36573585126071831024295961),(541,15053020595190753755202),(542,123159664394264),(544,113945944431076972180201525),(545,11806461201007503663129),(547,17181909044),(548,247727118509875222),(552,84122438541446),(553,38387859344233764246446133),(554,1585320401457225760),(555,14021110830164813267021),(558,703177750449056501326776868884),(559,8523620417),(561,1153047412446986404),(562,125358687707222),(563,140753461944496),(564,9408870925616228466740),(565,9371981930071911170222),(566,14499438108649850052614),(568,1720444883154165807),(571,9150553418602596302968),(573,210015244394575),(578,117655798063190),(585,4686017988557764313153),(587,314473646274561299195126587417),(607,1265562077188431904),(608,1540282755445891091),(611,8080498149338322731155),(613,1117010363855863863),(625,100617059221556),(626,103364361756724),(630,633902378359464569542607823026),(631,1031422181135917108),(635,124807187562548),(646,963870383936372790),(647,8781713155606768435252),(650,103915594154037),(653,127008962355252),(654,15503515783),(658,131404458352761),(661,193520556793888),(665,193520556679200),(673,10268844169),(676,130857387729079),(678,571992890495336477),(680,292766415063351318),(689,38387896201692564689485856),(690,74957828512114092743778357),(697,1148541614735728785),(709,1585336894332993561),(712,11611185204),(713,7563957791726800871560),(715,4685927911617078927385),(716,1035927981531652233),(722,11074052148),(724,968358592548855860),(725,12987768894067814449177),(729,1031422181739896884),(730,572004985794428960),(732,124807187431476),(735,11812503688),(737,129757741613220),(742,4685765761687045275677),(743,7969961801733610037300),(745,544971293200916497),(765,55011880726109111991148598),(767,208914457567291),(770,1031424930250530868),(776,103363288014900),(781,143615855595693014157250052100),(782,1648378493358686254),(790,633902075611559384113489526960),(794,1008889885857587221),(820,9002853371271070253108),(823,85772107948053),(827,5608481308422950846488),(841,26296424243129542303227924),(842,1261043633482833928),(845,14020966714974589665325),(850,115465919361883271307444302),(851,1261037034668236817),(853,9187455935386055524416),(855,16711688244),(872,175926222905361),(874,1396185707164516377),(878,1823994134176776196),(882,1765472083670319150),(884,3547445),(885,463921344992690196),(888,15237582613718174720022),(889,3481873),(896,3514649),(897,3547417),(901,3547421),(903,3514655),(905,1261043633348616209),(907,3252517),(908,1098981673708707892),(913,14942340130748496445506),(915,1819512527466643500),(919,69825498677313),(925,76774685616744108386590745),(928,136903627317300),(930,1441187618913443865),(931,140203035205839),(938,3547457),(941,1040437078246555702),(943,3481929),(947,14610298737421724516418),(954,127008023109798),(957,1040449723704950919),(960,544953148775776264),(963,100616455241780),(967,4685909895567288541209),(976,208923115077724),(991,1860053722890649650),(1006,1117012568181407864),(1011,13208620918393862373446),(1019,9150409303414520447096),(1035,125358687854678),(1038,436896996302168089),(1039,66522399842326),(1045,1878056573977665561),(1048,28412966742131483441569812),(1054,11806353092076257116189),(1060,1842030526073380910),(1064,69824827072537),(1066,3800443658182332719124),(1068,434205),(1073,69824827285557),(1076,1071983720075542734),(1082,1540287703248683030),(1083,1148544912532709552),(1085,945824577209174883543120560172),(1087,229256362344525),(1106,3468402264855426572310),(1108,1035932929870848134),(1109,572010482681421849),(1111,100066027872310),(1112,3578907060873260638230),(1113,4685765755087962161160),(1114,572010484828733460),(1115,572023676820955161),(1118,1121520016703037492),(1124,869295345343234198),(1144,14648255077280829849604),(1146,1441221704109432857),(1147,1117016417008582684),(1148,139650191073343),(1152,1396163717603188789),(1163,36573917189971610389684249),(1181,1540287703718486098),(1183,2892057),(1185,53332152950839),(1187,210015244501054),(1188,210015244501047),(1189,188022797295638),(1193,28412966809682178847457288),(1195,1540284404713701401),(1199,3383639),(1200,3383607),(1203,18740379584583234373206036),(1206,3416445),(1209,4501491996077509541920),(1211,130857387319462),(1212,3210048751039504711705),(1213,118209782268051),(1215,26297162157915840696205332),(1216,1153048512159940783),(1223,4686017983609290891319),(1224,3383679),(1228,8523538487),(1229,1585320400517603353),(1230,3137913),(1244,572002237216727069),(1245,3416405),(1251,1144038014772559993),(1257,3514721),(1261,210015244632158),(1262,3449173),(1269,1585336894333091865),(1271,210015244632126),(1273,1585320401322909713),(1274,1720444882952658999),(1277,544971293200875552),(1280,1400655222267109405),(1284,544965795038658580),(1285,104465886683271),(1289,262470492037476332793191841836),(1291,1441187618107924505),(1296,209465488711735),(1303,3416373),(1304,18135842874288826065534996),(1318,139653278580857),(1319,3383655),(1322,1878038432035807252),(1324,1071980420332527792),(1325,1540300897656692758),(1333,3800277004653611393031),(1335,16711983329),(1336,1711437683899146269),(1345,1531277205458821145),(1346,1585320401457348685),(1349,17181909221),(1350,7969714102104837128325),(1352,3514711),(1353,3449175),(1354,3137879),(1355,1823994134646661126),(1369,15436906617),(1370,11806488200064608370720),(1371,7674714813513627435144),(1372,1396149973036736550),(1374,38387896215219308503482400),(1383,1396185707164639270),(1386,208915732856892),(1388,7895909094915056517173),(1392,2398324448454615703560),(1393,9408965495159814340742),(1394,1585355586030723152),(1396,125359358943328),(1398,4685909894469454970900),(1399,4685765758937125298184),(1402,572004986129932341),(1403,1153052361793077452),(1405,4501491978483175751712),(1407,572004986935361601),(1408,114857398668308987412971580),(1409,3800466178931396591681),(1411,1261061223655587857),(1416,73752924623181822558961684),(1423,50581897388057),(1427,544953148775776276),(1432,136354744500320),(1433,1540300898461999129),(1434,125356540370998),(1439,229254348963900),(1441,819740904289386517),(1446,229254348963860),(1449,572004985794371609),(1451,864776896871931929),(1453,186922815430681),(1463,124830114095222515898785879),(1466,1396146124410372121),(1467,19647332181193240051105812),(1468,1396151622304055321),(1469,1540300898059345990),(1472,1477288985042141192),(1475,19647258394216945212899336),(1476,4685887361626099081248),(1484,436896997912608790),(1490,8523220012055154204807),(1493,16711983320),(1496,27807802752459428965023752),(1504,9150553435095270719608),(1507,8302003222551192674454),(1511,27808319261293492832469000),(1517,972869339471618183),(1522,549498533670461469),(1527,16711950552),(1528,1153027619224346784),(1534,1148524020133937318),(1544,463918594066194452),(1550,16711950551),(1555,4686022481711024578585),(1556,572004986935320598),(1566,210015244443713),(1586,1441187617906565137),(1587,3394507171931082637332),(1588,3394507171931082620936),(1597,1396149973036507155),(1599,1585336894333083680),(1603,3394480162978171920404),(1607,11437553349376742924335),(1617,126456051998774),(1621,1396146124343336982),(1629,175926223003680),(1631,140203236311206),(1635,188022595969049),(1638,4095636594410358423596),(1642,208919893893212),(1645,19647332235236435579551764),(1653,1445738495661514760),(1655,572010485164507168),(1656,138004683088038),(1661,193520556818464),(1672,1261055728781828104),(1675,136904567349401),(1677,140204444647640),(1680,544988887534764064),(1684,1396151622304153625),(1686,73752924623181824371146844),(1698,113945944431076972180258869),(1699,544983388030165045),(1701,16711876801),(1702,1585320401456799761),(1705,1153027619291398207),(1708,1711437683563700277),(1714,572016532814282784),(1716,9150292209824074612856),(1725,17114800344),(1731,972865490711117959),(1732,29319919527919613383016470),(1733,32945590051500394952376348),(1737,572013784035156033),(1738,17114800372),(1755,436899197472735254),(1756,14020966698481915109408),(1758,69827109437502),(1770,999917878962077875),(1773,1387141674270367764),(1774,15237433991081979469849),(1786,1711434934784532525),(1788,193520556818449),(1791,1531277204183556121),(1792,16711950489),(1793,1153061707239112879),(1794,1099004218327728277),(1796,1153061709118496990),(1809,131406002446473),(1816,53330676457497),(1820,136905574064343),(1821,1396185707164639257),(1824,140203236532443),(1826,9445746381771072995481),(1829,1720444884026662999),(1830,9408879934463072927916),(1838,767599900499239686596781842456),(1845,9445746397716004708497),(1846,9445800424966601416864),(1852,58488181990141856815126896510853546016),(1853,193520556818497),(1854,11437373172956055117849),(1855,1540300897388216345),(1860,117661570228361),(1861,93702598165046504173256710),(1867,1153061709118496958),(1870,1261037034399776776),(1873,136904298913985),(1875,32040297616812779986280454),(1878,7896134314484615553175),(1887,1441256888481579040),(1893,69825498456117),(1895,1860043276791988246),(1897,13691822217),(1901,9445881521098123124919),(1903,869283249036984348),(1927,9445881510653165437132),(1934,208923115626623),(1937,1040440378325917862),(1942,1261055727976554521),(1953,210015244501039),(1965,1116978479696379925),(1966,824242854582845526),(1981,9150598491985956544632),(1983,3579082729299630366775),(1986,6510272537),(1987,1116971880478351369),(2000,9408956494009484279928),(2003,1261055728781828116),(2007,463918594737479709),(2009,232759023736076107084845989908),(2016,32039965665502441817620524),(2017,1143997874074738712),(2019,3579082729298690842684),(2034,1540370717047709751),(2045,1116976278525190177),(2046,136354743648359),(2054,11843233081519421972505),(2065,1035953268822319128),(2068,84633957822841707158511636),(2075,26296350433634148407255060),(2079,1153027620231053345),(2080,15089733919008555704326),(2081,125357211459648),(2082,125354795540508),(2083,126456723087424),(2084,139653412798585),(2086,126454038732824),(2090,3910970979345934680080),(2096,67078330261564),(2098,140204444491991),(2108,210022761750655),(2116,126457864577158),(2132,139653278580839),(2133,127008962699471),(2134,16711983297),(2137,252559717614778690169397624836),(2139,1261029338288168967),(2144,1013430327178879126),(2148,572007734573498400),(2149,1144019321397625006),(2150,572007734573269021),(2151,69823350702109),(2153,8227797349361487675424),(2156,4685909894469454577684)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2722622 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1160f5832101d5 0x16fc2e1846b1da5 0x9a4128860d042e 0x185c250822480ff) (w 0xa46b2836106de 0x71467785610046 0x8e34180e300a6 0x236447088cf0b62)) (q (w 0x206c46a80a9215a 0x2472014c329215a 0x2a4175892d0b2e 0x23ac011892480a7) (w 0xa402985e9104a 0x7ba011c0430042 0x2a46a5805389fe 0x1aac5f788d48133))) (q (q (w 0x136401480230132 0xef2011c0210086 0xbac48e840101c6 0xac01940298152) (w 0x43453588b118ce 0xbbc41280e3038a 0x16fa015c3270006 0xaa019c2590b32)) (q (w 0xa601f80290bd2 0x13b446285e91185 0x365432a865b0052 0x1af40548d4b007e) (w 0x2364545828e8053 0x1af405480290057 0x352c01f80528053 0x30468d403f8152)))) (q (q (q (w 0xa401f86ab11aa 0x10c26c80230d7a 0x1f2011c0210152 0x2a44138829013a) (w 0xa460e88228053 0x840218b1f105e 0x38c401140298046 0x32c83281ee807f)) (q (w 0x84014803f0152 0x1bc0b2800c807f 0xa44307821300d2 0x85417b86470c4a) (w 0x39ec2c7854f0932 0x20c40c8d950396 0x1e344f987f104be 0x20942008369167e))) (q (q (w 0x2a441386bd0196 0x14c832882280a7 0x10c0118029007e 0x345c14740238042) (w 0xa600780a911b2 0x3b2c49680831199 0x19f432c865b0746 0xa601485030152)) (q (w 0x35ec0148e010215 0x3b2c49640298a06 0x840148022807f 0x7340a240218086) (w 0x3eca011c80b1f0e 0x41047d9402986e2 0x10e0898b990876 0x28c437c86511d9d))))) (q (q (q (q (w 0x43c1b483c52052 0x3532029c021121a 0x3c8a034cb07127e 0x26040c5407d8482) (w 0x26ec54140838d9e 0x20b449583170efa 0x266010890d0ab6 0x259c41881092165)) (q (w 0x2ee2ad81c5021e 0x161c20785390575 0x2a444e98957198e 0x11b438d8e8b0e86) (w 0x248c24c81870176 0x44c49b80e710ee 0x23ec46582ef1156 0x20b40e2810f125e))) (q (q (w 0x8448685cb0ab6 0x2ee04c88df04b6 0x1ee44788a950d49 0x514391876701be) (w 0x1f6437c878b08ae 0x1a0c5b78b991b6e 0x16418a893700be 0x23ec12d80bb0482)) (q (w 0x71408788df125e 0x2642e5855b105a 0x25e202cc021121a 0x20b4010890d0826) (w 0x142c04483ba8133 0x2640e0880b0966 0x24dc224884d03d6 0x1b3c416810f15ea)))) (q (q (q (w 0x104c46f80591232 0x2ff2044c021121a 0x1ae433086130fce 0x19342a783b31db6) (w 0x2ccc43a80ed126e 0x8c37c895f149e 0xc1c024884d01b6 0x24ac20980891196)) (q (w 0x20b4010890d021e 0x96c02c89190d9e 0xabc0da402391be 0x1c143db861d04c6) (w 0x331c26086ad008e 0x1c3c54887ef00c6 0x37743a182e30df2 0x11241d48e3b081e))) (q (q (w 0x15b4341810f15ea 0x1d40258ba4808f 0xc540248259005e 0x24dc02388cb0482) (w 0x96c01185cb002e 0x1b3c4168021121a 0x8e46f80591232 0xa2017c4b917c9)) (q (w 0xa608780db0372 0xda46db84550085 0x156c4ab895f0f16 0x23ec4958413021e) (w 0x774010890d125e 0x11e41680231232 0x4546c485390085 0x243449788fb1196)))))) (q (q (q (q (q (w 0x8c1b481dd0272 0x2b8a025c82d0042 0x177c4bb81010cba 0xa2c65f4059997e) (w 0x24dc02182410a72 0x156c2da81390096 0x23ec0238369021e 0x774010890d125e)) (q (w 0x10e41680231232 0x1b0c704824119e1 0x14c49b892b0c3e 0x36c81b88cb0b6a) (w 0x84486884d01f2 0x8c1b48043105a 0x12645c040478a9e 0xfdc30682170b86))) (q (q (w 0x12e20985e91246 0x187c720826f197d 0x944025892b0482 0x1d7c48088cb042a) (w 0x344437c86ff12c2 0x20b42da89370d86 0x84486802306d2 0x142c2d3404b8086)) (q (w 0x3e1c25981e900a7 0x16d449b86c30096 0x8448680471ff6 0x8c1b48043105a) (w 0xa140cb40478a9e 0x8fc52a882b0622 0x12e1b48a2f12da 0x24ac48083411195)))) (q (q (q (w 0x1be4206841312c2 0x16d46888953126e 0x844868ffb021e 0x11c0118369105a) (w 0x8405f890c8113 0x8e416802306d2 0x8448680291099 0x14a014c82d008e)) (q (w 0xa40f485931f42 0x97c01189370d86 0x22402f8f870966 0x8e41680210086) (w 0x8da014c1e30265 0x296c7a1847d150a 0xf544e980ed09c2 0x1f643f0895f1322))) (q (q (w 0x156447d853b14e2 0x10e010890d126e 0x187c07382710b7d 0x28a023c6c504b6) (w 0x52c55b83e7052e 0x1264252880b03da 0x3b44af878b0b0e 0x1b1412d80471256)) (q (w 0x192430f8b00808f 0x257c07684dd1256 0x161c3c6878b12da 0x11c2a1880b094a) (w 0x14ec0df80430d8a 0x24342ad825b0046 0x96c02e40438042 0x24dc4cc808a808f))))) (q (q (q (q (w 0x2434021884d008e 0x10e46f80230042 0x243401181210115 0x10e02188df0042) (w 0x202c1178543003d 0x274c0908df90666 0x251c3f787ed05c6 0x96c01483df0716)) (q (w 0x237c011832705de 0x24dc2ac804306b6 0x8c0458021121a 0x11c426402991be) (w 0x237c011802906e2 0xa5408c40298086 0xa2021c241067a 0x2432023c9371d96))) (q (q (w 0x232c0148021054e 0x24aa029c0290396 0x11c011819d026e 0x243429a84b900a6) (w 0xa601481cb0042 0x3ac023c24d0145 0x14e04b86cf04aa 0xa448c813f0045)) (q (w 0x5c05b405d91be 0x14541c4829300ba 0x96c20a8e450696 0xa448c80230d9e) (w 0x243446f805311be 0xa448c80230042 0x2434497856480a7 0x14e46580530042)))) (q (q (q (w 0x14c193808b0045 0x17457f88de80bb 0x10c49584130972 0x56c0428d688113) (w 0x24ac7d7884d03ca 0x14c01489190086 0x243402e88df0046 0x94410a40858042)) (q (w 0x87404785bf1f42 0x17a47d78923109a 0x24dc361819d1256 0x21408187f71852) (w 0x8c02980291232 0x243425c805d11be 0x49404440858042 0x8c0298085039e))) (q (q (w 0xafa044c021121a 0x2443ee408b88c6 0x22c20587471ef6 0x3ebc4268d69098e) (w 0x56419e825104a6 0x24ac04489370d86 0x1c409283010086 0x237c04281cf00aa)) (q (w 0x2464010890d00ba 0x8e01180530052 0xa6470800f105d 0x3e412800f11ad) (w 0x2112029c2df1041 0x1b34075405d8bd2 0x2267188902810b 0x22e2848bab1049))))))) (q (q (q (q (q (q (w 0x28c1da824d034d 0x2462f4800e811f 0x21204cc5e91049 0x1192047c6cd011e) (w 0x2a448388d3215a 0x1912051c0230042 0x12cc12f8e6b20f2 0x1bec3f48713100a)) (q (w 0x2c7c02588410a52 0x1b24071868310b2 0x8c01080a30112 0x84054890706aa) (w 0xe2c81f404b8046 0x22ba044c693206e 0x15b409d88a5010a 0x4f46a58509021e))) (q (q (w 0x12c01188630042 0xbc02e8846810b 0x19e432d862d0c06 0x1a0c0428045215a) (w 0x96c02580a90d46 0x8409e8d4b0a12 0x1bac462402f8046 0x38c1b8853f0112)) (q (w 0x6dc1c58966808b 0x2241ad83e907c2 0x23c41c405d81c6 0x43c022805d119a) (w 0x165416a40458152 0x24b202ec25b1db6 0x19e432a805d2152 0x14240178045215a)))) (q (q (q (w 0x2a40108d4b04b6 0xac0258023027a 0x1efa015c0230152 0x22e42ea8991011a) (w 0x156439d876f0206 0x134486c8aed103a 0x3fc46a88d90d06 0x1af436486cb11c2)) (q (w 0x8425c80e30056 0xae02580230152 0x1bea017c04b16a6 0x38c48e8fa71056) (w 0x43c4bf404586d2 0x12e405480450826 0x2a2c015804b01c6 0x11601581c30046))) (q (q (w 0x1b240178e311235 0x8c01580450d7a 0xbe04882ea8057 0x37d434c84710449) (w 0x25b443f87ed0582 0x2dec341877d1522 0x8c00780cb0052 0xac02985350972)) (q (w 0x16c4017400f8042 0x8c1758413001e 0x3e010802b00a6 0x2a400780cb007d) (w 0x10047e3402f8046 0x14d4054802f123a 0x14c00783690046 0x3c58180210056))))) (q (q (q (q (w 0xac02984b90a6a 0x29bc21e400f8042 0x8c010802b001e 0x2a470088270132) (w 0x84015800f087a 0x28bc0ff400f8046 0x32c417402186d2 0xae45b800e8047)) (q (w 0x2022017c5eb001d 0x233201fc8470d4e 0x19943bd40458062 0xa1c12c82e90492) (w 0x24b2025c24104b6 0x18c141405d8062 0x11ec1568236810b 0x115c4ed89470a5a))) (q (q (w 0x1a0c2b089eb0b16 0x1f244c887cb12da 0x3c33987d113a6 0xc01588c10113) (w 0x12c76588ce811b 0x22604488ef11c6 0x240c02582f111a9 0x23404488e71226)) (q (w 0x234a044c00f0ce6 0x23e007808d8552 0x1b3c32285250105 0x20c25981548107) (w 0x96c07188591072 0x3c33987d30e06 0x20c17888b88107 0x19cc001802b118a)))) (q (q (q (w 0xfa015c089001e 0x96c183804b0092 0x10842d6822c807f 0xb6417280b9010e) (w 0x12cc12f81e905ba 0x1dd402f80650ffe 0x532024c3270eb6 0x20ec0248e9d033e)) (q (w 0xfc46c80e310b2 0x26443e98703011e 0x22400786730f92 0x1f4c3aa88f50056) (w 0x212015c00f0ce6 0x1c0c3e4810f0ada 0xfe00786730fa6 0x1262fa8e4b1229))) (q (q (w 0x257c73f83f1007d 0xac00786730f92 0xfe01888e08057 0x1960fa804b121d) (w 0x157c29990b70575 0x2dd419a81c50aaa 0xbbc00180311266 0x1f444e9870305c6)) (q (w 0x19402286730fa6 0xf92041c00f007e 0x1b3c0f581e704d6 0x63c42780831236) (w 0x19cc3e982e30dd2 0xfc12d8065008a 0xac02e800f0062 0xc448d4065801e)))))) (q (q (q (q (q (w 0xc40668a4c8107 0x1960158065001e 0x39f2042c201001d 0xc1c0f588cd1aa6) (w 0x96c042891b0d9e 0x1f4c17188e1109e 0x3cb4018800f0ce6 0x19cc01587d30e06)) (q (w 0x186a015c00f00ca 0xf4c08f80d10732 0xfbc0308cbb079a 0x34440e18fa700c6) (w 0x1d540158369021e 0x25b43e986e90e06 0x3c03286730f96 0x4e25680128057))) (q (q (w 0xaa030c0311265 0x2b3a015c00f0bd6 0x1c5c10880011d4e 0xf2c341823100a2) (w 0x1f2417186e91bb6 0x20a43398a090fa6 0x20640078031105e 0x12c00785ed0056)) (q (w 0xac41388211036 0x400e800e8003 0x209c40d804b1032 0xac4108031105e) (w 0x2741784001801e 0x19cc0078031105e 0x6015800f0002 0x36f44a3834303a9)))) (q (q (q (w 0x89c0ed838b015a 0x19bc31a81310d9e 0x1f244c88231002a 0x12c40c80010ce6) (w 0x209c34185ad07ea 0x3c4108031105e 0x206c00782a30056 0x12c40c801d0056)) (q (w 0xc441788271036 0xe14015800f1042 0x2740078031105e 0x14643180018056) (w 0xce403e8e2312ed 0x20641208375062a 0x1364028881b04b6 0x146000802b104e))) (q (q (w 0x12647368ae50615 0x397431f8e4d002e 0x187c07386c510ee 0x1f4c171881b04b6) (w 0x136433987d113a6 0x3c000802b104e 0x5c028882e802f 0x421180178056)) (q (w 0x351c00b4051801e 0x16200bc00f0002 0x16630f8241074e 0x20bc02c80171031) (w 0x209c00084d900a2 0x2322000c02b001e 0x200bc12f0602 0x213a000c00f0bd6))))) (q (q (q (q (w 0x96c52c402b8062 0x16629a8d5880a3 0x205a031c54108b9 0x2acc000800f0162) (w 0x3ab40214065801e 0x152403983b9091a 0xe742e940438002 0x2024006831d208e)) (q (w 0x140403581052182 0x244c02e8907025a 0x400780650086 0x19c22990428087) (w 0x27434182f3208a 0x293459a8001027a 0x205c021800f0062 0x1960078ae9001e))) (q (q (w 0x409e809d08a5 0x9dc704406b801e 0x19cc47c8d4480fb 0xc4000813d013a) (w 0x432c20a4085801e 0x22612d86cf1c8a 0x402280851172 0x1b92042c00f0062)) (q (w 0x25244f780270ade 0x1ba44c882310752 0x19cc00e87d30f92 0x224341806b11b6) (w 0x4007803107ea 0x36447c803a804f 0x1f4c3e582e30042 0x9c01f83690ce6)))) (q (q (q (w 0xfd404282ef0112 0x16c4000813d013a 0x8600780310b5a 0xd0c0d68ea71571) (w 0x76c1ef80ad0716 0x21644218edf0262 0xb8c11888d504b6 0xfd43e987c90882)) (q (w 0x23043418673003a 0x2740108083122a 0x1942d68001027a 0x236200ec043001e) (w 0x19cc213844100ce 0x409e809d10b2 0x17448388c5001e 0x10c007801d1226))) (q (q (w 0x3d740388a8c803b 0x1f2010c0010072 0x13a013c4a70af2 0x3c00e8001000a) (w 0x4f404e8384803b 0x9c16840398002 0x5d400e40278d86 0x8da01dc00f0b96)) (q (w 0x3f9448740438556 0x19cc3e4895f0062 0xec2e5801d001e 0x3c2e5801d002a) (w 0xc7c02c88b88077 0xec3e587c912da 0x19cc2e5801d0ab2 0xe4469404f801e)))))))) (q (q (q (q (q (q (q (w 0x2384146890e8073 0x3c2e5801d0062 0x172c01c804f00b3 0x3a2201cc059001e) (w 0x1cc2a482870c42 0xc44668241149a 0x13e01c803b001e 0x12459a85b10689)) (q (w 0x25b44c8831f13a6 0x19cc3e587c90fa2 0x160c01d813d013a 0x13c2ac8001001e) (w 0x3a024c5cb003a 0x409e809d0336 0x40f1802080b3 0x12445f850715b2))) (q (q (w 0x160c3388039009e 0xec00785cb003a 0x3c2e5801d002a 0x400890488003) (w 0x16400e400f801e 0xbc0078001124e 0x19cc4ce82d68003 0x8e41df400f8926)) (q (w 0x13144bd816f0676 0x1b0c78740118602 0x760008192802b 0x8600080a71041) (w 0xd6c30184f70b81 0xe6363829c805f 0xe201dca0116f1 0x83450540398002)))) (q (q (q (w 0x126036825902ee 0x2bc1bd82610475 0x434c27e404f8002 0xbf41ad8e050cc6) (w 0x9d40ef82fb05ea 0x4ac2df805b04be 0x81c29a838300aa 0x4341821b07ae)) (q (w 0x80c03883dc80b3 0x19e212884e80cb 0x81c0328059126e 0xe0c10d80f70a6a) (w 0x87a02cc00107ae 0x20bc29a809f005e 0xf5c1c18059105a 0xdda017c0010042))) (q (q (w 0x27cc17e878d019e 0x97c13a880b05f6 0x81c03280550b7e 0x86c07b884d06da) (w 0xbc018882d0a6a 0xbe00083d70706 0x3fc83080d5013d 0x1f2c4dd86830b06)) (q (w 0x411a02cc0010ce6 0x41340008207000e 0x234a035c001040e 0x1b60008821000e) (w 0x237a035c02f00d5 0x1ac039c82d000e 0x17ea017c001005e 0x19c2ac898f0d06))))) (q (q (q (q (w 0xc41eb821b0a6a 0x20ba033c001005e 0xc40338819131e 0x250c4654067805e) (w 0x19e033802f00d7 0x4064866502a5 0x23841eb805880fb 0x16600080070062)) (q (w 0xbc02c80311f85 0x1cc0008067032a 0x10ba017c00100ce 0x90c3e840598a6a) (w 0x231c466842b0ce6 0xb3202cc03100b2 0xd40558a970e62 0x14d4690858f0aba))) (q (q (w 0xf34647827d0222 0xb5c55a8c7f04da 0xb8c3aa81dd072e 0x1f2c4dd87d30e06) (w 0x1f444e987c91322 0x24cc22140358ce6 0x1f4c3aa8031006a 0x231c24940358ce6)) (q (w 0xc02c8035008a 0x6bc0174035805e 0x13dc0678150808b 0x41c183d70636) (w 0x101c33987cb1376 0xc44998917109e 0xc02288e10002 0x11601a8031005e)))) (q (q (q (w 0x101c38c86110405 0x74467740598002 0x2d0c58884f706b6 0x16fc02680591072) (w 0xe0c1eb825b04b2 0x1a0c29a802f027a 0x22e401888cd0002 0xf201ac045006a)) (q (w 0x44dd896d0f42 0xc6c27b8d2c807b 0x25846558a12808b 0xf4437c84bf1976) (w 0xe542d580790a56 0x16244cd8479021a 0x24bc02cc1dd0a66 0x192c69440678a6a))) (q (q (w 0x1ecc0d0835b007a 0x1c0c4b68db903f2 0x1e543c6875505c6 0xf5c2d881dd00ce) (w 0xc6a033c0010a6a 0xe0c203807382f2 0x237a042c00107ae 0x112033c08500ce)) (q (w 0x19a022c0010706 0xd4465802f0006 0x9fc083830280cf 0x285c0a3814d0726) (w 0x9ec3a786fb107a 0x2260e8836d06ee 0x23e01a80670265 0x215470180811219)))))) (q (q (q (q (q (w 0x81c49580331152 0x118c2df8259009a 0x1b1446583d704b6 0x14dc04789370002) (w 0x4f47ad808911be 0xbc4658067109a 0x16fa017c0350006 0x3dfc01440358c72)) (q (w 0x12e429a80cb1332 0x40178741014e 0x23146c988cc8053 0x29c0658029032a) (w 0x401780a90e82 0x1abc397881a8053 0xa40008535005e 0x8e01780290046))) (q (q (w 0x2e24014c35b0089 0x33c04a40678d06 0x1e41ca8c870e8a 0x19c499800103ba) (w 0x7741c183d71b2a 0x1aba033c0010a6a 0x288434e40818002 0x2384341804506b6)) (q (w 0x3fc1c183d71b2a 0x42c1802f0102 0xbc011800300ce 0x365439788cc8047) (w 0x20445c85350706 0x8e0118001005e 0xbe000838300e5 0x1d12022c00107ae)))) (q (q (q (w 0x417a406780f2 0x22600082fc80e7 0x3c2047c0010635 0x41be40918002) (w 0x2660008382812b 0xbea04ec00105f1 0x41a9409f8002 0x29e00080ae8147)) (q (w 0x111a055c0010169 0x427140af8002 0x2d600084ee8163 0x16ca05bc0010b51) (w 0x42e740b98002 0x2fe00086048177 0x722060c0010ced 0x43a040c38002))) (q (q (w 0x3360008d8a8193 0x143a062c0010189 0x43c340d18002 0x366000851a81ab) (w 0xf0206dc00101e5 0x420340dd8002 0x38e00080fa81bf 0x22f2072c0010cd1)) (q (w 0x41eb40e78002 0x1e000800681d3 0x1692076c0010b71 0x400440ef8002) (w 0x10600080408013 0x3da078c0010b21 0x410d40f38002 0x3de000846881eb))))) (q (q (q (q (w 0xb8207dc0010759 0x427240ff8002 0x41600082fe8203 0x99a00cc0010031) (w 0x413941078002 0x42e00083f88213 0x1da063c001018d 0x410240778002)) (q (w 0x446000824a821f 0x81a089c0010329 0x400541178002 0x600081408017) (w 0x345c29f821f1231 0x466074843d1086 0x2f6c7028663178d 0x5dc02b805b0a02))) (q (q (w 0x264079806500aa 0x304447b405781d2 0x46470080570042 0x1cc044835b019e) (w 0x1542df8275013e 0x26407a80f300ca 0x15607485cb0046 0x208c04c8e39082d)) (q (w 0x20b202bc0550046 0x15c410800514de 0x15601180551046 0x333400e829f0159) (w 0x180c30585ff001a 0x1a6c309847f01a2 0x26443418dbd13ea 0x1f2c3e4875512da)))) (q (q (q (w 0x20c33983970fa6 0x1c855891911aa 0x10f405485ad01b2 0x8c04c89131046) (w 0xb142a6401d80aa 0x24c423892d0066 0x3a407a802f022e 0x6f45c44057800e)) (q (w 0xc402a805680b7 0x15c08b88d880af 0x16a02bc00700aa 0x24aa02dc53f06da) (w 0x1ce1948065822e 0x42447b83fd1371 0x24dc2d684b901ea 0x1cc0298e01004e))) (q (q (w 0x7470080551256 0x15c70088df00ae 0x209a00ec01d000e 0x7602a801d022e) (w 0x7448a80030511 0xa434e40278046 0x3a404288430a7e 0x25b4341802711aa)) (q (w 0xc448d86730f96 0xa047e040278046 0x2bec02f8b870ade 0x4342a885631712) (w 0x29c0a783dd053e 0x245409e8003009e 0x1a0c1cb80e90046 0x6242e6402986b6))))))) (q (q (q (q (q (q (w 0x1141ad80291086 0x4f404c8d951236 0x8c04088d50152 0x8c0138919003a) (w 0x1d542fa825c804f 0xc33987d31b7a 0x21243a24029872e 0x11630b86150876)) (q (w 0x70c36a82330035 0x25b434d8397021a 0x1fbc3f487eb05c6 0x14f4297804513de) (w 0xe5c49786830006 0x9c194801d0052 0xc0c06b8aee8037 0x8ac65d836b01a6))) (q (q (w 0xe5c0e190c9190e 0x25b466a803c808b 0x884022404f8d06 0xca4014892f0006) (w 0x13c3f4801d004e 0x1b5200dc0e90036 0x25844c889ef0ba2 0x741cb801b0e9a)) (q (w 0x11603082888037 0x26c36e802509a5 0x31947e0872701ae 0x8d4119810d0aa2) (w 0x1bec4dd81d915c2 0x1c043a986ff0de6 0x1be44b08d290ca2 0x1be44b08c7b0d2a)))) (q (q (q (w 0x39ac7c3880b0d2a 0x15dc361892f0a52 0xe6c07b40258652 0x1f40728275015a) (w 0x15636180e90132 0xe540678025190d 0xca409e8ffb00aa 0x3e429f8122804b)) (q (w 0x24dc012884d1eb6 0x4f4001801b008a 0x6e0138329003a 0x2b429f80e50055) (w 0x3641fa810f1c0a 0x194014805d0b5a 0x7404c80e90036 0x80a00dc0270652))) (q (q (w 0x15bc378402581c6 0xa44e3402b9f82 0x6c00e80270062 0xa453784ca8053) (w 0x3da022c0270036 0xfbc405825f0ae6 0x23dc43a87850e06 0x12e408b80a11256)) (q (w 0x29bc4868937022a 0x7400d8029008a 0xaf412c401b804e 0xa612d80510066) (w 0x18fa022c5cb208d 0x1b3c12d802f1e3a 0x3a46de8613008a 0xea433987cb12da))))) (q (q (q (q (w 0xf61ad803c805f 0x1164b6852f0832 0xf6341803d0179 0xbe013801b005d) (w 0x36f423f80430da9 0xbc1d486830d52 0x1a0c022803d0a7a 0x1f2c17180e90006)) (q (w 0x19cc3e987c91322 0x45c824402f803a 0x2d2017c031005e 0x1d42ce8dd5005a) (w 0x1345f884b32112 0x16fc019818d0052 0x96c18e85cb04b2 0xbc46f80650d9e))) (q (q (w 0x6c00e813d01d2 0x232014c0270652 0x29bc152402f800a 0x14fc0dc8bce8067) (w 0x23dc7ad84b900be 0x21448681210b7e 0x4f40748a6f04b6 0x6c014802f0066)) (q (w 0x328a00dc01d004e 0x230419488cb022e 0xb7200ec01b0046 0x12cc03a402780de) (w 0x29bc4654029805a 0x6c460801d0a1a 0x14245d5401b8046 0x8e08688b2803b)))) (q (q (q (w 0xbe4168ea31035 0xce46c8ea31255 0x57a01ec0831231 0x3740f281050646) (w 0x11c1f440438a02 0x1b1c06f81eb01d6 0xca468b8822808b 0x20b4018882e808f)) (q (w 0xfe01f88de809b 0x40c3aa8ebf0675 0x2743398b270fa6 0x3fc06780fb06b6) (w 0x3cc10140518082 0x6c0748099017e 0xd6c864804c80ab 0x31c02a804101f6))) (q (q (w 0x1cbc41740578036 0x14fc02b80cb008e 0x3fc06380550182 0x15402640478036) (w 0x1421e88b50092 0x33c07d80e90ce2 0x86010801b01fe 0x3a4416804900a9)) (q (w 0x22a026c01b01f6 0x134024805514de 0x3a42d880470042 0x8600d804101f6) (w 0x11e01080510035 0x1d9c0d281690165 0x60c23c84590a26 0x1e34385822319f6)))))) (q (q (q (q (q (w 0xddc13d81b10df6 0x23ec48c884d0a6a 0x10407f80cf06b6 0x136413280470042) (w 0x4a411c80a7064e 0x6c07d809d01d2 0xb401a810a809b 0x28c09780fd006e)) (q (w 0x32c03f80ad0696 0x8e4053804d015e 0x3a4062809d0252 0x8409e80ff01f6) (w 0x1ec405402d8036 0x2f040ab839d10f6 0x2b41a1834b0676 0x135c1fe80630572))) (q (q (w 0x1f7c3f4870b13ba 0x2b54027827b0362 0x10407f80cf06b6 0x14fc062892b11f6) (w 0x4a411c80a7109a 0x6c07d809d01d2 0xfdc0148018806b 0xd449b86c30432)) (q (w 0x3fc063802d0652 0x11c010813d0036 0x24347c289188053 0xb409e801c805b) (w 0x7601080470052 0x27405c80db0405 0x24ea016c01b01fe 0x257c0c186eb034a)))) (q (q (q (w 0x2d6c3bc876f0e16 0x12401688f70a7e 0x314486892b0972 0x33c07d835b01d2) (w 0x7400d804101fe 0x29bc01080470052 0x8e412c401d803a 0xfa010c25b0156)) (q (w 0x20ec29f835b19de 0x206c01688d516ae 0x31c02a80fb00ee 0x2382014c01d0036) (w 0x2d5c01480cb19de 0x15440d835b11aa 0x31c016883b0a7e 0x7400d80fb00ee))) (q (q (w 0xca482388de8053 0x3ec06280770052 0xe82014c01d0036 0x238201ac01b018a) (w 0x2d5c0188037916a 0x3fc067803511be 0x234c024802d00aa 0x3ec01088d50052)) (q (w 0xd600e801b01d2 0x206c5ab80cb006d 0x8446988d5006a 0x3a40248055005a) (w 0x6c07f80cf01f6 0xa92016c029003a 0x3ec0748a6f0042 0xb4014801d0036))))) (q (q (q (q (w 0x3e001800e8037 0x3c00ec01b15d1 0x3c22f8918801f 0x8600d9042801f) (w 0x2b2007c00f11be 0x2dc047835101e2 0xa608082030122 0x1f444e9804119f5)) (q (w 0x7400785610ce6 0x1040fe401d8042 0x3c00e88df1232 0x3bc00b8202801f) (w 0xa8a00bc0c701e2 0x2d3200ec01b000e 0x16244b9878d0b6e 0x6bc00e800e8043))) (q (q (w 0xce41209022803b 0xf14089809d06ea 0x332016c01b000e 0x2af467789730756) (w 0x14d434181c50ac2 0x9606d8024806b 0xd61e2817d0069 0xeac1ff83730449)) (q (w 0xd8c34186990d3a 0x26ec4b6878f1bfe 0x27ac2f6878d108a 0xb401a85350ac2) (w 0x2ba4007801d0036 0xea40d5401d8036 0x1c41681c50ac2 0x33c010402d9232)))) (q (q (q (w 0x158403b808f0a6a 0xb44658017038a 0x248c3418007105a 0x74486801b1232) (w 0x17a446c400f801e 0x3c054845f11ae 0x91400740178036 0x3c04080170036)) (q (w 0x33ea00bc999001f 0x230c18f80410f16 0x17b400d8559123a 0x7600d90430bd6) (w 0x5da010c01b1ff9 0xcf43fb80ef00e2 0x274010892b0482 0x3c00e882d1196))) (q (q (w 0x5e0078f85002e 0x117c46b81b305d5 0x3e1400d85590a6a 0xd1a00bc017001e) (w 0x3c7c2801b000e 0x3e00b8081002e 0x3c5984017848a 0x3e00d80170036)) (q (w 0x114200bc5cb1565 0x37408280bb1b0e 0x140402d884503ca 0x444412801b001e) (w 0x5a00ec01b120a 0x23ac14440178036 0x8600d801d123e 0x207c08381eb1089))))))))) (q (q (q (q (q (q (w 0x3c367891d021a 0x5c01088d70036 0x248a00ec01b003a 0x3c00e8021983a) (w 0x247200ec01b120a 0x39c49180170002 0x74461800f104a 0xa82000c01b120a)) (q (w 0xe2c1f789fb0d36 0x90406a83390206 0x247404e8683123e 0x1f2c4b687030bd6) (w 0x1d541c887c91322 0x10400086730fa6 0x600d801d1186 0x230c000804b11ad))) (q (q (w 0x17ac48e8905003a 0x3c48280210036 0x1400740018036 0x1b2405740018002) (w 0x4491800f000b 0x762f680018036 0x3c021805b1099 0x10486740218192)) (q (w 0x3c02188cb109a 0x860078021183a 0x14c0108c1d1059 0x237a010c00f003a) (w 0x74017800701ce 0x86007802100da 0x7ac06f8247034d 0xc52016c25b0d9e)))) (q (q (q (w 0x1e044fd805f058a 0xe2c19e81030082 0xbe04e82410672 0x1be41b589910541) (w 0x1a0c5bb814719b6 0x340b98190806b 0x188c31080a7015a 0x164c14d80870c82)) (q (w 0x7a412f84b305b6 0x2644169400d8036 0x22cc37d86f912da 0x43434180010d2a) (w 0x3dec3108640806f 0x17c16d800d0536 0xaac173403f806e 0x158c2a085310c0e))) (q (q (w 0xee57d803b092e 0x80a020c40118d1 0x31c0128bc10022 0xf3467580b08023) (w 0x23c7c3835b014e 0x9400880ef004e 0xb406388df073a 0x102008c00f0d46)) (q (w 0x213409e8f5b0a7e 0xb24163802a804b 0x3e1c1f780230df2 0x43447d892f1016) (w 0x17c067800c8047 0x8c0528037006a 0x24bc00085e91256 0x4342a883a9001e))))) (q (q (q (q (w 0x747fd85291196 0x1bc2006c021027a 0x1be4163840501c2 0x3e1c1f788b30df6) (w 0x43447d892f1016 0x12cc12f803e8047 0x24ac0678023014a 0x3c49785e9190e)) (q (w 0xdac08685510752 0x409e8ffb1712 0x74006801b1196 0x4f47fd80110042) (w 0x3c01688df0042 0x154401d400d803a 0x6e4341836d219a 0x92008c3a9021a))) (q (q (w 0x41c011c1f31f0e 0x1b3c0dc85e90066 0x2134465801111be 0x46007892f11f6) (w 0x237c00780230185 0x21340dc8011219e 0x400e8021001a 0x4242800f183a)) (q (w 0x10045d8400d803a 0x213409e8f5b0a7e 0x40c120833c8023 0x2742f4894b1256) (w 0x30f43f58a93012e 0x400786a30ada 0x34416800711be 0x12e46134001803a)))) (q (q (q (w 0x8600680010d06 0x237c01688511099 0x3c000801d0042 0x60078005001a) (w 0x1646f80071059 0xf32003c0ef04ad 0x3ff2006c35f071a 0x2932007c01b002e)) (q (w 0x5e018801b0002 0x390400984670029 0x5600d861f0d86 0xfd4262816f0159) (w 0x3b423b820301e2 0x24340048101011e 0x202a004c82d01ba 0xadc3c6854313e6))) (q (q (w 0x241ad80a7167e 0x20b449185350802 0x24dc4868319007a 0x6c000800f1256) (w 0x14741a580288013 0x6400f80ad0612 0x153c2a1825f056e 0x1e344f985891016)) (q (w 0x75c29d8401167e 0xf4004884d06da 0x3c49589230632 0x4416890d126e) (w 0x39e2004c0170036 0x1e54368800d18ca 0x157c38087030ea6 0x77403483ef0aaa)))))) (q (q (q (q (w 0x32ac82a400d821a 0xdac3ca822b05c6 0x16403c800d06be 0x24bc001810d00ce) (w 0xf429a80091196 0x2434007892b0632 0xe0008017126e 0x26001801700d5)) (q (w 0x5fc07680dd1099 0x153c0fd81c710d2 0xe547048e970416 0x1d1c13b825f0242) (w 0x1b0c7208013002a 0x24dc49589230c3e 0x3c00489191196 0x5c416800309b2))) (q (q (w 0x4032006c0010036 0x9dc35981610a9e 0x4c1ca8ffb15ee 0x24ac30f86c31c82) (w 0x4f40048919126e 0xc00788cb001a 0xe000801b002e 0x402004c00100b9)) (q (w 0xe9c1928071000e 0x24120833d0672 0xbc0044007813a 0x1e001800f000e) (w 0xc495800b126d 0xe000800f000e 0xc05485e91259 0x1e00d8001124a)))) (q (q (q (w 0xc00380951b29 0x452689368007 0x46c1a740078036 0xc4491800311be) (w 0x2432004c01b000e 0x1448c80091f0a 0x2600380310006 0x248c0868f870021)) (q (w 0xe440581cd1196 0x24022884d000a 0x1c018800311be 0x1b141c340058036) (w 0x1400188df00ee 0x2382002c0070062 0xc00280951b2a 0x20400240018002))) (w 0x2 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H3_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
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
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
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
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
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
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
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
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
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
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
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
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2825 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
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
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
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
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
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
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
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
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h15 h20 h28 h36 h42 h44 h52 h58 h59 h62 h64 h79 h92 h106 h120 h123
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u116 := (R u52 Z2647 52)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u126 := (R u62 Z3158 62)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2722622 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3904,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u85 (R u65 Z862 65) 85),(R u42 (R u36 Z1726 36) 42),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨(R Z272 u5 5),Z4012,(R Z272 u5 5),(R Z272 u5 5)⟩,(R u21 Z1080 21),Z1983,Z3105⟩,⟨⟨(R Z510 u106 106),Z4102,(R Z510 u106 106),(R Z510 u106 106)⟩,(R u121 Z1277 121),Z2256,Z3437⟩,⟨Z688,Z1540,(R Z2432 u79 79),Z3721⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3930,(R u1 Z40 1),(R u1 Z40 1)⟩,Z927,Z1811,(R u120 Z2838 120)⟩,⟨⟨(R (R Z347 u69 69) u79 79),Z4034,(R (R Z347 u69 69) u79 79),(R (R Z347 u69 69) u79 79)⟩,(R u21 Z1130 21),(R u36 Z2022 36),(R (R u62 (R Z3184 u58 58) 62) u64 64)⟩,⟨⟨(R u15 Z531 15),Z4143,(R u15 Z531 15),(R u15 Z531 15)⟩,(R Z1338 u92 92),(R u101 Z2317 101),Z3517⟩,⟨(R u15 Z734 15),Z1566,Z2483,Z3778⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3951,(R u1 Z92 1),(R u1 Z92 1)⟩,Z971,(R u101 Z1891 101),(R u120 (R Z2908 u116 116) 120)⟩,⟨⟨(R u65 Z434 65),Z4056,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u85 Z1170 85),(R u57 Z2080 57),Z3297⟩,⟨Z567,(R Z1393 u123 123),(R u62 Z2349 62),Z3575⟩,⟨(R u15 Z782 15),(R Z1604 u79 79),(R Z2589 u116 116),Z3835⟩⟩,⟨⟨⟨(R u36 Z150 36),Z3989,(R u36 Z150 36),(R u36 Z150 36)⟩,(R u21 Z1044 21),(R u37 Z1915 37),(R u121 Z2941 121)⟩,⟨⟨(R u42 Z474 42),Z4078,(R u42 Z474 42),(R u42 Z474 42)⟩,(R u120 Z1223 120),(R (R Z2195 u44 44) u59 59),Z3328⟩,⟨(R Z615 u92 92),(R u62 Z1507 62),(R u15 Z2392 15),Z3658⟩,⟨Z814,(R Z1654 u92 92),(R (R Z2644 u116 116) u123 123),Z3878⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3911,(R u65 Z21 65),(R u65 Z21 65)⟩,Z883,(R (R Z1760 u100 100) u106 106),(R Z2776 u56 56)⟩,⟨⟨Z288,(R Z4018 u20 20),Z288,Z288⟩,(R u21 Z1086 21),(R u101 Z1988 101),(R u57 Z3117 57)⟩,⟨⟨Z516,Z4127,Z516,Z516⟩,(R (R Z1310 u28 28) u58 58),(R (R Z2271 u100 100) u106 106),Z3454⟩,⟨Z700,(R Z1551 u126 126),(R (R Z2458 u44 44) u64 64),Z3756⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3934,(R u1 Z44 1),(R u1 Z44 1)⟩,Z931,(R u52 (R u36 Z1821 36) 52),Z2849⟩,⟨⟨Z360,Z4040,Z360,Z360⟩,(R u21 Z1140 21),Z2046,(R (R Z3234 u59 59) u64 64)⟩,⟨⟨Z546,Z4149,Z546,Z546⟩,Z1352,Z2329,Z3525⟩,⟨(R u15 Z744 15),(R u15 Z1572 15),Z2487,Z3794⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3955,(R u65 Z115 65),(R u65 Z115 65)⟩,Z982,(R u101 Z1896 101),(R u57 Z2924 57)⟩,⟨⟨(R u65 Z447 65),Z4060,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1196,(R Z2112 u106 106),(R u120 Z3307 120)⟩,⟨(R (R Z589 u28 28) u44 44),Z1470,(R (R Z2378 u106 106) u126 126),Z3598⟩,⟨(R u15 Z786 15),(R Z1627 u28 28),(R Z2593 u116 116),Z3858⟩⟩,⟨⟨⟨Z173,Z3997,Z173,Z173⟩,(R u85 Z1060 85),(R u101 Z1936 101),(R (R u121 Z2945 121) u123 123)⟩,⟨⟨(R u42 Z478 42),Z4086,(R u42 Z478 42),(R u42 Z478 42)⟩,(R u120 Z1227 120),Z2200,Z3339⟩,⟨(R u15 Z619 15),(R u62 Z1513 62),Z2399,Z3668⟩,⟨Z818,(R Z1658 u92 92),(R u52 (R u36 Z2650 36) 52),Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3920,(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z906 u20 20),(R u36 Z1771 36),(R Z2804 u126 126)⟩,⟨⟨Z293,(R Z4024 u20 20),Z293,Z293⟩,(R u85 Z1106 85),(R u101 Z1998 101),(R u121 Z3150 121)⟩,⟨⟨Z520,Z4133,Z520,Z520⟩,(R (R Z1314 u28 28) u58 58),(R u37 Z2287 37),Z3467⟩,⟨Z720,Z1557,Z2466,Z3762⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3941,(R u65 Z65 65),(R u65 Z65 65)⟩,Z953,(R u52 (R u36 Z1828 36) 52),(R u120 Z2889 120)⟩,⟨⟨Z400,Z4044,Z400,Z400⟩,(R u85 Z1156 85),(R u120 Z2053 120),Z3257⟩,⟨⟨Z558,Z4157,Z558,Z558⟩,(R (R Z1366 u28 28) u59 59),(R u62 Z2339 62),Z3550⟩,⟨(R u15 Z748 15),Z1584,Z2541,Z3816⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z3981 u20 20),(R u65 Z125 65),(R u65 Z125 65)⟩,Z1016,Z1905,(R u57 Z2928 57)⟩,⟨⟨Z462,Z4066,Z462,Z462⟩,Z1214,(R (R (R u42 Z2140 42) u44 44) u58 58),(R Z3313 u126 126)⟩,⟨Z600,(R u85 Z1487 85),Z2383,Z3616⟩,⟨Z790,(R (R Z1631 u28 28) u64 64),(R u52 Z2601 52),Z3863⟩⟩,⟨⟨⟨Z181,Z4001,Z181,Z181⟩,(R u85 Z1066 85),(R u101 Z1941 101),Z3052⟩,⟨⟨Z488,Z4090,Z488,Z488⟩,(R u57 Z1242 57),Z2211,Z3384⟩,⟨Z651,(R u62 Z1519 62),Z2409,Z3708⟩,⟨Z822,(R u37 (R u1 Z1677 1) 37),Z2700,Z3895⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3924,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z923,Z1785,Z2825⟩,⟨⟨(R u15 Z308 15),(R Z4028 u20 20),(R u15 Z308 15),(R u15 Z308 15)⟩,(R u85 Z1111 85),Z2011,(R (R u62 (R Z3179 u58 58) 62) u64 64)⟩,⟨⟨(R u15 Z525 15),Z4138,(R u15 Z525 15),(R u15 Z525 15)⟩,Z1334,(R u101 Z2307 101),Z3495⟩,⟨(R u15 Z725 15),(R u15 Z1561 15),Z2475,Z3769⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3945,(R u65 Z71 65),(R u65 Z71 65)⟩,Z967,(R u37 Z1878 37),(R u120 Z2900 120)⟩,⟨⟨Z404,Z4050,Z404,Z404⟩,(R u85 Z1166 85),(R u57 (R u42 Z2067 42) 57),(R Z3262 u123 123)⟩,⟨(R Z563 u79 79),(R (R Z1389 u92 92) u123 123),(R u62 Z2343 62),Z3569⟩,⟨(R u15 Z778 15),Z1597,(R u52 Z2554 52),Z3824⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3985,(R u65 Z129 65),(R u65 Z129 65)⟩,(R (R Z1037 u92 92) u116 116),(R u37 Z1909 37),(R u121 Z2933 121)⟩,⟨⟨(R u42 Z469 42),Z4072,(R u42 Z469 42),(R u42 Z469 42)⟩,Z1219,Z2170,Z3321⟩,⟨Z609,Z1496,Z2388,Z3652⟩,⟨Z794,Z1636,Z2636,Z3873⟩⟩,⟨⟨⟨(R Z191 u100 100),Z4006,(R Z191 u100 100),(R Z191 u100 100)⟩,Z1076,(R u37 Z1960 37),(R (R (R Z3100 u92 92) u116 116) u123 123)⟩,⟨⟨Z499,Z4094,Z499,Z499⟩,(R u121 Z1265 121),(R Z2220 u123 123),Z3432⟩,⟨(R (R Z668 u69 69) u79 79),Z1529,Z2416,Z3715⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 (R u65 Z1703 65) 101),(R u37 (R u21 Z2720 21) 37),(R Z3900 u20 20)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3905,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u85 (R u65 Z868 65) 85),(R u42 (R u36 Z1727 36) 42),Z2753⟩,⟨⟨Z284,Z4015,Z284,Z284⟩,(R u21 Z1081 21),(R u101 Z1985 101),(R u62 (R u57 Z3106 57) 62)⟩,⟨⟨Z512,Z4124,Z512,Z512⟩,(R u121 Z1280 121),Z2259,Z3439⟩,⟨Z694,Z1543,Z2435,Z3722⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3931,(R u1 Z41 1),(R u1 Z41 1)⟩,Z928,(R Z1813 u100 100),(R u120 Z2839 120)⟩,⟨⟨(R (R Z352 u69 69) u79 79),Z4035,(R (R Z352 u69 69) u79 79),(R (R Z352 u69 69) u79 79)⟩,(R u21 Z1131 21),Z2026,Z3211⟩,⟨⟨Z532,Z4145,Z532,Z532⟩,Z1339,(R u101 Z2320 101),Z3519⟩,⟨(R u15 Z736 15),(R u15 Z1569 15),Z2484,Z3780⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3952,(R u1 Z102 1),(R u1 Z102 1)⟩,Z972,(R u101 Z1892 101),(R u120 Z2909 120)⟩,⟨⟨(R u65 Z437 65),Z4057,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u85 Z1171 85),(R u121 Z2102 121),(R u120 Z3298 120)⟩,⟨Z576,Z1447,Z2359,Z3578⟩,⟨(R u15 Z783 15),(R Z1605 u79 79),(R Z2590 u116 116),Z3840⟩⟩,⟨⟨⟨(R u36 Z156 36),Z3990,(R u36 Z156 36),(R u36 Z156 36)⟩,(R u21 Z1050 21),(R u101 Z1932 101),(R u121 Z2942 121)⟩,⟨⟨(R u42 Z475 42),Z4083,(R u42 Z475 42),(R u42 Z475 42)⟩,(R u120 Z1224 120),(R Z2196 u59 59),Z3331⟩,⟨(R Z616 u92 92),(R u62 Z1510 62),Z2394,Z3661⟩,⟨Z815,(R Z1655 u92 92),(R (R Z2645 u116 116) u123 123),Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3915,(R u65 Z22 65),(R u65 Z22 65)⟩,Z901,(R (R Z1762 u100 100) u106 106),(R u120 Z2791 120)⟩,⟨⟨Z289,(R Z4019 u20 20),Z289,Z289⟩,(R u85 Z1103 85),(R u101 Z1995 101),(R u57 Z3118 57)⟩,⟨⟨(R u15 Z517 15),Z4128,(R u15 Z517 15),(R u15 Z517 15)⟩,(R (R Z1311 u28 28) u58 58),(R (R Z2273 u100 100) u106 106),Z3458⟩,⟨Z708,Z1553,(R Z2459 u64 64),Z3758⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3935,(R u1 Z45 1),(R u1 Z45 1)⟩,Z932,(R u36 Z1822 36),Z2850⟩,⟨⟨Z372,Z4041,Z372,Z372⟩,(R u21 Z1142 21),(R u120 Z2047 120),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z547,Z4151,Z547,Z547⟩,(R (R Z1363 u28 28) u59 59),(R u42 Z2330 42),Z3545⟩,⟨(R u15 Z745 15),(R u15 Z1573 15),Z2511,Z3795⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3956,(R u65 Z116 65),(R u65 Z116 65)⟩,Z983,(R u101 Z1898 101),(R u57 Z2925 57)⟩,⟨⟨(R u65 Z450 65),Z4062,(R u65 Z450 65),(R u65 Z450 65)⟩,(R (R Z1204 u20 20) u56 56),(R u42 Z2135 42),(R u120 Z3308 120)⟩,⟨(R (R Z590 u28 28) u44 44),(R u85 Z1475 85),(R (R Z2380 u106 106) u126 126),Z3603⟩,⟨(R u15 Z787 15),(R (R Z1628 u28 28) u64 64),Z2594,Z3859⟩⟩,⟨⟨⟨Z175,Z3998,Z175,Z175⟩,(R u85 Z1061 85),(R u101 Z1937 101),(R u121 Z2974 121)⟩,⟨⟨(R u42 Z479 42),Z4087,(R u42 Z479 42),(R u42 Z479 42)⟩,(R u120 Z1228 120),Z2201,Z3341⟩,⟨(R u15 Z621 15),(R u62 Z1515 62),(R u15 Z2400 15),Z3670⟩,⟨Z819,Z1659,(R u52 (R u36 Z2655 36) 52),Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3921,(R u65 Z27 65),(R u65 Z27 65)⟩,Z920,(R u36 Z1773 36),Z2806⟩,⟨⟨(R Z296 u69 69),(R Z4025 u20 20),(R Z296 u69 69),(R Z296 u69 69)⟩,(R u85 Z1107 85),(R u101 Z1999 101),(R Z3155 u126 126)⟩,⟨⟨Z521,Z4134,Z521,Z521⟩,Z1319,(R u37 Z2291 37),Z3488⟩,⟨Z721,Z1558,Z2467,Z3763⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3942,(R u65 Z68 65),(R u65 Z68 65)⟩,Z954,(R u52 (R u36 Z1830 36) 52),(R u120 Z2893 120)⟩,⟨⟨Z401,Z4045,Z401,Z401⟩,(R u85 Z1157 85),(R u120 Z2057 120),(R Z3258 u123 123)⟩,⟨⟨(R Z559 u79 79),Z4160,(R Z559 u79 79),(R Z559 u79 79)⟩,(R Z1367 u59 59),(R u42 Z2340 42),Z3563⟩,⟨(R u15 Z749 15),Z1586,(R u52 Z2542 52),Z3817⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z3982 u20 20),(R u65 Z126 65),(R u65 Z126 65)⟩,Z1018,(R u37 Z1906 37),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨(R u42 Z463 42),Z4069,(R u42 Z463 42),(R u42 Z463 42)⟩,(R u120 Z1215 120),(R (R (R u42 Z2141 42) u44 44) u58 58),Z3317⟩,⟨Z602,(R u85 Z1488 85),Z2385,Z3618⟩,⟨Z791,(R (R Z1632 u28 28) u64 64),(R u52 Z2604 52),Z3864⟩⟩,⟨⟨⟨Z184,Z4002,Z184,Z184⟩,(R u85 Z1068 85),Z1957,(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨Z491,Z4091,Z491,Z491⟩,(R u57 Z1245 57),Z2214,Z3395⟩,⟨Z654,(R u62 Z1520 62),Z2411,Z3710⟩,⟨Z823,(R u37 (R u1 Z1678 1) 37),(R u37 (R u21 Z2710 21) 37),Z3896⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3925,(R u1 Z37 1),(R u1 Z37 1)⟩,Z924,Z1808,Z2826⟩,⟨⟨(R u15 Z309 15),(R Z4029 u20 20),(R u15 Z309 15),(R u15 Z309 15)⟩,(R u85 Z1112 85),(R u36 Z2016 36),(R (R u62 (R Z3180 u58 58) 62) u64 64)⟩,⟨⟨Z528,Z4140,Z528,Z528⟩,(R Z1335 u92 92),(R u101 Z2310 101),Z3500⟩,⟨(R u15 Z727 15),Z1562,Z2476,Z3773⟩⟩,⟨⟨⟨Z88,Z3946,Z88,Z88⟩,Z968,(R u37 (R Z1888 u5 5) 37),(R u120 Z2905 120)⟩,⟨⟨Z405,Z4051,Z405,Z405⟩,(R u85 Z1167 85),(R u57 (R u42 Z2070 42) 57),(R Z3263 u123 123)⟩,⟨(R Z564 u79 79),(R (R Z1390 u92 92) u123 123),(R u62 Z2345 62),Z3570⟩,⟨(R u15 Z779 15),(R Z1600 u79 79),Z2560,Z3825⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3986,(R u65 Z130 65),(R u65 Z130 65)⟩,(R (R Z1039 u92 92) u116 116),(R u37 Z1911 37),(R u121 Z2934 121)⟩,⟨⟨Z471,Z4073,Z471,Z471⟩,Z1220,(R (R Z2191 u44 44) u59 59),Z3322⟩,⟨(R Z612 u92 92),Z1500,(R u15 Z2389 15),Z3653⟩,⟨Z795,Z1646,Z2639,Z3874⟩⟩,⟨⟨⟨Z261,Z4007,Z261,Z261⟩,(R u21 Z1077 21),(R u37 Z1961 37),(R (R Z3101 u92 92) u123 123)⟩,⟨⟨Z502,Z4097,Z502,Z502⟩,(R u121 Z1268 121),(R Z2221 u123 123),Z3433⟩,⟨(R (R Z670 u69 69) u79 79),Z1532,Z2420,Z3716⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 (R u65 Z1704 65) 101),(R u101 (R u85 Z2736 85) 101),Z3901⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3908,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u85 (R u65 Z873 65) 85),(R u42 Z1729 42),(R u62 Z2770 62)⟩,⟨⟨Z286,Z4016,Z286,Z286⟩,(R u21 Z1083 21),(R u101 Z1986 101),(R u62 (R u57 Z3111 57) 62)⟩,⟨⟨(R u15 Z513 15),Z4125,(R u15 Z513 15),(R u15 Z513 15)⟩,Z1288,Z2268,Z3445⟩,⟨Z697,(R Z1548 u126 126),(R (R Z2456 u44 44) u64 64),Z3724⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3932,(R u1 Z42 1),(R u1 Z42 1)⟩,Z929,(R Z1814 u100 100),(R u120 Z2840 120)⟩,⟨⟨Z353,Z4036,Z353,Z353⟩,(R u21 Z1132 21),(R u36 Z2029 36),(R (R Z3232 u59 59) u64 64)⟩,⟨⟨Z541,Z4147,Z541,Z541⟩,(R Z1340 u92 92),(R u101 Z2322 101),Z3521⟩,⟨(R u15 Z737 15),(R u15 Z1570 15),Z2485,Z3784⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3953,(R u1 Z103 1),(R u1 Z103 1)⟩,Z980,(R u101 Z1894 101),(R u120 (R Z2910 u116 116) 120)⟩,⟨⟨(R u65 Z441 65),Z4058,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1182,(R u121 Z2106 121),(R u120 Z3299 120)⟩,⟨(R Z587 u44 44),(R u21 Z1449 21),Z2370,Z3579⟩,⟨(R u15 Z784 15),Z1606,(R Z2591 u116 116),Z3841⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3991,(R u36 Z159 36),(R u36 Z159 36)⟩,(R u21 Z1052 21),(R u101 Z1933 101),(R u121 Z2943 121)⟩,⟨⟨Z476,Z4084,Z476,Z476⟩,Z1225,Z2197,Z3333⟩,⟨(R Z617 u92 92),Z1511,(R u15 Z2395 15),Z3663⟩,⟨Z816,Z1656,(R Z2646 u123 123),Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3917,(R u65 Z23 65),(R u65 Z23 65)⟩,Z903,Z1765,(R u120 Z2792 120)⟩,⟨⟨Z290,(R Z4020 u20 20),Z290,Z290⟩,(R u85 Z1104 85),(R u101 Z1996 101),(R u121 Z3143 121)⟩,⟨⟨(R u15 Z518 15),Z4130,(R u15 Z518 15),(R u15 Z518 15)⟩,(R (R Z1312 u28 28) u58 58),Z2276,Z3463⟩,⟨Z718,Z1554,(R (R Z2460 u44 44) u64 64),Z3759⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3937,(R u65 Z63 65),(R u65 Z63 65)⟩,Z934,(R u52 (R u36 Z1824 36) 52),Z2858⟩,⟨⟨Z375,Z4042,Z375,Z375⟩,(R u21 Z1144 21),(R u120 Z2051 120),(R Z3237 u59 59)⟩,⟨⟨Z548,Z4153,Z548,Z548⟩,(R (R Z1364 u28 28) u59 59),(R u62 Z2332 62),Z3546⟩,⟨(R u15 Z746 15),Z1580,(R u121 Z2516 121),Z3810⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3958,(R u65 Z117 65),(R u65 Z117 65)⟩,Z985,(R u101 Z1901 101),(R u57 Z2926 57)⟩,⟨⟨Z455,Z4064,Z455,Z455⟩,(R (R Z1205 u20 20) u56 56),(R (R (R u42 Z2138 42) u44 44) u58 58),Z3309⟩,⟨(R (R Z591 u28 28) u44 44),(R u85 Z1481 85),(R (R Z2381 u106 106) u126 126),Z3614⟩,⟨Z788,(R (R Z1629 u28 28) u64 64),(R u52 Z2598 52),Z3860⟩⟩,⟨⟨⟨Z178,Z3999,Z178,Z178⟩,(R u85 Z1062 85),(R u101 Z1938 101),(R u121 Z2976 121)⟩,⟨⟨Z480,Z4088,Z480,Z480⟩,Z1235,Z2203,Z3372⟩,⟨(R Z643 u5 5),(R u62 Z1516 62),(R u15 Z2401 15),Z3680⟩,⟨Z820,(R u37 (R u1 Z1666 1) 37),(R u52 (R u36 Z2661 36) 52),Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z3922 u20 20),(R u65 Z31 65),(R u65 Z31 65)⟩,Z921,(R u36 Z1774 36),Z2823⟩,⟨⟨Z300,(R Z4026 u20 20),Z300,Z300⟩,(R u85 Z1109 85),(R u101 Z2000 101),(R u62 Z3167 62)⟩,⟨⟨Z522,Z4135,Z522,Z522⟩,Z1322,Z2299,Z3489⟩,⟨Z722,(R u15 Z1559 15),Z2468,Z3764⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z3943 u20 20),(R u65 Z69 65),(R u65 Z69 65)⟩,Z956,(R u52 (R u36 Z1837 36) 52),(R u120 Z2894 120)⟩,⟨⟨Z402,Z4047,Z402,Z402⟩,(R u85 Z1158 85),(R Z2059 u100 100),(R Z3259 u123 123)⟩,⟨⟨(R Z560 u79 79),Z4161,(R Z560 u79 79),(R Z560 u79 79)⟩,Z1378,(R u62 (R u42 Z2341 42) 62),Z3564⟩,⟨(R u15 Z750 15),Z1588,(R u52 Z2545 52),Z3820⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3983,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1021,(R u37 Z1907 37),(R u121 Z2931 121)⟩,⟨⟨Z465,Z4070,Z465,Z465⟩,Z1216,(R (R u42 Z2142 42) u58 58),Z3318⟩,⟨Z604,(R u85 Z1490 85),(R u15 Z2386 15),Z3619⟩,⟨Z792,Z1634,Z2606,Z3866⟩⟩,⟨⟨⟨(R Z189 u100 100),Z4003,(R Z189 u100 100),(R Z189 u100 100)⟩,(R u85 Z1073 85),Z1958,Z3090⟩,⟨⟨Z496,Z4092,Z496,Z496⟩,(R u57 Z1248 57),(R Z2217 u123 123),Z3399⟩,⟨(R (R Z665 u69 69) u79 79),Z1521,Z2413,Z3712⟩,⟨(R Z825 u79 79),(R u101 (R u65 Z1692 65) 101),(R u37 (R u21 Z2716 21) 37),Z3898⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3926,(R u1 Z38 1),(R u1 Z38 1)⟩,Z925,Z1809,(R Z2829 u56 56)⟩,⟨⟨(R Z323 u5 5),(R Z4031 u20 20),(R Z323 u5 5),(R Z323 u5 5)⟩,Z1128,(R u36 Z2018 36),(R (R u62 (R Z3181 u58 58) 62) u64 64)⟩,⟨⟨(R u15 Z529 15),Z4141,(R u15 Z529 15),(R u15 Z529 15)⟩,(R Z1336 u92 92),(R u101 Z2311 101),Z3501⟩,⟨(R u15 Z730 15),(R u15 Z1563 15),Z2479,Z3774⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3947,(R u1 Z90 1),(R u1 Z90 1)⟩,Z969,(R u101 Z1889 101),(R u120 (R Z2906 u116 116) 120)⟩,⟨⟨(R u1 Z408 1),Z4052,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u85 Z1168 85),(R u57 (R u42 Z2074 42) 57),(R u120 Z3295 120)⟩,⟨Z565,(R (R Z1391 u92 92) u123 123),(R u62 (R u42 Z2346 42) 62),Z3572⟩,⟨(R u15 Z780 15),(R Z1602 u79 79),(R Z2566 u58 58),Z3830⟩⟩,⟨⟨⟨Z139,Z3987,Z139,Z139⟩,(R (R Z1040 u92 92) u116 116),(R u37 Z1912 37),(R u121 Z2939 121)⟩,⟨⟨(R u42 Z472 42),Z4074,(R u42 Z472 42),(R u42 Z472 42)⟩,(R u120 Z1221 120),(R (R Z2193 u44 44) u59 59),Z3325⟩,⟨Z613,Z1501,Z2390,Z3654⟩,⟨Z796,Z1648,(R (R Z2641 u116 116) u123 123),Z3875⟩⟩,⟨⟨⟨Z262,Z4008,Z262,Z262⟩,(R u21 Z1078 21),(R u37 Z1970 37),(R (R (R Z3102 u92 92) u116 116) u123 123)⟩,⟨⟨(R Z507 u106 106),Z4098,(R Z507 u106 106),(R Z507 u106 106)⟩,(R u121 Z1271 121),(R Z2222 u123 123),Z3434⟩,⟨Z671,Z1537,Z2425,Z3718⟩,⟨(R u21 (R u1 Z847 1) 21),Z1712,(R u101 (R u85 Z2742 85) 101),Z3902⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3909,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 (R u65 Z875 65) 85),Z1757,(R u62 Z2771 62)⟩,⟨⟨Z287,(R Z4017 u20 20),Z287,Z287⟩,(R u21 Z1085 21),(R u101 Z1987 101),(R u62 (R u57 Z3112 57) 62)⟩,⟨⟨Z515,Z4126,Z515,Z515⟩,Z1294,(R (R Z2270 u100 100) u106 106),Z3452⟩,⟨Z698,(R Z1550 u126 126),(R Z2457 u44 44),Z3735⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3933,(R u1 Z43 1),(R u1 Z43 1)⟩,Z930,(R Z1815 u100 100),(R u120 Z2841 120)⟩,⟨⟨Z359,Z4037,Z359,Z359⟩,(R u21 Z1133 21),(R u120 Z2045 120),(R (R Z3233 u59 59) u64 64)⟩,⟨⟨Z542,Z4148,Z542,Z542⟩,Z1341,Z2325,Z3524⟩,⟨(R u15 Z743 15),Z1571,Z2486,Z3789⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3954,(R u1 Z104 1),(R u1 Z104 1)⟩,Z981,(R u101 Z1895 101),(R u120 (R Z2911 u116 116) 120)⟩,⟨⟨(R u65 Z443 65),Z4059,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1190,(R u121 Z2109 121),Z3300⟩,⟨(R (R Z588 u28 28) u44 44),(R u21 Z1452 21),(R (R Z2376 u106 106) u126 126),Z3589⟩,⟨(R u15 Z785 15),Z1609,Z2592,Z3854⟩⟩,⟨⟨⟨Z172,Z3992,Z172,Z172⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1934 101),(R u121 Z2944 121)⟩,⟨⟨(R u42 Z477 42),Z4085,(R u42 Z477 42),(R u42 Z477 42)⟩,(R u120 Z1226 120),Z2198,Z3337⟩,⟨Z618,Z1512,(R u15 Z2398 15),Z3665⟩,⟨Z817,(R Z1657 u92 92),(R u52 Z2649 52),Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3918,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z904 u20 20),(R u36 Z1770 36),(R u120 Z2795 120)⟩,⟨⟨Z291,(R Z4021 u20 20),Z291,Z291⟩,(R u85 Z1105 85),(R u101 Z1997 101),(R u121 Z3144 121)⟩,⟨⟨(R u15 Z519 15),Z4132,(R u15 Z519 15),(R u15 Z519 15)⟩,(R Z1313 u58 58),(R u37 Z2278 37),Z3465⟩,⟨Z719,(R u15 Z1556 15),(R (R Z2461 u44 44) u64 64),Z3760⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3939,(R u65 Z64 65),(R u65 Z64 65)⟩,Z936,(R u36 Z1825 36),(R u120 Z2887 120)⟩,⟨⟨Z378,Z4043,Z378,Z378⟩,(R u21 Z1145 21),Z2052,Z3246⟩,⟨⟨Z554,Z4156,Z554,Z554⟩,(R (R Z1365 u28 28) u59 59),(R u62 (R u42 Z2335 42) 62),Z3547⟩,⟨(R u15 Z747 15),Z1583,Z2537,Z3813⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3960,(R u65 Z118 65),(R u65 Z118 65)⟩,Z988,(R u101 (R Z1904 u69 69) 101),(R u57 Z2927 57)⟩,⟨⟨Z459,Z4065,Z459,Z459⟩,Z1213,(R (R u42 Z2139 42) u44 44),(R u120 Z3310 120)⟩,⟨Z596,(R u85 Z1482 85),Z2382,Z3615⟩,⟨Z789,(R Z1630 u64 64),(R u52 Z2600 52),Z3861⟩⟩,⟨⟨⟨Z179,Z4000,Z179,Z179⟩,(R u85 Z1064 85),(R u101 Z1939 101),(R u121 Z2981 121)⟩,⟨⟨Z486,Z4089,Z486,Z486⟩,(R u57 Z1239 57),Z2205,Z3375⟩,⟨Z650,(R u62 Z1518 62),(R u15 Z2402 15),Z3707⟩,⟨Z821,(R u37 (R u1 Z1672 1) 37),(R (R u52 (R Z2669 u20 20) 52) u56 56),Z3886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3923,(R u65 Z32 65),(R u65 Z32 65)⟩,Z922,Z1782,Z2824⟩,⟨⟨(R u15 Z305 15),(R Z4027 u20 20),(R u15 Z305 15),(R u15 Z305 15)⟩,(R u85 Z1110 85),Z2009,(R u62 Z3178 62)⟩,⟨⟨(R u15 Z524 15),Z4136,(R u15 Z524 15),(R u15 Z524 15)⟩,Z1331,(R u101 Z2304 101),Z3491⟩,⟨Z723,Z1560,Z2472,Z3767⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3944,(R u65 Z70 65),(R u65 Z70 65)⟩,(R Z959 u20 20),(R (R u36 Z1840 36) u44 44),(R u120 Z2899 120)⟩,⟨⟨Z403,Z4049,Z403,Z403⟩,(R u85 Z1159 85),Z2064,(R Z3260 u123 123)⟩,⟨⟨(R Z561 u79 79),Z4166,(R Z561 u79 79),(R Z561 u79 79)⟩,Z1384,(R u42 Z2342 42),Z3566⟩,⟨Z777,Z1592,(R u52 Z2553 52),Z3821⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3984,(R u65 Z128 65),(R u65 Z128 65)⟩,(R Z1036 u92 92),(R u37 Z1908 37),(R u121 Z2932 121)⟩,⟨⟨(R u42 Z466 42),Z4071,(R u42 Z466 42),(R u42 Z466 42)⟩,(R u120 Z1217 120),(R (R (R u42 Z2143 42) u44 44) u58 58),Z3319⟩,⟨Z606,(R u85 Z1493 85),Z2387,Z3620⟩,⟨Z793,Z1635,(R Z2620 u59 59),Z3868⟩⟩,⟨⟨⟨(R Z190 u100 100),Z4004,(R Z190 u100 100),(R Z190 u100 100)⟩,(R u85 (R Z1075 u69 69) 85),(R u37 Z1959 37),(R (R Z3099 u116 116) u123 123)⟩,⟨⟨Z497,Z4093,Z497,Z497⟩,(R u57 Z1251 57),(R Z2219 u123 123),Z3412⟩,⟨(R (R Z666 u69 69) u79 79),Z1527,Z2414,Z3713⟩,⟨Z830,(R u101 (R u65 Z1698 65) 101),(R u37 (R u21 Z2719 21) 37),Z3899⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3927,(R u1 Z39 1),(R u1 Z39 1)⟩,Z926,Z1810,(R u120 Z2837 120)⟩,⟨⟨Z333,(R Z4033 u20 20),Z333,Z333⟩,Z1129,Z2020,(R u62 (R Z3183 u58 58) 62)⟩,⟨⟨(R u15 Z530 15),Z4142,(R u15 Z530 15),(R u15 Z530 15)⟩,(R Z1337 u92 92),(R u101 Z2313 101),Z3505⟩,⟨(R u15 Z731 15),(R u15 Z1565 15),Z2482,Z3776⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3948,(R u1 Z91 1),(R u1 Z91 1)⟩,Z970,(R u101 Z1890 101),(R u120 (R Z2907 u116 116) 120)⟩,⟨⟨(R u1 Z420 1),Z4055,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u85 Z1169 85),(R u57 Z2076 57),Z3296⟩,⟨Z566,(R (R Z1392 u92 92) u123 123),(R u62 (R u42 Z2348 42) 62),Z3574⟩,⟨(R u15 Z781 15),(R Z1603 u79 79),(R Z2588 u116 116),Z3833⟩⟩,⟨⟨⟨Z141,Z3988,Z141,Z141⟩,(R (R Z1041 u92 92) u116 116),(R u37 Z1913 37),(R u121 Z2940 121)⟩,⟨⟨Z473,Z4076,Z473,Z473⟩,Z1222,(R (R Z2194 u44 44) u59 59),Z3327⟩,⟨(R Z614 u92 92),(R u62 Z1504 62),(R u15 Z2391 15),Z3656⟩,⟨Z797,(R Z1653 u92 92),(R (R Z2642 u116 116) u123 123),Z3876⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4011,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u21 Z1079 21),(R u37 Z1972 37),(R (R (R Z3103 u92 92) u116 116) u123 123)⟩,⟨⟨(R Z509 u106 106),Z4101,(R Z509 u106 106),(R Z509 u106 106)⟩,(R u121 Z1274 121),Z2255,Z3436⟩,⟨Z678,Z1538,(R Z2430 u79 79),Z3719⟩,⟨(R u21 (R u1 Z849 1) 21),(R u42 (R u36 Z1723 36) 42),(R u101 (R u85 Z2745 85) 101),Z3903⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
