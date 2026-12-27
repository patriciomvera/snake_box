import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H4_R1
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
private def s2735175 : Store4 := (node (node (node (node (node (lf 548869) (lf 7449468967) (lf 1859683) (lf 10603749406)) (node (lf 96217938911367) (lf 12819325083) (lf 892977) (lf 138550545711156)) (node (lf 118208171532435) (lf 118210990497927) (lf 3514795) (lf 15772467302)) (node (lf 29140078370853) (lf 1761367) (lf 3391869) (lf 29140078370853))) (node (node (lf 2483200005) (lf 97318524493969) (lf 127008761233574) (lf 12215148598)) (node (lf 10403094675) (lf 103915996946589) (lf 8389615707) (lf 14362001475)) (node (lf 32437673631771) (lf 12175328519692063703106) (lf 3457321) (lf 32437673631771)) (node (lf 8412526037914533249156) (lf 2056411) (lf 100065222246416) (lf 8412526037914533249156))) (node (node (lf 13355835527) (lf 1387137825643986964) (lf 6778593321) (lf 1925283)) (node (lf 86321931657363) (lf 140200551866527) (lf 1153060609606910140) (lf 17047249022)) (node (lf 4228112407) (lf 14027448519) (lf 3473719) (lf 4228112407)) (node (lf 26940786663461) (lf 2072733) (lf 13087473688) (lf 26940786663461))) (node (node (lf 92919001391241) (lf 16711606441) (lf 68726792429645) (lf 11275165736)) (node (lf 1237015) (lf 1859779) (lf 1148555359906676926) (lf 138552827412566)) (node (lf 6509797401) (lf 123709085556937) (lf 3490145) (lf 6509797401)) (node (lf 3288703013) (lf 140202833862863) (lf 100066027552796) (lf 3288703013)))) (node (node (node (lf 1106053) (lf 12819226791) (lf 129757741859012) (lf 123155906297886)) (node (lf 927837191354310790) (lf 1548349) (lf 1666398938913718322) (lf 109963377180726)) (node (lf 118209782210711) (lf 127008023044231) (lf 3178773) (lf 16643981419)) (node (lf 55528894275589) (lf 1540278906820018198) (lf 3359103) (lf 55528894275589))) (node (node (lf 10000375941) (lf 3691421747) (lf 6913040425) (lf 13422362659)) (node (lf 12013723795) (lf 1135011022429847708) (lf 17114816731) (lf 15301640259)) (node (lf 120407194837147) (lf 1695939) (lf 3260715) (lf 120407194837147)) (node (lf 56628540153895) (lf 14698569883) (lf 125353990062096) (lf 56628540153895))) (node (node (lf 7305658333200028598407) (lf 1396149973036711974) (lf 8120770601) (lf 16912769148)) (node (lf 10537312403) (lf 1144019321196298414) (lf 1720444884831944766) (lf 126457259802696)) (node (lf 855771350710796430) (lf 14966972615) (lf 3277119) (lf 855771350710796430)) (node (lf 11342766217) (lf 69825498701911) (lf 125354526933016) (lf 11342766217))) (node (node (lf 6198790635083801870468) (lf 16711590041) (lf 1135037413930401964) (lf 139649252048936)) (node (lf 47832446984211) (lf 13490495621) (lf 141304224751841) (lf 15033262176)) (node (lf 204817) (lf 1008921229322191048) (lf 3359091) (lf 204817)) (node (lf 90673421238059478307602444) (lf 122610245099679) (lf 117658213859356) (lf 90673421238059478307602444)))) (node (node (node (lf 1204359) (lf 16040452239) (lf 129757741613220) (lf 136350046027806)) (node (lf 7674638247921714299016) (lf 4094074909) (lf 1859763) (lf 126456051843126)) (node (lf 1253401) (lf 114912455614661) (lf 3293467) (lf 17046683755)) (node (lf 125905692598437) (lf 122060220809414) (lf 3506559) (lf 125905692598437))) (node (node (lf 7231862348606289805445) (lf 12550840499) (lf 8121016393) (lf 15033172003)) (node (lf 7748434236364146507923) (lf 4228309039) (lf 2072701) (lf 876611)) (node (lf 981886983818403986) (lf 14027432133) (lf 3391797) (lf 981886983818403986)) (node (lf 127005338443943) (lf 1794205) (lf 85772107743256) (lf 127005338443943))) (node (node (lf 92919001325703) (lf 12282388647) (lf 1941739) (lf 100066832859176)) (node (lf 10537345173) (lf 175926021685296) (lf 141304358985919) (lf 138551887888456)) (node (lf 999903581552427150) (lf 16040714383) (lf 3547567) (lf 999903581552427150)) (node (lf 1433773) (lf 52232641437727) (lf 136349643374616) (lf 1433773))) (node (node (lf 112709673787525) (lf 136351657132184) (lf 140203773452495) (lf 109963242962996)) (node (lf 87421443301523) (lf 125907840311429) (lf 3162371) (lf 139653010145376)) (node (lf 303139) (lf 1794259) (lf 3408249) (lf 303139)) (node (lf 15906250925) (lf 140202699579551) (lf 136349911810076) (lf 15906250925)))) (node (node (node (lf 1597587) (lf 401455) (lf 127008828350631) (lf 11275624488)) (node (lf 1204243) (lf 68723570810925) (lf 3080313) (lf 138550679928886)) (node (lf 10268893321) (lf 936859236700815496) (lf 3309861) (lf 139654889193596)) (node (lf 99517413499013) (lf 999917328870719638) (lf 86871082516496) (lf 99517413499013))) (node (node (lf 10134560903) (lf 6863008549520194945170) (lf 827465) (lf 15435874339)) (node (lf 29139004497941) (lf 69823216672799) (lf 208915598770236) (lf 16644595832)) (node (lf 12684861595) (lf 15906480325) (lf 3522869) (lf 12684861595)) (node (lf 127005338427527) (lf 15101173917) (lf 92369177608216) (lf 127005338427527))) (node (node (lf 92918464454789) (lf 12282405033) (lf 1941613) (lf 117659019165736)) (node (lf 10537312389) (lf 811075) (lf 140204578824383) (lf 126458199326806)) (node (lf 253977) (lf 6510223377) (lf 3424599) (lf 253977)) (node (lf 1433763) (lf 123710025195679) (lf 10469269532) (lf 1433763))) (node (node (lf 87420906365063) (lf 94905178124558541550665754) (lf 1144045712696983758) (lf 126455917625396)) (node (lf 118208171548823) (lf 118211393167559) (lf 3252619) (lf 136354743648356)) (node (lf 1368227) (lf 1728709) (lf 3539321) (lf 1368227)) (node (lf 15906218125) (lf 193520556818512) (lf 10940039198) (lf 15906218125))))) (node (node (node (node (lf 155655) (lf 11879702695) (lf 15504023779) (lf 13087522846)) (node (lf 113810124955783) (lf 12550824091) (lf 1007699) (lf 139650057355316)) (node (lf 118209782145171) (lf 127007083520135) (lf 3547567) (lf 136354877866086)) (node (lf 29139809902597) (lf 52232641470487) (lf 3416479) (lf 29139809902597))) (node (node (lf 10000343173) (lf 97318390276241) (lf 130857387475110) (lf 548899)) (node (lf 12013707411) (lf 139100905971885) (lf 8389615675) (lf 14362894422)) (node (lf 10404369013426501148690) (lf 1695949) (lf 3162411) (lf 10404369013426501148690)) (node (lf 1368103) (lf 1794203) (lf 9664225296) (lf 1368103))) (node (node (lf 11208417415) (lf 1387141674136010772) (lf 991305) (lf 16643981347)) (node (lf 99516071190675) (lf 105015642808479) (lf 2089087) (lf 117661166649416)) (node (lf 122606218076311) (lf 14966989007) (lf 3506487) (lf 122606218076311)) (node (lf 10920688686960707141640) (lf 1135030266031079580) (lf 109961363914776) (lf 10920688686960707141640))) (node (node (lf 110511187435657) (lf 16711606425) (lf 139104127590605) (lf 15771959336)) (node (lf 30238650343447) (lf 13758963909) (lf 141304359002361) (lf 139652339056726)) (node (lf 237585) (lf 114912724066449) (lf 3514795) (lf 237585)) (node (lf 4094042157) (lf 123710025097375) (lf 10469531676) (lf 4094042157)))) (node (node (node (lf 1204357) (lf 11745419407) (lf 129757741858980) (lf 125354929586206)) (node (lf 97316510998665) (lf 4094124085) (lf 2056419) (lf 117659958689846)) (node (lf 118209782145159) (lf 7896134315035445444742) (lf 3293461) (lf 16644923512)) (node (lf 88255274378863047984037892) (lf 1540282755446259734) (lf 3383707) (lf 88255274378863047984037892))) (node (node (lf 11074117765) (lf 3959857203) (lf 991335) (lf 13423108168)) (node (lf 14161207443) (lf 1135011022027194524) (lf 17114816699) (lf 15302418532)) (node (lf 102815008776339) (lf 1794255) (lf 3309867) (lf 102815008776339)) (node (lf 56628540203047) (lf 1843419) (lf 126453501706256) (lf 56628540203047))) (node (node (lf 1122313) (lf 1396149973036711958) (lf 893035) (lf 17046683683)) (node (lf 12147925139) (lf 1144019321196298398) (lf 1720444884026638398) (lf 13422649416)) (node (lf 999886538786652302) (lf 16040714439) (lf 3375425) (lf 999886538786652302)) (node (lf 11342749833) (lf 53332690001951) (lf 126454038577176) (lf 11342749833))) (node (node (lf 24740957888517) (lf 16711491737) (lf 1957999) (lf 100067638165556)) (node (lf 47832447049751) (lf 125907571875973) (lf 141304291885304) (lf 15772418144)) (node (lf 6509764625) (lf 1008921229322190992) (lf 3391859) (lf 6509764625)) (node (lf 11879686309) (lf 140202699612319) (lf 123155772080156) (lf 11879686309)))) (node (node (node (lf 1335431) (lf 8781505959783715618958) (lf 1892455) (lf 138549069316126)) (node (lf 936845489248256140) (lf 8389107765) (lf 1728691) (lf 12214689846)) (node (lf 1677910037) (lf 110514274869385) (lf 3490077) (lf 17047576702)) (node (lf 99517145063557) (lf 122060220809366) (lf 3539327) (lf 99517145063557))) (node (node (lf 2617434119) (lf 12148170899) (lf 8121016361) (lf 15033720928)) (node (lf 1220629) (lf 4228309023) (lf 208915598884972) (lf 1925187)) (node (lf 1286173) (lf 1712333) (lf 3424565) (lf 1286173)) (node (lf 127005875314855) (lf 1843405) (lf 86871619387416) (lf 127005875314855))) (node (node (lf 110511187370119) (lf 12819292311) (lf 1958123) (lf 11274838056)) (node (lf 10268876933) (lf 1597507) (lf 141304358887647) (lf 139651399532616)) (node (lf 8191210140077751713934) (lf 8781650092566125265038) (lf 3244363) (lf 8191210140077751713934)) (node (lf 1417379) (lf 69825364418591) (lf 138548666662936) (lf 1417379))) (node (node (lf 95118293082253) (lf 136351657033880) (lf 140203773452463) (lf 117659824472116)) (node (lf 118207768879251) (lf 15369543813) (lf 3187075) (lf 126459138850916)) (node (lf 319523) (lf 1728659) (lf 3424633) (lf 319523)) (node (lf 11611185293) (lf 140202699514015) (lf 138548935098396) (lf 11611185293)))) (node (node (node (lf 873787397950718084) (lf 401453) (lf 131407143297191) (lf 12080021539)) (node (lf 1543675923) (lf 68723570810909) (lf 2097401) (lf 139650191573046)) (node (lf 10268876937) (lf 110514207752328) (lf 3211559) (lf 10268876937)) (node (lf 125906229502117) (lf 8255135771) (lf 9663963152) (lf 125906229502117))) (node (node (lf 11208302727) (lf 1482805) (lf 827433) (lf 15436374118)) (node (lf 29138736029701) (lf 96114251522628260181950494) (lf 17249050875) (lf 16912449603)) (node (lf 10537312397) (lf 1941709) (lf 3359031) (lf 10537312397)) (node (lf 127005875298439) (lf 16980385949) (lf 98966247473176) (lf 127005875298439))) (node (node (lf 110510650499205) (lf 12282405017) (lf 8389501029) (lf 123156577386536)) (node (lf 12147990677) (lf 1614019) (lf 1153061709118554334) (lf 14362173526)) (node (lf 6509813785) (lf 123709085573321) (lf 3490135) (lf 6509813785)) (node (lf 1532079) (lf 123710025162959) (lf 10940022812) (lf 1532079))) (node (node (lf 96217938927759) (lf 12819341499) (lf 1076488969238724782) (lf 12080472116)) (node (lf 118207768879239) (lf 127007486189767) (lf 3293443) (lf 138553766936676)) (node (lf 1466531) (lf 14161584277) (lf 3187075) (lf 1466531)) (node (lf 1433647) (lf 17248821471) (lf 92369580261406) (lf 1433647))))) (node (node (node (node (lf 548883) (lf 12819243183) (lf 8634112179769926238370) (lf 109961766567966)) (node (lf 113811198828687) (lf 16845856923) (lf 1007667) (lf 12214362166)) (node (lf 100615985488007) (lf 127008023109831) (lf 3383707) (lf 138553901154406)) (node (lf 55528894308389) (lf 1540282755446358086) (lf 3441021) (lf 55528894308389))) (node (node (lf 11074084997) (lf 97318457409704) (lf 843877) (lf 1335363)) (node (lf 14161191059) (lf 139100905971869) (lf 17114833147) (lf 15033172035)) (node (lf 87421711769747) (lf 1679555) (lf 3195179) (lf 87421711769747)) (node (lf 30239724216359) (lf 16846151899) (lf 117657408552976) (lf 30239724216359))) (node (node (lf 13355901063) (lf 846776247694688404) (lf 991273) (lf 16644333688)) (node (lf 10268876947) (lf 140200551833775) (lf 1720444884832075870) (lf 123158724870216)) (node (lf 105014031999119) (lf 16040730831) (lf 3522871) (lf 105014031999119)) (node (lf 11342766245) (lf 1826911) (lf 117657945423896) (lf 11342766245))) (node (node (lf 110512261177481) (lf 12148088985) (lf 139104127590573) (lf 136350717116456)) (node (lf 47832447000599) (lf 125907840344261) (lf 141304359002337) (lf 125359358771296)) (node (lf 6509797393) (lf 123709085556881) (lf 3285391) (lf 6509797393)) (node (lf 7315267629) (lf 140202833862815) (lf 13087506460) (lf 7315267629)))) (node (node (node (lf 1335429) (lf 16040452263) (lf 125909249589412) (lf 126454441230366)) (node (lf 792713258540826760) (lf 68723570860085) (lf 2056403) (lf 123157516910646)) (node (lf 6715326495144419672198) (lf 8486430125394151096454) (lf 3211543) (lf 16912449643)) (node (lf 99517413531813) (lf 12617996332616565440534) (lf 3408255) (lf 99517413531813))) (node (node (lf 11074183301) (lf 3691405331) (lf 843849) (lf 14362001443)) (node (lf 12013756563) (lf 1564735) (lf 16846119099) (lf 15435874371)) (node (lf 120407194820755) (lf 1794243) (lf 3457325) (lf 120407194820755)) (node (lf 56628540137479) (lf 15101288605) (lf 136349106503696) (lf 56628540137479))) (node (node (lf 84122371432583) (lf 1396146124410372118) (lf 909419) (lf 17046986878)) (node (lf 86321931657349) (lf 1144019320927797406) (lf 141304358985967) (lf 15772221512)) (node (lf 999903581552459926) (lf 13893165199) (lf 3408193) (lf 999903581552459926)) (node (lf 792726454291169416) (lf 69825498701855) (lf 10201423896) (lf 792726454291169416))) (node (node (lf 86321394720901) (lf 100067639099544) (lf 8523735143) (lf 12080144436)) (node (lf 47832446984199) (lf 15369609413) (lf 141304291885280) (lf 136354475212896)) (node (lf 794649) (lf 5839151123) (lf 3252619) (lf 794649)) (node (lf 12685025453) (lf 140202699579599) (lf 125354795368476) (lf 12685025453)))) (node (node (node (lf 1597575) (lf 1450033) (lf 61029808136231) (lf 139648580960286)) (node (lf 936845489248256136) (lf 8389107757) (lf 137454121795762) (lf 15772074038)) (node (lf 1261021641035644936) (lf 114362699792580) (lf 3178789) (lf 138555109113976)) (node (lf 125906229469349) (lf 118211594469526) (lf 83572547584016) (lf 125906229469349))) (node (node (lf 4765048839) (lf 12282388627) (lf 6912811049) (lf 15301640227)) (node (lf 29138736029715) (lf 8523341879) (lf 1711436586065690684) (lf 1597547)) (node (lf 10478020865789331144716) (lf 15906513101) (lf 3473717) (lf 10478020865789331144716)) (node (lf 127004935774343) (lf 2072801) (lf 10200834072) (lf 127004935774343))) (node (node (lf 110512261111943) (lf 12282290327) (lf 1925347) (lf 13087604776)) (node (lf 12147957909) (lf 581699) (lf 141304358887615) (lf 123159664394326)) (node (lf 253981) (lf 1712209) (lf 3293515) (lf 253981)) (node (lf 1532077) (lf 123710025195735) (lf 139648178307096) (lf 1532077))) (node (node (lf 112710479126669) (lf 136351522816152) (lf 131407143362735) (lf 123157382692916)) (node (lf 87421443301511) (lf 8412634141899923931268) (lf 3195139) (lf 15301697636)) (node (lf 417827) (lf 14698602707) (lf 3449251) (lf 417827)) (node (lf 15906218149) (lf 9371954918371161194702) (lf 139648446742556) (lf 15906218149)))) (node (node (node (lf 872488965) (lf 401449) (lf 130857387704518) (lf 12080930868)) (node (lf 82814444134824463330082835) (lf 103916399665309) (lf 2056315) (lf 13422362691)) (node (lf 84122707067016) (lf 114362699792520) (lf 3309863) (lf 84122707067016)) (node (lf 125906229436549) (lf 1827035) (lf 92368640737296) (lf 125906229436549))) (node (node (lf 13355786375) (lf 1387141674136125476) (lf 8121000009) (lf 1925155)) (node (lf 29139004465157) (lf 105015911309471) (lf 139105067180221) (lf 16913031292)) (node (lf 846763051944411276) (lf 1679501) (lf 3408183) (lf 846763051944411276)) (node (lf 6715398561535624495238) (lf 2072781) (lf 100065759117336) (lf 6715398561535624495238))) (node (node (lf 110511187370117) (lf 16711606453) (lf 8389501005) (lf 125355600674856)) (node (lf 12147925125) (lf 1630403) (lf 1153061709118423230) (lf 15772336214)) (node (lf 794655) (lf 114912858284177) (lf 3539287) (lf 794655)) (node (lf 1925295) (lf 140202833862871) (lf 92369446043676) (lf 1925295))) (node (node (lf 113810124972175) (lf 12685107355) (lf 1144045712696787118) (lf 15772057652)) (node (lf 118209782161559) (lf 113812943986823) (lf 3416479) (lf 139653278580836)) (node (lf 1859747) (lf 1613973) (lf 3219847) (lf 1859747)) (node (lf 3288719399) (lf 17248821457) (lf 98966650126366) (lf 3288719399))))) (node (node (node (node (lf 9518817198302440767492) (lf 11879702671) (lf 1876069) (lf 117658348077086)) (node (lf 927837190414786694) (lf 9224227824150620029082) (lf 679987) (lf 13087719478)) (node (lf 118208171532423) (lf 127007486173319) (lf 3490067) (lf 139653412798566)) (node (lf 55528894341157) (lf 1540282755446358038) (lf 3539325) (lf 55528894341157))) (node (node (lf 13221568645) (lf 1466419) (lf 8121016421) (lf 1597603)) (node (lf 10403111059) (lf 1135011022429913244) (lf 16980599003) (lf 15033983072)) (node (lf 102815008792731) (lf 1794253) (lf 3244331) (lf 102815008792731)) (node (lf 30239321546759) (lf 14967070875) (lf 123154966773776) (lf 30239321546759))) (node (node (lf 13356032135) (lf 1499191) (lf 598057) (lf 16912449571)) (node (lf 99516339626131) (lf 140200551768223) (lf 1720444884832075838) (lf 125357748158536)) (node (lf 122608365592727) (lf 14027448463) (lf 3391803) (lf 122608365592727)) (node (lf 11879653543) (lf 53332690001999) (lf 123155503644696) (lf 11879653543))) (node (node (lf 110512261243017) (lf 16711590057) (lf 130307497500845) (lf 138549740404776)) (node (lf 30238650327059) (lf 15369576645) (lf 141304358969569) (lf 126458870415456)) (node (lf 794653) (lf 123709085524113) (lf 3482023) (lf 794653)) (node (lf 7315234853) (lf 140202699612375) (lf 109961632350236) (lf 7315234853)))) (node (node (node (lf 1597573) (lf 16040583343) (lf 1062975421309026468) (lf 10604077086)) (node (lf 936828446616682632) (lf 4094074925) (lf 1859795) (lf 125356540198966)) (node (lf 7896026202252887867526) (lf 8486466157489704943750) (lf 3522841) (lf 16913358972)) (node (lf 95119098552453) (lf 122609976631495) (lf 3441023) (lf 95119098552453))) (node (node (lf 13221798021) (lf 12282405043) (lf 843817) (lf 14362632278)) (node (lf 14161240211) (lf 4228341815) (lf 9372081034554964132026) (lf 15436636262)) (node (lf 981871590655615122) (lf 1053962173398220994) (lf 3375413) (lf 981871590655615122)) (node (lf 88859811084653856798556166) (lf 2072795) (lf 139647641436176) (lf 88859811084653856798556166))) (node (node (lf 110510650499207) (lf 1396149973036613654) (lf 1007723) (lf 98967321215016)) (node (lf 99516339658901) (lf 516145) (lf 141304358985951) (lf 136352864600136)) (node (lf 999903581552459918) (lf 16040845519) (lf 3522881) (lf 999903581552459918)) (node (lf 10994736881380318609442) (lf 52232909938719) (lf 15771828248) (lf 10994736881380318609442))) (node (node (lf 95117487743109) (lf 136351657132200) (lf 8523735087) (lf 13087703092)) (node (lf 84022336846697872777953286) (lf 13758931077) (lf 141304157634784) (lf 138553498501216)) (node (lf 794641) (lf 1761491) (lf 3375481) (lf 794641)) (node (lf 11879686285) (lf 122609976598687) (lf 126454307012636) (lf 11879686285)))) (node (node (node (lf 1335443) (lf 3288719401) (lf 131407143526599) (lf 11274616867)) (node (lf 936845489248239752) (lf 8389107741) (lf 2039929) (lf 136351656640566)) (node (lf 10268893333) (lf 936859236700815496) (lf 3227941) (lf 139654620758136)) (node (lf 125905424130181) (lf 122060220711062) (lf 85771570872336) (lf 125905424130181))) (node (node (lf 9597689991) (lf 12550824083) (lf 991333) (lf 15302156388)) (node (lf 29139004465171) (lf 8523341855) (lf 208915598884924) (lf 16643981379)) (node (lf 10537361549) (lf 1679557) (lf 3506485) (lf 10537361549)) (node (lf 127005875364007) (lf 1843357) (lf 10939990040) (lf 127005875364007))) (node (node (lf 84122371432581) (lf 855784546461073558) (lf 2056427) (lf 109962437656616)) (node (lf 99516339626117) (lf 680003) (lf 141304358756543) (lf 125358687682646)) (node (lf 6509813789) (lf 6510223439) (lf 3359063) (lf 6509813789)) (node (lf 1925293) (lf 140202833862875) (lf 86871887822876) (lf 1925293))) (node (node (lf 918828892453707908) (lf 8254873627) (lf 140203773255855) (lf 125356405981236)) (node (lf 100615985504407) (lf 1630279) (lf 3227907) (lf 15772450916)) (node (lf 1351843) (lf 14430134419) (lf 3506553) (lf 1351843)) (node (lf 15906349229) (lf 1843297) (lf 10603487262) (lf 15906349229)))) (node (node (node (lf 2483101701) (lf 401425) (lf 130857387704486) (lf 12214255651)) (node (lf 10134659219) (lf 139100906021045) (lf 8523849851) (lf 13423370312)) (node (lf 1269787) (lf 114362699776136) (lf 3408169) (lf 1269787)) (node (lf 6641602578041397330052) (lf 1794259) (lf 98965710602256) (lf 6641602578041397330052))) (node (node (lf 11208351879) (lf 1387141674136125460) (lf 8120999977) (lf 1335403)) (node (lf 10182728842672787832836) (lf 140200551866551) (lf 17249050861) (lf 17046683715)) (node (lf 1302559) (lf 15906480269) (lf 3424567) (lf 1302559)) (node (lf 1384489) (lf 1679517) (lf 10201096216) (lf 1384489))) (node (node (lf 110512261111941) (lf 12282306713) (lf 8389500973) (lf 126455112319016)) (node (lf 6641530511650192507012) (lf 1728707) (lf 1153061708313116862) (lf 136353804124246)) (node (lf 237593) (lf 123709085573265) (lf 3318163) (lf 237593)) (node (lf 1053944579064430754) (lf 123710025162911) (lf 98966515908636) (lf 1053944579064430754))) (node (node (lf 113811198713999) (lf 12819325107) (lf 7449976881) (lf 136351522422836)) (node (lf 100615985488019) (lf 127008023060679) (lf 3449251) (lf 15435915366)) (node (lf 1351717) (lf 14094467220) (lf 3375485) (lf 1351717)) (node (lf 4228243495) (lf 140752589668560) (lf 100066161770526) (lf 4228243495))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x132238dc3c10be1 0x1c7e15c871d893e 0x6a390c4830991 0xe42391c05300ba) (w 0x162c2ab472587da 0x1ca62c5853a8e4f 0x21a395c5830b01 0x124420f40878422)) (q (w 0x1cbe23684c68e5b 0x150c26484850495 0x156c27f85010b1e 0xf6419747318ab2) (w 0x121c1c3473387c6 0x1cde114824a8e6b 0x3e41c9473981d6 0x1cf62c585888e77))) (q (q (w 0x31c09e473f8afe 0x3d400d4741824a 0x3ac1c4474381e2 0xf6c17c83968e8b) (w 0x374174837e8e8f 0x1d2e05c823e8e93 0x12642c4858b0add 0x1d3e2c1854c8e9b)) (q (w 0x15a628285690911 0x1d4613282690cc9 0x14ca3a9c4e30935 0x141429745338aea) (w 0xbfc0d984208eab 0x1d6617f84208eaf 0x14c22b0c5630ac1 0x9dc091474f8e9e)))) (q (q (q (w 0x14c412041238736 0xbfc1ca427789fa 0x1d6e1ef83928737 0x1d44327826b0cfd) (w 0x130625284c08ea3 0x152a3aec2b50991 0x1434077475f8b16 0x17c413585dc81df)) (q (w 0x1d8611482408a1b 0x1a0a289c5010a25 0xb9c33b476381aa 0x1d9e065801a8ecb) (w 0x15c23b4c3010035 0x12643b5c5310b06 0x1dbe39083848edb 0xcba39dc3f10e75))) (q (q (w 0x19aa3b8c3b1077e 0x19423b9c64f04be 0x1dce3b9826504b6 0x1dd618d83310639) (w 0x6a3bbc5830a61 0x1a4a35cc6450d72 0xe523bcc66104be 0x10dc2e4477b8602)) (q (w 0xafe15f81de8efb 0x1da23afc75f0b11 0x15d42b9476985ba 0x14ae29581ce8eff) (w 0x1bb23c0c3e507fd 0xcba3c1c65b04d6 0xe1a3c2c39d066e 0x3cc00d47878e42))))) (q (q (q (q (w 0x180c00d478981f6 0x3ec07985f98bf2 0x1d0c303460381f2 0x180e301862f0d46) (w 0x1612299c5330b09 0x14cc25b47438aea 0x1d9e06e87668f17 0x9123c6c49f096d)) (q (w 0xccc154831f004a 0xcbc00d82e3077a 0xaa6249837106e6 0x8cc3c7c3a10929) (w 0xba4171801b065e 0xaa63b382a906fe 0xb8c3c8c333063d 0xdc41b9832f0e46))) (q (q (w 0xe8427084ec8e47 0xb8c197839d075e 0x1c8e16e872306fe 0x1e4e06980c50035) (w 0x472391c2dd0e46 0x4640a8479580c6 0x5742d28607012a 0xbcc1bf45a582de)) (q (w 0xbbc1d083c28f2f 0xe4a3ccc37f0ee2 0x1e141bf479b86de 0x133c25747858f26) (w 0x133e0ee81db074a 0x15fa39fc73f0969 0x1e141c947938e52 0x1234270479d86de)))) (q (q (q (w 0x9223cfc3f10e76 0x127c15a84b70f26 0x45c3cc87888f27 0x9742de478986de) (w 0x9a433547998b76 0x12523ccc79904c6 0x1e7407982390976 0x76c0ee84bb86de)) (q (w 0xad412447a1837a 0x1e960b385b08f47 0x160c28f47a78ee2 0xe9c1fa451f8a62) (w 0x5440a4834907eb 0x1eae17d87708f53 0x11c0bc82fb0e45 0x15ec29147238836))) (q (q (w 0x1eb605f81cf0a12 0x161a3d7c2e70819 0x1dc415447b18a06 0xaa60de81d103b6) (w 0xaa23d9c43b0b91 0xaa60bc826704ba 0x173c16e82fb0f4d 0x3840a885b28f4f)) (q (w 0x14ec124824d0566 0x17542bf84d10a0a 0x8a41498793096e 0x174c24e81a30b7a) (w 0x5742d944d18b76 0x98422385b88f6b 0xd341a483c109a2 0x170c2e782dd0ee2)))))) (q (q (q (q (q (w 0x59c2d8849b0f4e 0x1ede16e877089a3 0x1e9c3dcc4470b85 0x163c2ad876e8f77) (w 0x14fc2a184ff0a02 0x13fe15a83c90492 0xb4410f80950b29 0x92429d85050a96)) (q (w 0x13842e982ad0526 0x8a427f85d509c6 0x7240d981c70b7a 0xd242e287bb0b72) (w 0x1edc1a68341060a 0x16ec0b385b109a2 0x173c20d81a305ee 0x1ee42dc44d18936))) (q (q (w 0x15622cac2670a03 0xe142c785598aea 0x13fc24284870eba 0x165426844ff8792) (w 0x1ec425a44d18f4e 0x129426d45958a8a 0x163c2ba853e8edf 0x15d626482490a7f)) (q (w 0x102420681f508d1 0xa7c15181de8f4f 0x13f42c084b6853f 0x13f617987a68547) (w 0xe122c0c2290479 0x118c20447b18792 0x1ef611482488f77 0x5440a582810591)))) (q (q (q (w 0x1f0611980b08f7f 0x150c2adc5630ab5 0x16e02d831e8f87 0x12523e2c2b50f79) (w 0x15fc25b47c7894e 0x80c0e381bc8f93 0x1f2e25581de838f 0x1b4a3e1c7c30499)) (q (w 0x111c32747cd888e 0x1f4622f84b48f9f 0x143a3e9c47f0969 0x13dc003450f8a06) (w 0xcec20444f789f2 0x1f56223865c89f3 0x15123ebc02f033d 0x140c29c45458a06))) (q (q (w 0x149e29381ce8a07 0x77a29cc5530641 0x1bf214ec2a1053a 0x102a150c6fb09c6) (w 0x10ec363455388ce 0x8e23edc6570fb3 0x111c32847dd815a 0x1196232840a8fbf)) (q (w 0x1a3f0c4850991 0x1482278c4f309e2 0x1f0c1c444f38ace 0xe2a290c0e50452) (w 0x115c3e547c381c2 0x1f8e159824e8f97 0x1b0a0e3c179038d 0x9323f2c659088e))))) (q (q (q (q (w 0xf042ee47e78452 0x1f5621c87d48fd3 0xaa2268c16d09a1 0x106402382dd05f6) (w 0xe24243824c8553 0x1fb622386048fd7 0x126a3f7c2f30819 0x111c36847f189da)) (q (w 0x14ec2ab87ea8fe7 0x1fae21c86888aaf 0x24a3fac3f709d9 0x14ec3de47f780e6) (w 0x1f223fcc54b0a0a 0x19a2282c5570a0a 0x1f543ed47c9888e 0xdcc11a84948fab))) (q (q (w 0x32409280b08fb7 0x19cc18284ba8ff7 0x138c0ed868309fe 0x9ac340867d037a) (w 0x126c131879904d2 0xb7417b81790346 0x13440888419008e 0x1ff602b808e8977)) (q (w 0xcba3ffc26309a1 0x9ac3d0480186ea 0xb740bc83050936 0x8ec2688419008e) (w 0x196225dc7ff0976 0x13423d0c65109fe 0x111c344480384d6 0xbdc2d284ff100b)))) (q (q (q (w 0x8241a683410692 0x200c0de87a10406 0x134417b81790346 0xb7425d830b0ffe) (w 0x200c3e444ff808e 0x1b4a3d0c4e30da6 0x1dbc13588038f92 0xc2c1a484ff0f42)) (q (w 0x106c02382dd0976 0x82439144bb89a2 0x126c13581bd03ba 0xfdc02381790976) (w 0x1eaa25dc7ff09a2 0x199c3f982dd0e1e 0x13fe25d84d104d6 0x1dbe191832b0785))) (q (q (w 0x12ec27f81670be5 0x13fe050814a8977 0x12ca3d0c2b30f79 0xc143ce47ab88b6) (w 0x12c43fa479d85ba 0xa0c24a47f38976 0xa6425a4285850a 0x133c24a47ff88be)) (q (w 0x5240a887dd071e 0x1ff21c7c1db01f2 0x1c8c30244cf80da 0x77410485fb088e) (w 0x11c0bc826b037a 0x1ff612384d107ee 0x1ff40a880e10a09 0x824270849d02ba))))))) (q (q (q (q (q (q (w 0x68c13581bd0416 0x106c02382f702f2 0x12ec14987f309a2 0x1c8c402449d848e) (w 0x1a540de86510412 0x5e424e826304d6 0x127626883f7008e 0x1c8c18583410b49)) (q (w 0x71c0de820b0412 0x127436e826304d6 0xfdc02382dd02f2 0x77439141c789a2) (w 0x5e4131826b037a 0xc2c3f984d707ee 0x11c16e81c70692 0x1e2427041c789a2))) (q (q (w 0x774104879d0f0a 0xdbc131826b037a 0x106c02382dd02f2 0x134425d84b107ee) (w 0x71e3f981c7060a 0xfdc39184470ce1 0x1d440de82090cfa 0x5e4131826904d6)) (q (w 0x71c2688047092e 0xa9c0ea82aa838f 0x71e0e3849a854f 0x116422d840b0dc9) (w 0x155c2c5857f096a 0x1b5433a80e50526 0x67a155c5c70d1a 0x1024206802508ce)))) (q (q (q (w 0x961b082e5063e 0x200c01282e70f4d 0x5e4334843b0dfa 0x13a411d87130832) (w 0x127624d81c70de2 0x8fc05c87710be9 0x93429d858b0a5e 0xbfc17d86e301ca)) (q (w 0xa4c38982dd0346 0x71c37884e90e32 0x6cc34d82290936 0xedc2fa44bb893a) (w 0xa4c11f80b909a3 0x71c37884e90e32 0x6cc34d82290936 0x20041c944d7893a))) (q (q (w 0x18543718733060a 0x9343d080e101ca 0x135c29885830a7a 0x1bc438982dd0346) (w 0x6cc34d8229038e 0xf7c3cd4505893a 0x1e8407086150a77 0xc2c2c1853d049a)) (q (w 0x141426b83230a62 0x6cc34d82290976 0x11c16e81a3093a 0x185224ec1c70de2) (w 0x1a6c16882b3071e 0x12ee19c840a871f 0x8f40bf84d7881a 0xe3c2a685830a62))))) (q (q (q (q (w 0xb7419180250616 0x13a438c82930476 0x874131869b0452 0x102a012c26b0cd2) (w 0xe3e23487a70fae 0x82421d86fd004a 0x6f433481d10416 0x11c0bc826304d6)) (q (w 0x175411d84e90e26 0x71c3788419093a 0xaa43e640258936 0x1a0c13386690e26) (w 0x17418f4025804a 0x10240cf83350553 0xb4224ec2e5081a 0x1e7c30482b30ff2))) (q (q (w 0xe3c191849d0616 0x19d4149843b0dca 0x11c16e81790346 0x8740df86ef0dd6) (w 0x6f40e8820904d2 0x11c0bc82630d1a 0x6fc271841b0832 0x126c01284e7038e)) (q (w 0x106e22386c4871f 0x126c01284e705f6 0x1edc2f5449d838e 0x171c282c6eb02be) (w 0x126c01284e7071e 0x1b921c7c49d038e 0xdbc1bf449d8876 0xe3c24b87828a63)))) (q (q (q (w 0x71c24d802509ce 0x120c0bf82aa8b4b 0xa4c1148521047a 0x155c2c5852f0cea) (w 0x1a3436a85c701ca 0xbdc0d185a504ce 0x6cc27186ef0832 0x94273838f0cb6)) (q (w 0x17aa155c1c70936 0x139c282441982be 0x126c01282ab060a 0x1e0c2e342ab838e) (w 0x139c0e384970556 0x961c7849b004a 0xaae1e982b70991 0x1082042c085029d))) (q (q (w 0xf6c1c8438f8806 0xdd41ea83908a0b 0x155e1bb83948a43 0xdbc1ca458b8206) (w 0x1c8e1b881308b4b 0x1d9a399c34b08f9 0x100c20f476785ba 0x16263aa85888ee3)) (q (w 0x12d23aac3c507fd 0x1ec109478388b6 0x15ce3a185728f0b 0x1c9c2b74743896e) (w 0x1e7609382868f13 0x5423cfc03d0841 0x3541bf47a1878a 0xafa3ebc36f0f6f)))))) (q (q (q (q (q (w 0xc0c18e42bf858a 0x16442ad838c858b 0x153e2a8854e8fe7 0x2322a8c07d06a5) (w 0x107201fc03b007e 0x1cfc38e47f98806 0xaae24f82aa8e7f 0x13723fec3b30f4d)) (q (w 0x20063e581df0582 0x8e2043c351010d 0x115c257423982f6 0x11e6229847888af) (w 0x11ea187c2dd061d 0xb74186447b88a6 0x10161708404861b 0xbd2185c2dd0615))) (q (q (w 0x5e40de42f585b6 0x11f6229847c837b 0x67a234c45108d1 0x5dc0d0419f82ee) (w 0x12be14187dc8343 0x6ba399c4530e65 0x5c40c541af82e6 0x1f7607587e28317)) (q (w 0x1a27dc4fb000d 0x141c04e400789ea 0x13d629181ce813b 0x73a283c525039d) (w 0x14b40f441cf8a52 0x9e62a3827883d3 0x1222190c5550641 0x160c13c44898ad6)))) (q (q (q (w 0x12262c1848884f3 0x2720f4c56703d1 0x15ec27a409d8ac6 0x1e2be800689eb) (w 0x145a283c57d0a0d 0x15940e745178ada 0x142e2af850a839f 0x13ea288c55f0a21)) (q (w 0x157c19044fb8abe 0xca6194801a8643 0x6a16fc2df0035 0x1ad400d42db85b6) (w 0xb4e169801a8a47 0x6a16ec2dd0035 0xc9400d42e185c2 0xcb6196801a864b))) (q (q (w 0x6a292c6550035 0x1a7c00d45298d56 0x151e35e801a8a5b 0x6a2aac6c10035) (w 0x1a1c00d455f8d46 0x1596357801a8ac7 0x6a2b3c5c10035 0x19bc00d456b8d4e)) (q (w 0x6e2f2801a8adb 0xcba00cc019065d 0x3c197457b8c4e 0x5600a832e801f) (w 0x1012197c6410af5 0x5ec257440582fa 0x12be31f852282f7 0xb82169c62505a5))))) (q (q (q (q (w 0x186429242e182fa 0x149631b85288a47 0x151a294c62b0a59 0x19342aa452d8c92) (w 0x1556317855e8a8f 0x15922afc6210ac5 0x16dc2b345638c76 0x159e319856a8acb)) (q (w 0x6a2b5c61d0ad9 0x1164207401b8bb6 0x15b61bf848f0972 0x15ee14882930be5) (w 0x15f6224843f0d8d 0x1ae22c1c2e7063d 0x1c2c00780150032 0xacc075824a8b83))) (q (q (w 0x164c2a2824a8bb7 0xf5c1f080148bcb 0x163439584b28c4f 0x19063b5823e8967) (w 0xc861e883cf0641 0x19da1e7c2290bb5 0x10dc37e43d1886e 0x19be21b868e8cab)) (q (w 0x1a1e21b84430d8d 0x1a7e14982970bbd 0x1a8e37d843d0da1 0x1372353c1b3083d) (w 0x12341ca46ab894a 0x1ad6118879c8d5f 0x1af61bb81010161 0x1be2360c22d0495)))) (q (q (q (w 0x92a3cec4450876 0xfc41c84487890e 0x32c06e82d28fc7 0x200e17e831681bb) (w 0x932403c2f90e49 0x542a34809834e 0x25a405c713001e 0x38c125407180e2)) (q (w 0x113c25a870c901b 0x127c3c1480f8896 0x1dee083877a9023 0xe42409c2e9063d) (w 0xb0c3c2481585fe 0x205e084879a8f0b 0x13120f1c1e30971 0x107240cc44f089a))) (q (q (w 0xbc16d481b85fe 0x6400a8524903b 0x7940f1481f801e 0x7961b7839a83c7) (w 0xf0a40ec1771039 0x1492410c37f066e 0x6416e4823820e 0x3c00a8554904b)) (q (w 0x132236ec6dd0032 0x152415d44c98e7a 0x152624584e08577 0x209e180810b0729) (w 0xc7240ac36f1029 0xcdc17a482985fe 0x2c065882b86fe 0x20be00a881c905b)))))))) (q (q (q (q (q (q (q (w 0x202a418c00f05e9 0x1302405c7130032 0x111c3ec44c189c6 0xe6424784208fb3) (w 0xbe418088249067 0x152c394824a904b 0x20de21d86f2906b 0x1d2241cc43b0df9)) (q (w 0xfbc1c8483b86de 0x13c18e483d85f2 0x107410681bc809f 0x1dd41b5483f8842) (w 0x11542024841863a 0xc740138314880b 0x2116065837e9087 0x1302423c20f08f5))) (q (q (w 0xe418b44c18676 0x212e1d084569093 0x2136180810b072d 0x13b2427c37705bd) (w 0xd1423e48518782 0x215621e865690a7 0x215e32e82590d1d 0x216607182b30495)) (q (w 0x6ae15881ab0491 0xe4242ac8550cb9 0x9420f485b87ce 0x2176261841d004b) (w 0xb7242fc2930969 0xecc1d5809f001e 0x1632430c04506fe 0x76c16648638912)))) (q (q (q (w 0x4ec03b42cb8596 0x2540f78029067a 0x3d42914029811e 0x3e43ad41ef81e2) (w 0xcf622c8410859b 0xe1a3adc03b0f3d 0x10dc32e479f8906 0x127c151858c90cb)) (q (w 0x1c7614d871d10cf 0x107a434c05305bd 0x102a0e3c41d038e 0x100c204486b8806) (w 0x21be0dd838e90db 0xc52438c403038d 0x21243a3487385fe 0xdf41d9801506b6))) (q (q (w 0xe223a3c3010756 0x1e2424c484981ca 0xb5c16a88759092 0x21e621b86a890ef) (w 0x92c24c87290add 0x125243ec22910f7 0x284169487f8806 0xf2415a87309103)) (q (w 0x39427186bf1107 0x221616a82d71092 0x15fc16887d3098d 0x12242b4854d0b1a) (w 0xb6416b82290526 0x1fca3e9c2b5093e 0xb5407582ab07a6 0x8440a842ab85ae))))) (q (q (q (q (w 0x34c44043d389be 0x22062b784988fe7 0x1aa4443c2e70d39 0x8fc14885e29113) (w 0x1dfc24c488b8452 0x2236221869c8eff 0x1d1616b82d50e89 0x472447c0630b45)) (q (w 0x5bc2d1889180ae 0x59c2f1812505a6 0x1c9c1c480e11127 0xb5c16a84990ade) (w 0xbec20e48958fe6 0x59c2f1489788e2 0xf042f148998782 0x78c0fe87ac9137))) (q (q (w 0xb4411f84a302ce 0x8a414987bd0912 0x4358862305ae 0x639582d9000a) (w 0x1802002c7f31125 0x122644a81e382ba 0x1cea311c1e30d49 0x33444846b186de)) (q (w 0x188c07c80048f5b 0x1a9424486a10d4a 0xb5c16a8388800b 0x188e22486528913) (w 0x224600c800f05a5 0x103c0cb819d04dd 0x7541bf8469091e 0xe8c169813105e6)))) (q (q (q (w 0x2256173888c9127 0x224c057889d86fe 0xecc1db84370d52 0x1fcc0028497076a) (w 0x224e21f8652800b 0x178a44fc1f5033d 0xb9c1bf48a1824a 0x29c0a1810c9147)) (q (w 0x1a7435688150736 0xdbc002843d084e 0x1ab2053c8770d42 0x36416941438856) (w 0x57c2f1443d8142 0x1fba453c5bf114b 0x67409c82450922 0x564300812505a6))) (q (q (w 0xb4a09cc8a70b7e 0x229c09c80a101ae 0x5fc19e84b88273 0x1cac169823d05e6) (w 0x15e42b881250a06 0xa4c0ac84990c02 0x229c09c866d0452 0x29c35441398b7e)) (q (w 0x1a1400285bf0272 0x65443c40a78d76 0x125c152824504e6 0x1eba050c0ad0142) (w 0x4e60ca80ad8806 0x29c00280a1114d 0x59c45086008143 0x15e42a28859054b)))))) (q (q (q (q (q (w 0x229219ec2290932 0x19b419e86a50776 0x1a1400285bf0142 0x64c13940a1814e) (w 0x19020c9c0dd048a 0x8a424c82910172 0xa0c13e81930cda 0x125c1d181330262)) (q (w 0x1405082d30b7e 0x16053889b0d0a 0x28613584410ca5 0x1a72053c26b0ca5) (w 0xbcc17486a90142 0xed444c86a48143 0xe4c1a483948327 0x9f61da86a484e7))) (q (q (w 0x2032141c15d0549 0x151439c42a58452 0xdfa19ec38d0aba 0x584352438d866e) (w 0xbcc27c43bb8bc6 0x1acc21d86a909fa 0xb7c27cc26b0ca6 0x1fcc410848f015e)) (q (w 0xeee31283bb0b7e 0x157602b816f0b45 0x1adc169819309f1 0xdfa27cc48f000a) (w 0x1435b84f90142 0x16fa050c2d3087a 0xeec050843d82da 0xe8c00286b70326)))) (q (q (q (w 0xc1439240a18d4a 0x1a9414180a08777 0xa0e17f87748143 0x194a27cc49f0eb9) (w 0x9ac35486418876 0xacc075833c8e4b 0xf941ee86010d42 0xcf61e282d705aa)) (q (w 0x1afc24f886309f1 0xb6416b83c5067a 0xae415242d98452 0x100c17387fc854b) (w 0x111c35686a90d3a 0x99c329842f0876 0x1adc05081930d66 0x1f4c336433d800a))) (q (q (w 0x64c35d8685067a 0xcf6273849a8327 0x1adc05081930d7e 0xdbc1c84005800a) (w 0xe4402283928143 0x194a1f2c36f0327 0x15418d47f3885e 0x1a74354830105ce)) (q (w 0x444136842d084a 0x203613387f28ffb 0x9ac3f947fd8ffa 0x1ff600287fd0b7e) (w 0x10740dc834f08f9 0xd0c00a48218842 0x1a7402a831d0eea 0x1aa421d84390ca6))))) (q (q (q (q (w 0x1acc1d388210806 0x123c0c948218612 0x2084269849a90b3 0xc24210842310b2) (w 0xe5c26988529043 0x100c18e841d0936 0x10ec22386a90d3a 0x6e401d81b50ca6)) (q (w 0x208618488210086 0xe5c1a183750029 0x10c18e8775072a 0x41c1cc48598076) (w 0x1ff441086ac90c7 0x9ac32047fd800a 0x67a320c6a9087a 0x1024206882188ce))) (q (q (w 0x12541d4801505da 0x16fc135826902f6 0x21c423884cd02da 0x2435986410806) (w 0x126c19e86a5000a 0x226622386528753 0x11ac2df88710e49 0xad439884cb01ca)) (q (w 0x1ec41e4855b0b22 0x1c9616b82d50b23 0xc7244dc43b0d51 0x10740dc88a190a6) (w 0x226c201838f0eb6 0x6e618182670ca6 0x1a7444cc2671131 0x1aec3e9866d0372)))) (q (q (q (w 0x1afc39286a509d2 0x1434283a90936 0x21720dcc7fd0d42 0x3d40a843a98916) (w 0x136c42384dc8e4b 0x1f4c406866c89b7 0x139c27486bf0d76 0x6e435686a50936)) (q (w 0xb9c20447fd8d0a 0x22961e484f8908f 0x8fa453c26b0879 0x2cc2b648a98452) (w 0x22ae11e823f02fe 0x1ff43f9c8a70fe5 0x4720dcc1b90d5a 0x1c9c24487fd81c2))) (q (q (w 0x21dc2df84990ade 0x344445866c914f 0x16fc45380b301aa 0x12642bc850310ee) (w 0x222e34281b90d6e 0x223444580530879 0x222e0dc86b7000a 0x21ea453c2e30629)) (q (w 0x10c4356487b890a 0xe5418083090d3a 0x1a8421e80fb06de 0x6e435b80051116) (w 0x10f6181831a8863 0x108213ec43104f9 0xc0c445c403036a 0xe9c1ef812e915b))))))) (q (q (q (q (q (q (w 0x22be05988a2874f 0x222a458c3df07c9 0x22c4300488b8612 0x22c643b86a102b2) (w 0xb641d380cf0cd9 0x3ec180811d072e 0x189a067c0530022 0x180415586bf0eea)) (q (w 0x14c359804501ea 0xaac06a811c8557 0xaae02982d90cda 0x10404187750029) (w 0x4bc09882810e4a 0xaac02986b301a2 0x16fc00880cf0d42 0xedc09740cf9162))) (q (q (w 0x14c067811d01ea 0x1adc35d88b10b7e 0x1a9413e83a30022 0x1a1400281b90862) (w 0x12643c48488819f 0x4be07080fb0d42 0x344336869f1151 0x140c08e80b301aa)) (q (w 0x188a155c4990af2 0x16fc09782ab00a2 0x1aec067869d1162 0x140dc86b704fa) (w 0x1621886a50d0a 0x33e24f874d0eb9 0x30c11983770161 0x5444840b181e6)))) (q (q (q (w 0xd6c401412f8d66 0xeac1d982e7025e 0x7e423441b980a6 0x674018840f04fb) (w 0x1edc247837305be 0xecc17380d5076a 0x228a155c1b90c4a 0xb4c06182d986e6)) (q (w 0x30e0dc82ab00ba 0x1a820dcc4030819 0xb5406e874710ea 0x1e9a06ec2d70d66) (w 0x228c1da83b3091e 0x30c2df82e701ba 0x223443c86850d66 0x37615a82d08187))) (q (q (w 0x5fc43c88950ad9 0xa6c11f823d0166 0x140c39583b50d76 0x178c24c85790ae2) (w 0x19b43428229076e 0x1f4c35d40c38186 0xaae27384e90d7e 0x92a14ac2950fa1)) (q (w 0x3941d3c229056a 0x30c24d86b6881f 0x1e9c44c88868863 0x194c44d86b30806) (w 0x19b440686ad04ce 0x13a434283b30556 0x30e06186b70862 0x1ab2155c4e90935))))) (q (q (q (q (w 0x9ac329842f0b22 0x22142df82d705aa 0x30c35284c309da 0x1e9a218c6850936) (w 0xb9c43685918676 0x1a9432084030d66 0x10c435f84e30186 0xa4c11e44318936)) (q (w 0x16fc22380a68c47 0x10c4053c69d02da 0x1a92312c0c30d4a 0x1ab2313c0c30fe6) (w 0x1ab2218c6270862 0x10c434e842d0c4a 0x30c0b686a48863 0x19061bb839a8c4b))) (q (q (w 0xbfc41f88590841 0x1afc201889a8d7f 0x18942df826b0ca6 0x10c621886a10d66) (w 0x29c21886270d59 0x1afa053c0c30d4a 0x10dc35b44318806 0xbec18e4627814e)) (q (w 0x18c1ae831e8e4b 0x1aa417381650b46 0x178c221869d0c4e 0xef41d7812f0782) (w 0x29c35b80c30d4a 0xc5a097c6250b7e 0xe5c02981658686 0x3cc16945a381f6)))) (q (q (q (w 0x34c3cb474781f6 0x1d1e1b783930e8e 0x30c35282ad0001 0x3840a686250d0a) (w 0x1a843a284890c02 0x16fc00283c50e8e 0x15142a785710c4a 0x15bc39385790a06)) (q (w 0x1a1405386b70932 0xd64447831e8003 0xb9c00083f906aa 0x189c35484430d3a) (w 0x18942df80c30d4a 0x1aec24c85770ac2 0x605386b7025e 0x354053889d0d6d))) (q (q (w 0x4be31285bf06de 0x1a9408e80f903c5 0x78e31285bf0186 0x9c17a805305a5) (w 0xe34097c12f03c6 0x1a841b780b10fae 0x1416b82d5070a 0x78e31285bf01aa)) (q (w 0x1f5c00280b1025d 0x16fc06a836f071a 0xdcc3e040b18c4a 0x47401b855d05a6) (w 0x122430080e10296 0x1405886a10e8a 0x16fc06a80c30d4a 0x1c9c0f183c50c4a)))))) (q (q (q (q (q (w 0x29c35b84990ade 0x6000866d0d0a 0x1adc18d82ff0285 0x228a002c00104c6) (w 0x14c16983770236 0xdd41c94005800a 0x97c2198652806f 0x17418d82ff0d5a)) (q (w 0x98c35b80050002 0x3f43cd40058002 0x112412f8652814f 0x413186b70002) (w 0x1022002c0050d3a 0x2c6247840d113e 0x17402982d905a5 0x194c08d84490d3a))) (q (q (w 0x413186b704be 0x100c21986ac8187 0x140c121817f081a 0x178c24c82910af2) (w 0x194c1bf80d10166 0x19b413186b704be 0xe2208dc00104b6 0x12642b787270ffa)) (q (w 0x30c08d80b101a6 0x96c131825f0d6e 0x1a8400082d705aa 0x31416c4005800a) (w 0x97c44986b68187 0x14354800104c6 0x46e033831e800b 0x2222097c21505a1)))) (q (q (q (w 0x1adc329843f0892 0x14000826304be 0x50e16086b4800b 0xe5c1c98309109d) (w 0x856017819e83c7 0x1662169c35d0aa1 0x1ed216ac16f02ba 0x642b242d782da)) (q (w 0xbd62e7800f002a 0x4c21acc09f09fd 0xd8400a41318502 0xdd442d428186b6) (w 0x122607a811c870b 0x62a098c1310295 0x13ec28b80ed1012 0x12e227fc52b0a4e))) (q (q (w 0xd4423d41e783ce 0x79c11e447b8422 0x79e39587770532 0x1c9c12680350711) (w 0x3b42bc856f0a8a 0xad41e48786806b 0x99c21d86168713 0x5c40ba86228aa3)) (q (w 0x70c025811c8abb 0x8743d1854109e6 0x9ac13186170c3e 0x15060b8817502e6) (w 0x8742cd80610c2d 0x2cc2a0421f843e 0x70c28f855c8a83 0x9a4135861b0c2e))))) (q (q (q (q (w 0x87c28fc17102e6 0x192c27186470096 0x87e059811d0a82 0x15742a0c2690c35) (w 0x192c271859b8c8e 0x156c29e87770712 0x9342a285930a86 0x166a1c4c17502e6)) (q (w 0x1ddc1c4863109d2 0x187c316824d0a7a 0x5d40b980f701f2 0x574318438981c2) (w 0x1ddc2ae864709d2 0x187c159824f0a7a 0xe242fb817304c6 0x87e10f854101c2))) (q (q (w 0xe3a1c4c1b70ee1 0x111430b454185fe 0x150e12e864304b2 0x18a431c81390c69) (w 0x185c221842b086e 0x190c2adc4450273 0x190c24d84e90b37 0x66c232455b8ab6)) (q (w 0x17de1b788a28bc7 0x190a300c4990c85 0x190c09c849b088a 0x105c1cc41398936) (w 0x100c40d4417892a 0x189613386168c47 0x18040b682690b69 0x5cc3d187290ade)))) (q (q (q (w 0x187c2ad863102ea 0x166a2a1c64b0a86 0x4e609c854309c6 0x150e15a853f098d) (w 0x18e443684030b21 0x185c31a842f05ce 0x4e431e82670aa2 0x154622386248273)) (q (w 0x166c2a881390c51 0x4e42ae861a8273 0xd2c18545518eee 0x18c22c8c41f0ab7) (w 0x166e0b6849b09ce 0xa4c2cd878d0c95 0x190c2ae85030b0e 0x186c2a885710932))) (q (q (w 0x59c2ec455d8272 0x47427380d10c62 0x87428f804b0936 0x192c300826b0c2e) (w 0x15c409c861b0f8a 0x934070855d0b6a 0x5cc2a8853d0c3e 0x98c300404b82ea)) (q (w 0x15c42ae85b50096 0xcd418f404b8aa2 0x154619a84088a3f 0x157602582ab0c8d) (w 0x166e14883c10bb1 0x15762ae816d0c61 0x5cc3d182770a79 0x4e430d817102ea))))))))) (q (q (q (q (q (q (q (q (w 0x5cc131861e82e7 0x192c2ae85b5043e 0x12c323849b09c6 0x4e42cd861a82e7) (w 0x9de3b6823c843f 0x18022aec0670239 0x87c323417382e6 0x15e4281823d0096)) (q (w 0x186c0b8817502e6 0x100c3ab404b8272 0x5c607986408273 0x5ce205833b08d1) (w 0x16fa0bac36f115d 0xcfc13e4005800a 0x9f643b8004843f 0x16b219fc3731059))) (q (q (w 0x155a2cdc66500ca 0x644174557813e 0x16fe37b881e8b6b 0x9322ecc4a50929) (w 0x1b42300c0e9045a 0x1d0c24c46178886 0x21616380848c37 0xad4114883505a1)) (q (w 0x148617f85208c3f 0x13c2312c87b098d 0x12c00344f18096 0x13de02584f6800f) (w 0x14aa27dc04b09f5 0x12c293452b8096 0x13d602584f48a4f 0x73a283c04b0a0d)))) (q (q (q (w 0x12c27f41cf8096 0x13fe174831a8097 0x147627d851d035d 0x1b0c36b80ad0db1) (w 0x62c27d85188c4f 0x3c00a85668c53 0x172a316c6eb0032 0x40c1c946318852)) (q (w 0xccc18b463586ee 0xb8c1c680230c73 0x2be05787228c7b 0x8f411f80210c51) (w 0x1e00380ee8c53 0x6d4077c3090841 0x190e01183168c83 0x191e11480e50495))) (q (q (w 0x192e22a8451108d 0x108a329c03d0615 0x11c20e466d85ee 0x11542298685883e) (w 0x1a8618488628d3b 0x1cba354c1a90f79 0x192c36646ad893e 0x1ad6216864b8dee)) (q (w 0x1ade12b82f70f85 0x85620582150811 0x75e22a845103ae 0xe2a35dc0e9070d) (w 0x1a9a1c5c3c91106 0x922353c45508a6 0x15bc2a2873d0fc2 0x121c42446cd8af2))))) (q (q (q (q (w 0x1c9c2bc854501ca 0x1d3c16844878ade 0x75c21486f68e47 0x1d0e28b85268e5f) (w 0x114622a84510815 0x6f23a2c42f0e01 0x774229841f0d3a 0x198c3a281dd88aa)) (q (w 0x9a439786628d3b 0x1bac0e3870104d6 0x1154229849b09d2 0x1cd42f284ca8e5f) (w 0xf2407282b51106 0x13a40b686ea8e8b 0x173e24d872f0b9e 0x8fc125809b0c51))) (q (q (w 0x1e0c0d682290d52 0x127c14987c5052a 0x1cac2c985030a8a 0x6b615a86ad0b1a) (w 0x107c34a81a30f89 0xa5622a84530d4e 0x2174353c4250e01 0x15d2375c45508a6)) (q (w 0x220c1c58735082a 0x39415a87450792 0x1c0437586b48717 0x105622a845310ba) (w 0x97413381dd0d4d 0x15d60d6870083bb 0x9842a28695052a 0x10ec3c186630b0e)))) (q (q (q (w 0x1acc0ee867d0526 0x1c3c20a8713093e 0x99c34e41dd8b9e 0x107c2ba429584ba) (w 0x75c13081c50d2a 0x1bdc22882950cfa 0x1c3c20a871303ba 0x1acc22a84530b9e)) (q (w 0xdfc06883c283af 0xa56113824883bb 0x13e439887350bc9 0xad4228c0e5082b) (w 0x11560c2823c88a7 0xb422bac53f0d59 0xc322e7c6ad0ebe 0x8ac11e430d8082))) (q (q (w 0x8d407f87fa8457 0x69c27b40ff86e6 0x87416841a78a4e 0x128c14684b48bcb) (w 0x10dc221864a8cc7 0x6bc283851a8c97 0x75c325870a8cfb 0x192e0d1824e83af)) (q (w 0xf2c07587350bb5 0x149e15785268797 0x13c62788509017d 0xb443de81c10479) (w 0x7062a785450a06 0x10822edc25b0d19 0x1e402446958376 0x8ae146822a8093)))))) (q (q (q (q (q (w 0x171a04ec0e90139 0x3a4360428d8bb6 0x77e0eb81de8bb7 0xa7227ec1d709f9) (w 0x75c3d3429d83ae 0xafe0eb82be8d3b 0x200214fc1d7053d 0x75c00746a783ae)) (q (w 0x560eb8014801f 0x20c200cc1d70031 0x75c43046b383ae 0x1b060eb88248d6b) (w 0x10c235fc1d70d7d 0x75c140443183ae 0x75e0eb85b48503 0x1e002809b000d))) (q (q (w 0x15aa146c28d0ce9 0xac429545b5801e 0x3c00c855e8dd7 0x1c0600c852c8def) (w 0x1c2e1b0835b1015 0x16d2387c2290069 0x148a2dac019002a 0x77a389c00f0032)) (q (w 0x4c40a8472f858e 0x12e2041c0f50106 0x121411e41318526 0x3c00a87008e63) (w 0x18a40f082d08e03 0xa5c2ee4745847a 0x1d3e39884b68e8f 0x16ea1e9c2c707a5)))) (q (q (q (w 0x1ce615981590e72 0x6e2353c3d30d4d 0x1ec0464757832a 0x30406685668ebf) (w 0x145628a818a8183 0xaf616182bd03bd 0x3c00c80150035 0xc6619a83188587)) (q (w 0x1db614781870479 0x1bda389c0150e25 0x7fc0d746f7802a 0x11be23784c683ff) (w 0x1dc6263847f05a1 0x107a2c8c5910841 0x87c01847878e66 0x64423247898822))) (q (q (w 0x3c407a86b888cb 0x82c10481508f2f 0xd7c1b285c08413 0x77c3e581428417) (w 0x1e9e1f185c08287 0x157a3e1c3eb0b81 0x3c430547d181e2 0xce423447e18a4a)) (q (w 0x107a3fdc40b0fe7 0x14f412547fd88d6 0x1fce0fb87f29003 0x62406c0f10ad5) (w 0x13821d6c3ad0772 0xfcc3e143b988ee 0xc7c1a0830e8f87 0x11ac211481f8636))))) (q (q (q (q (w 0x20b6238830a904b 0x11ee0a8847b09c1 0x1f42417c48f0d39 0xd3418b47d181ea) (w 0x209617b88249063 0x20d6111822103bd 0x1baa3a1c7430315 0xd443df46eb855e)) (q (w 0xe3a3dfc475069e 0x83410782110f52 0x20fa424c7bf08fa 0x8341c7455b8ab6) (w 0x20604081de909f 0x1ae242cc4390df1 0x10c210485b80a6 0x10fe21f86e48087))) (q (q (w 0x195a430c44510c9 0x11143344863888a 0x21d621b86e490cb 0x197a43bc4450c9d) (w 0x1e1c2104879888a 0x221617d84228f0f 0x6400780150a51 0x222621586f2910f)) (q (w 0x216a3ddc2e50f75 0x240cf485b80ba 0x8540f5840a911b 0x20960d18824911f) (w 0x892160c2c10e5d 0x81e04b808f040e 0x1c4a164c1d50591 0x11cc1c4472f87d6)))) (q (q (q (w 0xad4391823e9123 0x3dc3e848938452 0x2161f980848fa3 0x50a04ec22d0139) (w 0x440414143853a 0x8b623887be8107 0x20a04ec36d0139 0x9842de40838656)) (q (w 0xcf42ea47bf84d6 0x68c424841e912b 0x130c1d387c501c2 0xf643d348498806) (w 0xfcc23882d28f4f 0x2266094814c85a7 0x226e0b3816d0b61 0xee61f982c70771))) (q (q (w 0x2276201847110b9 0x215244fc4450cb5 0x10cc383457d8afa 0x110c43148558cd2) (w 0x1b3441284ca90c7 0x1cf439383c90f62 0x111433046cd8ade 0x22be18182dc904b)) (q (w 0x11ac12b82ad0995 0x38421084230922 0x1cf43d8838705ee 0xb8217bc3c90e4e) (w 0x1ec600a8019001e 0x17b2444c4371111 0x10dc31b48b1886e 0x22d621586789167))))))) (q (q (q (q (q (q (w 0x1b22406c0f51019 0x126c36748b78856 0x22ee21c86569173 0x22f637c82ab0dc9) (w 0x22e636284e91171 0x196a45ec43b1179 0x22f445fc6650556 0x1ecc2dc48bd82da)) (q (w 0x102245ec8bd1183 0x230e173849b097e 0x111c45c48c58806 0x22e645e816d118a) (w 0x1bb2463c4470d9d 0x22e4464c16d076a 0xebc1de87129173 0x22e40b688be9197))) (q (q (w 0x16e446187b89173 0x22f420188b90ba2 0x22f622287e89173 0x9d645c849704e9) (w 0x54245cc43b0bd9 0x23361f188bf80fa 0x1f40a883430129 0x73e0e782ba919f)) (q (w 0x1a3215dc20503bd 0x5b42f548d182da 0xf042f548d38782 0x234e0af88d291ab) (w 0x1fba46bc16d0ce9 0x1ada46cc403032e 0xab423584230e5a 0xbdc2418721098a)))) (q (q (q (w 0xbde39e87270792 0x234a262c4370c15 0xebc37b46b7876a 0x234e22186888e5b) (w 0x159217bc1b305ed 0x100c46c88ad0fb6 0x129422185c30efa 0x15bc2de82f70baa)) (q (w 0x9d41da85c70932 0x110c2e142f78d6e 0xbdc13085d0894b 0x9d613a86b70b7a) (w 0x1264235866d090d 0x192c072873d0c4a 0xc7a17bc0e50e52 0xbdc440448786ce))) (q (q (w 0x9c6123827085ef 0x9d2312c15f11a9 0x1c84366427184e2 0x9d61e4856f0e7a) (w 0xaac2e383c10f49 0xb6a138c6b704e2 0xbb419780150032 0x110c2f3464b85e6)) (q (w 0x1ade42c86ce8cdb 0x19c2366c8c70cc9 0x60402547218886 0x91c0008229030a) (w 0x616221867e8097 0x3b410e82190a39 0x153c1d380dd0f8a 0x1427847a58a8a))))) (q (q (q (q (w 0x1aee1b686ba89e3 0x13c4003836d070d 0x1bb412f889e800f 0xe1e13883b506db) (w 0x1e92440c079011d 0x140c14888a9017a 0x23542a283a701d2 0x1bc408880050826)) (q (w 0x202607688088f4b 0x1a3424c87a50af1 0x9c41da86750dda 0xa4446a4387870e) (w 0x115442486e48523 0x153430487290eee 0x187c16880eb0a96 0x98c3468229056a))) (q (q (w 0x196c10e83810522 0xaac33a86f104d6 0x1152075c271070e 0x8a422a43878e46) (w 0x1c8e21a86ce88ab 0x233c0a483f502a1 0x1c9c1e543f580f6 0xdc424a43cb8e52)) (q (w 0x212622188b68f4b 0x1b22197c32f05bd 0x197a456c447085e 0x195e4568657085a) (w 0x22de2f781610b95 0x233e0b383c10bd9 0x13c246ac47709bd 0x59c45e46bb8d76)))) (q (q (q (w 0x1c4244fc89f117b 0x211c36948db9032 0x211e42a84490806 0x141a08dc2e70235) (w 0xd743924855855e 0xb9c457831a8e4b 0x22be46c80670186 0x102246ec4430da5)) (q (w 0xcc61b483350662 0x22be0568177115d 0x172a13ac2750931 0x9942e148df8856) (w 0xef400a48e18886 0xebc18d8341061e 0xc3e17380670236 0x19b2471c42b0bdd))) (q (q (w 0xc3c46f466d8782 0x233a472c8891092 0x22bc33648e7886e 0x5b4472816711ce) (w 0x2382336c381117a 0x9c43be8195015a 0xe040b688e50cda 0x3c16f466d917a)) (q (w 0x5dc0be87ae917b 0x22bc0ca82708f5f 0x5542fd48e1815a 0xc7c01e831491cb) (w 0x1d8e3b185d491cf 0x1b9a43cc42b10f1 0x23a6336842b076a 0x15ba475c66d10e9)))))) (q (q (q (q (q (w 0xed447544c98992 0x13c604d84f091d7 0x19b4476c4430d89 0xed444f466d876a) (w 0x19b447588e911c2 0x227e21687028cdb 0x3941c588830f3d 0xad4328438b8792)) (q (w 0xa2c11e479f8cd2 0x147428d81890a0e 0x92c076876d035e 0x151428187bd0bb6) (w 0x4e437a41898452 0x209422184370d96 0x6be1ee879a8273 0x173419e816d0dd1))) (q (q (w 0x141e388869304c6 0x1b2c13084470cc1 0x209612e867a8deb 0x1bfc28381390e11) (w 0x1732283c6930db6 0x10cc330488382da 0x238612e82590e12 0x217a0d7c1af0dd1)) (q (w 0x23842b8867b0e56 0x112c19e87090932 0x1aaa470c693089e 0x94c470870d09ca) (w 0x220c37483dd035e 0x141c38886db0d26 0x1de42198708835f 0x217a129c69304c6)))) (q (q (q (w 0x94c0d744338ae6 0xf1405341af8a0e 0x94e42f867a814f 0x130c053874d11b5) (w 0x1a4c13187090d26 0x141e1a080a0814f 0x4e621581390dfd 0xbe431a8843095d)) (q (w 0x20922b9c35b109a 0x131c2c6872b10be 0xe5c084860f056e 0x112c21686ff060a) (w 0x15cc365844d089e 0xed438681390e12 0x4e634986db035e 0xbbc17983ab0d65))) (q (q (w 0xf9435a84af05d2 0x18fc1b7879b0142 0x4e434986db0c6a 0x183c0ac85cc8273) (w 0x6bc053813907be 0xf143cd40a78db6 0x236c1e6860f0212 0x130c24c856f0e7a)) (q (w 0x1b6c0d780a70dd2 0x1bd438440a78d26 0x98421786608273 0x20622b9c2ff0dfe) (w 0x112c1c883c50966 0x12ce1b78573089e 0x3c1bf83430c85 0x12bc1de82e9075e))))) (q (q (q (q (w 0x1c341b788270722 0x4e42b9858b0966 0x1b6c0d780a70e12 0x38410440a78d26) (w 0x68c023824f037a 0x19dc201841d083e 0x131c3c183c508d6 0x1ca439e872b09f2)) (q (w 0xb4433c854b0a9a 0x127c15a821d0b9e 0x59c33a84e70d06 0x1e6414b81550bfa) (w 0x4442ef86810c9e 0x4e6134826304d6 0x15320d3c1a5034d 0x6be10e82d10546))) (q (q (w 0x82625181a70f79 0x1ca400280b7035e 0x60c0c0823f0a96 0x15343bb8229047a) (w 0x217a0d7c21d05a2 0x17d4205849f08b2 0x17b42f784e70806 0x203c0bf81af0bd6)) (q (w 0x1ddc1148387047a 0x1ca4354854d0e56 0x15ec10e82d10a96 0x83c10887a0835f) (w 0x107c23587330996 0x1f1407081a3071e 0x100c2738719074e 0x1bec37786130e0a)))) (q (q (q (w 0x8a41c38111035e 0x152c39486a90e7a 0x4e42bd821d05a2 0xe1e0aa85f2835f) (w 0x12be2f584e70be9 0x140738209096d 0x604395854b0e52 0x1ddc114823d0306)) (q (w 0x39e10e82d10a9a 0x8240d3812104f1 0x12bc07380b7049e 0x203c0c081830f1a) (w 0x6bc1c3823d047e 0x153439487770e56 0x1410e82d10a96 0x4e4114857b0222))) (q (q (w 0x131c23f885e81cf 0x14bc281873d0b0e 0x127c114823f1126 0x11bc019851c8243) (w 0x151439e83a70f8a 0x2f43c685870afe 0x127c0d68121016e 0x177432d84e70cd2)) (q (w 0x44400280e70cce 0x39e09c857b04d6 0x6063cf833d0cb5 0x1514281804b0479) (w 0x117c25c404b8452 0x20240d3c4fb0dd6 0x2f402585870452 0x6be15882af016e)))))))) (q (q (q (q (q (q (q (w 0x5fc2b682e70835 0x6bc29e8777047a 0x1ac436a804b0b0e 0x1405980b7017a) (w 0xabc15882290222 0x1b9415986090dd2 0x15c038404b8876 0x75411283310c5a)) (q (w 0xd3423d86bf0ace 0xddc057807b0082 0x5340a8848d091e 0x3e439d8037072e) (w 0x69a038c33d07e2 0x161c3748111000a 0x8a4025823f0a06 0x117c03581e8815f))) (q (q (w 0x1b14173886c80d7 0x70c0d484470dce 0x48c22c8135003a 0x1bac28884b70972) (w 0x1ba4057818300d6 0x13cc21d86e50566 0x161c29b85130a6a 0x8a4025823f0a06)) (q (w 0x53200ec33d043a 0x102c269881d01ea 0x1164201886d10ba 0x47c0d484b90dce) (w 0x7404c809d0c02 0x169c03886d51012 0x140c394858702c6 0x12c11f852f0a6e)))) (q (q (q (w 0x1bbc304843b0dca 0x4e4114857b067a 0xad425782b3055a 0x9ac13180e70302) (w 0x12e17387cc803b 0x21b4035c42f0e0d 0x116421d86fd0096 0x3e429d404b856a)) (q (w 0x140c11f81af0dc6 0x8a408880050a8a 0xacc15a86150e22 0x142c384b8800b) (w 0x7437887190096 0x39c15a84af0302 0x4e42bd826304d6 0x8540e882c8800b))) (q (q (w 0x1cac201885f08b2 0xb442e7854d0d22 0x87434d849f055a 0x76328843b0d1e) (w 0xbcc015821f0821 0x1f408c87d1011e 0x1bdc0b185a1119a 0x17841d583b307fa)) (q (w 0xae328843b0d1e 0x7401581550bfd 0x178434c868d09ce 0x9a4131826b000a) (w 0x175a002c1390af6 0x177200ec16702ba 0x74002402b82ce 0x1c60b385ec8097))))) (q (q (q (q (w 0x107c20e80470379 0x5a40ac85988133 0x2be17c8390813b 0x39e20581f30429) (w 0x1b02057c3db015d 0x47e2ab879b073a 0x48e23883050839 0x4d622f845b0c51)) (q (w 0x1a0c0c3b3110d 0xb7c1c840078d76 0xa4c13b418385ba 0x5e40be8420834f) (w 0x70e31782ff035f 0x148a0f4c66d0ce5 0x5cc31b41f3888e 0x5dc0e984b10876))) (q (q (w 0x8428e417382fa 0xb42104c0330136 0x9ac30c42258526 0x9de32285b7085e) (w 0x5e424d84e30f0d 0x5cc32481d902fa 0x9dc31d826b0a46 0x3400b85b70c8a)) (q (w 0x110c29441738026 0x9de00b8013001a 0x5f40bc80130b21 0x5dc05688b284f3) (w 0x5cc21582770c76 0x9de2ae826e82e7 0x11a40be817709ad 0x110c35c42c98816)))) (q (q (q (w 0x11ee2168562870f 0x5f40bb81d30591 0x74e0b6817282ef 0x107c164c33d0e65) (w 0xb24210448d871e 0x7640be8179083e 0x158a0ecc1d30c66 0x3400b81d9084a)) (q (w 0x5dc31b41d98026 0x74c31982ab03b2 0x5de0bb88b283a7 0x110c31d87590c55) (w 0x1ae40be81790856 0x4c00b800d03a6 0x1ae4336817682f3 0x4c00b800d03a6))) (q (q (w 0x5f61ef881682ef 0x4c0bb81790aa9 0x60c006c017001a 0xe9c3eb856a8027) (w 0x157c27c85930a8a 0xbd41ca80e101fa 0xf7c2a385f902b2 0x14b400983c507ba)) (q (w 0xb7416d832d076a 0x3416f83250652 0xb7c16e83948027 0x57417a8603001a) (w 0xcb4009862d02da 0xe0400683250652 0x3f634e85be8027 0x3f20bbc22f0bb1)))))) (q (q (q (q (q (w 0x83423e4179886e 0x4f20e9c421083a 0x10ec07e41d980e6 0xca416d832d05c2) (w 0x3f6258800d064a 0xb2607e83b50a59 0x14b41e081670035 0xca4164862d01fa)) (q (w 0x3f6006832d064a 0x1ffc14c81870e61 0xc6c032836a8533 0x221c16e82db062a) (w 0x341928329065a 0xc6a164c0fd0a46 0xb241db80df00ce 0xb7c16e82db06fe))) (q (q (w 0x3f4291823b110e 0x3419683250652 0x37c133856a81bf 0x1ae4336817881fb) (w 0x1b7416d82e101fa 0xc94194832d0026 0x5dc0e940fd801a 0x16fc2b1869d107e)) (q (w 0x3f4291843b085e 0xcb417080df0ad6 0xc9419482dd05b6 0x148a06fc00d05be) (w 0x111c2b185bf0eae 0xb6c196842d0872 0x37c00683250652 0x149421c80de81fb)))) (q (q (q (w 0xb6c19284b10d3a 0x9c20bbc2e1001a 0x3f423d817984d6 0xc9419480130dba) (w 0x14b406f800d065a 0x4e06f81f302ee 0xe1a07ec4850c35 0x20a009c0df0026)) (q (w 0x12a43d2408387c6 0x5de2a8869c81bf 0x19a20f9c0d306fd 0x202c17d8707085e) (w 0x1d3a164c3ab0766 0x1a0a170c7770e56 0x126a192c71704ce 0x231441c43298fea))) (q (q (w 0x1ac3e486d30cd2 0x1c5c19286690652 0xff4164831480d7 0x126c21d86fd05ce) (w 0x1ac37887cd0cd2 0x1ae38b83250cd2 0xc5442182e70341 0x1b4c1d5870b0592)) (q (w 0x19a20d0c23b0f92 0xb9c34e42c98876 0x1bc40b685d4864b 0xb9c05841a18342) (w 0x25c1a3808c8163 0x2c605888a28653 0x17d2196c3e9006d 0x126c1fb816710a2))))) (q (q (q (q (w 0xd1c15586f0868f 0xe1c002849a870f 0x6841a386f1076e 0x9ac38b41a18e2e) (w 0x109437e41a18342 0x57c26886f0868f 0xff404b438782da 0x6841c385d488f7)) (q (w 0xb41bf406b80d6 0x1bf20d0c36f005e 0xecc34e43878872 0xb8614982e0895f) (w 0xecc1d580af1015 0x126403544b386de 0x151c413869a89a3 0x17543b180c30ec2))) (q (q (w 0xb4059836f02fe 0xa6c38c44d78bee 0x32408f85f5077a 0x1a6c4138547013e) (w 0xdbc32682430ec2 0x5842fa411f8166 0x1bc408f868301b6 0x15e428184d70966)) (q (w 0x17dc016817f09a2 0xe741a4864a805b 0x47e1b781e3072a 0xd2620e834f0721) (w 0x12ce1a5834f072d 0xb6035802d11b9 0x3a021c043107d 0x1412268c3bf0762)))) (q (q (q (w 0x195403544d7860a 0xdcc422402d805a 0x1416222806a89e7 0x1952288c229034d) (w 0x1c642888683032a 0x1ac01686e30cda 0x1416282866902fe 0x1b8c336845b0e31)) (q (w 0x211a289c06b005a 0x1bf422c806b037e 0xb8434145298a26 0x1bf42948669032a) (w 0x12642b8817f0a26 0xb4371866d0e32 0x96443242e180d6 0xb8442f86830a27))) (q (q (w 0x12642b8872b090a 0xb4371866d0e32 0xb86282869b00d6 0x1a0c28285130d35) (w 0x1c640bf82e1034e 0x1ac01686e30cda 0x1ae1ea8036805b 0x7ca170c3e90c95)) (q (w 0x80c02441f385d2 0x1e603c87a907ea 0x9620180250ff1 0xe52101c42f0e09) (w 0x9c433943f581e6 0x5b42dd450585fe 0x1b0417c800e8a27 0xe44296c3af0a53))))))) (q (q (q (q (q (q (w 0x231433b4535877a 0x19fc13887510876 0xd0c19985b48a6f 0x5a42cf453b873a) (w 0x154613585bb00ca 0x15462a8853b0639 0x13e22aac72b0f55 0x193a27cc69f10ce)) (q (w 0x2622aec679085e 0x102c1a5846903a2 0x1a74175881d0616 0x2c2018043008a) (w 0x13a41db81388abf 0x33408e41398936 0x2261088088819b 0x17f2108c3b30b69))) (q (q (w 0x4e433a880d02ba 0x19dc22086708ac7 0x193c1bf82f305d2 0x1e42220c56304d6) (w 0xd2c2da830b05de 0xdbc1b88043038e 0x98c08c8441091e 0x2413581390cea)) (q (w 0x20c426744418ac6 0x1a022b1c05d06ba 0x14a41ca456b8ea6 0xdbc1de879b07d2) (w 0x157413886730212 0x1a04338826d0c3a 0x15b60ac85ba8213 0x17f22b9c42f0cf1)))) (q (q (q (w 0x19c2084c1090ada 0x14de34084970a6e 0x19cc0f281170881 0x19c4084855d0a6e) (w 0x14142a888148213 0x1a0413584250cf2 0xc6a08bc6710212 0x19dc17383af0a52)) (q (w 0x5bc2cf811700ca 0x18741de82ab0cea 0x45e33881090d02 0x16ea220c2ab0d01) (w 0x6fc24b87510716 0x5e433c84410cea 0x98433581170ce6 0x15ac34186810212))) (q (q (w 0x9ac28941098f9e 0x41c0808182822f 0x45c084417983c6 0x42415586748213) (w 0xf2422841098d02 0xe4c1d28494822f 0x1252051c09f0146 0xdfc1d0811f0152)) (q (w 0x28e201836f0146 0x205417f853b0629 0xf4439082e7116a 0x47e1d582108153) (w 0x2220c1c00b0145 0x100c34e408986a2 0xe2e1e8821185ce 0x20ba1d2c2b5098d))))) (q (q (q (q (w 0x1d42220c8a305ce 0x21ec2644451888e 0x38e15c80e30932 0x42433f80a903d1) (w 0x14a418a40a98962 0x213a0f4c3bd05ce 0xae623c847d05fe 0x38a23cc05d10d1)) (q (w 0x13444040e3879a 0x131e1848394879b 0xf943cd809f05b9 0x4ac35e44c98142) (w 0x136e25484da8257 0x174a282c20f08f9 0x6e229bc66704d6 0x7240e584210626))) (q (q (w 0x161c25b453b8806 0x9ec0f682ba896f 0x171405c85e883db 0xaee181869484f7) (w 0x95a12ac2550f81 0x83e0db8389041e 0xdcc24a87cb0f0d 0x76c00b8403045e)) (q (w 0x32c12a438983aa 0x100c1b982850712 0xa16065824484ab 0x77c0cd840b03ee) (w 0x5c1178403036e 0x136428241b784aa 0x27c0528257092a 0x107c210834b045e)))) (q (q (q (w 0x91204fc403036e 0x2960cd840b03ee 0x212c3dd84a70031 0x40c055830b092a) (w 0x2940ef8891041e 0x108420f834b013e 0x4400b8255036e 0x9e200bc22f0806)) (q (w 0x1fbc16d409f8f5e 0xb740ce80ab881a 0x100c20f841d0376 0x4a0dbc09f002e) (w 0x1032055c0ab033a 0x12540cd80a506f6 0x95c39984d9057e 0x6ec2108045041e))) (q (q (w 0x5c11784030156 0x2aa04fc1b7013e 0x5e0068403002e 0x5c052c3090d29) (w 0x1f1a00bc403013e 0x35c018409f86ea 0x115c195847c81af 0x11c406f8014833b)) (q (w 0x6de325840881bf 0x6da0fbc8630d99 0x20840dc420f88ce 0x8be201864b036e) (w 0xc0c172831910d9 0x1dc212ac4030eb6 0x15bc39e85790a9e 0x1cac149849f10be)))))) (q (q (q (q (q (w 0xaa40cf42798ae2 0x3140698012857f 0xb7416d831a818b 0xb6e19d869c81a7) (w 0x7fe12581ff0499 0x92e1d583b30b81 0x4aa18cc127029d 0xddc1fa412b846e)) (q (w 0x6b63e981ac846f 0x141a1a4c3050691 0x3435343758686 0xc3e457830e86f7) (w 0x17421c4c4030919 0x111433343f5912a 0x129e2158704891b 0x4a129c44b04a5))) (q (q (w 0x10a4373444b801e 0x214c18a45058dca 0x11d60e382fb08ea 0x1eaa283c26b0b95) (w 0xa6c3a54551893e 0x10d621a86c48abb 0x35a16dc40305b5 0x19c206bc06d05d2)) (q (w 0xf740c9456b84d2 0x6061d581808adb 0x53a2bdc4250d1d 0xd64092813d03da) (w 0x1646336866686b3 0x17ca2ccc3eb1131 0x3322cfc15f076e 0xedc002405d80ba)))) (q (q (q (w 0x174a066c3f70936 0x20fa066c0cd0b3e 0x123438a459f8616 0x1e2246c26504d2) (w 0xedc2ef407987e6 0x4e609c85bb02be 0x114a027c303009d 0xcd420844538792)) (q (w 0xb943ba83150396 0xdbc264882a8397 0x16d601185308823 0x20fa09cc13911ad) (w 0x11422dbc6530eb6 0x114609c85bb092e 0x16ec3a8843b0ec9 0xafa2e7c4970272))) (q (q (w 0x21b434e81f5066a 0x100c2e782bf8372 0x19dc13581090962 0x4e42dd87510876) (w 0x11443388573092e 0x125c09c85bb0ea2 0x12ba09cc1850213 0x19fa0c2c40305ce)) (q (w 0x19fa228c10910ee 0x13d2257c109116a 0xf2406744f58562 0xf4645783d0819f) (w 0x1142289c5130ce9 0x144c084867f07a2 0x19fc45a81390ce2 0xcac26d41398212))))) (q (q (q (q (w 0x2a6054868087a3 0xe2c09c8361114d 0x12c4084867f0e42 0x47a054c4af0152) (w 0x42433f872105f6 0x19fc45a80a90272 0xd3418640a98212 0x47e21b86d68213)) (q (w 0x9ba09cc4a909b9 0x149a137c11d00c2 0x142c05f85db0562 0x840c585190a2e) (w 0x4fc07a87e08317 0x16fc03c8524827f 0x49c094812503be 0x4fc31b814902a2))) (q (q (w 0x149203cc07500e6 0x16fa082c0ff020a 0x16fa094c3b107e6 0x1492186c3d907c6) (w 0x16fa1a6c1070202 0x52a1c5c3ef07d2 0x1d41c58137069a 0x1a3a1a6c07b00da)) (q (w 0x11462e483d988a6 0x21409f81050dfa 0x1bec2df86e50296 0xf041d883b7026e) (w 0x1b5c03d806d00ea 0x5b42e44085869a 0x1ec036820500f2 0x1e141ec40798dca)))) (q (q (w 0x134045803b0b92 0x22c03c80948117 0x1b5c03d83c10df6 0x1b9409486fd069a) (w 0x16fc1a1834f061a 0x1e604280750762 0x172409f87951055 0x1a3c1e086fb08a6)) (w 0x1e429280ff06e6 0x4a418686fd0dca 0x1d41a686d7010a 0x7980da))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1491011),(2,9482761497892474789984),(3,6936816843471500443858233213370372),(6,163),(7,119860593524869),(9,9798992004),(10,119860593524871),(11,127008962437301),(12,119860593524883),(13,702641815212294172),(14,10604478561),(18,1121527164602982526),(20,936830645841281160),(21,92369446510632),(22,17047003262),(26,13909236889828251287559),(27,122060489285782),(31,792725353370058887),(33,8523413684433464918167),(36,59847953106111429574983815),(37,9482761497892609032345),(39,1040445876621942919),(45,936859236566179973),(46,905309847033135237),(53,123709756727446),(56,125354795368545),(60,564553554285513307335121018980),(64,6862963503626974257287),(65,8301967165713808564359),(67,131401304367238),(68,131402243891334),(76,8781690634856698331304),(78,10604380185),(79,1139534965237276850),(80,14899929286),(81,69823915677937120580886660),(82,1040455773166428295),(83,7181353014),(84,1474612),(85,8449626698791435518086),(86,127008962584740),(87,1013428127752904905),(88,8449514108251398111364),(96,8264848494286016135264),(97,125907571515539),(98,10268876934),(102,138555177050236),(103,4686036011202611175479),(105,7416320781044350500996),(107,60755200895666459170111621),(110,1441221703773904944),(111,77077839584555615481380999),(113,4686017983607143129113),(115,8707894651362471116941),(117,9372085527155850346583),(119,1040455773166289031),(126,68727597400115),(127,100615985537171),(130,68915523942523503203352676),(132,126457260597391),(139,38388006895679900456771609),(141,1031438677367398553),(143,125358687854678),(144,38388006738039069622050836),(145,1148544913740849359),(149,968376734893375635),(151,175933739221052),(152,208915598770229),(154,51177813408810595619684113652467777542),(156,1153061707239350462),(159,8412431454075081490532),(161,77075699505508196780597405),(178,8228180212511533465736),(184,1040449724912705683),(185,1335320),(186,125908511432725),(187,1135033015347060932),(188,8523395679379462021252),(189,100067639189659),(190,123709488029855),(192,123708884189256),(193,8523427206779433664659),(194,1135034115060146377),(196,589386673847065438610858651662851745628200),(197,421967749281364223386256700565464404918293),(201,122060220809351),(206,9372081034555299414190),(207,810742502202318980),(208,14429757573),(211,563016477431971876),(213,1396172513025081391),(214,572025879065452597),(215,15503769763),(219,1062975421309206734),(220,127008962543780),(222,819750800968704134),(224,130868507639794965915516969),(225,127007083225174),(227,1121527164602957921),(229,1031437028100194473),(231,311992928758686608703401328670),(233,1144041314113405126),(235,981897982156251301),(236,6936754980772325261457),(238,76170591758966841065111705),(239,102266259734690),(241,8523395679379461947524),(242,127008023060630),(243,1878069767647412269),(244,76473007681313984501850274),(246,105016045478050),(247,6198822165229935296552),(249,115462211051653),(251,16644636840),(255,767611684168060962188527058950),(257,138553901154345),(259,7674620246167789863048),(260,252559716987521837670137520149),(261,9150598490336890331256),(263,8449626719135353905325),(264,1135034115059974345),(266,8707894651362471149736),(271,16913375373),(274,1441220604396478512),(277,1387177408666705956),(278,8818584112558756847766),(279,571997517196726894896272965764),(283,118210788794515),(284,837769598330101906),(293,136354543026296),(297,1711466822836895851),(298,1040457421762928775),(311,74960116241681894742327441),(312,1139537711398584407),(313,118211594543254),(314,69820152100728444130148407),(315,74960817226978738568347796),(316,1697926886896156725),(317,7895909108658213396501),(318,66526292500535),(320,1013429776953188487),(321,1040449725181534344),(322,846776247694688403),(326,1008859096713429016),(328,1139533857469997109),(330,1396214294936739878),(332,14020912673430744506413),(334,851279847053607069),(335,1139514621721690274),(336,9482747975546707083364),(337,229256563998780),(338,11437553313092724842521),(339,138551150149788),(340,936859236566245509),(341,16980582625),(348,9372022475663905243337),(349,1040455772226904199),(350,860288145685758111),(351,5111739217637712799111837010690201),(352,1148522919883980959),(353,981897982155915292),(354,1040445876621869191),(356,139649252048997),(357,139650796011678),(358,1013428127752511641),(361,77077544328550300773507217),(362,10604380257),(363,10604445793),(364,125907571474579),(365,1135037413729280196),(366,896305396087570564),(367,950348591616016516),(368,8449613206687204286623),(378,981897982155882520),(379,69820152100722944894230553),(389,963883583378350214),(391,9335083943272935399577),(396,8191210155471250104462),(400,122407650373614628820762655),(402,1135033015347019977),(404,932341889620869256),(406,120410952949910),(407,65894242622850078675615876),(408,8449626722434090123464),(414,17114800353),(415,125357748822163),(419,139653278580839),(420,1040455773166649551),(428,549698878387688027940367483020),(438,1117015865172369504),(442,14430118095),(445,9445881505701604614294),(450,140202431144134),(451,139653278580809),(452,9187519006130461589670),(453,8412719718539650654308),(454,14094540948),(455,127008962560166),(461,1040449725517078678),(466,1720444884832075831),(467,1396185707164639254),(468,1148555910400819431),(470,123708883837075),(476,1148555357825917087),(477,1148544913002610895),(485,1860039978256883743),(486,7674561691126296838279),(487,1396163716932083743),(488,1153061707776245979),(489,9445881505701805940886),(498,14899929223),(506,1013393487498772504),(514,15436906723),(519,11437553330685045284889),(520,8412715214939754872964),(522,38388006882169101574660118),(523,619042261483807790925434208406),(524,123155772080153),(525,123158724870185),(536,8523427204579471048872),(537,1697925787183579189),(538,1008916274606768169),(542,1040442027995627655),(543,1026943868463743017),(544,1135033013870600340),(549,981897982155833478),(552,564555669647308095268017938519),(553,4686035998007800291353),(554,11363649245956488470569),(555,1144052860663316666),(562,1139536614974136489),(564,138554371571884),(567,1720444884831682607),(570,628948804112657879697423106145),(572,7785431311701242953865),(573,9482639860569623068808),(574,139654017433774),(579,1013420430231478408),(580,716156463324659847),(582,138550613057660),(590,125359358738473),(594,109961364316184),(595,138553901154425),(601,131406069620886),(603,237502901207100),(605,1031448573240713380),(608,1148557009912176828),(610,125354929758238),(611,1040449725516660871),(612,999917325649092740),(615,7674552683927042113669),(616,13825712261),(619,1040455223410835663),(632,1033125767164584837124),(633,13154820243),(634,14352044305545041469484),(635,1787965337157812228),(636,6641530497904686121015),(637,1823994134176776196),(638,1135033015347019909),(639,110514207260805),(640,109962438311960),(641,3547445),(642,1035953273653952553),(643,1121522762394681368),(646,702645662562713628),(647,3547417),(648,563016477566214180),(650,14315123785353289572356),(654,252559716987521837668862312452),(655,1067465825119142024),(656,1040455223679312073),(657,756685010740740136),(658,1026900988382969956),(660,8043748802220925706402),(661,1819512527466643500),(662,9335020887380594319522),(664,14430011540),(665,3121461),(666,9335052418625903861922),(667,1135044003616849944),(668,14610298737421724516418),(669,1040457421494231177),(671,3137847),(672,1040457422434017446),(673,1400689311288770615),(674,3547447),(675,1143994578694602878),(676,1148548762098712766),(679,3547457),(680,208915733127269),(681,1031448573240516772),(682,229256563998821),(683,118210788761747),(684,3449175),(685,591805162583386717836973244550),(686,11363757328498918924313),(687,5111739217637270090757169476722821),(688,3514721),(689,62569327638966539927036037),(690,684627416702812184),(691,1008886589873487968),(692,1860053722890649650),(693,1121506268646277172),(694,1148541614467727495),(698,1400689311490039870),(701,125356540223542),(702,125357748715641),(704,1387141674270367780),(705,125908041670792),(708,3137845),(709,118210789040275),(712,756672915240050728),(714,1400688211777126460),(716,9408825870374541697174),(717,9150490359409638965264),(719,571996610354788228586070671494),(721,64987400661665223802036359),(722,14430027926),(730,118210654445701),(731,571996610354788228586070671497),(735,1026940575633997924),(736,1117012568181407864),(749,1396163717401862163),(753,1139536614974202029),(754,175926021685289),(763,125908511432852),(768,1396163716931960851),(779,138551887888505),(781,68727665008700),(783,4685743240939995267094),(785,1071983720276877513),(786,139103254085657),(787,7895945109968381460552),(788,51177306242105847302383458256748167174),(790,1008926177124515936),(792,1035911483957256216),(796,923348437818704008),(798,945868635180155013),(800,1040455773166313607),(803,11437373172956055117849),(805,125908712800453),(811,15436677288),(817,1711436585125765173),(822,16979533911),(823,125356540370998),(830,262474118076930293647676858374),(834,130857387704455),(835,15302459513),(846,1135033015347019972),(847,98966516506685),(848,8523395679382683246727),(849,1135032463845720185),(854,1720444885033345086),(855,138003139313814),(856,140202162249881),(857,8412697195593711812805),(858,68009825913684786888851607),(859,136354744303736),(860,1116972980930379896),(863,8523413693780588937384),(885,1819512527802261548),(891,981897982156128310),(896,1135026966690889852),(903,13909236889828251312135),(905,981897982156013608),(909,139104864895004),(910,4686035996356855111709),(911,14093884498192558907423),(913,1117002666804568105),(914,1040445326866129032),(915,3383639),(916,3383607),(917,3416445),(918,1139523969114095670),(919,77077249176143169047486504),(921,139654017376430),(922,1540282755446104086),(923,1396149973036736534),(924,11437792057201571323935),(926,3383679),(927,38388007008281438160666684),(928,6936791010669057171596),(929,262473513614020486333089488900),(930,435612606965043339685143058709363996901382),(931,756690507694317608),(932,115462211281029),(936,84120693014568),(937,17114833145),(938,140752589553759),(941,127008760733831),(942,1720444884831944759),(943,6494042131301458346120),(947,896315842521899142),(948,7933005284632488460420),(949,3088693),(950,1387164214124494893),(951,138553499181212),(953,84116263829544),(955,3416373),(957,968389382095757447),(958,125354527105048),(959,3448953),(960,1153061707440586911),(961,1711436586065633340),(964,76170776127303093832450181),(965,169882936098876),(966,208915733127228),(967,124259512500402),(969,4686035977664687652902),(970,905307647808536721),(971,9150301217023463555192),(973,14899929238),(974,16644866089),(977,1396185707164614694),(979,9150598493085333971064),(982,707149264204210309),(983,15369576611),(984,124809201172684),(985,125354526449688),(986,86871619936280),(987,115461875736729),(988,109961363660824),(989,1139536614974398665),(990,1396149973036736550),(991,136900539498520),(993,9408956492908697215096),(994,1396185707164639270),(1002,15302459560),(1003,118210654806169),(1004,15302459433),(1005,137454121574547),(1006,1396163716931960863),(1007,100066833014838),(1009,1148536116573946015),(1010,117661167321174),(1011,1396146124611698710),(1012,139099495530524),(1013,109963377418294),(1014,109961766314014),(1015,125909249327237),(1016,139654890201312),(1017,138554371514557),(1019,7674638263315883761806),(1021,9298190461722317652132),(1022,127008760971375),(1023,1711436586065240109),(1024,1873531533537984534),(1025,7674777890300112208007),(1026,109963377033257),(1027,1148536116574019785),(1029,1144034165945630846),(1032,1711437685778587708),(1033,114362699284613),(1034,127008492937417),(1037,1071983720075550921),(1038,108312969494662),(1039,8486466154740724072582),(1041,68916704534140921744228452),(1043,968389382095954055),(1044,1040449725382860936),(1045,1026936177184374916),(1046,77077839584549018143350918),(1049,8523395679381877997718),(1050,837766848812695697),(1051,126459138850857),(1053,118210990350469),(1054,968389382498754719),(1055,8523413684433464918150),(1056,8265069197059324772488),(1057,114362699792517),(1060,15436677241),(1061,139654890217658),(1065,139654017458350),(1066,14499618258134516482092),(1067,1026920227554115624),(1068,136354743648329),(1069,9150490368207477612664),(1070,1148554810150936802),(1072,15302197369),(1073,13423149177),(1077,129757876101284),(1078,129757876101316),(1079,1040457421293019271),(1080,1121527164602982497),(1081,1040449725382860996),(1082,125359358943328),(1084,15436415097),(1086,544969643463712790),(1087,1126026915805282482),(1090,1071983718800367782),(1092,15436906617),(1093,1040457422433755271),(1094,810742502202318983),(1095,8707894651362471190696),(1099,1148544913740783817),(1101,10470228065),(1102,1148554809681158351),(1103,136354877866057),(1104,9372022460269601341576),(1105,125908175888532),(1106,14093884498192760496183),(1108,1387141674270367764),(1109,940927525594490895379229745202),(1110,15436677161),(1112,125354795540508),(1115,1035913686403563617),(1116,125354794885148),(1117,109962437894184),(1118,65894242622850079749456006),(1119,8191286718314182787217),(1120,125355601100824),(1121,1139547610292175049),(1123,136352864600105),(1124,139104864895001),(1125,139102046715944),(1127,139103522553953),(1128,123157516566553),(1129,109963377582134),(1130,9445881505703953678511),(1132,127008962322565),(1135,126454038732824),(1137,126454307168284),(1138,92369580261405),(1139,114362699776135),(1142,123158725075040)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2735175,get4 s2735175 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2735175 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x21616083f3029d 0x114c36b812b1045 0xaf409f868f0b92 0x49c31b83190296) (w 0x20ac1b985248117 0x172408e8795009a 0xaf40a3868f08a6 0x41422840958c6e)) (q (w 0x1b5c04a8149027e 0x21437e808b0716 0xf041db86fb0dca 0x18dc03c81df024e) (w 0x16fc03e806d00e6 0x1d609d80750762 0x1f41df83b10b7d 0xccc1a185be80f3))) (q (q (w 0x4f40f6839d0126 0x1e40a580c90c6e 0xeb203cc12500ea 0x5b4372408586be) (w 0x17241ac8093010a 0x1e409f8145028e 0x53a03cc0750c6e 0x1b941d6807d07c6)) (q (w 0x49409f85c902da 0xefc2df408580f2 0x52403e814d073a 0x1e603c8085024a) (w 0x131a042c66d0d85 0x9a4054408b81f6 0x25607880128127 0x41606c80c90025)))) (q (q (q (w 0x1e6a094c49f0e7d 0x14fc38f412b8202 0x840034137854a 0x4ee0f28888800f) (w 0x3f209ec2590151 0x4a07ec55d0536 0x1dac07e413f846a 0x40c00940fd8932)) (q (w 0x12342e941038216 0x51e33686d88217 0x16820a4c66d0da9 0xe240e4816908f6) (w 0x7443df849b09da 0x64420581f1043e 0x23420f6c40308ca 0x1efc0f68205867a))) (q (q (w 0x100c3fd81b883db 0x81610287be84b3 0x81424d83ab09d9 0xaf41d986f6857b) (w 0xd2c102849b09da 0x100c0e2841f071e 0xaf619d81b6840b 0x190400980a30dee)) (q (w 0xd2c10282710d16 0x100c0e2838f083e 0x2364133826b0c42 0x102c25f8258838b) (w 0x7b424d8403038a 0x7b60cf8258838b 0x81617382db10d9 0x81434481c50fbd))))) (q (q (q (q (w 0xc2402184c684b3 0x1eec23a872c85b7 0x1a343a9840305ce 0x201424d825909d2) (w 0x8520e2c1c50ca2 0x21b212cc47d03a2 0x100c27e82f30676 0x100c3ed8013061b)) (q (w 0x100c0e384cd069b 0xd661fb849b09da 0x16e41ac82bb0f71 0x100c130826302da) (w 0xe26234821486b3 0x8521c5c2610fc9 0xd2423e81d1097e 0x5c130849b06de))) (q (q (w 0x9c41c543ad8806 0xeb21c5c01706b2 0x98c461838b0ea6 0x7141ac8403038e) (w 0x8d41bb887e838f 0xd6620180a5103a 0x126c1a684cd09d9 0x67a15dc4030576)) (q (w 0x21b40dc81f50342 0xbcc08141a1802e 0x1ac27643778342 0xbc4007406b813e) (w 0x944035864a813f 0x107c1bb81a10936 0x100c20e830510ba 0x1abc266873280d7)))) (q (q (q (w 0x102c10a835903a2 0x94624d80170806 0xcb4178c1590c11 0x1cca196c5c70c5a) (w 0xcf41c481d303a2 0x94419c832d09d2 0xddc035849b0966 0x5c20182630342)) (q (w 0xd32035c1c5038e 0x754399819d10de 0x13a41c4819d83a2 0x68624d80170806) (w 0x74e36a827109d9 0x8520d0c3390341 0x74c27481a1033a 0x5c131849b0806))) (q (q (w 0x196c15d841a833b 0x126c0ce875309ce 0x7d4186819e833b 0x6860dc801710da) (w 0x74e13884e90da9 0xe240ea84570699 0x100c18583230656 0x6ec0d082e7002e)) (q (w 0x67420f841d10ba 0x98c24d81d30342 0x1bba00bc0170806 0x1ac00b419d819a) (w 0x21fa00bc1c5038e 0x5a035c4ad073e 0x16f200bc1c504c2 0x5b42de41a184d6)))))) (q (q (q (q (q (w 0x6ee130868d04d6 0xbec1d983ab0ded 0x16840328367063a 0x68413081bb02d2) (w 0x98434787eb04c2 0x10ec32841a1802e 0x6ee00b868f0342 0x6ec21d82630b71)) (q (w 0x98c0dd41c58342 0x71600b81c50b92 0x17720e3c33d0cd1 0x57c45c41d382be) (w 0x7140d0801703a6 0xaac06641c5876e 0x9460b685b8842b 0xaee0dd82630342))) (q (q (w 0x5c15d816d0f65 0x196a0ddc1bb04c6 0x5c0d082bb893a 0x16a00bc1bb038a) (w 0x13e027856705d2 0x228202dc2670151 0xe3c41f820d0076 0x6862018017048e)) (q (w 0x202a0ddc1690b5d 0xc741a181c5873a 0x83617f88150506 0x155c1a7838d0389) (w 0x17c0e485470846 0xdbc17f820d00aa 0x58c2fa41c5902a 0x1942d784ed076e)))) (q (q (q (w 0x9ac0e286e304e2 0x202a106c49b04ce 0xbec27683b30756 0x71437182710936) (w 0x13b2141c26b04ce 0x126c141831d07fa 0x9ac0e286e304e2 0x1bf4164820d04ce)) (q (w 0xa120e2c02d015a 0xe1c369420d8466 0x5a42ea4271838a 0x8e404882690b5e) (w 0x91c41f80110eb6 0x2440dd4283802e 0xa0c13581c90baa 0x212c1c7835110fe))) (q (q (w 0x7c4429873308fa 0x87c23481d103aa 0x100c012840b097e 0xcdc1bc802d04e2) (w 0x6e41c341bb8936 0x714369802d0376 0x6ee1d484e0805b 0x6ea0e2c4d11055)) (q (w 0x22a20ddc47107e6 0x6240c541d18526 0x410d82cf0432 0xbd210cc545048e) (w 0x89415683bf0376 0x59c44d82190762 0x8f42e681bf0826 0x15142a787390b66))))) (q (q (q (q (w 0x8a4281823f0476 0x5c016816d0526 0x6dc1d8889a8377 0x116c2e48403113a) (w 0x4c40b6802d08b2 0x99c05481bb0b0e 0x4d409441bb8986 0xa4c07680e90a06)) (q (w 0x2a420a85930452 0x413382b5114a 0xf240df8017048e 0x622074c1bb005a) (w 0x3b4003412983fa 0x15641d3823d047e 0x164c2c785450a06 0x1e452815d0e3a))) (q (q (w 0x5e209ac3c11135 0x13443da817987e2 0x59c1b783bb0b62 0x5cc2e2849b09da) (w 0x3a4135813507ee 0x9ac0df81350a6e 0x107c23583a481d3 0x1e4c2bf81a30e7a)) (q (w 0xe9a09ac49f0f1a 0x10042a285690706 0x4d427c85870afe 0x127c11483b70f1a) (w 0xbd20c4c0a90526 0xdbc26b838d0756 0x48405981890b8a 0x6740168293056a)))) (q (q (q (w 0x171c24d84e909ce 0x9ac13380a901d2 0x8427d40e9802e 0x8fc3b686eb01da) (w 0x1ef41268601047a 0x91c00085450a06 0x14cc09840ed8452 0x132c29f83a68263)) (q (w 0xe441ca83c501c2 0x68c4194189856a 0x6ee1d387c501c2 0x23020dfc0fb0025) (w 0x8143dc41fd81d2 0x3a42dc82ab03fa 0xad401641fd8b8e 0x10ec2fd4219802e))) (q (q (w 0x344244421b8c16 0x21a138c5b70b3e 0x5e40a880090f5a 0x174058428381f2) (w 0x157c19982a880bb 0x46407880d305d6 0x100c13880c100ba 0x18b202ec017048e)) (q (w 0x17412a80f50b32 0x14269828304e2 0x1b94201889d004a 0x130c123823b0876) (w 0x138c30480170cb6 0xacc24d8093000b 0x5c1568219067a 0x1760fe817301d2))))))) (q (q (q (q (q (q (w 0xf3c36a84310835 0x14112854b0e52 0x943a984d5033a 0x9a405482bb0936) (w 0x5c32d8247043a 0x1740fe81730986 0x12c43f8400581d2 0x8a40e04025800a)) (q (w 0x9a414880a88163 0x3841d380928183 0x18b4231886c8233 0xc1401b81e3013e) (w 0x9a405481bb0232 0x1ff42654037802e 0x9a4075409f8346 0xf1404f87c48233))) (q (q (w 0x1b5413480370152 0x1ca401684030232 0x874168854b0e7a 0xde00b865b0182) (w 0xdc37284550125 0x304168854d0eee 0x67432d821d002e 0x5cc0748005004a)) (q (w 0xb2002c05d03fa 0x6fc0f14025867a 0x127c05884b6806f 0xa4c3c6409f8526) (w 0x67413480a90183 0x8f423782088233 0x140c39e83a70f8a 0x4642c3857f0a8a)))) (q (q (q (w 0x8a41498121013e 0x104c24f82690152 0x67400b82470002 0x7f402e80050556) (w 0xafa002c005004a 0xb9c02ec40304d2 0x4660ea8238813f 0x167c13484671119)) (q (w 0x227443681b90d3a 0x6ee00b82470806 0xde01b80f303c5 0x2820dfc4d3061a) (w 0x14020e0c30507de 0x756258820501d2 0x7120f1c2fb05a5 0x1244249885d08e2))) (q (q (w 0x16e40ea87b2838b 0x1e400941d581d2 0x7f60f8888e80f3 0x18c1348097040e) (w 0x91c20188710ab6 0x18e00280e9002e 0x1e4267807d09a1 0x18c00281670bda)) (q (w 0x39a031c1d5079a 0x1e62018269043e 0x1d403840e781d2 0x14258806301ce) (w 0x46406f406383aa 0x126c27681ed00e3 0x3a400b824704d2 0x14438840307ee))))) (q (q (q (q (w 0x9a40cf40758022 0x1d6258807481bf 0x100c10780e901bd 0x6e206fc3270646) (w 0x156c03a80df0976 0x7540748017048e 0x37e00288710806 0x54a073c75b0589)) (q (w 0xb409683eb09aa 0x1cf417288a503ae 0x8f40fa852f10da 0xb740bf819f01e2) (w 0x20fc04380ad05f6 0x2a4114829301ce 0x91c06f849b04d2 0x7540b980e9002e))) (q (q (w 0x21e00288710806 0x242ad82eb0551 0x91c2018871010e 0x75400280e9002e) (w 0x91c2ad885c810f 0x5bc00240df802e 0x18c04385a901e3 0x16fc1ae87d880c7)) (q (w 0x59c2f683b1077e 0x197407885a9000a 0xcc2043c06301d2 0x100c4388345013e) (w 0xfdc0748063010e 0x18e0ea84b1000a 0xc0c1c7803f1081 0xb5201fc4030eb6)))) (q (q (q (w 0x22418883130122 0xe240fe803f107e 0x13b444e805d05ca 0x91c24d807904d2) (w 0x12c41fb80e9002e 0x14438840303aa 0xc9c074822e807f 0x2403a82690646)) (q (w 0x5c123803f0ab6 0x21c420181d501d2 0x574305403f800a 0xfe0028063007e) (w 0x12c404f80e90fca 0xfc36b80e903aa 0x17606a80a8807f 0xefc1d881e30e25))) (q (q (w 0x59c0b7850d0b3a 0x13b400280e9092e 0x12c400283f70936 0xfc074843b1176) (w 0x5742fd406383aa 0x14031843b00eb 0x13b201fc03f01d2 0xbfc24d848f0fc6)) (q (w 0x3a400b82470d7e 0xfc258800507ee 0x1fc4358803e80c7 0x1e600284b107ee) (w 0x10ec30584310fd9 0x17ec01f8017048e 0x1ee201fc07901d2 0xfc2dc85b300c6)))))) (q (q (q (q (q (w 0xfe002815d01d2 0x18e01f87530df5 0x21c424d8753037d 0x18e0b9800500c6) (w 0x7b4176801100e1 0x27c18681bb01be 0x5c12382690ea6 0x14438840301d2)) (q (w 0x44150849a8023 0x46261803f00c6 0x1304118806b05e9 0x9b42f1829f03be) (w 0x100c438889d08e6 0x91c00885c90ba6 0x5cc00280e9002e 0xb9c3dc4011807e))) (q (q (w 0x126a031c0e90b72 0x174c031886d097e 0x8b2031c5c9007e 0x1814035c4030086) (w 0x91c0ae84470d8e 0xd2c002801701d2 0x5c123806a80e3 0x1d4074865d0696)) (q (w 0x1ae00280e900e2 0x3a403588710fa9 0x3a43ea406b800a 0x12fc19d81dc80e3) (w 0xfdc32581b706de 0x18c24d8403000a 0x8ba03cc07100d6 0x167c004801504d2)))) (q (q (q (w 0x3a400b824700f2 0x1c4201806b00c6 0x100c134825880d7 0x1e6461870080e3) (w 0xd2c03c87bb09d9 0x100c438849b0342 0xfc00283f701d2 0x1bec467800480f3)) (q (w 0x1ac03c8087807e 0x12fc038406b8022 0x21c4035832b0022 0x18c24d80e9000a) (w 0x4424d84ed010e 0x17a2008c00507ee 0x10ec00840638782 0x1ac1e0802a80d7))) (q (q (w 0x199a002c0e9000a 0xfc07480050876 0xb1c0a740058022 0xa740ec401180f6) (w 0x31c09280110286 0xecc1d580148023 0x4c1d58018807f 0x2a43a483b3007e)) (q (w 0x17b414b85e4807f 0x153c39585510cba 0x6f2035c5930b1a 0x1c6211835300fe) (w 0x127c15a806b0749 0xedc038846b00d7 0x5c123806907f6 0x126c13380050222))))) (q (q (q (q (w 0xb41558205019a 0xbec1ad831d067a 0x11ac1db806a80d3 0xc74034803b0846) (w 0x1d2401f835b05f6 0xb41558205019a 0x2a41338017067a 0xd6c14088bc8077)) (q (w 0xbec007403f86c2 0x39c16f883f0766 0x123c1b88373007e 0x5c123800d0076) (w 0xcba01dc0a904ce 0x3416e403f801e 0x1ae0b6800480d3 0x99c32d82e70939))) (q (q (w 0x1d1c333407189e6 0x1c6035807080f3 0xefc027835d0c59 0x5a42f585a70762) (w 0x14038806b02be 0x74a01dc03b0152 0x1413383b70fb2 0x21fc0ed884a809f)) (q (w 0x4c2ad82330132 0x1c62018017048e 0x1403b82070139 0x27203fc4030eb6) (w 0x66c20581f9011e 0xd44021822d00fe 0x1c4342875b060e 0x1a741bc864b09ae)))) (q (q (q (w 0xff40278403061a 0x1400b824709ce 0xedc1d983ab04ce 0x112a021c49b076a) (w 0x57c2f3404f802a 0x1fe002844700e3 0x1fc043c16d0cb5 0xec13380050086)) (q (w 0x2274325407f8152 0x100c24d869d09da 0xbc40ae821a8113 0xbc122829d0772) (w 0x122c247882b06fe 0x13b40e2847110ba 0x36c13380050936 0x22419f804f001a))) (q (q (w 0x1fc1e083b1077e 0xbe01d80a90086 0x2a201dc019009d 0x5401f404381b6) (w 0xebc1de803a802b 0x126c2748624807f 0x12027c00500d6 0xe1401d407f82be)) (q (w 0x6c418e834510a6 0x188c2a081cb0a76 0x5c12382ff0862 0x100c02783248113) (w 0xb9428f886c811f 0x91c136853b011e 0x8ec0028111002e 0xbc4002408f805e)))))))) (q (q (q (q (q (q (q (w 0x157429984b88123 0x1b942f5869f08b6 0x8ec1d8816d033a 0x1400b802f0452) (w 0x26600c808f009e 0x24204ec3710f1d 0xe74002816d029a 0x2740bd823904fe)) (q (w 0xc0c0878069001e 0x5c123809905fe 0x14088802f0476 0x72427f80d2801f) (w 0x3c0d78421036a 0x5c123809904da 0xbc11d80050222 0x3c44b84ec801f))) (q (q (w 0x14f2007c04f0936 0x68c305824d0aaa 0xb4211849f026e 0x8a41dd883d069e) (w 0x3840028017005e 0xbfc1c883c50736 0x116c098855c80d3 0x8a40b686e50bd6)) (q (w 0x2460028017005e 0x23c00787b10762 0x1ac0b485a6801f 0x11c421181c90e4a) (w 0x444123826d09da 0x1400b802f0476 0x3c17d849b009e 0x3c0b6819c801f)))) (q (q (q (w 0x672007c04f000a 0x276027809980d6 0x27e171833310e5 0x3c04783bf0121) (w 0x150c1d3400f813a 0x1cac408408f893e 0xecc220853d0bda 0x4842f480b3081e)) (q (w 0xad40af8293076e 0x3c066833d005a 0x5c002802f009e 0xdbc034803a8123) (w 0x22402780cd013e 0x3e048800f0a42 0x1aca034c3610075 0x1ad41d583b30c96))) (q (q (w 0x3400780a10f36 0xea044c36f09ae 0x70408640918766 0x2c00484d104e6) (w 0x140888017048e 0xefc00c400986de 0xb0a005c0130146 0x2c00d80a3057a)) (q (w 0xdbc46c8349001a 0xb200cc88b0806 0xf7c1ee85d7026e 0x1400b8089078a) (w 0x13c0ce83b7005e 0x1d742c488a88037 0x104441583c50166 0x3c00b836f0012))))) (q (q (q (q (w 0xb424f802f0526 0x226027819d0c66 0x224004817905e1 0x1400d86330bd6) (w 0x6416d800a8037 0x5c123836f0012 0x18cc00d889d0806 0x4d401640098bd6)) (q (w 0x5c11482930012 0x100c017804f033a 0xa4c09a40098036 0x8a419e802d0806) (w 0x6c0048017005e 0x1fc027806b033a 0x1fc1db85e88013 0x1ac36a400b8012))) (q (q (w 0x1b12004c0090016 0x2e002800f02da 0x103c047847f0b29 0x127c07282930c3e) (w 0x1400b802f001f 0x1b9400cc0250012 0xefc01d401b80d6 0x1fe2f580258762)) (q (w 0x3c016889d067a 0x5c035801b02be 0x160028009005e 0x12004c3d70075) (w 0xedc2f340058872 0x1400c800a801f 0x672002c04f0132 0x6b43df400b876a)))) (q (q (q (w 0x1428382670152 0x1752005c3f70016 0x2e19e800b04d6 0x17b200bc1690b41) (w 0x71c32d4019884a 0xb615784f48037 0xbe22084250cb9 0x13dc31484610a71)) (q (w 0x128405b80bd006a 0x186c45484b90906 0x140c114829b03ce 0x13e2b8872b0af2) (w 0x13c1ab83c707f1 0x1ae1df85dc809f 0x22fa044c3f30e5d 0x17dc430408f87e6))) (q (q (w 0x21840c288788133 0xbe42d1409d8cca 0x27604e81f68147 0xe3431e85570a45) (w 0xe431c40b786de 0x1c4c2d282e3016e 0x196a05ec36f100e 0x16e418b80e30502)) (q (w 0x3ec01c85fb0ca2 0x1c4a063c77b104e 0x148c05b802302ca 0xe442988557018e) (w 0x262011c5a506de 0xe441ce802306fa 0x2f2011c66906de 0xaa011c023070a)))))) (q (q (q (q (q (w 0x59c035409981a2 0x26604c825080d7 0x2a205bc25d0151 0xbc32f40bd8466) (w 0x195c04c806b000a 0x3ec0f2402f800a 0x31e0cc80a88133 0x2a2066c18d0151)) (q (w 0x1d0405440d5848a 0x32e06580a881b7 0x2a206fc2650151 0x65405440e984b6) (w 0x4360cd80a881e3 0x2a2087c23b054d 0x1edc0544119853a 0x4b63eb80a88243))) (q (q (w 0x2a2098c7490151 0x20ec054413590ae 0x53e3b380a8826f 0x3aa0a1c1430151) (w 0x8ec13b40eb8476 0x59611d84f882a7 0x94a0b9c4f30151 0x2ac05441798476)) (q (w 0x5ee24680a88157 0x2a206bc0d70151 0x8ec137410b8216 0x63610680a8830b) (w 0x1962008c0110151 0x84436b40a9885e 0x65621584370db2 0x15dc2278561009d)))) (q (q (q (w 0x91c00084990c36 0x58c2d640018536 0x6660b185a8809f 0x228a034c35b00d1) (w 0xf40a780ab091e 0xf60b98315063e 0x2222055c36f100d 0x2bc01d414f8826)) (q (w 0x2be1d983ab06de 0x1b7c00280a90db1 0x1452054c6df04d6 0x109436c419b805a) (w 0x116c3a1419f800a 0x186c0f384b90946 0x34445141a18e56 0x1ebc23c8582835f))) (q (q (w 0xccc1e141b78186 0xcd41a080148373 0x123c17384090636 0x30c3d7847906e2) (w 0x200c01d4015836e 0xb9c1d583b30502 0x7cc061801300a6 0xe740dc41b7802a)) (q (w 0x28c1cb8317007e 0x28e02980fb0602 0x734046819100ed 0x52c1658287106a) (w 0x1244277810f07a2 0x1a741ce83a30742 0x114023804106d6 0xc6c3b783330372))))) (q (q (q (q (w 0x21e412f830f0236 0x10f409087af092e 0x4c0db80a300a6 0x540d781f30186) (w 0x55c308404785ce 0x126c03bc6ed0be2 0x28c02580768147 0xec1ce83a30296)) (q (w 0xd040228041007e 0x7cc0618013036e 0x541998047035e 0x30c00980530636) (w 0xc7c173801503e6 0xb9c061801300a6 0x161200ac01503e6 0x2f424a40418efe))) (q (q (w 0x11e1f98548808b 0x57c37683b70be1 0x54025c5d102da 0x1de06482d880a7) (w 0x17dc09b80cb0025 0xeac034803c8147 0xea061c2e70f5e 0xac32d40c986ba)) (q (w 0x43e1fb802b8266 0x27208dc0af10c5 0x46c32c866d092e 0x16e208dc087013b) (w 0x196a090c11b0ee6 0x196a0a5c09d02de 0x2352035c09d00d6 0xb1c035803b0112)))) (q (q (q (w 0x43c2ee84ef0762 0x33c33483cb0bf6 0x12642b781210b22 0x19b404e84970cb6) (w 0x133c1e6852280d7 0x941fc807d06aa 0x50c08c807301b6 0x18640a5859d00d6)) (q (w 0x33c33485770ac2 0x43c2ee85fb0b22 0x15bc1e5811b0b72 0x27432d81210932) (w 0x3540d1829480d7 0xd0415681eb0092 0x1341e6808f011a 0x13603e852303de))) (q (q (w 0x15c06380d710c5 0x15140088073009a 0x46c2dc805d0af2 0x19a40a1806b078a) (w 0xf2c2fd8591019e 0x46409084990ade 0x196c08785dd0c32 0x5bc2ce8025013a)) (q (w 0x27432d810f0bba 0x7bc23b84d08023 0x4416383d309be 0x33c334849709de) (w 0x43c2ee85fb0b22 0xf2c08d85b90cda 0x196c09084990ade 0x4603583c5013a))))))) (q (q (q (q (q (q (w 0xdec156812f0fed 0x1f426781ef011e 0x1341ae8862809b 0x16e42a7803b0112) (w 0x16742c882930bba 0x4424c8579077e 0x177427783b10236 0x5bc336809d092e)) (q (w 0x302026c09d0cb6 0x4402bc5710e56 0x13433485910932 0x43c04e865b00ea) (w 0x1d2008c09d0cb6 0x196404e865b0d62 0x21c2dc404d8022 0x30404e8669009a))) (q (q (w 0xbcc098857c809b 0xdbc07d80f30a46 0x9cc0088659025a 0x1741c683b10e26) (w 0x134008865906de 0x19a435888e4809b 0x1342ee80790f1a 0x94400886590962)) (q (w 0x106020809d0cb6 0x199c46582f90045 0x4432c88630082 0x16e41db81d28023) (w 0x19440d687508047 0x1994002865f04c6 0xfdc00d80230022 0x199410a80110cca)))) (q (q (q (w 0x1fa4015801b8022 0x199400d865b005e 0x7842c040118022 0x1ef401987368037) (w 0xae21785ca8047 0x2152017c0230cf9 0x7fc39b851b0562 0xe11480030136)) (q (w 0x1262019c0eb113d 0xae440d404184f2 0xad413c404d8692 0x107c416842080d7) (w 0x1e6078801080eb 0x1b92043c1c301a5 0x11143764089802a 0x1460288010811f))) (q (q (w 0x4204dc42d0bcd 0x1c1a005c00b0876 0x5c4043409d885a 0x4a43de40878702) (w 0xfa431640c18a8a 0xef429640c787de 0x35e01084f081a7 0x1c0a06dc87d0046)) (q (w 0x171a075c42d0886 0x1742078c89b0832 0x17a2079c5f102be 0x98400840fb8cda) (w 0x1bc405786d2821f 0x46e336868a8233 0x4861f383ed0075 0x5e2063c3df018d))))) (q (q (q (q (w 0x3401b4129889e 0x4be3d781e8806f 0x42098c26b0021 0x63c008414b8446) (w 0x336066801082af 0x420b8c2210021 0x194008406180c2 0x19e033801080cb)) (q (w 0x4202cc0590021 0x97c008405580aa 0x4f609e801082f3 0x420c7c1b10021) (w 0x6cc00841a3836a 0x6460c88010835f 0x420cbc1970021 0x724008405f80be))) (q (q (w 0x37e06f80108363 0x4202dc05b0021 0x1e42064011839a 0x6d6033831a8367) (w 0x69c24c84850865 0x15e02b84988377 0x2ec08a801f0481 0x52c02c8096803f)) (q (w 0xc84295405980de 0x89c06a40bb839e 0x45633685d281ab 0x4a0dec3ab0075) (w 0xae41a280e71086 0x39e17f86230806 0x4a04ac0f50129 0x132202fc05f00aa)))) (q (q (q (w 0x10b437340d981b2 0x140dfc6c501eb 0x109437341c18dda 0x21d437641c3800a) (w 0x100c0cb87ee838b 0xc0401c85a4838f 0x72617985308073 0x16d2096c2f30259)) (q (w 0x2040094027804e 0x5340a88125024e 0x1b9c21480888103 0x4c421a8131000a) (w 0xdb4044c0050dce 0x1ae0358498824b 0x52437781250d1a 0x49e04486ed0702))) (q (q (w 0x49c0a6c44901bd 0x22437680150d8a 0x49e04486ed10ea 0x37c0d280d50491) (w 0x334086843e81ab 0x1f740d280de819b 0x35406681430c12 0xac424c85790a8a)) (q (w 0x7ec09386f10c66 0x37a066c0890dda 0x3562a782d1042e 0x12642f58579052e) (w 0x3a434682b1019a 0x22437681490dde 0x91c14640cd8702 0x3542bc40e98222)))))) (q (q (q (q (q (w 0x3a434682b10932 0x1bb402e80cd0512 0x3043a2405d8112 0x8c16885db0356) (w 0x153c15882290162 0x23a058c5030a8a 0x494346408f8112 0x126414985790162)) (q (w 0x1bbc37486a500ba 0x22437683810292 0x73c0a0873480bb 0x1c9c2a782250176) (w 0x8ac0d385110ade 0x117424c85790a06 0x6ec24081bb08be 0x17409386e90d4a))) (q (q (w 0x1bb41c081490dde 0x5e434640b18112 0x74401081a08177 0xa4c02e86e90452) (w 0x23c05885030ae2 0x52437784990af2 0x2ec1c080890dda 0x1bb422280df011e)) (q (w 0x14282405d8112 0x23e21586e68113 0x11cc0ef81910aa5 0x4e426f84ab0076) (w 0x2c6201800d09ba 0x2ee1d583e30075 0x3061ff83ab00d1 0xecc06083e10011)))) (q (q (q (w 0x33602e86d48013 0xea06ac1290e19 0x15c2074c36506be 0x8a42a2818b03ce) (w 0x15e428181d10a22 0x3342e3410d8932 0x6d41758086824b 0x15040d182ff00ce)) (q (w 0x1cc0a58096824f 0x36c0168508812f 0x12642bc8545017e 0xe0c380030042) (w 0x198c241870f0cf9 0x116c14c878301da 0x15c439585790a06 0x69c0cd82930932))) (q (q (w 0x5c410940218452 0x11cc0c782c700f6 0xef40908534805b 0xc5a03dc00d06de) (w 0x6e43b4801300aa 0x3409b8173004a 0x238a05fc03b05c6 0x36e25380fd004a)) (q (w 0x222406d801511bd 0x36e424807b0156 0x1da425484050089 0x36c09b80bf0146) (w 0x2ac03d81930722 0x341b78849015e 0x1cdc0708392808b 0xab41b785790a8a))))) (q (q (q (q (w 0xfc27780b10932 0x234c34384030246 0x1ee0228815092e 0x71c01d81830025) (w 0x15b426b86870766 0x11440a836f00f6 0xc2409f407b801a 0x6bc081839904ae)) (q (w 0x136411a84168163 0x2c4052841f0026 0x1a1c0e384030206 0x20541b7807b035e) (w 0x68c077407b808a 0x12a443f80bd0026 0x100c091840d0c96 0x1ec34381c700f2))) (q (q (w 0x11141b78045102a 0xfc41df801c808b 0x1141f683e70076 0xec04f808e803b) (w 0x7436283ed07ce 0x7602283dd0886 0x113c22683a5014d 0x1cc1608080808b)) (q (w 0x170a03dc00d00da 0xfbc1704081885a 0x16f40ac85fe814b 0x5c43af40a7821e) (w 0x2fe21788368163 0x4a06dc42f0dcd 0x3b61b786a1038e 0x92077c78b1151)))) (q (q (q (w 0x1344009407d80fa 0xdbc07f8827107a 0x40e1fe831e81fb 0x14a2090c00d03bd) (w 0x340a14123801a 0x4fe00682c08273 0x34a01ec00d0079 0x3406c40d3801a)) (q (w 0x1bb40b385f0801b 0xb340aa861081b3 0x17c406c804b06de 0x5060ae861081b3) (w 0x25c194833306d1 0x9203dc14b00f6 0x12c1b780f904e6 0x3e6376814101b2))) (q (q (w 0x36607c83b701b1 0x172a07cc4390de5 0xf042f74143885a 0x140b681428293) (w 0x10b407c414381b2 0x340e4856481f3 0xb5c1f8812b07ca 0x22b2006c3f701e2)) (q (w 0x5b42e14171800a 0xaac07a41438286 0x5ce0a180d9000a 0x3bc15181131001) (w 0xa4c114849f056a 0x72204ec005013a 0xff408480270052 0x2841f28013002e))))))))) (q (q (q (q (q (q (q (w 0x27405383df0256 0x1424d810f09da 0x5e0ce800501f2 0x1cf42d982b70d59) (w 0x1e342de857f02fa 0x171c2ea8293035a 0x67400280170b96 0x5c19e81c0802f)) (q (w 0x5e06c814302e6 0x1b440d6810f0d11 0x1b4c00286c90556 0x36400b86c5067a) (w 0xf6c04840178286 0x144568016804f 0x1094372401781b2 0x5c09880d88053))) (q (q (w 0x28200bc0d902e2 0xfc09781230686 0x522048c3bd075e 0x1404ec5cb02be) (w 0x34c0c440a181b2 0x29e00b846d06de 0x28400b8091068d 0x3643f880a1014e)) (q (w 0x1a44048857a8143 0x5c06c8005021e 0x28606c80a10fe2 0x282053c065090d) (w 0x92050c017015e 0x28419e80f10156 0x80a050c0d9002e 0xdd447340ab800a)))) (q (q (q (w 0xaa069c025020a 0x34c2fb402b800a 0x1405f40d385ce 0x24405784ec81df) (w 0x10bc37940918936 0x1404880be81f3 0x24606c80170142 0x22205fc0af0b8d)) (q (w 0x34c0784089815e 0x5b404440d3867a 0x1ecc006808981a6 0x24404480bf0112) (w 0x3606c80170142 0x4c200bc017002a 0x10bc00286f30876 0x36400680170262))) (q (q (w 0xecc3d380c0801b 0x1bb41db80f2802f 0x1c540b3871a8113 0x24414980068123) (w 0x12c0888229056a 0x3436f87170792 0x12c2238178800f 0x24636780070d2e)) (q (w 0x3fc068885b0239 0x12c0b385f101ee 0x50404880070d2e 0xc41778368800f) (w 0x16403781570652 0x2c409040318296 0x5443cb803100da 0x1f406880610632))))) (q (q (q (q (w 0x2340a2807a8063 0x16609f80730296 0x18440b780310b59 0xfdc0b385f102ba) (w 0x16b403080590096 0x17c40ae861102de 0x12c1fb800702ce 0xc41df87c28063)) (q (w 0x17c4003815d0c22 0x1e367844702ce 0x17043cb82e90ac5 0x3441df83b102a6) (w 0x5742d685f10c22 0x1c025816f02ce 0x1be421d804b02f2 0x1d52003c00700a6))) (q (q (w 0x58c2d6816501d2 0x17c41d583b50e2a 0x13aa018c0070dda 0x1b7c36780310066) (w 0xc638b8007001a 0x184400b83b509d5 0x1c37685f102aa 0x13a00bc6970062)) (q (w 0x18441d587810416 0xc600386ed02aa 0x1e5c17981970f11 0x1840274033823a) (w 0x92c04180c50066 0x139402581550c22 0x1bb400b85f10062 0x1e5a018c6b7000e)))) (q (q (q (w 0x20c06281531026 0x19c004824b07fa 0x17c40aa86110062 0x12c00380170dda) (w 0x2600386ed076e 0x2200bc4711109 0x111c004c04b02f2 0x6dc37c40318d9e)) (q (w 0x1bb4004804b0876 0x17ba003c031000e 0x20445b40098136 0x1c002800902c2) (w 0xc60038005037e 0x1c00281670011 0xce21781308013 0xc4054800900b9))) (q (q (w 0xcc3644009801a 0x543794031800a 0x10ec21780338b96 0x16c400a80188097) (w 0x5b400380050bde 0x3c2004c00902ce 0x260068009019a 0x171200cc007042a)) (q (w 0x4c42e5404f8152 0x1862168059800a 0x57c0038005115a 0x170c0b8813080db) (w 0x1b60af800700da 0x1be34781ad0df9 0x6dc2de81ad07e9 0x57c005803300de)))))) (q (q (q (q (q (w 0x1c0048005067a 0x1c087801900da 0x140af80328017 0x1c036842f0876) (w 0x6b42fa400b8016 0x17bc087833d0bc2 0x2400c8007000a 0x2c2f7842f0016)) (q (w 0x170a004c007000a 0xbf4012400b8262 0x1dc02f831b103e 0x3d200cc00505ce) (w 0x1b14003800502da 0x64014402582da 0x340b686e7004a 0x960038009000a))) (q (q (w 0x940b6800501b5 0x1840054025800e 0x1722005c025000e 0x16400c84250262) (w 0x24012800d0016 0x14456800b800e 0x12c005400d800e 0x940038005001a)) (q (w 0x110c003c009076e 0x2e0a387048013 0x17ba006c0fb0be5 0x57c2f6401982be) (w 0x12d422c801910d6 0x90c242817f0f06 0x1b6200cc293047e 0x1b82012c707003a)))) (q (q (q (w 0x1852014c719003a 0x1bc2019c607003a 0x1bba025c6d5003a 0x46c34c40598cda) (w 0xa3c00d80dc80bf 0xad401787c48037 0x14840348828805f 0x20541de80c680c3)) (q (w 0x1bba036c0af0c12 0x274382406f815e 0xfa404f803a80e7 0x1b1203bc81507de) (w 0x1b203dc6d1076a 0x12642bc8545054a 0x162c073406d800e 0x74057868d10ea))) (q (q (w 0x1ec003806d05fe 0x1cc0b6807b00de 0x56c019406d8012 0x1c00e86d300ee) (w 0x1b400380250012 0x941da86f0804b 0x1c00e806d0052 0x1b840af8062804b)) (q (w 0xedc02c4025804a 0xe040af800d02da 0x11c40234029800e 0xa40124033912e) (w 0xa62228006804b 0x1a023c3630191 0x5d437240598856 0x16401240638d8a))))) (q (q (q (q (w 0x1b600e8118804b 0x2ea037c413094d 0x1b4a039c0c10766 0xea03dc6c3003a) (w 0x1b52019c0330762 0x1de373860900ee 0x178203ec3b70bdd 0x10dc0034081876e)) (q (w 0x2462758072811b 0x12c403683b30329 0x1c025800900f6 0xea025c16d004a) (w 0x15c003403b85c6 0x6bc00b81bc80af 0xecc1db85f50bde 0x6200bc00f0102))) (q (q (w 0x140c00b81330172 0x12642b8872b0af2 0x78c03f4017800e 0x182437885a702be) (w 0x15c00b86e70d8a 0x1c215815902d2 0x1ffc2418034802f 0x1cac09480210a3a)) (q (w 0x1c13e82290ae2 0x7c05a842b0562 0x191c07281d10fce 0x143c2a280170452) (w 0x1c24c85790a06 0x5e012816d0012 0x3c05783b704f5 0x6605c80170012)))) (q (q (q (w 0x18c0ac842700ed 0x2400c86c50daa 0x6600b816d000e 0x125c05780910c0d) (w 0x56400784c30962 0x2400b815f000e 0x3f4346401f804a 0x140c0ac81d10c12)) (q (w 0x12640af85790bd6 0x2400f86c50daa 0x5c012816d000e 0x111400b804b0032) (w 0x100c0264017800e 0x23402c85c90b96 0x741b780090b86 0x6600b85c5000e))) (q (q (w 0x5c2e184b10409 0x1c00b877d0012 0x454003801711be 0x5e00380170032) (w 0x71c01b83d5004d 0x1b5c03380608033 0x10dc00b868710ea 0x54361401f800e)) (q (w 0x7c00b80070886 0x49c00c86c48043 0x1c221801f0042 0x544244019802e) (w 0x10dc3798017003f 0x1a00cc019000e 0xba4081402180d6 0x9e3378006804b))))))) (q (q (q (q (q (q (w 0x68c18180490331 0x9404a811d018a 0x10dc1db80731162 0x5c003868700ce) (w 0x5541db88b0804b 0x1c21b80250c16 0xd60d88074804b 0x5c00c802500b9)) (q (w 0x5c00a88d2804b 0x8430b4037800e 0x1c3368179006e 0x5c00c8025002a) (w 0xde46980068043 0x34406280830301 0x47402880348093 0xd604a86d30092))) (q (q (w 0xd43028155001d 0x5420183810012 0x1740128021038e 0x2224007c019002e) (w 0x5e400b4021800e 0xedc0b185ee804b 0xbcc04a81850b56 0x744455860d0166)) (q (w 0x943488229079e 0x15c42a285030e56 0xa4c01084990af2 0x1c007800b092e) (w 0x5c00c805d0702 0x6608f8006801f 0x2640da82e9010d 0xda010c06705fe)))) (q (q (q (w 0x540134025804a 0x5c0bc8017004a 0x444000810c804b 0x185c013c007002e) (w 0x1cac06a8025080e 0x104c00784990ae2 0x9a01ac0070cda 0x144400081d10006)) (q (w 0x140c2a280170222 0x1c00784990af2 0x35401a86a30003 0x126433685710e56) (w 0xe01280070826 0x1c001800900f5 0x8f406b823e8007 0x32004c0170222))) (q (q (w 0x1e6c37080070782 0xbc10084cb078a 0x8c02280090516 0x1cf40b3801b0f46) (w 0x3842a785450a06 0x126443e85790ade 0x1c1148413001e 0x1040018025056a)) (q (w 0x9400182b5000e 0x3c00182b504ea 0xe01280070826 0xc01080150031) (w 0x59c0074009802e 0x38443e400d8826 0x34401982ad02a6 0x184c00685f3077e))))) (q (q (q (q (w 0xf2c06a80010e32 0x19b42b8856f0e56 0x3c24b80090932 0x9412380070826) (w 0x22000c003002e 0x9400082b504ea 0x6209800f000e 0x2222001c0071092)) (q (w 0x5c00180150002 0x37c000c029000e 0xc1411b80128007 0xfc00f80078116) (w 0x41b7812d02f6 0x3600080928013 0x1c0c00180150e45 0xdbc01f812d000e))) (q (q (w 0x5ec0048001001a 0x53404240078002 0x4003801502f6 0x1b3c2238002800f) (w 0x1c0008093002a 0x32c07384a6800f 0x4370801d0bee 0x2b430b40098c2e)) (q (w 0xe0403c806f0016 0x2622280010012 0x2e0d1875b0021 0x28c18080550635) (w 0x1294007c00105ce 0x1c004866d0b8a 0x63425e887e8023 0x103405280ed017a)))) (q (q (q (w 0x1814424840310d6 0xdbc03c86c501c6 0x4007866d00f6 0x110c0088009076a) (w 0x5e000813c8023 0x3e007801111a6 0x1e4203842b0c4d 0x4004866d001e)) (q (w 0x16a004c4450886 0xe418d400f8002 0x417380a30602 0x1c46485d08023) (w 0x16c004c0090e2a 0x2ac00440198002 0xac007401b8032 0x16aa003c009000e))) (q (q (w 0xf41d7804702d6 0x1421786c905ce 0xaac00280db0002 0x240038019088e) (w 0x2b425240078036 0xc2e8842b0b96 0x30a004c00100f2 0x1fcc20640198002)) (q (w 0x1e400384b110d6 0x1114001401b8002 0x7400a88c6803b 0x1114004401d8006) (w 0x5b4004c01d0ba2 0x1e4056808e803b 0x7600e88ed0002 0x110c00c83b700e1)))))) (q (q (q (q (q (w 0x1ae2004c009003a 0x11a40c681f10016 0x71c00d81b30672 0x12c4075840310d6) (w 0x14c3678079000e 0x1114004c0010012 0x17bc1db86e68017 0x1b3c22380088037)) (q (w 0x3a004c00b00a6 0x2e004801102e2 0x10bc008c00f0011 0x1400586d9003b) (w 0x24c2e5400b8012 0x40048005003a 0x6a42ba824e803f 0x1f2010c00701ca))) (q (q (w 0x84011c6e702be 0x1c08b8009000a 0x44005801f056a 0x228c021889a803f) (w 0xb9c01e8177091e 0x400384b1002a 0x440048005115a 0x125c2b583f4800f)) (q (w 0x49400c84470002 0x2c1c08009000e 0x5b4003c01f0022 0x1400e80070046) (w 0x10bc34840078012 0x240028011000e 0x1c05b8008800f 0x33c08a40078002)))) (q (q (q (w 0x2e00081348013 0x4e2008c001026d 0x408540158002 0x170c01886ce8003) (w 0x4c00886868033 0x4e00384c48023 0x1c34380070275 0x41c0808010803b)) (q (w 0x1c0ae801d0026 0x4e00185d08023 0x440b680070f3a 0x7608f86de8023) (w 0x1c0e280070022 0x7e00386868023 0x1722010c00f0021 0x14006816d0c62))) (q (q (w 0x141400380210022 0x1c0108011000a 0x19b406780008023 0x1742000c0070df2) (w 0x1a5a004c0030012 0x24008402180be 0x440b680010876 0x400b80208003)) (q (w 0x1e72000c0110702 0x22000c001000e 0x6000801108a6 0x2600380030b91) (w 0x1a5a005c0070015 0x40058437002e 0x1722000c0070f3a 0x2008c007001a))))) (q (q (q (q (w 0x10ec0084017801e 0x60b680170002 0x3e2008c4250b95 0x443a4017800e) (w 0x70c3764021800e 0x1c00086e50042 0x13a010c0af0003 0x405786d7086e)) (q (w 0x216400c4023800e 0x660118007003e 0x442e4400d801a 0x1c00c8005001a) (w 0x1c0108686801b 0xc740b4859a8023 0x1b3c17f852100d2 0x421284390e06))) (q (q (w 0x1c00886f9001a 0x3c006c0070f3a 0x4421d80168023 0x74006c00d000a) (w 0x3436b819f000e 0xbdc004400d800e 0x10ac00684370de6 0x19bc2228007056a)) (q (w 0x91c0054009800e 0x2622284370012 0x2437c800501f1 0x2437c800f000e) (w 0x3c0094005800e 0x2006c0090017 0x2400780f3076e 0x1421d800d0222)))) (q (q (q (w 0x1c0a786f88003 0xc2ea4005884a 0x5b437840098002 0x57c00085f5076e) (w 0x25c00a40018012 0x260328047005a 0xe00380030ef9 0x169a006c16d0035)) (q (w 0x17ac0b483b10012 0xeac01d400985e2 0x165c0328725014e 0x5b400483b702d2) (w 0x4002815f001a 0x600386870006 0x2240b680038016 0x3c00080030222))) (q (w 0x4077879c8003 0xe 0x0 0x0) (w 0x0 0x0 0x0 0x0))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H4_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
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
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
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
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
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
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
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
  intro h16 h28 h32 h44 h52 h56 h58 h59 h64 h92 h106 h108 h110 h120 h122 h123
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u46 := (R u110 Z2329 110)
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2735175 := ⟨⟨⟨⟨⟨(R u1 Z7 1),(R u21 Z1142 21),Z2488,Z3967⟩,⟨Z343,(R u85 Z1487 85),(R u56 (R u52 Z2872 52) 56),Z4048⟩,⟨Z551,Z1800,Z3337,Z4149⟩,⟨Z894,Z2170,Z3874,Z894⟩⟩,⟨⟨(R u1 Z43 1),Z1214,(R (R Z2644 u116 116) u123 123),Z3986⟩,⟨(R u65 Z437 65),Z1543,(R u57 Z3111 57),Z4083⟩,⟨Z621,(R u37 (R Z1888 u5 5) 37),Z3512,Z621⟩,⟨Z933,(R u110 (R u101 Z2310 101) 110),Z3902,Z933⟩⟩,⟨⟨(R u65 Z127 65),(R (R Z1312 u28 28) u58 58),(R u52 Z2663 52),Z4008⟩,⟨Z486,Z1595,(R Z3206 u122 122),Z4102⟩,⟨(R u16 Z730 16),(R u101 Z1985 101),Z3577,(R u16 Z730 16)⟩,⟨Z990,(R u110 (R u106 Z2374 106) 110),Z3927,Z990⟩⟩,⟨⟨Z184,(R u92 Z1429 92),Z2770,Z4028⟩,⟨Z512,(R u101 (R u65 Z1704 65) 101),(R Z3263 u123 123),Z4131⟩,⟨(R u16 Z790 16),Z2048,Z3762,(R u16 Z790 16)⟩,⟨(R u21 Z1077 21),Z2416,Z3945,(R u21 Z1077 21)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u85 Z1166 85),(R (R Z2588 u116 116) u122 122),Z3972⟩,⟨(R Z352 u69 69),Z1500,(R (R (R u57 Z2929 57) u58 58) u59 59),Z4053⟩,⟨Z557,Z1811,Z3412,Z4156⟩,⟨Z903,(R (R Z2194 u44 44) u59 59),Z3880,Z903⟩⟩,⟨⟨(R u65 Z66 65),(R u57 Z1239 57),(R u52 Z2651 52),Z3993⟩,⟨(R u65 Z446 65),(R Z1550 u96 96),(R u121 Z3143 121),Z4087⟩,⟨Z648,(R u101 Z1894 101),Z3522,Z648⟩,⟨Z945,(R u101 Z2320 101),Z3910,Z945⟩⟩,⟨⟨Z139,(R (R Z1363 u28 28) u59 59),(R u52 Z2667 52),Z4014⟩,⟨(R u106 Z492 106),(R Z1601 u96 96),(R (R Z3234 u59 59) u64 64),Z4107⟩,⟨(R Z771 u80 80),(R u101 Z1995 101),Z3610,(R Z771 u80 80)⟩,⟨(R u92 Z1023 92),Z2388,Z3932,(R u92 Z1023 92)⟩⟩,⟨⟨Z188,(R u92 Z1436 92),(R Z2803 u120 120),Z4033⟩,⟨Z528,(R u106 Z1753 106),Z3302,Z4135⟩,⟨(R u32 (R u16 Z794 16) 32),(R Z2058 u120 120),Z3833,(R u32 (R u16 Z794 16) 32)⟩,⟨Z1102,Z2421,Z3951,Z1102⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u85 Z1171 85),(R (R Z2593 u116 116) u122 122),Z3978⟩,⟨Z402,(R u32 Z1512 32),(R u121 Z2943 121),Z4058⟩,⟨Z565,Z1845,Z3447,Z4160⟩,⟨Z922,(R (R Z2217 u108 108) u123 123),Z3885,Z922⟩⟩,⟨⟨Z87,(R u121 Z1268 121),(R u52 Z2655 52),Z3999⟩,⟨Z455,(R u32 Z1558 32),Z3158,Z4091⟩,⟨(R Z669 u69 69),(R u101 Z1932 101),Z3564,(R Z669 u69 69)⟩,⟨Z969,(R u110 (R u106 Z2362 106) 110),Z3918,Z969⟩⟩,⟨⟨Z175,(R u92 Z1369 92),(R u101 (R u85 Z2736 85) 101),Z4018⟩,⟨(R u106 Z498 106),(R (R u32 (R Z1628 u28 28) 32) u64 64),Z3241,Z4112⟩,⟨(R Z775 u80 80),(R u101 Z2000 101),Z3620,(R Z775 u80 80)⟩,⟨(R u85 Z1060 85),Z2400,Z3937,(R u85 Z1060 85)⟩⟩,⟨⟨Z286,(R (R u92 Z1443 92) u96 96),Z2849,Z4038⟩,⟨Z539,Z1757,Z3317,Z4140⟩,⟨(R u21 (R u1 Z836 1) 21),(R u121 (R u106 Z2096 106) 121),Z3859,(R u21 (R u1 Z836 1) 21)⟩,⟨(R u85 Z1106 85),Z2427,Z3958,(R u85 Z1106 85)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u56 (R u32 Z1191 32) 56),Z2636,Z3982⟩,⟨Z406,Z1518,(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),Z4063⟩,⟨(R u92 Z599 92),(R Z1867 u116 116),Z3495,Z4167⟩,⟨Z926,(R Z2222 u123 123),Z3897,Z926⟩⟩,⟨⟨(R u65 Z116 65),Z1282,(R u56 (R u52 Z2659 52) 56),Z4003⟩,⟨Z471,Z1572,(R (R (R Z3184 u46 46) u58 58) u64 64),Z4098⟩,⟨(R u110 Z707 110),(R u101 Z1937 101),Z3570,(R u110 Z707 110)⟩,⟨Z981,(R u110 Z2370 110),Z3922,Z981⟩⟩,⟨⟨Z179,(R u92 Z1422 92),Z2753,Z4024⟩,⟨(R u106 Z503 106),(R u37 (R u1 Z1678 1) 37),Z3252,Z4126⟩,⟨(R u32 (R u16 Z783 16) 32),(R u56 Z2031 56),Z3719,(R u32 (R u16 Z783 16) 32)⟩,⟨(R u85 Z1065 85),Z2412,Z3941,(R u85 Z1065 85)⟩⟩,⟨⟨Z331,Z1470,(R Z2853 u120 120),Z4043⟩,⟨Z545,Z1796,Z3322,Z4145⟩,⟨(R u85 (R u65 Z868 65) 85),(R u110 (R u106 Z2148 106) 110),Z3864,(R u85 (R u65 Z868 65) 85)⟩,⟨(R u85 Z1112 85),(R (R (R Z2456 u44 44) u46 46) u64 64),Z3962,(R u85 Z1112 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u85 Z1156 85),(R u121 Z2516 121),Z3968⟩,⟨Z344,(R u85 Z1490 85),(R u57 Z2924 57),Z4049⟩,⟨Z554,Z1801,Z3339,Z4151⟩,⟨Z897,Z2183,Z3875,Z897⟩⟩,⟨⟨(R u65 Z63 65),Z1220,(R (R Z2645 u116 116) u123 123),Z3989⟩,⟨(R u65 Z440 65),Z1544,(R u57 Z3112 57),Z4084⟩,⟨(R Z644 u5 5),(R u101 Z1889 101),Z3517,(R Z644 u5 5)⟩,⟨Z936,(R u110 (R u101 Z2311 101) 110),Z3904,Z936⟩⟩,⟨⟨(R u65 Z128 65),(R (R Z1314 u28 28) u58 58),(R u56 (R u52 Z2664 52) 56),Z4011⟩,⟨Z488,Z1596,Z3211,Z4104⟩,⟨Z763,(R u101 Z1986 101),Z3578,Z763⟩,⟨(R Z1010 u28 28),(R u110 Z2379 110),Z3928,(R Z1010 u28 28)⟩⟩,⟨⟨Z185,(R u92 Z1430 92),Z2796,Z4029⟩,⟨Z518,(R u106 Z1749 106),Z3291,Z4132⟩,⟨(R u32 (R u16 Z791 16) 32),Z2050,Z3763,(R u32 (R u16 Z791 16) 32)⟩,⟨(R u21 Z1078 21),Z2417,Z3947,(R u21 Z1078 21)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u85 Z1167 85),(R (R Z2589 u116 116) u122 122),Z3973⟩,⟨Z391,(R u32 Z1501 32),(R u121 Z2939 121),Z4055⟩,⟨Z558,Z1813,Z3418,Z4157⟩,⟨Z906,(R (R Z2195 u44 44) u59 59),Z3881,Z906⟩⟩,⟨⟨(R u65 Z67 65),(R u57 Z1242 57),(R u56 (R u52 Z2652 52) 56),Z3994⟩,⟨(R u65 Z447 65),(R Z1552 u96 96),(R u121 Z3144 121),Z4088⟩,⟨Z656,(R u101 Z1895 101),Z3524,Z656⟩,⟨Z954,(R u110 (R u106 Z2356 106) 110),Z3911,Z954⟩⟩,⟨⟨Z141,(R (R Z1364 u28 28) u59 59),(R u37 (R u21 Z2710 21) 37),Z4015⟩,⟨(R u106 Z495 106),(R Z1602 u96 96),(R (R Z3236 u59 59) u64 64),Z4108⟩,⟨(R Z772 u80 80),(R u101 Z1996 101),Z3614,(R Z772 u80 80)⟩,⟨(R u92 Z1029 92),Z2389,Z3933,(R u92 Z1029 92)⟩⟩,⟨⟨Z264,(R u92 Z1440 92),Z2806,Z4034⟩,⟨Z531,Z1754,(R (R Z3312 u96 96) u120 120),Z4136⟩,⟨(R u16 Z795 16),(R Z2061 u120 120),Z3835,(R u16 Z795 16)⟩,⟨(R u85 Z1103 85),Z2424,Z3952,(R u85 Z1103 85)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1180,Z2594,Z3979⟩,⟨(R Z403 u80 80),(R u32 Z1513 32),(R u121 Z2944 121),Z4059⟩,⟨(R u16 Z566 16),Z1848,Z3456,Z4161⟩,⟨Z923,(R (R Z2219 u108 108) u123 123),Z3886,Z923⟩⟩,⟨⟨(R u1 Z102 1),(R u121 Z1271 121),(R u52 Z2656 52),Z4000⟩,⟨Z459,(R u32 Z1559 32),(R (R (R Z3179 u46 46) u58 58) u64 64),Z4092⟩,⟨Z671,(R u110 (R u101 Z1933 101) 110),Z3566,Z671⟩,⟨Z971,(R u110 (R u106 Z2366 106) 110),Z3919,Z971⟩⟩,⟨⟨Z176,(R u92 Z1373 92),(R u101 (R u85 Z2742 85) 101),Z4020⟩,⟨(R u106 Z500 106),Z1659,Z3245,Z4113⟩,⟨Z776,Z2009,Z3665,Z776⟩,⟨(R u85 Z1061 85),Z2401,Z3938,(R u85 Z1061 85)⟩⟩,⟨⟨Z287,(R (R u92 Z1445 92) u96 96),Z2850,Z4040⟩,⟨Z542,(R u106 Z1758 106),Z3318,Z4141⟩,⟨(R u21 (R u1 Z842 1) 21),(R u121 (R u106 Z2100 106) 121),Z3860,(R u21 (R u1 Z842 1) 21)⟩,⟨(R u85 Z1108 85),Z2428,Z3959,(R u85 Z1108 85)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u56 (R u32 Z1197 32) 56),Z2639,Z3983⟩,⟨(R u1 Z408 1),Z1519,(R (R (R (R Z3099 u108 108) u116 116) u122 122) u123 123),Z4064⟩,⟨(R u92 Z605 92),(R (R Z1868 u108 108) u116 116),Z3500,(R u92 Z605 92)⟩,⟨Z927,(R u37 Z2296 37),Z3898,Z927⟩⟩,⟨⟨(R u65 Z117 65),Z1288,(R u56 (R u52 Z2660 52) 56),Z4004⟩,⟨Z473,Z1579,(R u110 Z3187 110),Z4099⟩,⟨(R u110 Z715 110),(R u110 (R u101 Z1939 101) 110),Z3572,(R u110 Z715 110)⟩,⟨Z982,(R u110 Z2371 110),Z3923,Z982⟩⟩,⟨⟨Z180,(R u92 Z1423 92),(R u56 Z2764 56),Z4025⟩,⟨(R u106 Z504 106),(R u101 (R u65 Z1692 65) 101),(R Z3258 u123 123),Z4127⟩,⟨(R u16 Z784 16),Z2042,Z3722,(R u16 Z784 16)⟩,⟨(R u85 Z1066 85),Z2413,Z3942,(R u85 Z1066 85)⟩⟩,⟨⟨Z334,(R u85 Z1475 85),(R Z2855 u120 120),Z4044⟩,⟨Z547,Z1797,Z3325,Z4146⟩,⟨(R u85 (R u65 Z873 65) 85),(R u106 Z2152 106),Z3866,(R u85 (R u65 Z873 65) 85)⟩,⟨Z1129,(R u110 Z2464 110),Z3963,Z1129⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u85 Z1157 85),Z2537,Z3969⟩,⟨Z346,(R u85 Z1493 85),(R u57 Z2925 57),Z4051⟩,⟨Z555,Z1808,Z3341,Z4152⟩,⟨Z898,(R (R Z2191 u44 44) u59 59),Z3876,Z898⟩⟩,⟨⟨(R u65 Z64 65),(R (R Z1230 u96 96) u120 120),(R u56 (R u52 Z2648 52) 56),Z3991⟩,⟨(R u65 Z441 65),Z1545,(R u121 Z3132 121),Z4085⟩,⟨Z645,(R u101 Z1890 101),Z3519,Z645⟩,⟨Z941,(R u101 Z2316 101),Z3908,Z941⟩⟩,⟨⟨(R u65 Z129 65),(R Z1339 u122 122),(R u56 (R u52 Z2665 52) 56),Z4012⟩,⟨(R u106 Z489 106),Z1597,(R (R Z3232 u59 59) u64 64),Z4105⟩,⟨Z767,(R u101 Z1987 101),Z3579,Z767⟩,⟨(R u92 Z1017 92),Z2382,Z3930,(R u92 Z1017 92)⟩⟩,⟨⟨Z186,(R u92 Z1434 92),Z2797,Z4031⟩,⟨Z522,Z1750,Z3293,Z4133⟩,⟨(R u16 Z792 16),Z2052,Z3823,(R u16 Z792 16)⟩,⟨(R u21 Z1080 21),Z2418,Z3948,(R u21 Z1080 21)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u85 Z1168 85),(R (R Z2591 u116 116) u122 122),Z3974⟩,⟨(R Z400 u80 80),Z1507,(R u121 Z2940 121),Z4056⟩,⟨Z559,Z1814,Z3424,Z4158⟩,⟨Z920,(R Z2196 u59 59),Z3882,Z920⟩⟩,⟨⟨(R u65 Z69 65),(R u57 Z1251 57),(R u56 (R u52 Z2653 52) 56),Z3997⟩,⟨(R u65 Z449 65),Z1553,(R u121 Z3150 121),Z4089⟩,⟨Z657,(R u101 Z1898 101),Z3531,Z657⟩,⟨Z956,(R u110 Z2359 110),Z3915,Z956⟩⟩,⟨⟨Z172,(R (R Z1365 u28 28) u59 59),(R u37 (R u21 Z2716 21) 37),Z4016⟩,⟨Z496,(R Z1604 u96 96),Z3239,Z4109⟩,⟨(R Z773 u80 80),(R u101 Z1997 101),Z3615,(R Z773 u80 80)⟩,⟨(R Z1038 u116 116),Z2392,Z3934,(R Z1038 u116 116)⟩⟩,⟨⟨Z284,(R (R u92 Z1441 92) u96 96),(R u56 Z2811 56),Z4036⟩,⟨Z532,(R u106 Z1755 106),(R (R Z3314 u96 96) u120 120),Z4138⟩,⟨(R u32 (R u16 Z796 16) 32),(R u57 Z2080 57),Z3854,(R u32 (R u16 Z796 16) 32)⟩,⟨(R u85 Z1104 85),Z2425,Z3953,(R u85 Z1104 85)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1182,Z2613,Z3980⟩,⟨(R Z404 u80 80),(R u32 Z1515 32),(R (R (R u121 Z2945 121) u122 122) u123 123),Z4060⟩,⟨(R (R Z589 u28 28) u44 44),(R (R Z1865 u108 108) u116 116),Z3488,Z4165⟩,⟨Z924,(R (R Z2220 u108 108) u123 123),Z3895,Z924⟩⟩,⟨⟨(R u1 Z104 1),(R u121 Z1277 121),(R u52 Z2657 52),Z4001⟩,⟨Z462,(R u32 Z1560 32),(R (R Z3180 u58 58) u64 64),Z4093⟩,⟨(R Z696 u46 46),(R u101 Z1934 101),Z3568,(R Z696 u46 46)⟩,⟨Z972,(R u110 (R u106 Z2367 106) 110),Z3920,Z972⟩⟩,⟨⟨Z177,(R u92 Z1375 92),(R u101 (R u85 Z2745 85) 101),Z4021⟩,⟨(R u106 Z501 106),(R u37 (R u1 Z1672 1) 37),Z3246,Z4124⟩,⟨(R u32 (R u16 Z780 16) 32),Z2011,Z3668,(R u32 (R u16 Z780 16) 32)⟩,⟨(R u85 Z1062 85),Z2409,Z3939,(R u85 Z1062 85)⟩⟩,⟨⟨Z288,(R (R u92 Z1446 92) u96 96),Z2851,Z4041⟩,⟨Z543,Z1761,Z3319,Z4142⟩,⟨(R u21 (R u1 Z847 1) 21),(R u121 Z2102 121),Z3861,(R u21 (R u1 Z847 1) 21)⟩,⟨(R u85 Z1109 85),Z2429,Z3960,(R u85 Z1109 85)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u56 (R u32 Z1200 32) 56),(R (R Z2641 u116 116) u123 123),Z3984⟩,⟨Z429,Z1532,Z3105,Z4079⟩,⟨(R (R Z613 u80 80) u108 108),(R (R Z1869 u108 108) u116 116),Z3505,(R (R Z613 u80 80) u108 108)⟩,⟨Z929,(R u110 (R u101 Z2304 101) 110),Z3900,Z929⟩⟩,⟨⟨(R u65 Z118 65),(R (R Z1310 u28 28) u58 58),(R u52 Z2661 52),Z4006⟩,⟨Z476,Z1591,Z3193,Z4100⟩,⟨(R Z718 u80 80),(R u110 (R u101 Z1940 101) 110),Z3574,(R Z718 u80 80)⟩,⟨Z983,(R u110 (R u106 Z2372 106) 110),Z3924,Z983⟩⟩,⟨⟨Z182,(R u92 Z1424 92),(R u56 Z2767 56),Z4026⟩,⟨(R u106 Z505 106),(R u101 (R u65 Z1698 65) 101),(R Z3260 u123 123),Z4128⟩,⟨(R u32 (R u16 Z787 16) 32),Z2044,Z3724,(R u32 (R u16 Z787 16) 32)⟩,⟨(R u85 Z1068 85),Z2414,Z3943,(R u85 Z1068 85)⟩⟩,⟨⟨Z335,(R u85 Z1481 85),(R Z2856 u120 120),Z4045⟩,⟨Z548,Z1798,Z3331,Z4147⟩,⟨(R u85 (R u65 Z875 65) 85),(R u110 (R u106 Z2161 106) 110),Z3868,(R u85 (R u65 Z875 65) 85)⟩,⟨(R u21 Z1130 21),(R u110 Z2475 110),Z3964,(R u21 Z1130 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u85 Z1158 85),Z2541,Z3971⟩,⟨(R Z349 u69 69),Z1496,(R u57 Z2928 57),Z4052⟩,⟨Z556,Z1810,Z3408,Z4153⟩,⟨Z901,(R (R Z2193 u44 44) u59 59),Z3879,Z901⟩⟩,⟨⟨(R u65 Z65 65),Z1235,(R u52 Z2649 52),Z3992⟩,⟨(R u65 Z443 65),(R Z1549 u96 96),(R u121 Z3137 121),Z4086⟩,⟨Z647,(R u101 Z1891 101),Z3521,Z647⟩,⟨Z944,(R u101 Z2317 101),Z3909,Z944⟩⟩,⟨⟨(R u65 Z130 65),Z1341,(R u56 (R u52 Z2666 52) 56),Z4013⟩,⟨Z491,Z1599,(R (R Z3233 u59 59) u64 64),Z4106⟩,⟨Z769,(R u101 Z1988 101),Z3591,Z769⟩,⟨(R u92 Z1020 92),Z2387,Z3931,(R u92 Z1020 92)⟩⟩,⟨⟨Z187,(R u92 Z1435 92),Z2798,Z4032⟩,⟨Z524,(R u106 Z1752 106),Z3296,Z4134⟩,⟨(R u32 (R u16 Z793 16) 32),Z2055,Z3830,(R u32 (R u16 Z793 16) 32)⟩,⟨(R u21 Z1083 21),Z2420,Z3949,(R u21 Z1083 21)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u85 Z1170 85),(R Z2592 u122 122),Z3975⟩,⟨(R Z401 u80 80),(R u32 Z1511 32),(R u121 Z2942 121),Z4057⟩,⟨Z562,Z1817,Z3439,Z4159⟩,⟨Z921,Z2207,Z3883,Z921⟩⟩,⟨⟨(R u65 Z71 65),(R u121 Z1265 121),(R u56 (R u52 Z2654 52) 56),Z3998⟩,⟨(R u65 Z450 65),(R u32 Z1554 32),Z3155,Z4090⟩,⟨(R Z666 u69 69),(R u101 (R Z1904 u69 69) 101),Z3563,(R Z666 u69 69)⟩,⟨Z959,(R u110 (R u106 Z2361 106) 110),Z3917,Z959⟩⟩,⟨⟨Z174,(R (R Z1366 u28 28) u59 59),(R u37 (R u21 Z2720 21) 37),Z4017⟩,⟨Z497,(R u32 (R u16 Z1614 16) 32),Z3240,Z4111⟩,⟨(R Z774 u80 80),(R u101 Z1998 101),Z3619,(R Z774 u80 80)⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2395,Z3935,(R u21 (R Z1059 u5 5) 21)⟩⟩,⟨⟨Z285,(R (R u92 Z1442 92) u96 96),(R u56 Z2815 56),Z4037⟩,⟨Z533,(R u106 Z1756 106),(R (R Z3316 u96 96) u120 120),Z4139⟩,⟨(R u32 (R u16 Z797 16) 32),(R u121 (R u106 Z2093 106) 121),Z3858,(R u32 (R u16 Z797 16) 32)⟩,⟨(R u85 Z1105 85),Z2426,Z3954,(R u85 Z1105 85)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u32 Z1187 32),Z2632,Z3981⟩,⟨(R Z405 u80 80),(R u32 Z1516 32),Z3052,Z4062⟩,⟨(R u92 Z594 92),(R Z1866 u108 108),Z3491,Z4166⟩,⟨Z925,(R (R Z2221 u108 108) u123 123),Z3896,Z925⟩⟩,⟨⟨(R u65 Z115 65),(R u121 Z1280 121),(R u56 (R u52 Z2658 52) 56),Z4002⟩,⟨Z465,(R u32 Z1563 32),(R (R (R Z3181 u46 46) u58 58) u64 64),Z4097⟩,⟨(R u110 Z706 110),(R u110 (R u101 Z1936 101) 110),Z3569,(R u110 Z706 110)⟩,⟨Z980,(R u110 (R u106 Z2368 106) 110),Z3921,Z980⟩⟩,⟨⟨Z178,(R Z1393 u123 123),(R u101 (R u85 Z2746 85) 101),Z4022⟩,⟨Z502,(R u37 (R u1 Z1677 1) 37),Z3247,Z4125⟩,⟨(R u16 Z781 16),(R u56 Z2019 56),Z3716,(R u16 Z781 16)⟩,⟨(R u85 Z1064 85),Z2411,Z3940,(R u85 Z1064 85)⟩⟩,⟨⟨(R Z298 u69 69),(R u21 Z1467 21),Z2852,Z4042⟩,⟨Z544,Z1765,Z3321,Z4143⟩,⟨(R u85 (R u65 Z862 65) 85),(R u121 Z2106 121),Z3863,(R u85 (R u65 Z862 65) 85)⟩,⟨(R u85 Z1111 85),Z2435,Z3961,(R u85 Z1111 85)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u56 (R u32 Z1202 32) 56),(R (R Z2642 u116 116) u123 123),Z3985⟩,⟨(R u65 Z434 65),Z1533,(R u57 Z3106 57),Z4080⟩,⟨Z618,(R (R Z1870 u108 108) u116 116),Z3509,Z618⟩,⟨Z930,(R u110 (R u101 Z2307 101) 110),Z3901,Z930⟩⟩,⟨⟨(R u65 Z126 65),(R (R Z1311 u28 28) u58 58),(R u52 Z2662 52),Z4007⟩,⟨(R Z481 u42 42),Z1592,(R u110 Z3198 110),Z4101⟩,⟨Z724,(R u101 Z1941 101),Z3575,Z724⟩,⟨Z989,(R u110 (R u106 Z2373 106) 110),Z3926,Z989⟩⟩,⟨⟨Z183,(R u92 Z1428 92),(R u56 Z2768 56),Z4027⟩,⟨Z506,(R u101 (R u65 Z1703 65) 101),(R Z3262 u123 123),Z4130⟩,⟨(R u32 (R u16 Z789 16) 32),Z2046,Z3756,(R u32 (R u16 Z789 16) 32)⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2415,Z3944,(R u85 (R Z1075 u69 69) 85)⟩⟩,⟨⟨Z336,(R u85 Z1484 85),(R u56 Z2863 56),Z4047⟩,⟨Z550,Z1799,Z3333,Z4148⟩,⟨Z883,(R (R (R u106 Z2167 106) u108 108) u122 122),Z3873,Z883⟩,⟨(R u21 Z1140 21),(R (R Z2486 u80 80) u108 108),Z3965,(R u21 Z1140 21)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
