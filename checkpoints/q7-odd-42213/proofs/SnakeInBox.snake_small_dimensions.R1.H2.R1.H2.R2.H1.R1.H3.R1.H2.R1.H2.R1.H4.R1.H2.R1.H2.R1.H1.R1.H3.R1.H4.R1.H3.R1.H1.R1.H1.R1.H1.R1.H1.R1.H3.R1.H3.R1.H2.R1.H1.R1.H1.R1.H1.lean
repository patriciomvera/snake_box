import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1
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
private def s2753263 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 100065222246416) (lf 57349) (lf 57349)) (lf 15906218149) (lf 123159329751184) (lf 140754200232120)) (node (node (lf 13892968591) (lf 1835104) (lf 13892968591) (lf 13892968591)) (lf 34638307680295) (lf 6376087635) (lf 3162371)) (node (lf 103914654638235) (lf 139100905971869) (lf 15101321435) (lf 3375413)) (node (lf 56628540153895) (lf 5436383241) (lf 127008828350631) (lf 3293535))) (node (node (node (lf 11074117765) (lf 1277980) (lf 11074117765) (lf 11074117765)) (lf 16040452263) (lf 186923151433810) (lf 68727731888189)) (node (node (lf 12013723795) (lf 138555109113976) (lf 12013723795) (lf 12013723795)) (lf 855785096552530070) (lf 53332555816989) (lf 3178765)) (node (lf 12819112087) (lf 17114325179) (lf 53332690051153) (lf 3277119)) (node (lf 819750800968704134) (lf 7315529805) (lf 68726792429645) (lf 3506533))) (node (node (node (lf 13355835527) (lf 123157382692916) (lf 13355835527) (lf 13355835527)) (lf 1466419) (lf 1761367) (lf 1153060609606910140)) (node (lf 3691175955) (lf 4228341787) (lf 105181121517887267174711324) (lf 3440925)) (node (lf 123705863938193) (lf 6778691653) (lf 1859683) (lf 3408201)) (node (lf 97318121808009) (lf 8707854109071898083468) (lf 140203773452495) (lf 3309935))) (node (node (node (lf 92918464454791) (lf 123159530176596) (lf 92918464454791) (lf 92918464454791)) (lf 1387141674136125476) (lf 999917878962176150) (lf 140204578824415)) (node (lf 2293782) (lf 68723570860085) (lf 139103053652125) (lf 3457321)) (node (lf 125905692598437) (lf 6912925767) (lf 1062977070778040516) (lf 3473749)) (node (lf 12483674284) (lf 16040714439) (lf 1859795) (lf 3342715)))) (node (node (node (node (lf 1204357) (lf 126453501706256) (lf 1204357) (lf 1204357)) (lf 1433647) (lf 6107603027) (lf 8389615707)) (node (node (lf 6493974569610265067656) (lf 126459138850916) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 1396149973036711958) (lf 14967087323) (lf 3227907)) (node (lf 121506840682637) (lf 1135011022429847708) (lf 140202833862863) (lf 3506485)) (node (lf 10846928735012546469894) (lf 180325276237832) (lf 1044962122311188646) (lf 3440993))) (node (node (node (lf 13221798021) (lf 98967321215016) (lf 13221798021) (lf 13221798021)) (lf 1450033) (lf 121510599237843) (lf 1711436586065559612)) (node (lf 7748434236364146507923) (lf 101717107974313) (lf 53332555767885) (lf 3375385)) (node (lf 14966546575) (lf 17114325167) (lf 193520556818512) (lf 3440961)) (node (lf 26940786663461) (lf 5167947789) (lf 139104127590605) (lf 3424615))) (node (node (node (lf 7305658333200028598407) (lf 138550545711156) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 3959873587) (lf 1540278906820018198) (lf 2089087)) (node (lf 5838921751) (lf 12685107355) (lf 139103053766869) (lf 3195173)) (node (lf 55528357437477) (lf 55531042021381) (lf 15436906723) (lf 3539273)) (node (lf 6789194545579406164104) (lf 7449747535) (lf 131407076245678) (lf 3391859))) (node (node (node (lf 86321394720901) (lf 136353669906516) (lf 86321394720901) (lf 86321394720901)) (lf 169328817643556) (lf 123709622509781) (lf 1153061709118554302)) (node (lf 1270064574820999186) (lf 4094009373) (lf 53332690034775) (lf 3195179)) (node (lf 99517413499013) (lf 56630687883271) (lf 1062977070777794724) (lf 3408215)) (node (lf 3288702989) (lf 8781650092566125265038) (lf 2039929) (lf 3441021)))) (node (node (node (node (lf 872488965) (lf 92369446043676) (lf 872488965) (lf 872488965)) (lf 4228243495) (lf 14430150867) (lf 13946306041455445753914)) (node (node (lf 7674638256168252850312) (lf 139653278580836) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 101717107957927) (lf 16846151899) (lf 3326211)) (node (lf 8117414157133615939732) (lf 4228309039) (lf 14967070935) (lf 3424567)) (node (lf 127005338443943) (lf 181425459019852) (lf 128108608659625) (lf 3539297))) (node (node (node (lf 2617319431) (lf 123156577386536) (lf 2617319431) (lf 2617319431)) (lf 3288702993) (lf 121510599237781) (lf 141304224768221)) (node (lf 99516339626117) (lf 101717040857256) (lf 53332555702301) (lf 3490073)) (node (lf 999887088542466190) (lf 21475344444) (lf 141302345441489) (lf 3178821)) (node (lf 1333091880732508196) (lf 14832771277) (lf 130307430383788) (lf 3178861))) (node (node (node (lf 1140924421) (lf 123157516910646) (lf 1140924421) (lf 1140924421)) (lf 12550840499) (lf 119311441748119) (lf 1720444884832075838)) (node (lf 12282159251) (lf 16845889723) (lf 139103322218709) (lf 3162407)) (node (lf 29140078338053) (lf 125907840311429) (lf 1603340847750594628) (lf 3260747)) (node (lf 8560118009301034123400) (lf 7449862223) (lf 1007667) (lf 3424633))) (node (node (node (lf 112711552966797) (lf 125358687682646) (lf 112711552966797) (lf 112711552966797)) (lf 103916265447573) (lf 123159866687700) (lf 141304359002361)) (node (lf 12550643867) (lf 68723570810925) (lf 69825498701903) (lf 3326251)) (node (lf 810742502202318980) (lf 127007486173319) (lf 1612349146651181094) (lf 3539287)) (node (lf 7315234853) (lf 6510223437) (lf 3080313) (lf 3383707)))) (node (node (node (node (lf 4630814725) (lf 117658213859356) (lf 4630814725) (lf 4630814725)) (lf 12819243183) (lf 14430134419) (lf 17114816731)) (node (node (lf 10109185075051814371347) (lf 139653412798566) (lf 10109185075051814371347) (lf 10109185075051814371347)) (lf 105015642841255) (lf 9224371956933029675162) (lf 3482023)) (node (lf 10805797007) (lf 69823216672815) (lf 17114587351) (lf 3391803)) (node (lf 100617059360903) (lf 14631420108) (lf 128108541542568) (lf 3375461))) (node (node (node (lf 10134560903) (lf 139649252048936) (lf 10134560903) (lf 10134560903)) (lf 97318390276241) (lf 990910679573217428) (lf 141304224653533)) (node (lf 810733704834072708) (lf 4228358203) (lf 68725718556701) (lf 3277083)) (node (lf 999903581216882830) (lf 1613893) (lf 9445746397716005191840) (lf 3227975)) (node (lf 101716168335525) (lf 15906480325) (lf 69826438291503) (lf 3342701))) (node (node (node (lf 2751602697) (lf 136351656640566) (lf 2751602697) (lf 2751602697)) (lf 12550824083) (lf 122609976631495) (lf 141304358985951)) (node (lf 14429642887) (lf 1548349) (lf 139103322218653) (lf 3326247)) (node (lf 10773348923201055662084) (lf 125358554259588) (lf 130307766132933) (lf 3178833)) (node (lf 163831125229612) (lf 14966989007) (lf 1666398938913718322) (lf 3539321))) (node (node (node (lf 11745239183) (lf 138552827412566) (lf 11745239183) (lf 11745239183)) (lf 828761849185206420) (lf 6376104027) (lf 141304291885304)) (node (lf 1286173) (lf 139100906021045) (lf 12913288357932669026382) (lf 3309873)) (node (lf 1368103) (lf 126457663250566) (lf 131407277777095) (lf 3277149)) (node (lf 12685025453) (lf 123709085573265) (lf 141303956054201) (lf 3539327))))) (node (node (node (node (node (lf 155655) (lf 116557896908816) (lf 155655) (lf 155655)) (lf 15906349229) (lf 123159329734800) (lf 136904768684216)) (node (node (lf 927837190414786694) (lf 136354475212896) (lf 927837190414786694) (lf 927837190414786694)) (lf 30239992635415) (lf 8255168603) (lf 3187075)) (node (lf 121506840682651) (lf 139100905906333) (lf 123710025162959) (lf 3391797)) (node (lf 56627600613383) (lf 180325276237892) (lf 131407143297191) (lf 3318163))) (node (node (node (lf 13221601413) (lf 136349911810076) (lf 13221601413) (lf 13221601413)) (lf 16040583343) (lf 186922681647172) (lf 68726792364093)) (node (node (lf 14161207443) (lf 139654620758136) (lf 14161207443) (lf 14161207443)) (lf 828762948696850582) (lf 68725718605909) (lf 3244301)) (node (lf 14966595727) (lf 12819292335) (lf 1585320401457348688) (lf 3350935)) (node (lf 1035923583082487942) (lf 5436448781) (lf 68726792429613) (lf 3539301))) (node (node (node (lf 11208417415) (lf 126455917625396) (lf 11208417415) (lf 11208417415)) (lf 3691421747) (lf 52232641372183) (lf 1153060609606779068)) (node (lf 5838659603) (lf 8254873627) (lf 123709890978005) (lf 3490077)) (node (lf 1351717) (lf 5704818693) (lf 6913040483) (lf 3424585)) (node (lf 128105521160357) (lf 1695823) (lf 140203773452463) (lf 3342703))) (node (node (node (lf 92918464454789) (lf 125358553464916) (lf 92918464454789) (lf 92918464454789)) (lf 1387141674136125476) (lf 972895731106496662) (lf 140204578824383)) (node (lf 18790662152) (lf 4094074925) (lf 8265136760400524181660) (lf 3506473)) (node (lf 99517145063557) (lf 5839052807) (lf 1062977070778040484) (lf 3490133)) (node (lf 1417261) (lf 13893165199) (lf 1859763) (lf 3375485)))) (node (node (node (node (lf 1204359) (lf 1179664) (lf 1204359) (lf 1204359)) (lf 3288719399) (lf 5704933395) (lf 8389615675)) (node (node (lf 7674566190327676371080) (lf 1867876) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 1396146124410372118) (lf 14832853203) (lf 3252619)) (node (lf 121508719763613) (lf 1564735) (lf 15101321423) (lf 3522869)) (node (lf 10847144907794660253702) (lf 180325276221448) (lf 1071984270166769830) (lf 3473761))) (node (node (node (lf 7231862348606289805445) (lf 100066832859176) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 3288719401) (lf 119311307530437) (lf 14020088513050138345532)) (node (lf 99516339626131) (lf 136901614297269) (lf 68725987057749) (lf 3408153)) (node (lf 14966841499) (lf 1144019321196298414) (lf 193520556802128) (lf 3506497)) (node (lf 22542605918217) (lf 7315628109) (lf 139104127590573) (lf 3457383))) (node (node (node (lf 1122313) (lf 139650057355316) (lf 1122313) (lf 1122313)) (lf 3691405331) (lf 1540282755446259734) (lf 69827243532351)) (node (lf 47832446984211) (lf 16845873339) (lf 121510733455517) (lf 3227941)) (node (lf 29139809902597) (lf 11953940565911115702276) (lf 1876069) (lf 3162443)) (node (lf 8560118009301034123428) (lf 6375989319) (lf 139654017433774) (lf 3252619))) (node (node (node (lf 95117487743109) (lf 138552693194836) (lf 95117487743109) (lf 95117487743109)) (lf 101716973740197) (lf 136903762043093) (lf 1153061709118423230)) (node (lf 1270064576834273307) (lf 8389107757) (lf 69825498701915) (lf 3244331)) (node (lf 125906229502117) (lf 12027736550504854511622) (lf 1892455) (lf 3424599)) (node (lf 7315267629) (lf 1712209) (lf 3080313) (lf 3506557)))) (node (node (node (node (lf 2483101701) (lf 98966515908636) (lf 2483101701) (lf 2483101701)) (lf 7449468967) (lf 14698586323) (lf 17114833147)) (node (node (lf 7674638256168252833928) (lf 1884262) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 105015777091751) (lf 14967070875) (lf 3350935)) (node (lf 8117414157133615939724) (lf 8523341879) (lf 17114587355) (lf 3473719)) (node (lf 100616656707719) (lf 1695949) (lf 136904835915945) (lf 3228003))) (node (node (node (lf 4764803079) (lf 125355600674856) (lf 4764803079) (lf 4764803079)) (lf 3288670225) (lf 119311307415701) (lf 141304224768189)) (node (lf 117108525670533) (lf 136351858475176) (lf 68725987057693) (lf 3522841)) (node (lf 999903581619568790) (lf 175926021685296) (lf 141302345441441) (lf 3227973)) (node (lf 1333088032240467976) (lf 15906513101) (lf 138554371571884) (lf 3244397))) (node (node (node (lf 2751537157) (lf 125356540198966) (lf 2751537157) (lf 2751537157)) (lf 12148170899) (lf 122610110881991) (lf 1720444884831944766)) (node (lf 14429642899) (lf 12550824091) (lf 123709890928797) (lf 3211559)) (node (lf 55528894341157) (lf 125908377182341) (lf 1603340847750594596) (lf 3293515)) (node (lf 8560118009301034107016) (lf 7449731087) (lf 811091) (lf 3449251))) (node (node (node (lf 918828892453707908) (lf 126458199326806) (lf 918828892453707908) (lf 918828892453707908)) (lf 101716973625493) (lf 136354006221012) (lf 141304359002337)) (node (lf 14698127515) (lf 68723570810909) (lf 69825364451415) (lf 3178801)) (node (lf 1026919682631073957) (lf 127008023044231) (lf 1612345298024710182) (lf 3178845)) (node (lf 7315365933) (lf 53331750395921) (lf 3080313) (lf 3408255)))) (node (node (node (node (lf 10000343173) (lf 123155772080156) (lf 10000343173) (lf 10000343173)) (lf 16040468655) (lf 981902380739747986) (lf 17114816699)) (node (node (lf 10134659219) (lf 2031736) (lf 10134659219) (lf 10134659219)) (lf 100617327796375) (lf 1810525) (lf 3514795)) (node (lf 12819112091) (lf 11732696719070832541742) (lf 17114587343) (lf 3440955)) (node (lf 127005875364007) (lf 1679437) (lf 136355080093864) (lf 3391845))) (node (node (node (lf 11208302727) (lf 100067638165556) (lf 11208302727) (lf 11208302727)) (lf 97318457409704) (lf 972894631594852500) (lf 141304224653501)) (node (lf 954848892909928580) (lf 4094124083) (lf 68725718491165) (lf 3293467)) (node (lf 10805813393) (lf 5704884293) (lf 9445746397716005126304) (lf 3260743)) (node (lf 101716705222823) (lf 13758931085) (lf 69826438094895) (lf 3211631))) (node (node (node (lf 139273) (lf 138550679928886) (lf 139273) (lf 139273)) (lf 837769598330101906) (lf 118211661586583) (lf 141304358985919)) (node (lf 14429905047) (lf 4094124085) (lf 139103053717709) (lf 3375401)) (node (lf 10773348927599370608644) (lf 1630279) (lf 130307766132901) (lf 3375445)) (node (lf 1433773) (lf 16040730831) (lf 2056419) (lf 3187075))) (node (node (node (lf 13892722831) (lf 139652339056726) (lf 13892722831) (lf 13892722831)) (lf 846776247694688404) (lf 6241869907) (lf 141304291885280)) (node (lf 1279055281468424204) (lf 139100906021021) (lf 12913288357382577635406) (lf 3326257)) (node (lf 30239724216359) (lf 5436399685) (lf 128108608413863) (lf 3342685)) (node (lf 15906250925) (lf 123709085556881) (lf 136904835801273) (lf 85771570872336))))) (node (node (node (node (node (lf 141838207991812) (lf 117657408552976) (lf 141838207991812) (lf 141838207991812)) (lf 15906218125) (lf 1728595) (lf 2056315)) (node (node (lf 44533509398541) (lf 138553498501216) (lf 44533509398541) (lf 44533509398541)) (lf 34638307581975) (lf 6376087579) (lf 3195139)) (node (lf 121508719730843) (lf 851282596235411612) (lf 140202833862871) (lf 3424565)) (node (lf 56628540203047) (lf 1477224662940811272) (lf 1071984270166999238) (lf 3375457))) (node (node (node (lf 11074183301) (lf 138548935098396) (lf 11074183301) (lf 11074183301)) (lf 16040452239) (lf 1531274456545771588) (lf 1711436586065690716)) (node (node (lf 12013756563) (lf 139654889193596) (lf 12013756563) (lf 12013756563)) (lf 855785096552431766) (lf 51133398294557) (lf 3522835)) (node (lf 10403111055) (lf 140200551833775) (lf 1585320401457348688) (lf 3375425)) (node (lf 1035927981531652230) (lf 6241755205) (lf 1639370194458083372) (lf 3359079))) (node (node (node (lf 13355901063) (lf 1474612) (lf 13355901063) (lf 13355901063)) (lf 3959857203) (lf 1540282755446358086) (lf 1139548160517701820)) (node (lf 3691175943) (lf 94905178124558541550665754) (lf 139103322218715) (lf 3522845)) (node (lf 29140078370853) (lf 6778560517) (lf 194620404039779) (lf 3457353)) (node (lf 128105521225897) (lf 5436465223) (lf 131407143362735) (lf 3482023))) (node (node (node (lf 92368171745412) (lf 126458065109076) (lf 92368171745412) (lf 92368171745412)) (lf 169328817643570) (lf 999917878962077846) (lf 140203773386943)) (node (lf 18790662152) (lf 4094074909) (lf 9298167940976811278492) (lf 3522857)) (node (lf 125906229469349) (lf 6912794631) (lf 1044961022799544484) (lf 3539285)) (node (lf 3288703013) (lf 16040845519) (lf 1728691) (lf 3391869)))) (node (node (node (node (lf 9798992004) (lf 136349106503696) (lf 9798992004) (lf 9798992004)) (lf 4228259887) (lf 6107619411) (lf 8523833435)) (node (node (lf 7674638247921714299016) (lf 136354743648356) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 1396149973036613654) (lf 16846135515) (lf 3260675)) (node (lf 6936696433977169445004) (lf 4228341815) (lf 17114603743) (lf 3359031)) (node (lf 10847144912193109417990) (lf 647245) (lf 1071983720075411622) (lf 3490145))) (node (node (node (lf 1105927) (lf 116559507521576) (lf 1105927) (lf 1105927)) (lf 3288719377) (lf 121510330785989) (lf 1711436585126035516)) (node (lf 117108525670547) (lf 136901614297257) (lf 53332555767837) (lf 3424537)) (node (lf 12819030159) (lf 175926021685296) (lf 141302345490649) (lf 3522881)) (node (lf 26940786647049) (lf 7315496973) (lf 130307497500845) (lf 3506535))) (node (node (node (lf 2751537159) (lf 116560447045686) (lf 2751537159) (lf 2751537159)) (lf 11289668611578937106450) (lf 122610110882003) (lf 69826438225983)) (node (lf 47832446984199) (lf 12819325107) (lf 139103053766813) (lf 3309861)) (node (lf 55528894308389) (lf 125908377247941) (lf 55531981545509) (lf 3195211)) (node (lf 8560081976655523119240) (lf 7449731143) (lf 1007715) (lf 3375481))) (node (node (node (lf 95118293082253) (lf 139652204838996) (lf 95118293082253) (lf 95118293082253)) (lf 101716973740181) (lf 136904298930391) (lf 1153061708313116862)) (node (lf 1270064576834265106) (lf 8389107741) (lf 53332690001999) (lf 3260715)) (node (lf 125905692565637) (lf 127008023109831) (lf 61029808136231) (lf 3473751)) (node (lf 4094009381) (lf 6510223439) (lf 3080313) (lf 3539325)))) (node (node (node (node (lf 4630585349) (lf 100066027552796) (lf 4630585349) (lf 4630585349)) (lf 7449600047) (lf 14295916691) (lf 16980599003)) (node (node (lf 1812127763) (lf 136354877866086) (lf 1812127763) (lf 1812127763)) (lf 105015777091735) (lf 14698569883) (lf 3416479)) (node (lf 8117414155484147122316) (lf 8523341871) (lf 140202699579599) (lf 3506487)) (node (lf 127005875314855) (lf 1794253) (lf 136904835899561) (lf 3309923))) (node (node (node (lf 2617434119) (lf 1376296) (lf 2617434119) (lf 2617434119)) (lf 11215841098488869093392) (lf 121510330671253) (lf 139105067180253)) (node (lf 117110136348821) (lf 136351858458792) (lf 68725718556749) (lf 3162395)) (node (lf 999903581619568782) (lf 21475344432) (lf 9445746397716005191888) (lf 3342661)) (node (lf 1333091880732508168) (lf 14027432077) (lf 1957999) (lf 3260781))) (node (node (node (lf 73733) (lf 126456051843126) (lf 73733) (lf 73733)) (lf 12550856883) (lf 122610110881943) (lf 1720444884026638398)) (node (lf 118209782145171) (lf 16845856923) (lf 139103322218701) (lf 3227943)) (node (lf 55528894275589) (lf 116561924366468) (lf 1603336999258325028) (lf 3342667)) (node (lf 483373) (lf 100949364644900102929432590) (lf 811059) (lf 3473785))) (node (node (node (lf 9731956871) (lf 1753174) (lf 9731956871) (lf 9731956871)) (lf 846777897163571364) (lf 136354476007638) (lf 141304358969569)) (node (lf 12550627475) (lf 95509714816837451367415836) (lf 69825364418639) (lf 3211569)) (node (lf 1026915284316102788) (lf 126458200178887) (lf 1612349146650951718) (lf 3195229)) (node (lf 7315234829) (lf 6510223377) (lf 141303956185305) (lf 3441023)))) (node (node (node (node (lf 11074084997) (lf 125354795368476) (lf 11074084997) (lf 11074084997)) (lf 12819226791) (lf 1744981) (lf 1144052860663316666)) (node (node (lf 10403094675) (lf 2064508) (lf 10403094675) (lf 10403094675)) (lf 105015642742935) (lf 53332555817045) (lf 3547567)) (node (lf 14966595739) (lf 12819325111) (lf 9371954918371161194702) (lf 3244349)) (node (lf 127005338427527) (lf 5436448837) (lf 136355080077480) (lf 3424613))) (node (node (node (lf 13355786375) (lf 116560312827956) (lf 13355786375) (lf 13355786375)) (lf 97318457376912) (lf 990909030104334484) (lf 141304224522429)) (node (lf 954862087049461892) (lf 8254890043) (lf 105180088500219139439820828) (lf 3326235)) (node (lf 15100813469) (lf 6778626117) (lf 9445746397715736690848) (lf 3342663)) (node (lf 97318121824393) (lf 15906611405) (lf 1648378493358686254) (lf 3244399))) (node (node (node (lf 2751602697) (lf 139650191573046) (lf 2751602697) (lf 2751602697)) (lf 1482805) (lf 122609976533143) (lf 141304358887647)) (node (lf 118209782145159) (lf 4094124061) (lf 121510330736797) (lf 3408169)) (node (lf 99517413531813) (lf 5839118407) (lf 128108474179749) (lf 3391829)) (node (lf 1532077) (lf 14027448463) (lf 2056403) (lf 3219847))) (node (node (node (lf 11745222791) (lf 125359358771296) (lf 11745222791) (lf 11745222791)) (lf 846777897163456660) (lf 8255152219) (lf 141304291852512)) (node (lf 1279072875734867994) (lf 103915996946589) (lf 123710025195735) (lf 3227955)) (node (lf 56628003282983) (lf 4765294601) (lf 131407143526599) (lf 3211615)) (node (lf 12684992677) (lf 123159329751244) (lf 140754200363224) (lf 92368640737296))))) (node (node (node (node (node (lf 1106053) (lf 123154966773776) (lf 1106053) (lf 1106053)) (lf 8707709976289488437388) (lf 5839167571) (lf 8523849851)) (node (node (lf 44533509398537) (lf 139653010145376) (lf 44533509398537) (lf 44533509398537)) (lf 1396149973036711974) (lf 8255135771) (lf 3219847)) (node (lf 103914654638229) (lf 1135011022429913260) (lf 15101321431) (lf 3473717)) (node (lf 56628540137479) (lf 180324605132808) (lf 1071984270166999206) (lf 3408225))) (node (node (node (lf 13221666949) (lf 139648446742556) (lf 13221666949) (lf 13221666949)) (lf 8781505959783715618958) (lf 186923151433796) (lf 1711436586065690684)) (node (lf 14161240211) (lf 855784546461073558) (lf 68725718605853) (lf 3277079)) (node (lf 12819062927) (lf 17114325175) (lf 193520556818524) (lf 3408193)) (node (lf 1384489) (lf 7315497029) (lf 1639378441399271468) (lf 3408231))) (node (node (node (lf 13356032135) (lf 136351522422836) (lf 13356032135) (lf 13356032135)) (lf 3557187603) (lf 1540282755446358038) (lf 1153060608667254972)) (node (lf 5838659591) (lf 12819341499) (lf 123709890977949) (lf 3178789)) (node (lf 24741763391493) (lf 55531042086981) (lf 15504023779) (lf 3490121)) (node (lf 128105521160329) (lf 6376005711) (lf 140203773255855) (lf 3359091))) (node (node (node (lf 9887797121270329483268) (lf 1736788) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 169328347856932) (lf 999917328870719638) (lf 1153061709118554334)) (node (lf 2293768) (lf 8389107765) (lf 1826911) (lf 3162411)) (node (lf 125905424130181) (lf 56630687948871) (lf 1062975421309026468) (lf 3359063)) (node (lf 4094042157) (lf 16040714383) (lf 137454121795762) (lf 3416479)))) (node (node (node (node (lf 1089541) (lf 138548129792016) (lf 1089541) (lf 1089541)) (lf 7449485359) (lf 5839151123) (lf 8523833403)) (node (node (lf 7674638256168252850316) (lf 138553766936676) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 105015777091763) (lf 14832853147) (lf 3293443)) (node (lf 8117288054694580748428) (lf 8523341883) (lf 140202699612375) (lf 3408183)) (node (lf 100617059377319) (lf 745549) (lf 136904835916005) (lf 3514795))) (node (node (node (lf 1543577607) (lf 117659019165736) (lf 1543577607) (lf 1543577607)) (lf 3288703017) (lf 117112149942421) (lf 141304224768237)) (node (lf 117110136283283) (lf 136901614280873) (lf 68725987057741) (lf 3473689)) (node (lf 855771900466610318) (lf 175926021685296) (lf 123709890896033) (lf 3547567)) (node (lf 10920688686960707141640) (lf 14027432133) (lf 139104127393965) (lf 3539303))) (node (node (node (lf 73735) (lf 117659958689846) (lf 73735) (lf 73735)) (lf 12282405043) (lf 119311441748167) (lf 1720444884832075870)) (node (lf 10256777044238822162438) (lf 12819325083) (lf 123709890928845) (lf 3326245)) (node (lf 55528088969221) (lf 117111747289221) (lf 59930162274341) (lf 3244363)) (node (lf 8560118005452542083208) (lf 5302181903) (lf 1007699) (lf 3408249))) (node (node (node (lf 112710479126669) (lf 123159664394326) (lf 112710479126669) (lf 112710479126669)) (lf 103916265447589) (lf 136904298930389) (lf 1148555359906676926)) (node (lf 10537361555) (lf 33538661785629) (lf 69825498701911) (lf 3309867)) (node (lf 125906229436549) (lf 118211393151111) (lf 1612349146651181126) (lf 3490135)) (node (lf 3020201997) (lf 53331750412305) (lf 3080313) (lf 3359103)))) (node (node (node (node (lf 4630618117) (lf 116558702215196) (lf 4630618117) (lf 4630618117)) (lf 11879702695) (lf 14698602707) (lf 16980598971)) (node (node (lf 5570224147) (lf 138553901154406) (lf 5570224147) (lf 5570224147)) (lf 101717107859607) (lf 16846119067) (lf 3449251)) (node (lf 8117414157133615890572) (lf 69823216705591) (lf 14967038159) (lf 3522871)) (node (lf 127004935774343) (lf 1794255) (lf 136355080093924) (lf 3342691))) (node (node (node (lf 4764917767) (lf 138549740404776) (lf 4764917767) (lf 4764917767)) (lf 97318524493969) (lf 990910679573217476) (lf 139105067180221)) (node (lf 117110136283269) (lf 1531963) (lf 51132995575837) (lf 3244315)) (node (lf 999903581619536014) (lf 21475328048) (lf 8302034753247350751392) (lf 3211591)) (node (lf 1333091880732491784) (lf 14832738501) (lf 69826438291535) (lf 3309933))) (node (node (node (lf 2751537157) (lf 1490998) (lf 2751537157) (lf 2751537157)) (lf 12282388627) (lf 119311441649815) (lf 141304358985967)) (node (lf 12282159239) (lf 9224227824150620029082) (lf 123709890863261) (lf 3309863)) (node (lf 10773132750418941878276) (lf 125358017388676) (lf 1603340847750348836) (lf 3359055)) (node (lf 483375) (lf 14027448519) (lf 679987) (lf 3506553))) (node (node (node (lf 113809185431687) (lf 136353804124246) (lf 113809185431687) (lf 113809185431687)) (lf 846777897163571348) (lf 136354476007636) (lf 141304224751841)) (node (lf 981886983818403986) (lf 103916399665309) (lf 12913153249393756520526) (lf 3244337)) (node (lf 1026919682631049348) (lf 117661570228358) (lf 13208364209366475784230) (lf 3244381)) (node (lf 11879686309) (lf 12396644407632502292496) (lf 141303956185273) (lf 3506559)))) (node (node (node (node (lf 13221568645) (lf 126454307012636) (lf 13221568645) (lf 13221568645)) (lf 11745419407) (lf 1531274456545771588) (lf 2072701)) (node (node (lf 14161191059) (lf 2080894) (lf 14161191059) (lf 14161191059)) (lf 855785096552530086) (lf 68725987057755) (lf 3383707)) (node (lf 10805764239) (lf 140200551866551) (lf 1843297) (lf 3277117)) (node (lf 127005875298439) (lf 6241787981) (lf 1941613) (lf 3457381))) (node (node (node (lf 11208351879) (lf 117659824472116) (lf 11208351879) (lf 11208351879)) (lf 97318323159184) (lf 990910679573102740) (lf 1153060609606910172)) (node (lf 1237015) (lf 4228341811) (lf 105181121531399715726917660) (lf 3391773)) (node (lf 15100813457) (lf 5167947781) (lf 9445746396616225063072) (lf 3375433)) (node (lf 101716168335497) (lf 15906480269) (lf 1648386740299874350) (lf 3285391))) (node (node (node (lf 335881) (lf 117661971955796) (lf 335881) (lf 335881)) (lf 33538661834789) (lf 999917878962176198) (lf 141304358887615)) (node (lf 18790662152) (lf 8389107771) (lf 139103053717661) (lf 3424553)) (node (lf 95119098552453) (lf 6912860231) (lf 130307497435301) (lf 3424597)) (node (lf 1532079) (lf 14966972615) (lf 2056371) (lf 3309947))) (node (node (node (lf 13892706439) (lf 126458870415456) (lf 13892706439) (lf 13892706439)) (lf 1499191) (lf 6241869851) (lf 141304157634784)) (node (lf 1279072875734867980) (lf 139100905971885) (lf 140202833862875) (lf 3309875)) (node (lf 30239321546759) (lf 5436399625) (lf 131407143526567) (lf 3277151)) (node (lf 11611185293) (lf 114912791199888) (lf 140754200363192) (lf 98965710602256))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1112453c3610889 0x208a454c36709da 0xb64172864509be 0x22b63e987889157) (w 0x22c629388af8d5a 0x2c40b482fd04f9 0x22ce12782a082d3 0x22d6058816304f9)) (q (w 0x111a45bc6070ca5 0x173c32948b9880e 0x22f63f3879a9177 0x1aa434f87670895) (w 0x992460c0e5117f 0x145422f48c38486 0x231e3f88766918b 0x1fc438648c98e7e))) (q (q (w 0xa24466c6a91197 0x1f92467c24301c2 0x234e3c388d18fce 0x12bc29388d58c4a) (w 0x178c2c348d78b42 0x236e06480e091b3 0xe6403980770119 0x23762ee866680e7)) (q (w 0x111c46fc8c70d51 0x194c2e8828891c3 0x1a6c3fa871511c7 0x23963b5876f0d2e) (w 0x239e28585010731 0x32474c5d7088d 0x10dc21c8027015a 0x18fc2ee843891d7)))) (q (q (q (w 0x23be121828891db 0x1082478c6130c7d 0x1fc43f748f3880e 0x23de472844691eb) (w 0x175c47cc2e504c9 0x95c12a80f691f7 0x23fe33888f091fb 0x1afa480c5430add)) (q (w 0x1fc43e646bf8fce 0x1d6a481c5ef0fde 0x1b02482c7670fe2 0x3fc483c7050fa6) (w 0x1f9c393426184c2 0x242e3ee874c9213 0x1ed63bc87bf0f69 0x1e12486c6130c85))) (q (q (w 0x24463f7890f8fe2 0x241421149138a52 0x1a7c3e385d8922b 0x245e33885fc8f8f) (w 0x1db248cc7d30e09 0x1c0248dc7ab0f8a 0xc9c152491d9196 0x248619382a0923f)) (q (w 0x1e1c491c7e70eb9 0x243e4878766924b 0x1cac493c78f0f19 0x24ae48487029253) (w 0xb0c076492d865a 0x1f4c3af42c3890e 0x3fc21286c1090f 0x24be2838460884b))))) (q (q (q (q (w 0x1114498c5cf0c9d 0x24d634d87f69267 0x248249bc6130c81 0x5740f04939849e) (w 0x24f618986529277 0x243249fc7f10e49 0x232c39249418ce6 0x251619a82871287)) (q (w 0x11fe242847f0a49 0x99a4a3c70d050d 0x1a6c36149498486 0x17bc34d87d68d87) (w 0x1e0c3a9478d8f1a 0x252e0ec83910dde 0x2bc4a6c25304ed 0x2546057800c929f))) (q (q (w 0xf3e1e783d31265 0xf4e24d82d90c85 0x1bc60ec86930de1 0x24ce38187e70f9d) (w 0x25564a489538bde 0x11124abc4110871 0x17542aa49599176 0x2576180864292b7)) (q (w 0x10e24afc61703c1 0x13741cc496189be 0x7dc0f049638996 0x259e3f3870292cb) (w 0x1d8c4b4c78f0e11 0x108c4b6c26712d7 0x1e7c3e2876092df 0x14aa4b8c5550846)))) (q (q (q (w 0x6542c54973924a 0x25de180827692eb 0x7824bcc18f0549 0x24fc3f7431f863e) (w 0x25ce4b98426927f 0x17fa4bdc78f0ec5 0xabc2ff497d8ce2 0x26062cf864692ff)) (q (w 0x260e39487d30fa1 0x261e19a89858bda 0x108c4c4c9230f9d 0x26363f887a49317) (w 0xa8a4c7c60d0ca5 0x185424c49918bca 0x265626683989327 0x7624cbc5d70845))) (q (q (w 0x13644ae46ef8dde 0x266e1db83989333 0x26242f5499d8912 0x268645d8446933f) (w 0x3fa4d1c6950e1d 0x93c4bb49a58966 0x269e0ef825a92ef 0xa2a4d4c9430661)) (q (w 0x1c044d5c69f0e1a 0x26be48c87e8935b 0x12cc179862904ca 0x26ce4b188ea9363) (w 0x25424dac7d30fd1 0x8a419b4951816e 0xd3c24684e4936f 0x26e621d84391366)))))) (q (q (q (q (q (w 0x267621d899d0871 0x77c24886590c39 0x26f6337867a9377 0x34c00680b71372) (w 0x24f222ec41108ba 0x2fc2e8846109ce 0x1c343f7828d050e 0xc4c19a87250d3e)) (q (w 0x26fe18982869373 0x270618989a9050d 0xcc4484c9090fc9 0x27163f386dc9387) (w 0x271e36f87d30e51 0x14724e4c3b90b65 0x4bc1ef84938926 0x175c13249cb826e))) (q (q (w 0x273e04d800c939b 0x10dc21c8461004e 0x1236208848d0922 0x1eea4e8c2910561) (w 0x274e2de83911216 0x10444d949d5862a 0x25624ebc04706ee 0x1a5c34d87f50ede)) (q (w 0x13bc14387110e2a 0x1f4c3b549598626 0x276622287f50ed7 0x25642e885d7127a) (w 0x1f4c3a1495989de 0xe244eec78913b7 0x1744f0c52913bf 0x278e309866680bb)))) (q (q (q (w 0x27963fa87d30e21 0x1a224f3c653050e 0x1437589e98f96 0x159410085b293d7) (w 0x8040e949ed8ac2 0x9f24f7c5b303f6 0x158c2b2863b0866 0xbfc0f049f182ca)) (q (w 0x27d63e986de93e7 0x9dc4f9c2f913e5 0x144f4874e93ef 0x4ec47e49e98722) (w 0x23f615081370272 0x179c15082d10c39 0xb5430e49f984ae 0x179c32d82a093f7))) (q (q (w 0x234c31449fd84ae 0x9e24ffc52b11a7 0xd4c4f64a019276 0x281612182629407) (w 0x1112503c24f04f1 0x1f9c3a04a0989de 0xb3409c4a0b8eba 0x1a7c4a34a0d85a6)) (q (w 0x25161898944928f 0x283e07984cd0931 0xcd2508c25103c1 0x16a42b14a138626) (w 0x285e30b85e6942b 0x17541434a1984b2 0x287612182869437 0xbee17d830303c1))))) (q (q (q (q (w 0x81a4cac4e11329 0x5342aa4a1f804a 0x288e48886529443 0x2a2348c6930d21) (w 0x1f6c3a5469384a6 0x2722512c3910d42 0x158c0e9856503f6 0x1542513c2af02ca)) (q (w 0x1d743cd841f0ba6 0x7f40f0479b8d2a 0x22cc13c8277063a 0x2ac0064a29849e) (w 0x28b612a85e69457 0x1582517c16d0ac9 0x1e1c2934a318672 0x28d646387e29467))) (q (q (w 0x1c5451bc78f0edd 0x274613589d09473 0x7824a6c0ab1299 0x2c44bb4a3b84aa) (w 0x1a7c3c2852692ef 0x28fe2228a3d8ece 0x1892520c4ab080e 0xc4c50e4a438c0e)) (q (w 0x291e30a85e6948b 0x17f2524c4ad0841 0x24a41984a4b88e2 0xb9c46149298a4e) (w 0x11c2527c709149b 0x147c528c5fd08a6 0x18a2529c41d0af6 0x211417389c39386)))) (q (q (q (w 0x24ac1984a558956 0x295e173892b84ca 0xabc52a4a598486 0xc2c10e85ff0342) (w 0x294c333866d0c0a 0x294e2c1857b008e 0x19b2469c8d30a4d 0x107428f829314a2)) (q (w 0x160c2bd8a530bfe 0x294e229866694a3 0x295633684530bf9 0x215a52dc46b0bf9) (w 0x1c9434f870d143a 0x23252ec2e70662 0xbb43ff881300da 0x1c94072833100b6))) (q (q (w 0xa34386869f0d52 0x1ffe52e883b0192 0x17fc1578a5d1089 0x204e02381a102f2) (w 0x204a52ec3df06ed 0x682409c30b043a 0x19b20ddc2170376 0x11c4098a5d94ba)) (q (w 0xa4c2ff48138882 0x11c220881314ba 0x219a409c5830af6 0x186c0f04a5f94b6) (w 0x204c52f887494c3 0x189a409c57b14a2 0xb9c4e04a519212 0x28e41454a638486))))))) (q (q (q (q (q (q (w 0x324121844b14cb 0x215a534c4ef14cf 0x29b61ad8a6b92b2 0x4ec4054a6f82f2) (w 0x149c1fa84b31042 0x179a538c7850a52 0x111420289fb93f6 0x4e4538869f0ece)) (q (w 0xd6c1bb839707be 0xf8c28f89cb0c3e 0xa4c14b829106ee 0x160402384ef14de) (w 0x234435549cb90ea 0x1e3c3a34a6f8c5a 0x272e4e5889e8e8f 0x1aca536ca6d113d))) (q (q (w 0x29c607386b38d3a 0x272e2bd8a5f1395 0x272a539c51108c1 0x17c1c449cb9026) (w 0x29de05f80e494eb 0x272e2bd89cb0bfd 0x107a53cc341084d 0xabc4224a7b8682)) (q (w 0x29fe2bd85ff14fb 0x109c540c4870fd1 0x15942cf83390c4a 0x173c2104a838ac6) (w 0x1fa43b18a858c52 0x1c1438486970d36 0x12ac17388c3150f 0x25ec53c4a8994fe)))) (q (q (q (w 0x18a44298a8b8fd6 0x217430382e71506 0x16042ff81b91512 0x15ec53f81950956) (w 0x1a2c344800494ff 0x53454188909513 0x99413485d10286 0x2a0e25582e7150e)) (q (w 0x175c34b875f0841 0x2a1c31482650fd2 0x2a3e35580e6951b 0x16042bd8a831071) (w 0x2a0e4e5881314fe 0x109c0d989c50eb9 0x22c407349c58682 0x2a461738a8c9163))) (q (q (w 0x2a0c30389cb0956 0x187424b80a89507 0x9cc0b785e7001a 0x68415881df04d6) (w 0x211224bc5ff0c3e 0x17c0734a938556 0x2a5e02f8a8e952b 0xaac42b89bf113d)) (q (w 0x1d7420f85d7108a 0x1d0434f86950e1a 0x20d402f83870e7e 0x12ac0bc888b0682) (w 0x2a6e0ee861c9533 0x76c2b189c90ac9 0x187c02381a1092e 0x2a760788132892f))))) (q (q (q (q (w 0x113c22b8a93092d 0x147c20e85fd08e2 0x29fc541835b1532 0x15ec2c088131396) (w 0x290224bc57b0bfe 0x17c1c3481389de 0x29fe37887c29483 0x1a12541c0bf01c1)) (q (w 0x16f400287bb0fba 0x194406284f11533 0x214a54fc28d127a 0xe9c3124aa18682) (w 0x2a9651d82a09547 0xe544fc4aa78336 0x158c014800d06aa 0xa41ac49f98ac2))) (q (q (w 0x1a5c3a1838286b3 0x9d2554c52b0f12 0x22b436f4aab849e 0xb442f346df8a56) (w 0x66c0f08aa704aa 0x1b9634e86e4915b 0x3238bc69d0e2d 0x9dc45a8aad84a6)) (q (w 0x2ac60c881e0955f 0x125c30f851f0cf5 0x113c4fc4ab38c92 0x1c2a4fcc60308ae) (w 0x27ac0ec469d8d3a 0x27ae2cf86248e17 0xd5255ac16b1555 0x2ae600f8ab78772)))) (q (q (q (w 0x59451385630aca 0x68415589f89577 0xe542f3861d03be 0x341aa841904a6) (w 0x11c2b085630052 0x2af61558a0693f3 0x8cc1fa86df035d 0x20d436fc05f1016)) (q (w 0x2afe10f8217011a 0x179c4fc861b03c2 0x106412983af0776 0x5ac006835500ca) (w 0x158c014814302ca 0x27e602381790ac2 0x7841df83b3157d 0x227c0bc861b0b66))) (q (q (w 0x19420c82530bce 0x50c0b5816f001a 0x16ca55fc61f008e 0x9c55e81a103b6) (w 0x2afc2b283b906aa 0x187c02389f91576 0x2a1e543826493f3 0x2a441738abb8ba2)) (q (w 0x211455fc4ab1523 0x16042bd8ab313f2 0x7624fcc4ab083a 0xc4450d4ac18dd6) (w 0xb7c0ab81d90aaa 0x1824312862903e6 0x1b1c3be86eb09f6 0x1a2434186870d16)))))) (q (q (q (q (q (w 0x30400286810d0a 0x13c41a819510ae 0x39c070805500be 0x1e1c3f4879f0a4e) (w 0x1a5c34c870d0d56 0x1d841f6869f0d2a 0x25cc3ad875d0ebe 0x5e44458341084e)) (q (w 0x2a0421046878956 0x1a1e22086868d13 0x1a1a345c74f0721 0x1a1e55f89f91566) (w 0x1bae17e82f703c1 0x2ab23a7c2af155e 0x1d7e13e827702c6 0x27e62ef82cb1401))) (q (q (w 0x107c500c5cf0c51 0x2ab634a875d0fca 0x394557c05f1069 0x2b0e1a083829567) (w 0x2b1644786711121 0x227c563c6711139 0x184c52985fc9593 0x294e564889f113a)) (q (w 0x186428980f30931 0x160c2bd8a529597 0x78420c8a1894a7 0x2b360b38161001a) (w 0x1aaa567c4ad12e5 0x5c2568c7030fce 0xedc323826f03fa 0x2b4e2b0802906aa)))) (q (q (q (w 0x1b7a4e8c1b913a1 0x191c24d83b1011a 0x155c45e874095ab 0x167c44583411482) (w 0x5d400e802115aa 0x16a45694ad58286 0x85c56a883495a7 0x16bc31b81e1043e)) (q (w 0x271256ac61702f2 0x126c445883500be 0x9bc0fe8172938b 0x2b544e2864702e7) (w 0x179c30a839915a6 0x10740bc835b13a2 0x113c2ff81b90286 0xdb42c0857b0bfa))) (q (q (w 0x1d0c561888a95a7 0x1d0e29487890d2e 0x29043a486e50365 0xf041f587429587) (w 0xd6620e835b06b2 0x1d743a1c99704cd 0x2b5e34a8ad58e06 0x17c42280e70d56)) (q (w 0x158419c883515b3 0x11840ff84e706b2 0x66c155829703c2 0x50c0dc85810af6) (w 0x2321acc36d0732 0xa41d783bb00ca 0x2b763a3838295b7 0x6cc1f586e30682))))) (q (q (q (q (w 0x222c00e8021011a 0x202c56d856102ea 0x17c42b89b90466 0x85c41a835b0286) (w 0xd640d081db043e 0x18c430a86170732 0x16042bd80470bce 0x17e43438a5306da)) (q (w 0x5e456981b913a2 0x5cc4e2864486b3 0x106400680290ac2 0x15ec02383590bba) (w 0x5e40a181b90b02 0xd6645e86dc82e7 0x17c1a081b30aae 0xe642d488351116))) (q (q (w 0x167c31785e7082e 0x5e40dc89d102e6 0x2b4c0a1836d0b02 0x1b8e012827682e7) (w 0x9da4dcc01d00c9 0xd0456149c583fa 0x179a4e8c05f1116 0x22b431781a1134e)) (q (w 0xa40b6856102de 0x804518416d8012 0x50c4e8817115b2 0x208425686de934f) (w 0x87c10b80ab15b6 0x6842b082770732 0x22b431786330c2a 0x269c129816b0bce)))) (q (q (q (w 0x20d44e8816d001a 0x1604023817906b6 0x115c569814306da 0x15ec0b98603089e) (w 0x94c50b81e082db 0x268c56a49a782ba 0xd044d38845143a 0x215c56683131116)) (q (w 0x6440ca814302f2 0x252448e89be9347 0x268c006491d8486 0x21124d1c581008e) (w 0x58c48ec857123a 0x113c0b681951346 0x5e40a181730c06 0x5b63438a530af6))) (q (q (w 0x19420b9c1791239 0xd0410784230b9e 0x1b1c3798159046a 0x16c00286810d06) (w 0x1fd407383350026 0x1a5c35487250eb6 0x1c4406280c10d3e 0x26fc46782e30e1a)) (q (w 0x69c18982431382 0x6540b9817910ae 0x5ce422868714a6 0xcc412082d904e9) (w 0x1a5c3868729137e 0xc4c35486ad0d3e 0x185c12885e68e23 0x74c405823903c2)))))))) (q (q (q (q (q (q (q (w 0x1c44073804b00b6 0xabc3018857089e 0x294c2c0817902e6 0x6440ca816d0d0e) (w 0x18cc2f341738af6 0x1f143a2463384ea 0x179a3a2c6af0e23 0x96a48ec617141a)) (q (w 0x1d1407340a5814a 0x269e50584229347 0x1fbc4df85d11279 0x4ec3fe4a0d8e1a) (w 0x1d742134a17826e 0xaac5554a318d2a 0x2b3639483349587 0x1ff2569c0f105ad))) (q (q (w 0x14aa56ac05f00b6 0x2b6e0738ad9915e 0x158a56fc2ab1165 0x5344e84ae18b56) (w 0x20d44228ae39116 0x1854572c399142a 0xd6c15582910bce 0x93c3194ae782f2)) (q (w 0x222c4e8814d108a 0x17fc41a88ad15c2 0x15ec0bc835b15ce 0x2b92319c36d0b02) (w 0x105c22786030556 0x158c57149d186b6 0x20d442285e70c5e 0x17f430182ab0522)))) (q (q (q (w 0x115c3194ae382f2 0x5e41ad89d115c6 0x18ce1b685810af6 0x92c2118343153d) (w 0x1d744df85d10bae 0x1a7c34a870d0fde 0xc4c07386a90d56 0x15ac41a805f10ae)) (q (w 0x11c0d0820902f2 0x294c0b681730c66 0x1744329416d8d0e 0x39a319c9bf02e7) (w 0x294e34f89d18d52 0x2a7e14688cd01c9 0x108c571c9230d55 0x1a0c340800495cb))) (q (q (w 0x1a1c0b6889c8d03 0x1a543ae842082db 0x1aa407246838d56 0x2b9e3b3869f0d0f) (w 0x2b22574c0c90892 0x2bae42d85ff0626 0x2bac157805f106d 0x1dbc34d8715051a)) (q (w 0xd6c42d80c90892 0x2bae203857b02f2 0x2b0c13b80251455 0x2bb612782ab0dd6) (w 0xaac577c4710c05 0x5b420e857b0a3e 0x216c5758ae895e3 0x21e4203835b15e2))))) (q (q (q (q (w 0x231c3804ae982da 0x3244a4844915d7 0x1f143704af1880e 0x19b257ac6af15e7) (w 0x282427388a51592 0x2bde2c1835b088a 0x1d9c34f86a91529 0x654149883715ee)) (q (w 0x101c1ad8af110b6 0x2bde46f844895e3 0x2be620380c911b6 0x108c3ae8695152d) (w 0x53444785650672 0x2be442d8195106e 0x101c2c0857b06b6 0x2ba44248af10286))) (q (q (w 0x193a54bc16d10f2 0x223a49ac76f126a 0x2ba60a1814d0aca 0x15ec28f8a9715dd) (w 0x149a54bc16d083a 0x29942244aef895a 0x2bee064824315e3 0x99a57ec3270cdd)) (q (w 0x7cc4a54aff8d3a 0x92418886250c52 0x13b4274839d0ba2 0x149c295828b051a) (w 0x1e143f18715083e 0x1dbc34f869b0eb6 0x12ac06484490ece 0x5e442b869b880e)))) (q (q (q (w 0x26c4fe476f86b6 0x9dc012800d013e 0x27f612782ab1586 0xcc405f830b15bd) (w 0x1a54355872701c2 0xb643aec4210eba 0x11c3b7884513fa 0x1dbe25584070b02)) (q (w 0x2bb441382ed0eb9 0x1dbc425885d0336 0x11c0bc835b0d36 0x38234dc4070956) (w 0x1dbe210875d95c6 0x2afc1ad88130d35 0x1a542738a328d37 0x125c34d88749027))) (q (q (w 0xcc234dc16d152e 0x1d3c0d049fd85da 0x28ce06280e48e9f 0x14a254bc61f1591) (w 0x1e1407384230702 0x1d9c34f86a90eb6 0x101c54b84ef1412 0x3cc1cc4aed86b6)) (q (w 0x1ab63e986ac9603 0x2c160708b038e52 0x2bb443a4b07866a 0x282234dc16d0d36) (w 0x14aa51ec4ef147a 0x2bb607384270702 0x292a584c6130cd1 0x10740b6857b0d36)))))) (q (q (q (q (q (w 0xdb443a416d8a3e 0x1a6c52f83768d37 0x29b42bd816d008e 0x5e410e819b1612) (w 0x80c1824a4b8b06 0x190c31f82fb0592 0x29fa214c5e70852 0x194c10a85bd061e)) (q (w 0x294c3f74a5f8c9e 0x185c0f081e314be 0x17c09c84290c0a 0xf7c44f883509de) (w 0x11c41bb83c307c6 0x17f42c0851f0ad6 0xa4414b82ab0882 0x292c0d082931612))) (q (q (w 0x160c2bd85ff008e 0x39c56882668853 0x294e02a80e69497 0x299c4f184ef113d) (w 0x215c422837707be 0x654157844106b6 0x160c02381790852 0x21d2214c57b0bfe)) (q (w 0x10a44338a6d88d6 0x10a62bd85fd02da 0x219a585c2430515 0x13bc43a4b0d82da) (w 0x2c462648398961f 0x2c4e21d8439076e 0x10dc58ac4db1621 0x2c4c04d800d004e)))) (q (q (q (w 0xdb4235841108c2 0x2c3e2738b0f008e 0x21d458bc41108c1 0x2c662bd8603052e) (w 0x101405f8ae71411 0x95418e85e7154e 0x2c6e0cd81e10c2e 0x1fbc50485cf14bd)) (q (w 0x78c4e8869f0ece 0x20d402f8b1b0fdf 0x11ac1bb83c310ea 0x11c2b5835b0bf2) (w 0x10a45868b0f0b02 0x29c43b84b1b832a 0x2474538c4051412 0x20d402f87ef03c2))) (q (q (w 0xddc1e183e307be 0x1fbe2b5835b0882 0x20d402f89a31481 0x179c31884370672) (w 0x1fbc58c887508b2 0x2c3c2c0804706b6 0x66c0ca8429161a 0x2c6c3018291052e)) (q (w 0xb9442244598af6 0x283434f87250662 0x2c3c41088570626 0x104443a47ef82f2) (w 0x11c3f784df11d6 0x2c340bc835b14d6 0x256443a47ef88b2 0x1fbc235835b10ae))))) (q (q (q (q (w 0x2b24586817908b2 0x1d7a22cc4290c3e 0x1fbe0c882af13e6 0xddc23584111625) (w 0x1c344df8856923b 0x149c2eb87850d3e 0x21d4277849b147a 0x1cfc520495986b6)) (q (w 0xce450487670d3e 0x256421c843f080a 0x11c4a886030556 0x25661ad817910ea) (w 0x5e41ad819b14d5 0x68412789f69347 0x25642fc89a313ef 0x15ec48e836d10ea))) (q (q (w 0x116454b804712a2 0x10a60d38429161a 0x254421487ef1069 0x10a60238b0d08b2) (w 0x94c21e801f0019 0x7e413c81d30bca 0x11664a8875f02ba 0x179c0b184150019)) (q (w 0x1164508895104f2 0xe4c1cb874f09ca 0x180c4fc846b06ee 0x6540c882af0ebe) (w 0x11c4a885810af6 0x11242eb828a88b3 0x10a422c88348e9f 0xd4c2b2475f8a3e)))) (q (q (q (w 0x24764e5889c8fdf 0x1d3a4acc5df1379 0x3924d1c70d0ece 0x1a7c35489cb80be) (w 0xd6c43a80c91346 0x66c42b875f02f2 0x10444d98308941b 0x11c506836d08d6)) (q (w 0x28360ef81db0852 0x10444ce845d08c1 0x147c1b68a5b08d6 0x254421485830af6) (w 0x247222ec21d008e 0x2476214816d0bf2 0x9ec4cec0290019 0x10e421f85e5082a))) (q (q (w 0x267421e4a3d92a2 0x9dc13e85e504a6 0x11c4a88a3d123a 0x256413b4a3d941a) (w 0x4240464a6b8bfe 0x50c4dc86df0122 0x24742fe895904f6 0x28f424d84e514d6)) (q (w 0x25442c1857b02f2 0x1d7c28f842908b2 0x283410b821d043e 0xf7c1eb83970726) (w 0x426023845d06ee 0x117619b8b0301c9 0x26f20d7c9c7035d 0xf7c0f082cb058e))))))) (q (q (q (q (q (q (w 0x9dc0fe846b06ee 0x93c55e85ff0c06 0x116408481a10556 0x15ec023851f12a2) (w 0x268a084c4290b06 0xc4c4e144598192 0x42443346df8c0e 0x1f94312410982da)) (q (w 0xb9c313416d8d2a 0x24760a681b28ebf 0x11824acc9a91439 0x26e629380bf09ce) (w 0x1a54355878701c2 0x205425986290fca 0x104442d82e71366 0xb944d98824937b))) (q (q (w 0x90c53189b39382 0x11ac0238179137a 0x26cc42d49bd8822 0x10444de85d10c0e) (w 0x11c0bc836d08d6 0x216a4d9cb0d0852 0x26cc531887914d2 0x26ce1ad81790852)) (q (w 0x215a4dec04706ed 0x1b404749b39366 0x28f62e88628941b 0x1a5438187e504ca) (w 0xc2c393833094c7 0x1814381866f0d2a 0x29a617389b104ca 0x99453488130e05)))) (q (q (q (w 0x1ad2409c4b305ce 0x11ac4eb46b58fb6 0xb9c4ac49d7937a 0x1a7c22c869a92b3) (w 0x11661ad86290fc6 0x8a434dc1d31069 0xcdc0258143035a 0x1c0439280e504c6)) (q (w 0x3244d1869f0d52 0x17e443a82e70486 0x181422c849b11d6 0x2564185866f0bba) (w 0x15ec023817906b6 0xdb41738b0d0b06 0x147c4eb867b07be 0x208442b8b0d0852))) (q (q (w 0x10444dc828a88b3 0x21ec386878708d6 0x1c0c57d869f0d2a 0x26c413285cf0e02) (w 0xb9c22c84b31026 0x2c342c1817906b6 0x116642b82431366 0x384358896904c9)) (q (w 0x26cc22c8ac88e1b 0x204e02f88c088b3 0x23ae225890f0a51 0xa824b4c74501c9) (w 0xfd402e49a38482 0x1761ad88fd101e 0x1b6c48e8a2f111d 0x282400687670d3e))))) (q (q (q (q (w 0x179c20284150856 0xa6418e861d03c2 0x5e41ad860300ba 0x17643c84ef008e) (w 0x29c24d9c353087d 0x4e44fd805f06b6 0x2fc02e82930522 0x2b1c56484ef1182)) (q (w 0xe5c1f183df00be 0x2c342c0857b06b6 0x11640ca88370336 0x11c1bb842910f2) (w 0x2ba41a6888e80bb 0x1c0c3708269123a 0x1abc1cc86950d32 0x179c073848d0d56))) (q (q (w 0x17c412829105ca 0x11ac20889d70c06 0x5e441b805d06da 0x10a42c0857b008e) (w 0x17622c8195161a 0x20740738af51239 0x10dc408834d00be 0xe64469849b0966)) (q (w 0x139c302848d13ae 0xa5c14884610bce 0xdb423584110c06 0x16042bd804702f2) (w 0xb9c22c8195161a 0x124428e448d80ba 0x4e2248c3df0cb2 0x10e4013800d013a)))) (q (q (q (w 0x6b450b4659808e 0xcdc2958269010e 0x1c9c3c3870501ce 0x1fa434a86970d56) (w 0x126c27286290fca 0x10da0d6c2e70a3e 0xa5c14981ad0cb2 0x196c30e41ad8c06)) (q (w 0x177445682a103ba 0x112443a46598bbe 0x1d9c38182650bae 0x1aa4355869f0d2a) (w 0x17e432c80bf01c2 0xb9c2c0835b035a 0x147c24886050bba 0x26f41f183970726))) (q (q (w 0x11640ca805d091a 0x1762bd8429161a 0x6b628f8afd0cf5 0x6b2248c05f1239) (w 0xf7c214858300ba 0x13bc41c405d88b2 0x95c2f341ad905e 0x3bc0544459882a)) (q (w 0x1744224581815a 0x125c44e405d8212 0xdda02ec42900ba 0x1234422442994b6) (w 0x174214810906ee 0x176023857b161a 0x4263c787a10aad 0x2a1a246c7f10db5)))))) (q (q (q (q (q (w 0xb4c2f3449785e6 0x242c3be42d585aa 0x13ee27d86598722 0xcda164c2c9060d) (w 0x28e422443078466 0x1a560fe83088cb7 0x297234bc6071279 0x68410e869994aa)) (q (w 0x256441f469f808e 0x1ffc42746e18ffe 0xf8c336830b0dc2 0x1b861bb83df07ae) (w 0x11bc57d840710d5 0x2214424885b10f2 0x184c53085fd0dc2 0x1b86023835b02f2))) (q (q (w 0x1c0e19a89430519 0x6fc370850d0ccd 0x6ec34f897f0322 0x11c2c1857b00ba) (w 0x21bc53388408e0b 0x199c273870510a2 0x6ec1ad81790dc2 0x6fc0c8897f008e)) (q (w 0x15ec2c1805d0d3e 0x6fe23688808377 0x1742bd81bb0bfa 0x6ec14986988377) (w 0x17fc2c1857b008e 0x17fa0ddc89f0af6 0xf8c58046998556 0x1a7e47381370266)))) (q (q (q (w 0x158a370c5070a6d 0xf5c29b47058772 0x1ffe17383368fcb 0x2202420cb05066d) (w 0x6ec44f88498cea 0x104421d41bb80ba 0x125e25c8496915b 0x154a473c7f10f31)) (q (w 0x18a2485c2670baa 0xbcc25c88f31502 0x256623586029287 0x6d24dcc36d08e1) (w 0x174c2b749bd80be 0x23ca4fdc44913af 0x11b43004a178972 0x28e60408134945f))) (q (q (w 0x108252ac0790121 0x1f4c3fa4a5d8972 0x29a6237860094cf 0x163c535c5470b11) (w 0x2a1e036811694e3 0xe2a574c5c303c1 0x26d43ce4afb9416 0x2c36281845e9603)) (q (w 0x1b8e12786e31585 0x2c3e20b84fd08bd 0x1082589c0d50019 0x19aa58cc8b9120a) (w 0x1a0c06f4b1b8a1a 0x12e4344862881bf 0x11402382a28d07 0x2c761f085ca8d13))))) (q (q (q (q (w 0x2c7e2db85b91295 0x161a590c5d30ae5 0x24142244b238a8e 0x2c96203836111e6) (w 0x1e823cec7d30f39 0x299c3d44b278f1e 0x1eae3e287aa94cf 0x14e2594c4d70a7d)) (q (w 0x1e92595c4fd098e 0xd6c2c6448d891a 0x4243b147a58b6a 0x155c580862a8213) (w 0x118c2bd82a28ec7 0x5e405f82a29603 0x1e7e3e2879e965b 0x1a523e2c58f0c05))) (q (q (w 0x1a5613c8277058e 0x1f42597c19b053d 0x17ac31487d1936a 0x1122598c607136b) (w 0x231c3e64b339642 0xd842f5844b166b 0x2ce61ad8572966f 0x101c2f58b35088d)) (q (w 0x2cf648188b69677 0x108258bc469162d 0x6824c4c5eb1312 0x2cfe10e829d0086) (w 0x1d9a5a0c36110e9 0xd04224855511ce 0x25923b3c54306c2 0xf42c448e78432)))) (q (q (q (w 0x2d0e2ed866892cb 0x9e25a2c5e304e9 0x1a440024b478bc6 0x2d2628284648d23) (w 0xc7a5a5c079026d 0x77c184431f864a 0x2d3e0b78278969b 0xa7a5a8c5b50cd1)) (q (w 0xc943348b538442 0x8741514b558c26 0x19525abc24f1166 0x2d5c0f04b59927e) (w 0x150c2b84b5b8c2e 0x267e4cf8a5c96bb 0xe1a4e2c9c504f1 0xc2c1524b5f934e))) (q (q (w 0x8cc4054b6182f2 0x1cb6397872c96c7 0xa7a5b2c7f90666 0x87c09b4b678616) (w 0x15ca5b4c323054a 0x2db61b08b6b8a86 0x28a25b7c1f70475 0x181c3144a2996ae)) (q (w 0x93c5aa89f296e3 0x2c9e59386b096e7 0x2ea5bac09f0bcd 0x2de60058b77800e) (w 0x1ea25bdc043053d 0x134421c47a98fa6 0x2c662038b188fa7 0x18fa084c109083d))))))))) (q (q (q (q (q (q (q (q (w 0x181c3284b7d8ab2 0x225c176881e96ff 0x784190866a9703 0xd044474b8394c2) (w 0x840ff8174970b 0x29616980a4970f 0x1a7a169c2ab0dc5 0x13d41e7469f827a)) (q (w 0x1a3e3478004879f 0x12342c6850009 0x1a9404c40058d1a 0x1a3637381d88133) (w 0x762352c6e903b1 0x1bf412641d98dda 0x93637f824c8dc7 0xb12373c7190589))) (q (q (w 0x1d2c1c842c58e36 0x1bb63a683908dd3 0xe4237ec7510721 0x1d541c846ff8ea6) (w 0xf563ab83d48723 0x151238cc7930a89 0x1e542a2471b8f2e 0x17663e485d88a8b)) (q (w 0x18423a5c7e10c21 0x1fc41ea46118fbe 0x1b9e3f386e687ab 0x1ac22ecc7e70bb1) (w 0x1cbc36246b18f1e 0x26639780988d8b 0x1a32368c7db0da1 0x1f6c374468d8fb6)))) (q (q (q (w 0x1b263ee86c88dd3 0x1a12397c7dd0ee9 0x1f7435246858fba 0x1bb63ee86ec8d4b) (w 0x1b52365c7cb0d95 0x1f2c39946d58f96 0x1ce63e587388e67 0x1c62371c7cb0dc5)) (q (w 0x1efc39d47198f96 0x163df80048e77 0x1bf20ecc7bf03b1 0x1e0c35d46fd8f7e) (w 0x1d363c187808d77 0x1bfa347c7830d1d 0x1c8c36746ff8f06 0x1af639186bc8d9f))) (q (q (w 0x1bea36cc7230db1 0x2a9c15246fb8e46 0x1d462ca8a268e47 0x99a039c00700e5) (w 0x53448547538baa 0x1d5e4c283368eab 0x1dd612382450e15 0x1e0613482650296)) (q (w 0x9e44e2801d02e9 0x1e3e0ca85888f07 0x1e4e3fc87170511 0xe623cac695053d) (w 0x190a3cbc4ff0a12 0x1f262d887bf8406 0x10e421f83b90bba 0x9da3e5c4d111da))))) (q (q (q (q (w 0x177c30d89c50612 0x17b449982648613 0x1f7618f82a08fb7 0x1f7e2f789830661) (w 0x252a3f0c2e50ead 0x154c2aa81eb074e 0x1fc61b088428fcf 0x112c20783631511)) (q (w 0xd044484843888e 0x24ce0b182789217 0xee43e4c7c90c7d 0x239445c4983886e) (w 0x289e307893c930b 0x9d2553c51913c5 0x10244f44b89804a 0x2b8c2134b8b8816))) (q (q (w 0x12b45c7c0e7171b 0x2e4e10085b09723 0x259c491899704c9 0x190c0fd895e972b) (w 0x2aec546495f8c8e 0x2aee2358600951b 0x2e5e0be81830e15 0x5d25ccc6130cd5)) (q (w 0x9d413b80250402 0x2e6e32386430bbe 0x16325cec0c11511 0x13ac4c74b9f8b96) (w 0x3a604a80e8931f 0x118a5d0c5df0c89 0x6045ae4ba38bba 0x1435380ce974b)))) (q (q (q (w 0x1a9e1288ad2819f 0x2e9e2da84e70ccd 0x18542888417141d 0x106406980a8941f) (w 0x2ac07782530153 0x2eae06080e09753 0x2eb6029804d0d21 0x149a5d7cbab01ce)) (q (w 0x13ac4c78bb19222 0x3041444bb3893a 0x5ec37886910492 0x6d40a7814902fe) (w 0x92c1444bb5836e 0x2ed25dcc0c1176f 0x1f525d6cbb9175a 0x127420f47d595e6))) (q (q (w 0x2eee2758526976b 0x14645cc4bbd893a 0x2f061de85b0977f 0x248c47a88bb0841) (w 0x2f0e29387870f0a 0x190a5e2c5d70511 0x76438f4bc78c2e 0x12845dd471f85ea)) (q (w 0xee401483569777 0x2f2e0c085729793 0x2eb25e6cbad0721 0x10e25d6c7170dca) (w 0x2f4626f8bcf816a 0x10e25e9c3bd0c85 0x17441434bd5816e 0x17c1a0838a97af)))))) (q (q (q (q (q (w 0x2f6e0bf828a97b3 0x1aa25eec0c51739 0x23d44714bdf91ea 0x1e443c2871711c7) (w 0x2f8e255852a97c3 0x325f2c60b0c51 0x2c4a5f3c0d301b2 0x83c3284be981ba)) (q (w 0x1ec42d34beb841a 0xd6c1c44bed8dd2 0x2fc60f58bec97df 0x8341058bd717d5) (w 0x1d66374875897e7 0x2e625fac1eb0b4d 0xc3c3784bf7864e 0x1acc54a4bf98722))) (q (q (w 0x2b025fdc5f30fb2 0x15ca15fc2bf0dc6 0x1bec1c846e38baa 0x2ffe0f3862c97fb) (w 0x30062d083470f35 0x15ca5f2c2df17c9 0x82c5ae4037806e 0x14c0734c03841e)) (q (w 0x109c1a38b8a980b 0xf442b74c078842 0xd401b4c098796 0x302e35987d8806f) (w 0x19aa606c5f101ca 0x303e30983270a32 0x2fd237bca890ded 0x14644524c118742)))) (q (q (q (w 0x30562a185509827 0x155a60bc3ed0d15 0x190a2abc3a50756 0x2fc260cc27b0bbe) (w 0x1bc43dc4bf18756 0x252a5facbf51837 0x183c3294c1d87da 0xeac2a84c1f861e)) (q (w 0x308e60585f29843 0x10f2612c543006d 0xf243274c278822 0xcc2614c4f10a52) (w 0x146442e4c2b861e 0x30be1f68388985b 0x28ca618c3f50715 0x2fc4e54a33809a))) (q (q (w 0x25e04b84209867 0x19aa5ffc1eb17fd 0x2bd40db4c358cfe 0x1d1c3eb4c3781ce) (w 0x30ee2e68c289873 0x30f620880b50879 0xa9a61fc30b0ca5 0xe843cd4c4181b6)) (q (w 0x13c43294c43873a 0x311e3078650988b 0x312621d83b709c9 0x1ede37f87b70b49) (w 0x119a625c7c30b79 0x39259fc66f167e 0xb7c6154c4d915e 0x8ac11786ee9857))))) (q (q (q (q (w 0x314618a8334989f 0x277629489dd0715 0x194a629c72d1855 0xc6a62ac72511ea) (w 0x2fec44d431b8e42 0xcd44e381b48e43 0x31660bd831118af 0xcc262dc5db0cdd)) (q (w 0x10442334c5d8e5a 0x277e4ef852a98bf 0xcc2630c1830ae5 0x130416e8c5598aa) (w 0x252c3b9830f0c1e 0x307c4a54c638dd2 0x319e204841e98cb 0x31a635687290661))) (q (q (w 0xe443fc86b3175d 0x2ebe117822b18ca 0x2f3646589f51799 0x1952635cb0301cd) (w 0x2d6419a4c6d91ea 0x31be30b864496b3 0x1c94471c8cb11c5 0xd141c34c71866a)) (q (w 0x15541ac81b298e7 0x6ca1acc5430302 0x47c0464c758302 0xd6c2324c778126) (w 0xedc1ab4c79817e 0x2bc63dc4390876 0x2ec445b4c7d8012 0x31fe1e385269763)))) (q (q (q (w 0x39a640c8cd1771 0xb4c0ba4c83964e 0xcd2642c2ab1556 0x2bd40d94c8798d6) (w 0x3226555814301ce 0x5e45ab88250dd6 0xe1a645c24f0546 0x2dc388843b0672)) (q (w 0xd6c072800d0d5e 0x118422f80bf01b2 0x3236208846b18fa 0x52417585a30ec5) (w 0x323e2558b8e8ec7 0x22c2648c60711a5 0x10ea649c4370936 0x1eba4cdc4391336))) (q (q (w 0xbb44e14c958e2e 0x29441984c978966 0x13c427586fe94a3 0x31661158c589933) (w 0x326e27884eb0d15 0x2f745448c8101c9 0x23d46238c4e9903 0x29043a4873f175a)) (q (w 0x1f0439c85bd06d6 0xc4c64c8c9b0722 0x2f0a5d6c4eb09e2 0xd046474bc3895a) (w 0x2ed62048bb4993b 0x1c442a88c1117b1 0xa1c3878713117a 0x32043d98ac10492))))))) (q (q (q (q (q (q (w 0xd042a18359029e 0x1b6a608ca9f018a 0x2b040da8249128e 0x53c64081491822) (w 0x2a7c062834106b2 0x6d44e3832c8db7 0x1b6c0eb822b05ea 0x53c0a48c810e3a)) (q (w 0x2a7c062834106b2 0x27741f68bae85eb 0xcb61a084a9175a 0x1c9439483ed1799) (w 0xcb45d6833513ba 0xd045d98b8f0952 0x10442358c92865b 0x18ce47a863286b3))) (q (q (w 0x11ac21c46db9196 0x8bc631471d8822 0xcd44c788b70a4e 0x1c4439688f50f16) (w 0x19523c5c7490e7e 0x39435985bd0ff2 0x118c39c80bf0f7a 0x290239cc35b06d6)) (q (w 0xfb41f887390f16 0x36c490473993ba 0x251e33889368f17 0x3925d6c24f0f15) (w 0x219a57ac1b515ea 0x29dc1514baf991a 0x315c39481790d5a 0x5e46444bcd866a)))) (q (q (q (w 0x322c5ab82a313e6 0xaac06d8b91191e 0x222c42b8341049e 0x17c5d78c118e42) (w 0x2dc55e4baf8e42 0x2c0406e800d133a 0xaac4ac859906b2 0x11ac63e8857049e)) (q (w 0x17c0d388670822 0x2ebc273805f1822 0x19c45cc4b018e42 0x2ebc64e889c975f) (w 0x126c3cd4c118616 0x184c4a386430b3e 0xb6464e8ac9113a 0x1aac35687290662))) (q (q (w 0x304444f834101ce 0x60417a479b913e 0xd045c88c9d065a 0x5fc54f42f58626) (w 0xbd618982f5018a 0x219c12e8c590f36 0x17c390888b191a 0x60436d432d9602)) (q (w 0x39c01686a90e72 0x145c1cc834f001a 0x146444f83130a22 0x139c62c83590672) (w 0x219c208846b18fa 0x146444f43598e42 0xd6412e8c5905ea 0xcb4580805f1116))))) (q (q (q (q (w 0xcb6255852685eb 0x149a1acc3f30a55 0x177c13c46db8966 0x2fc1ad84668e73) (w 0x39c45785288f37 0x119c2f085889603 0x1c9446582889823 0x318e484833698b3)) (q (w 0x682471c31311c5 0x32062c485850442 0x31c2566c6ad1599 0x24942104c718626) (w 0x2e2413b49258a4e 0x322611185c89713 0x251a645cb9913c6 0x10640064bd397a6))) (q (q (w 0x149c488864e991b 0x324e303864e991f 0x32161558b731909 0x9da64ec323165d) (w 0x21d264fc0b50dd6 0x1d404442f585ea 0x19041008ac29943 0x19c43098b73190a)) (q (w 0x122c2f34c858556 0x328e1ed85ca8917 0x30c239ec73d06d5 0xf2c2944c3180b6) (w 0x1d5a652c3ed0706 0x1e342934ca785d6 0x1e363c6852a9953 0x1542601cc030669)))) (q (q (q (w 0x117a655c33d0b42 0xee41ab4cad86b6 0xe0c027836a995f 0x32ce60485289963) (w 0x14aa658ccb10715 0x12c0e64c7f98fe 0xc440c28286996b 0x32e60c3828a996f)) (q (w 0x1bbc560868f17ba 0xf241e2856e9977 0x16fa659ccb3197b 0x8c419b4cbf8f76) (w 0x33060c7829e8463 0x55a661c50f08bd 0x1f3c2f7415783e2 0x331e1a48426998b))) (q (q (w 0x173433785b50ae1 0x26d2664c6290c0a 0x6ec2c34ccb8b9e 0xde2666c6490b0a) (w 0x33462bc8ccf87c2 0x133c669c4c30731 0x335e1fa852899ab 0xa9266cc3130661)) (q (w 0x19dc3004cdb817e 0x337e33a860099bb 0x10fa4c4c4071311 0x28c46624ce189a2) (w 0x33443334cc58682 0x338e1a0838699a3 0x2592672c59f0ad1 0x173c22349658076)))))) (q (q (q (q (q (w 0x149c487844699cf 0x33a62cf8550921f 0x229a675c5cf11a5 0x15e42e44ced918e) (w 0xf7c1bc4cef87c2 0x15740ba4cf188c2 0x27140ba4cf38052 0x16ac3224cf584f2)) (q (w 0x33e659088a699ef 0x161a084c3410211 0x17aa67dc58500ba 0x151c2b04cfd8f9a) (w 0x34062cf8cff8b1e 0x325a9c22316a5 0x34160688d0381ae 0x29c2683c41108c5))) (q (q (w 0x2dec56f4d09833e 0x10c0d14b7b849e 0x288e51185269a17 0x34362c7854719f5) (w 0x2fb2687c58f0bfd 0x31c3484d1183e2 0xe444218d138186 0xf3c1ea4d158d16)) (q (w 0xf5648d8572879f 0x25c268bc39309c5 0x255a68cc5430682 0x26344fd495788d2) (w 0x134432349fb918e 0x347653386509a37 0x2d3a55ac2fd1569 0x3746834d1f8162)))) (q (q (q (w 0x348e06b82a29a43 0x28aa2a9c5430aa5 0x10344874a2b8162 0xcda692c49f09d2) (w 0x19425ffc2eb17fe 0x1082693c6071206 0x1122694c4790902 0x2cd42f74d2b8192)) (q (w 0x17bc46587cc966b 0x151c2f34d2d8512 0x1c36172870c9a5f 0x34c621b80270871) (w 0x107a5c6cb8d01c1 0x94c4ce4d339246 0x34d621e827d04ee 0x239269bc4ad084d))) (q (q (w 0x99269cc4ef0626 0x89409b4d3b92d6 0x2cd659a84489a7b 0xe1a3f2c5030fc9) (w 0x19b261cc5ef1872 0x34cc3e74d3f8a12 0x8040b84d338bde 0x350e2af843c9a83)) (q (w 0x34aa6a2c4df0c89 0x17c5c84d47918e 0x184c1948b1a9a93 0x19dc4cc4d4b8cee) (w 0x35361fc853c9333 0x3823d1c69d0f45 0xf7c2314d4f91be 0x11ac2304d5188c2))))) (q (q (q (q (w 0x99448380fc9aa7 0x1f1c38082649aab 0x3566236892e9aaf 0x356e21c83b70875) (w 0x1552624cc490871 0xcc26aec7070f3e 0x35861738d5f98b2 0xcd26b1c5b50add)) (q (w 0x299c2b74d658466 0x1eb43a38a4094cf 0x359e17686de8f5b 0x17f26b4c3130ca1) (w 0x19d42fe4d6b8b1e 0x117c02284609adb 0x35c61dc85b09adf 0x35ce06c836f08c9))) (q (q (w 0x35d6208846b1add 0x16140ce83e50b95 0x3642334d778b12 0x2d246bb84649af3) (w 0xdcc2c4804308da 0x35ee02184629693 0x34aa6bec5ad02e1 0x232602f83871192)) (q (w 0x11c26bfc13d0a71 0xc4c1444d818a3e 0x33326c2c2431b07 0x15642fe4d878bb6) (w 0x392476c8ed19c2 0x32243354ce180b6 0x1c5c4df4d898cce 0xc4c32a4d8b8f5e)))) (q (q (q (w 0x34b62e88d2c9b1b 0x10e21b7c36f08cd 0x35ba247c495091e 0x90c2ec4d8f8bba) (w 0x364e3eb85ee9b23 0x16ca6cac4150871 0x151c2b24d97840a 0x34ee69d84229b33)) (q (w 0x9926cdc24311f1 0x177431f4d9d85e6 0xebc1d984371b3f 0x135c09e85369b43) (w 0x36960648d849b47 0x35ba6d3c2030b65 0x164c3014da9882e 0x18ec013827c9b57))) (q (q (w 0x15942b18a1506aa 0x18ee157816512b2 0x1f7a6d6c9130ca9 0xde422f4daf85b2) (w 0x36ce0cb81ce9b63 0x1182539c41714e5 0xb941984db5882e 0x36e619382a69b6f)) (q (w 0x84c2df4dbb8bca 0x36fe33886009b7b 0x10da6e0c04706f1 0x19cc4784dc389a2) (w 0x6541514dc589a2 0x37260ff81709b8f 0x281a6e5c2a904ed 0x15926e6c2a902ca)))))))) (q (q (q (q (q (q (q (w 0xb9c19844338866 0x3746474828a9b9f 0x3232353c3210d4d 0x3236232846106e6) (w 0x2cd26e9c21b0b95 0x11e41c84b35880e 0x11bc2fe4dd58756 0x376601481709baf)) (q (w 0x15bc2b982130311 0x37762a3878e9bb7 0x93c15580b504f1 0x78417d8c6e9bbf) (w 0x37862558aac98df 0x2c2207bc2cf01ed 0x23a41444de3863e 0x379646388cb0192))) (q (q (w 0x18fc10182c703c1 0x6c0e44de78c86 0x1dd4132401b804a 0x330e20b8cc28eeb) (w 0x5626eec5911bb9 0x1a3c36580cd17b6 0x17225edc6ef1582 0x15526f4c22507ce)) (q (w 0x308c0704deb8682 0x1d9e20387669847 0xd845b6891b0895 0x12cc17688d29bdb) (w 0x2dd61688b749bdf 0x6a634cc6901c1 0x8cc643401b83f2 0x2dc4994c8780b2)))) (q (q (q (w 0x17bc60580e69267 0x37ce19182a49be3 0x111a591c19b1645 0x16407349319262) (w 0x37de2f282789beb 0x112a6fcc16f06a9 0x5ac5704dfb8192 0xace0d382b29bfb)) (q (w 0x37fe2f3857d08cd 0x19421d3c3a70705 0x119a4f2c31313ca 0x337a700c66f0bba) (w 0x19d42ff4e0388da 0x181c277864e9c0b 0x382625588f29c0f 0x161c705c3e106ed))) (q (q (w 0x383e15686029c1b 0x16c2708c2d91301 0x383a709c3bf040a 0x13643214e1588e2) (w 0x38662ee843c9c2f 0x295270dc95304c5 0xf6429f4a55846e 0x387e27785269c3b)) (q (w 0x2822710c39f0981 0x388e61483c50b9e 0x24c2569c25515a5 0xd52712c44b0f4a) (w 0x11a43e94e278052 0xefc6cb4e298822 0x2dee1558b7a9b2f 0x36826a9c4111aa5))))) (q (q (q (q (w 0x184c18443b18762 0x300625a8c008613 0x18ea5e9c61317a5 0x76c11f463b8b2a) (w 0xe4c200423d847a 0x105463e423f8806 0x100e3388bd28803 0xe425e9c39f1885)) (q (w 0x2882621c49d0952 0x17746a14a218a86 0x137c32186471832 0x10f263ec0b50602) (w 0x306432385dd1792 0x137c05a830112ba 0x306670981169793 0x350e2f88b950f9d))) (q (q (w 0x99a6d0c71b0f8d 0x19cc4f14e1382aa 0x38b615685fe9c57 0x2572717c96b04d1) (w 0x179a266c615099a 0xee43234e318a92 0x38d615586009c67 0x38de5cd843104ed)) (q (w 0x374646588c71ba1 0x38c71cc8df1a55 0x38ee064805f06c2 0xd8420780c30891) (w 0x35766ae82669c7b 0x22e271fc4730a71 0xa1a720c0e111be 0x15c2721c2b90576)))) (q (q (q (w 0x83c1068a1b9436 0xa42ae83569c8b 0x391e1b0856e8abb 0x3240714e498a86) (w 0x393630985e69c97 0x13e2727c0c3088d 0x1122728c6ed0efa 0x92c1454e5386c2)) (q (w 0x2a8c20f4e558196 0x395e4688923096a 0x179a72cc5c30b15 0xfd44054e5b8cae) (w 0x397e2e1866e9cbb 0x14e2574cae90b19 0x19c44f14e1d9c3a 0x398e26c86449cc3))) (q (q (w 0x370a732c50508cd 0x93c6e54e6788d2 0x39a617586289b97 0xcba51cc3291471) (w 0x3166189824318b2 0x39ae30684f30c9d 0x1942736c13f0261 0x13d44a54d2d9a5a)) (q (w 0x2b743eb4e6f89e6 0x9141324add8bde 0xfec1fc83989ce3 0x39d63398bf69ce7) (w 0x39de294839f0a4d 0x383a73cc0db1ab1 0x39f64458e7b8b2a 0x39fe2c985951111)))))) (q (q (q (q (q (w 0x62a740c5b71125 0x1de2741c68f0dae 0x3a1e7108e858dfa 0x3a2640a8e7b1039) (w 0x3a2e34786d70311 0x28241e683631531 0x23641514a99914e 0x6542c885869d1b)) (q (w 0x27424c4e8f8a8e 0x317662e87f89d23 0x3a4e0ac868f0d99 0x3a5656086d50311) (w 0x3a5e42e8e6110b5 0x249274cc46d19b9 0x390274dc4e9093a 0xc346274e9d8192))) (q (q (w 0xe0a74fc331066e 0x45a750c3ed06ba 0x38ca08ec115023a 0x5341334e33876e) (w 0x74400e81ca9d47 0x3a9e2ef863e9d4b 0x125e4a185d1092d 0x3aa61028203022d)) (q (w 0x12f2755cab10b15 0x1192756c6e90ee6 0xc12757cc8d06f2 0xc6a758c1db03be) (w 0xaa4555431b83b2 0x65c1b985889d67 0x13b4274868a9d6b 0x3ae610785bc9d6f)))) (q (q (q (w 0xa94150818f1475 0xc7c3374a3b855a 0x3af619d89e89d77 0x10f2499c2a91265) (w 0x178c16b4ebf816e 0x3241444ec18bb6 0x389c2b14ec38486 0x3b1601e83769c4f)) (q (w 0x6d26bcc3731af1 0x28723eac5f10faa 0x2c9c2a84ec78302 0x3b260c081b4964f) (w 0x342e14f8d0b0541 0x37662b18dd90ac1 0x31c2765c0c91669 0x112a638c4ef0192))) (q (q (w 0x27a2766c4ef1a72 0x1c5c3194ecf878e 0x34aa319c7d90f9a 0x1c5c0648bc5978a) (w 0x3b463e688c70fb2 0x399a769c46d06ed 0x10446984e678822 0x26442304ed589a2)) (q (w 0x3b66188894a9daf 0x233a76dc24f053d 0xb8c3784edd8192 0x22ec4534edf85b6) (w 0x2e5a770c8c711ea 0x326a771c245048e 0x1b8c4df4ee59512 0x26343ec87170302))))) (q (q (q (q (w 0xbac4a54ee78f9a 0xd045104ee985be 0xc2c05f82a69dd7 0x33e61b08cf89ddb) (w 0x3361b480cd1665 0x1892599c6cb1581 0x2c6a777c6090946 0x1b8c1434ef1864e)) (q (w 0x1f643e68717131a 0x119a371c1810be2 0x6da779c0db1322 0x231c7294ef580be) (w 0x336a77bc5f30f9a 0x3b442f74cdb8616 0x6f40d14ef986c2 0x11c6bd41bd8076))) (q (q (w 0x231c4c68cf89af7 0x26a64d48ec299f3 0x195277dc6070c4d 0xc4c69c88e90f26) (w 0x1b5a77ec4ef0192 0x3c066ed8eff8d1e 0x3b34474856d13cd 0xc4c77e84ef1a72)) (q (w 0x50c13449e78192 0x229c2e98e469e07 0x381c3fa876b0f52 0x31ac19b4f0589de) (w 0x239447487929e0f 0xc4c06487938d2e 0x3c2e0a682629e13 0x271e19b89c7036d)))) (q (q (q (w 0x108a786c04106f1 0xb641324f0f8682 0x37ee2778dfa9e23 0x1542662c4ab1989) (w 0x98a0abc55502ae 0x9241434f13848a 0x13c42db864e9e2b 0x3c661a08b949e2f)) (q (w 0x134c28384690a6d 0xd042518c669e37 0x1034279844498cf 0x91c0674f1d86c2) (w 0x3c865cb85729e3f 0x3c8e0a4822f036d 0x16021fbc75907ed 0x160620a825701a2))) (q (q (w 0x15523acc0c301c5 0x2daa792c14f0692 0x1a2a793c18306d2 0x3ca654484f309ea) (w 0xfc41c583a50a55 0x15402786f69e57 0xc3c62346f7846a 0x25e04b80ce9e5b)) (q (w 0x2a22797c05f0715 0x1892798cac102fe 0x22ca799c60908f2 0x1141bb4f358552) (w 0x3ce609380889e6f 0x1f7a79dc33d0705 0x12a42954f3d8626 0xcc018874e9e7f))))))) (q (q (q (q (q (q (w 0x1a94369474f8192 0x3d0e18583309e83 0x2c5a7a0cf410315 0xc3c3774f4581b6) (w 0x3d2664c8f47862a 0xd5272bc4071cad 0x5143c04f4b8012 0x2cc4d94f4d84d2)) (q (w 0x2fb65de8bec9367 0x30727a7c5cd0ae1 0xfc42954c1d893e 0x12bc1ac4f51895e) (w 0xcbc0d48a1c86b3 0x3360c380cc8353 0x3d4e10882150ae1 0x3d5602680c701c5))) (q (q (w 0x2e6273ac50d1ce9 0xda42244f578ce6 0x107a7accd130d22 0x307a1a3c3471842) (w 0x1f1a7adc39109e6 0xf346494f5d88fa 0x3d7e27a8445079b 0x1bf637e8779097d)) (q (w 0x344c694877b097d 0x1f344638449088a 0x101c2108423074a 0x3c3a3bdc7cf1246) (w 0x1f3c4918f61880e 0x168c3134f638be2 0x3d9e4918f0e9ecb 0x6cc0db820b0319)))) (q (q (q (w 0x1dcc1e586e8831b 0xe9469484bf0ef6 0x248c20384210846 0x344c621477b8f9e) (w 0x10842768c231ed3 0x17c43e78923080e 0x56c0ea824c9ed7 0x1b3423e818d0f8e)) (q (w 0x17c1ae8d150da6 0x344c342868f0e36 0x111406380c30192 0xd841a183a5118e) (w 0x22941278db882b7 0x182c313424d90b6 0x10840ad84228c17 0x248c3ec86e504ba))) (q (q (w 0x231c20384450f9e 0x3d8c59d85f10f9a 0x29d41e3839082b7 0xe9460284431a26) (w 0x34a43ec86b30842 0x108c3eb874702b6 0x17c43e78923080e 0x17c43ec86b31396)) (q (w 0x184630887c682b7 0x1c6e222837d01cd 0x1f3446387d90d66 0x248c20384231ec7) (w 0x38a7b6c5f10f9e 0x39a7b7c44906fa 0x1acc7b58f71802a 0x248c20384230fb2))))) (q (q (q (q (w 0x108a7b5c5f10f9e 0x3dce2038f6f9ede 0x34b6696856d0519 0x38fa0adc15b1069) (w 0x39a42d24e3f827a 0xb8c0a982689cd3 0x90417387da9eeb 0x3dde73a8921106e)) (q (w 0x13d41c88f711a25 0x3244158f771072 0x1acc15a8f73017e 0xe943e688c70fb2) (w 0x20c420384210846 0x2fec4148f6d1a52 0x56c2f887cf1246 0x3dac38d415b8bd2))) (q (q (w 0x248c463842302b6 0x1f643e787cd0d66 0x3d920adc4070be2 0xca4584471b85d6) (w 0xb7c30548298b86 0xd0c1ae89e88c17 0x3db60cf85889ecb 0x30fe3028c3f0541)) (q (w 0x9a27bbc6d30319 0x3dee0a28f7985c6 0x22427bec0750091 0x3dfe429887d1cea) (w 0x12fc3b9835d0dd1 0x1bfc2a246e9874a 0x18422a2c35d06c2 0x18461ae85450dfe)))) (q (q (q (w 0x1d2a3b9c2e11e25 0x2e6223ec47d057a 0x18fc42b85ab063e 0x19cc440474b8c26) (w 0xcec1b18f649e27 0x221c5fb88509ecb 0x37260108dc89f03 0x9a23e3c25f0f8d)) (q (w 0x2e82177c14505de 0x192c6d04ba18b56 0x192e14582890302 0x2eda6d0c5c31c55) (w 0x16ac0b840cb8196 0x3e0e1e38382976f 0x39427c2c0d70549 0xc443774f878796))) (q (q (w 0x3e2e2ed86669f13 0x394a7c1c3cb1f05 0x30247284905920a 0x120e2e684831f1b) (w 0x376a7c7c32903c1 0xcc2244f91806e 0x3e4e2e882628067 0x36627cac2a902b5)) (q (w 0xb8c3774f978b22 0x1bac45a4f9985b6 0x35c068818f001a 0x93c1938921053e) (w 0x150c2aa48b5904a 0x19b46f481369f37 0x1b403785b09f3b 0x397a7cfc1170c8a)))))) (q (q (q (q (q (w 0xbec4864e5f8652 0x3e8e171894a9f43 0x1f344638d2b10ad 0x101c72883cb0be2) (w 0x22744c484b508f2 0x3e1e7c38eca9f4b 0xe947d3c9230845 0xf2c2f886fd0f9e)) (q (w 0x262423c84071d96 0x12dc7c34fa98c3e 0x262423c88571f52 0x1f7a7c3cf6b1f4a) (w 0x5947cb4fa585be 0x3eae18f8cc09f53 0x308c7d6c0bf1241 0x3e1e7c38f95049e))) (q (q (w 0x11e425584b51ca1 0x3b2c1e589891f5f 0x3e863398fa09d97 0x21fa7c3cf871089) (w 0x17546dc856f032a 0x2fc17382650482 0x3ebc1e583d10892 0x214434e88c7131a)) (q (w 0x17c476587d90f9a 0x2fec4188f87080e 0x3dca765c9890956 0x3dc43bd4faf8192) (w 0x3c4c7c0477b8846 0x231c7d7888509ce 0x1f3c3e686b31246 0x3b2c7b585f10fb2)))) (q (q (q (w 0x1b407881e09d97 0x44617d81170222 0x153c0f886c702b1 0x174400c86270d02) (w 0x30c6a187db04d2 0x23446a1cbfb018e 0x1f643e78b350d3a 0x39441e585eb05ce)) (q (w 0x3b2c28f8f8708f2 0x1dea59ac989096a 0x1f643e786b31246 0x147c2038b350be2) (w 0x8b43f0477b9d96 0x3ec0f7877500ce 0x2a2435186b701da 0xb9473882690032))) (q (q (w 0xf2c22480c70186 0x248c46384231ca2 0x1f3c3e6869d0d8a 0x11e420385f10fb2) (w 0x12dc7c38ecb0a3e 0x20aa0f7c9890ef6 0x3aca3bdc8371cea 0xc740f047e182ca)) (q (w 0x377444c49898646 0x7be0f7889e966b 0x101c6898f710845 0x14a41e28c429d97) (w 0x231c49384451d96 0x1f343eb86b31246 0x17ac59d87d90f9e 0x3b2e0f784071952))))) (q (q (q (q (w 0x3aca7b5c0c91675 0x7f43234eb382ba 0x3e062ef8b1a9ee3 0x2cec05f893910ad) (w 0x6543f8493983de 0x2fc4638445123e 0x20ec2f88b3b0f9a 0x56c0f784071272)) (q (w 0x21147ca88568fe3 0xca437547f18fe2 0x7bc7b587f09077 0x24e6339889c8fe3) (w 0x101c7c3cf650845 0xb9c6a14f95894a 0x1f3c46887d90d3a 0x377443e4d438be2))) (q (q (w 0xd6c1b0834110fe 0x248c4638423088a 0x3dac3e787cd10a2 0x20c40f784070be2) (w 0x1912765cecb17f6 0x98a7d7c5ab0606 0x2052131c2e302a6 0x19cc2f484411c7e)) (q (w 0x107442d8f950a1a 0x1f3446384451a86 0x248c20384210936 0x2cec06185f10f9e) (w 0x2e146ee88969c7f 0x101c211835b06c2 0x11146a1815b1cea 0x248c20387cd118e)))) (q (q (q (w 0x38fc59d85f10f9e 0x3dac0f787f11d96 0x2cd4485415b83de 0x1114211835b06c2) (w 0x1f3c3e68923118e 0x101c7b5885d0be2 0x56c5fd883903de 0x7be1278dc682b7)) (q (w 0xe1a3f8c2110315 0x64c7c24b358686 0x350e16b81e09677 0x3dba71fc3431d79) (w 0x231c49187d90d66 0x17ac3e784070f9a 0x31c71f84229d7b 0x248c2038ebd0186))) (q (q (w 0x13d427985eb0f9e 0xe7c1c1415b82b6 0x112401783869d7b 0x1d1c3e688c706c6) (w 0x101c4c54ecb8fae 0x5946cc498b8bd6 0x377458e8e8e9b33 0x194475c832e9ed7)) (q (w 0x262454e81e09edf 0x3e165f5832e953b 0x161c58e83231a79 0x3d8c2f54d3d8f1e) (w 0x56e4c5815b080e 0x9944c5c1ed02b1 0x13d471f4f6384ce 0x3ec647a8d689f2b)))))))))) (q (q (q (q (q (w 0x33023cac24f0f29 0x9dc4e286eb1312 0x3440064cc1849e 0x394c48d8b6c9f67) (w 0x164c70685889f6b 0x162458e85869c1b 0x3ee63a083869f6f 0x180a7ddc5951c09)) (q (w 0x31c3474fbd8b2a 0x179c051800c9f7f 0xe9437e4fc18a92 0x26243758eb29f87) (w 0xbb43414eb38646 0x56c44d46838c0e 0x26343f58cc89f8b 0x2c643ad897b09ce))) (q (q (w 0x340a58cc4b914ba 0x330666080ab0162 0x3f146608eb315bd 0x19dc4dc83769983) (w 0x2622664c6030b16 0x3f02759c24f138a 0x27e60c7819513f2 0x58c7598b7b053e)) (q (w 0x93c6e68abd04ee 0x6c4c44eb39f8a 0x1a0c410401b853a 0x22747e3c4071f83) (w 0xa7c0c789f31f93 0x26c05d82d30036 0x3f14127841d1d66 0x2d6c2f34eb39982)))) (q (q (q (w 0x2ec0ae8549013e 0x27cc1698ac30fc2 0x7bc5ab8a291f92 0x3f14127841d1d66) (w 0x346444c4eb39982 0x17fa7e5c8911f93 0x2d4c7e585931992 0xa7c3ca831f13e6)) (q (w 0x37342038441083a 0x50c12789c504ee 0x9dc6e689f9157a 0x1e5655e8163049e) (w 0x22440e885931f91 0xe4163831f11ce 0x50c3ca8b7b0326 0x373455e8277138a))) (q (q (w 0x2ea3cac24f080e 0x3200dc09b0036 0xa7c00d88e785a6 0x2c9200dc09b049e) (w 0x209c45288990972 0x19c1ae8a2493f3 0xeb430481f50892 0x1fac07f86290c5a)) (q (w 0x25ec02d86c5118e 0x297406f87650eb6 0x37e203881f0972 0x20747448fbb08e1) (w 0x37c58c84411f6a 0x37e16c8407083a 0x223c2568fbb1109 0x225c2038fb5164a))))) (q (q (q (w 0x3c4fc80df116a 0x2fc13f89f3001a 0x6540c781790136 0x3acc3ca801b053a) (w 0x239c20e8fc51982 0x330475987950136 0x26c5bb401b9f8a 0x3f1420e87950036)) (q (w 0x1a5200dceb31982 0x76206fc27713e6 0x173435c8571041e 0x3f43148be50586) (w 0x1b144c687eb0666 0x1d943ad897b0e5a 0x229444c84b914ba 0x78c1858407104e))) (q (q (w 0x76406189f883b3 0xb1c4f981e1064e 0xa8c0bc81ef05b2 0x7661278adf16ae) (w 0x15240f08b750019 0xb4c56187e102ba 0xa8c0c980df03b2 0x6c0f78adf16ae)) (q (w 0x93c7e28cc11d66 0x19c4486401b908a 0x76633b8e1681bf 0x2c722b8cec503a1) (w 0x164c46c878f0446 0x1e5615185e3054a 0x45ac5930bfd 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,220453289377796),(13,6789226070771495510068),(25,12617964804666367746055),(27,1612345298024325127),(46,1121523314164293729),(57,4422080338314117699579800034803847),(75,841827035181132539737149587460),(76,15975249690491451785235),(82,100067639189659),(84,968371786755506323),(101,1396163717401862163),(102,13209409044479287418887),(103,3173083187703512612868),(111,1148557009912299708),(116,1270064574820999191),(123,981889732597473426),(132,3984951634066867372068),(136,76472675441732034132869265),(142,8228238752157111845004),(171,881501563282706316697627066372),(173,8120885333),(180,828761848849604741),(182,1878069772278399068),(185,1720444882952634419),(198,732949363068065805943653335046),(212,792375319181330021054232731685),(214,9371909852130196578344),(215,11843025890646184722440),(221,1121523314164293758),(222,1035925232752582793),(223,136903762042976),(236,9335178538108174434461),(247,8523224525002711048342),(280,175925887344657),(286,11879645328),(287,15034097808),(294,76169005104756330836492342),(304,27807507699143586621923340),(305,1387164214124494893),(345,136351858475049),(351,19042574141505591390339090),(353,155039394127890),(354,126941712344346214680379418),(356,1135011022027194523),(361,1121499673590669445),(362,124258908332187),(375,1387137825308483613),(378,1026920227353051177),(381,139100905914525),(387,175925887311889),(388,9408969982265559056532),(397,4648863265240792809516),(399,140200551833772),(406,1585335794821480533),(419,107606942186589563183054925),(428,1585335794821341201),(439,8191322758109539254407),(456,224306412503116),(467,1477240606530576454),(472,9445872495206566863053),(486,14093884498192559104071),(487,68629144009654251201440942259461283910),(489,1153060609605738557),(490,1544791303614152742),(507,3542180230654153293840),(512,1026939476591943827),(513,1148557009912176828),(530,27808430166961558508511244),(532,77380439978837199902269574),(537,70126147164367078200475797),(556,1126024165952250003),(558,32988570238984),(574,15053110685878018875453),(575,1585320401255923739),(577,108203509989015271401840716),(579,3449173),(581,1126024166489415858),(582,2941225),(583,986407079945396372),(584,1333121018595975206),(585,9371954918370892693659),(587,562997787881807901),(614,1153060607526084765),(637,4649007398023202455628),(674,3689794720588882346055),(681,1603340847884836900),(683,1603336998922854436),(686,128106796458149),(696,574468863360720706075104714918),(704,117110270566547),(748,1878068121400131634),(773,208915598770235),(776,562167408009590360131198339197857029374002),(793,13909417040410885677094),(797,636377653938286083874718392489),(805,562214267069036816479660004715971211501590),(812,192970331111500),(813,1400667318371532822),(832,213856219611140),(833,572025877857714205),(834,216055242866692),(835,27649032200),(836,896317493198864519),(837,217709342736460),(838,213858904293420),(839,222652312633348),(840,224851335888900),(841,7748447747163028619411),(842,76169374120719644240347284),(843,1720444885033271351),(844,1153058409375260853),(845,8560118009300698333224),(846,3547445),(847,8301953676907440742550),(850,216057927548972),(851,9408965480865357799581),(854,3449113),(856,3514649),(857,3547417),(858,3186971),(861,3318043),(862,3350811),(863,3416349),(865,3514653),(866,3547421),(868,3219749),(869,3252517),(871,3350821),(872,3186983),(874,3252519),(876,3350823),(877,1585335794821480477),(879,572025878327296055),(880,8302025743849005645984),(881,4464575975086398824489),(882,3547433),(883,126035017979635242799349786),(884,307038147393944828785136803868),(885,103915996954781),(886,216060075294796),(887,222105241501740),(888,224854020571180),(891,14811038588914363713847305),(893,3350833),(894,37480242601799905253621788),(895,222657145061452),(897,279253416688271382),(898,8560320698774472663204),(901,2140029502323630850052),(902,29140413816854),(904,3481929),(907,3547447),(908,218259904036963),(909,1711436586065633325),(910,1121517267924459668),(911,37478951172067865758367772),(912,2031657),(913,8523251547150365327510),(918,3547457),(919,3219805),(921,3252549),(924,1130504673687797908),(925,3285319),(926,15053002578593220976646),(929,12545173125541533229092),(930,2695449),(931,3514697),(933,77380661434350473758605366),(934,3318111),(935,12618969110134265028615),(936,76171514145718916993065096),(937,169331434889252),(938,13135468948546837192745),(939,8120664112),(940,153937466515464),(942,2793494),(943,1711436586065690677),(945,37783433323425291303231529),(947,3800484190580992409622),(949,3449175),(951,50583239802902),(953,1387177408666705956),(954,93089501958331363569483780),(957,9408852879875328360488),(960,93089501958331363569770502),(961,68915560935102388437680265),(965,1148536114828992690),(966,66526963794000),(967,8560329705973257527465),(969,38388006882169101574660118),(970,628948804112468715316786282646),(971,140202833862860),(973,999917328869679127),(974,3449189),(975,3481957),(977,2924853),(978,1040455769877504071),(980,3449191),(981,3481959),(982,197367035363369),(986,2990429),(987,4021840617514677665836),(991,9445872513899875238061),(994,1121523316177961144),(995,124826092322162294972129317),(996,9445872513899271258316),(997,77380587534781988810170516),(1000,3121529),(1001,9335065929974743187604),(1002,544961945942671368),(1005,66524480446514),(1006,9408668240540568223894),(1007,8120680508),(1008,1031427681043259561),(1010,68010194893611054185111712),(1011,7220787912409933663545093641322532),(1015,8560320698775009263749),(1016,10847144917140509089798),(1023,175930249486384),(1033,423386198426591254),(1044,1153061709319823535),(1053,1148522921024987293),(1056,4026925078),(1057,14648255077280829849604),(1060,141304358969440),(1107,1540287703718486098),(1108,12618036870511105556559),(1109,626473226892776360600414953525),(1110,972895731307806868),(1111,2892057),(1112,53332622934024),(1113,855785096552554646),(1114,1153058409308160169),(1115,1720444885033271358),(1116,1540282755446382614),(1117,1720444882952806462),(1118,3416421),(1119,1265563178176659478),(1120,423386198426435592),(1121,169328817659957),(1122,9408812373322977894598),(1123,3383639),(1124,3210102802482377187369),(1125,3383607),(1126,2547993),(1127,34088551882774),(1128,3416445),(1129,4612235510914550038588),(1130,1589839396126687324),(1131,4612235513113774637133),(1132,1071984270166614182),(1133,18791194679),(1134,1153061708313116883),(1135,2810137),(1136,1265563178176757782),(1137,1860056471401062422),(1138,12655038443398636167190),(1140,1540282755446104086),(1141,3579091736498750930966),(1142,5192923331458787924176897320853652),(1143,1396149973036736534),(1144,1153061709319864540),(1145,186923151450197),(1146,3383679),(1147,38386863152508585411797014),(1148,169328347856925),(1149,169330361147421),(1150,549711270910469350301679886478),(1151,1148557009912430812),(1152,1612349146651205702),(1153,3137657),(1154,1535784103621312534),(1155,2531613),(1156,3121473),(1157,1144039658134085701),(1159,3579091739247999860758),(1160,3137889),(1161,210562987049040),(1162,188571949088836),(1163,1148557009912398040),(1164,3449141),(1165,2941271),(1166,10920927384338228887560),(1167,1148519072331514006),(1168,1148519072331612310),(1169,3416405),(1170,436900847076155474),(1171,3514721),(1172,436900847075967036),(1173,34088887427122),(1174,169878707732528),(1175,1013428677844287638),(1176,115465033918161135642271766),(1177,7859137233649826865285),(1178,1544804499364626526),(1179,1153061709319864508),(1180,141304358772860),(1181,837769048171552933),(1182,1720444884831944759),(1183,3137857),(1184,1148557008301686972),(1185,4612235505416387600413),(1186,571987392601653286),(1187,1148557009912430780),(1188,169328482099236),(1189,3320765255823988736044),(1190,846777897163399315),(1191,959370087072440467),(1192,117110136283270),(1193,2531449),(1194,66524144902180),(1195,1013430876867567764),(1196,1121523864994226360),(1197,1603336997244919844),(1198,9445872513898734067869),(1199,9445872497403912134830),(1200,9335025395928627650708),(1201,121510330744989),(1202,1044962122310688903),(1203,3416373),(1204,22078996488),(1205,2793781),(1206,187470289715236),(1207,3136315825087020679204),(1208,3726683702387559399460),(1209,436899747094724676),(1210,8781695141206178586793),(1211,9334881264245931221125),(1212,7010591510958125162646),(1213,3514709),(1214,1148557009912398008),(1215,1153058409375244457),(1216,1153060607593250925),(1217,5192923331761314540496532849467602),(1218,38386863152510234679238678),(1219,8120680496),(1220,12819292332),(1221,10773348932546904498180),(1222,3383655),(1223,1720444883154198590),(1224,950360688727212182),(1225,9335052421375286984858),(1226,139103053660317),(1227,186922681532467),(1228,9335178538108174377117),(1229,8043753310768959438996),(1230,108312969494662),(1231,563016479579717661),(1232,115465033918152339079282710),(1233,855785096552300595),(1234,10478313637150787346444),(1235,180875367694404),(1236,391847256468676661),(1237,1860016886029533206),(1238,1391642524783001622),(1239,3121461),(1240,4612235510911798231069),(1241,8449599696438547423365),(1242,563017031751532604),(1243,21476286524),(1244,8523404687681584226503),(1245,1157563659545469103),(1246,162730942472230),(1247,1396185707164614694),(1248,571990141716283430),(1249,563017029805129788),(1250,828761849185280148),(1251,270242368673054728),(1252,138554371514540),(1253,18790817814),(1254,169330361204789),(1255,83023128215684),(1256,3375112),(1257,4095636601008770613294),(1258,38387490409365485067534399),(1259,1612349146651058246),(1260,1724930340168548422),(1261,3449161),(1262,436900846270709768),(1263,436899746759098376),(1264,436900846270726152),(1265,1153061709319880926),(1266,1400689311288770615),(1267,4686022490508124414007),(1268,3320765255821304053764),(1269,1711498158918287452),(1270,9298203974172413624516),(1271,76171071437359852419358856),(1272,42706581388693543860147165085721600169),(1273,139100905971886),(1274,3449129),(1275,626453277144609765429198618758),(1277,15237506057473788264470),(1278,175930249560093),(1279,4612235510914415722556),(1280,1711436584052219964),(1281,76170886956420413016080517),(1282,1387141674270367780),(1283,828762948898160788),(1284,12618144956902162448454),(1285,2793801),(1286,62870636653085369849487502),(1287,139102919516317),(1288,99517816225964),(1289,175930383720496),(1290,9335097462319832735908),(1291,1531292598621872157),(1292,1139534964633067667),(1293,108210298332287599078989862),(1294,1396149973036736550),(1295,71333560125763488272449669),(1296,13134545706772720951337),(1297,4686022487209388245054),(1299,1720444882952609847),(1300,828762948898046100),(1301,99516339626118),(1302,1126024165750956215),(1303,1153058408905760952),(1304,229254349103172),(1305,153935319212039),(1306,3121495),(1307,3514711),(1308,9408839390520346411162),(1309,9187334333253415149718),(1310,1711436584052031539),(1311,3579091739247999860806),(1312,180324605132841),(1313,1711437685778645084),(1314,1396185707164639270),(1315,1139534965237235890),(1316,1531277205324840989),(1317,29140413874184),(1318,169333179736117),(1319,235303877402677),(1320,563017030878871612),(1321,2293765),(1322,7674633757517434462344),(1323,68723637919794),(1324,68723637936181),(1325,1153058409375523029),(1326,1531292598487629853),(1327,115457101795687044351639596),(1328,140204578291884),(1329,1878069770264739893),(1330,1544764912113598486),(1331,1724939137335443526),(1332,1153058408905744568),(1333,1044962122512515238),(1334,136903762026582),(1335,1265580222016356412),(1336,1121523316177813670),(1337,120411020517526),(1338,180325276237865),(1339,18791718920),(1340,186923755470933),(1341,1531279404817883218),(1342,136901614182452),(1343,201764276387884),(1344,3121493),(1345,2293911),(1346,14021056788618216644668),(1347,66497856833787026402869393),(1348,218254266122244),(1349,209463743840341),(1350,563000536660934709),(1351,3407880),(1352,68725651447861),(1353,136901614297140),(1354,2293801),(1355,141304224751742),(1356,56827072960676825969641413021031088132),(1357,1144052860663316653),(1358,67102135280663800793243798),(1359,279253416017051656),(1360,1026920776303419446),(1361,14020088513049064480837),(1362,7010591510958058078358),(1363,1153061709319880919),(1364,436899746759098436),(1365,846777897297813668),(1366,15385147558010427047996),(1367,1376265),(1368,1040433780048076967),(1369,18791858198),(1370,8449437548707872874653),(1371,130306356584580),(1372,130306356584585),(1373,1153058408234655928),(1374,1121496924677243028),(1375,68725986992181),(1376,217707194990636),(1377,1121499673590669476),(1378,9482747975546707083364),(1379,141304358969468),(1380,141303955308668),(1381,1148538865957093533),(1382,18858098736),(1383,436895898468384797),(1384,2531609),(1385,9224227824150620070045),(1386,11275468809),(1387,1878047778421514276),(1388,154487894016080),(1389,53332488617992),(1390,66525822763076),(1391,1121500773102297238),(1392,9335097462319832473764),(1393,2793753),(1394,154487088627780),(1395,23018520584),(1396,77077544414117043620905126),(1397,2810165),(1398,12988039205702968508501),(1399,1585320401457291293),(1400,26297162157928486757777430),(1401,3481897),(1402,216195324652470280),(1403,1265559329550417942),(1404,47834460635191),(1405,187472101801992),(1406,1148555359906676919),(1407,238047824592932),(1408,53332622835720),(1409,2629913),(1410,2629654),(1411,4161142806),(1412,1153061709319880894),(1413,1396146124611698710),(1414,8302007728900404797638),(1415,1013430327178879174),(1416,1139532216055480524),(1417,968374535333134468),(1418,139103053717710),(1419,1013431976379195542),(1421,1153061709118447806),(1422,139654017376430),(1423,38387490413869084560539692),(1424,1612345297018077222),(1425,8781695141208258961583),(1427,1265570875697807428),(1428,77379554463061318959366301),(1429,77379554476576516559077533),(1430,828762948695810071),(1431,8523251547150365376687),(1432,572025880273715260),(1433,161082346160172),(1434,1477227411719389189),(1435,544992186069606422),(1436,1612398074918617126),(1437,855785096552456327),(1438,572025880273731646),(1439,5172633490890096238072543470485671),(1440,14362140743),(1441,1153061708313157822),(1442,1022420481855627428),(1443,1022418282630906004),(1444,75264192600716641195188359),(1445,8191210148874247389329),(1446,1135011021691650204),(1447,8449437547608159715461),(1448,1153061709118161007),(1450,77380661434325732129390767),(1451,828762948898250902),(1452,572017632124321840),(1453,76473819184913246393303190),(1454,1612349146651205670),(1455,382851053001408520),(1456,828762946816958503),(1457,9664077865),(1458,210560637960240),(1459,828762948696850495),(1460,8191183131675536392342),(1461,1612345298226036774),(1462,1612345298226176038),(1463,97318457376933),(1464,1711437685778513980),(1465,77380661434328480975610037),(1468,116558702747783),(1469,1121500773102297223),(1470,77380587633865579531305157),(1471,1720444885033402430),(1472,1135033560404377661),(1473,1153061707238981804),(1474,1135032458745126981),(1475,125355601207437),(1476,846777897163571333),(1477,3136320334185749331972),(1478,50583239688214),(1479,50583239688200),(1480,436895897662758920),(1481,130307430383781),(1482,1878047778421571637),(1483,31131979875570177766735876),(1484,1153061709319749822),(1485,633901773084911518939671339176),(1486,1787959290179403780),(1487,76775312959217785179062438),(1488,9335083946570597949613),(1489,1130522268155822230),(1490,13208364209366676987945),(1491,1153061709117513823),(1492,118209647976595),(1493,18790932499),(1494,1148536114828992693),(1495,1148557009912316094),(1496,4686035998008270356542),(1497,572010485097603134),(1498,1531277205727518788),(1499,76473302878739515617616004),(1500,170428463505427),(1501,1585336894333083677),(1502,1585336894333083733),(1503,1153061709319692478),(1504,130307430523052),(1505,4685909895568832315421),(1506,103374594950228149008785430),(1507,1153060607593251003),(1508,9445872501803636400285),(1509,13208332681418425950249),(1510,55617340012278741486346248),(1511,8117540287063797440669),(1512,9335025395928627847325),(1513,1878056575655616589),(1514,8117540287063797440645),(1515,1396183508611162150),(1516,1477236208819634217),(1517,421966752096624259329823143097241952206852),(1518,218256749289476),(1519,3137817),(1520,13023973324872827199510),(1521,1585335794821406800),(1522,208915598639163),(1523,14429642884),(1524,118209782145156),(1525,1720444884831576111),(1526,7139722654736088710976728262606892),(1527,180333262274568),(1528,4575283473772683313201),(1529,14094708658021262041135),(1530,37480722140567033904218156),(1531,1153061709319749815),(1532,38386715538020300621201452),(1533,991273),(1534,167681563672652),(1535,1711543788650594349),(1536,1878069770868924493),(1537,13209309965288424849455),(1538,18790817797),(1539,102762421323924269376258052),(1540,1612345298024915023),(1541,3088665),(1542,8120352776),(1543,1153061709319692471),(1544,70126220933327874010955926),(1545,1135029716073300092),(1546,1603340847884836932),(1547,1783478784793124940),(1548,71637267518359673010102420),(1549,200664764760108),(1550,309514329703929954547395837996),(1551,210015244501051),(1552,13134536697925876686916),(1553,991254),(1554,1612345298225651719),(1555,990910129817288852),(1556,14094897809210108289103),(1557,175930384293947),(1558,1004420926618452022),(1559,1477234009393643528),(1560,180326417072145),(1561,18791718953),(1562,77078319285482020820205758),(1563,26391030824968),(1564,66525151657992),(1565,14094897809208564785231),(1566,8117535783463230546077),(1567,945862056898437423727169757278),(1568,968378385771675814),(1569,1837521980522930254),(1570,14093884496543492988990),(1571,1720444884026376251),(1572,623989487689483388551901184148),(1573,1837529677708247086),(1574,23689609224),(1575,222105241526313),(1576,175930383663151),(1577,238052791263291),(1578,572024229194088508),(1579,279249567927812104),(1580,4685743240939995267094),(1581,1148548762098712766),(1582,25703202876),(1583,999917329072046230),(1584,13208332681418425835527),(1585,25568968752),(1586,945824576877196547209141010476),(1587,1531292599561445461),(1588,4161241110),(1589,2629640),(1590,1860056472475123774),(1591,9335115471767049961629),(1592,572010484828921904),(1593,1477236207812411397),(1594,10920936392636995239944),(1595,7674638251220450508936),(1596,999917878961037335),(1597,8412688192243149996164),(1598,9445872502353392214173),(1599,193520556802127),(1600,70126220951332925597876358),(1601,2924552),(1602,77078356174455570743861416),(1603,4161085457),(1604,131407076245695),(1605,9445881522747927675086),(1606,8523395679932774531204),(1607,4686022494356415168604),(1608,4686035998008270356540),(1609,1720444885033402462),(1610,2941239),(1611,563017030140674077),(1612,1824027674583752780),(1613,1783495277937418316),(1614,1040432681274720431),(1615,7859141737249454276765),(1616,6493974569610130817159),(1617,139654017458350),(1618,1585447395251576900),(1619,68727597301805),(1620,66526963810396),(1621,1603350193599430733),(1622,999917878962176071),(1623,130307430326404),(1624,99143944944950097314693188),(1625,13209454080476299665487),(1626,8560081976655523119113),(1627,1396172513025081391),(1628,11437445226701466550279),(1629,6287802010311564371225781291073540),(1630,1612345298024800335),(1631,1765480330611507246),(1633,1148538315999994054),(1634,563016480653582421),(1635,1531279404817883141),(1637,563016480049487932),(1638,9408961004756541432034),(1639,131407076188294),(1640,77380661420841873899577478),(1641,1013431426489106636),(1642,123709890928846),(1643,193520556818449),(1644,175930383761463),(1645,828762947890700311),(1646,1139547610023657656),(1647,1148554809278398648),(1648,18790662161),(1649,1477236208819552264),(1650,1044961020786016365),(1651,1540298698834763798),(1652,1603411766250586180),(1653,4612122919274464043068),(1654,1860043277261791314),(1655,131407277514926),(1656,69521204589670402033369222),(1657,1049447026616762533),(1658,68915560935102388437680260),(1659,9335178527112722612397),(1660,1860043277261791270),(1661,9187550532977523703905),(1662,3375225),(1663,1121526065091354820),(1664,1121523316177797229),(1665,100615448576132),(1666,12282159236),(1667,972895731307823254),(1668,9187519006128649724039),(1669,69520245219352135872135336),(1670,1121527164602982497),(1671,1153058409308528824),(1672,4575283472122610548773),(1673,224855966539780),(1674,103366625970308452287348740),(1675,8265136760400524206236),(1676,463926292661288996),(1677,9445872506202488479932),(1678,1616862093402554430),(1679,8449437547608159789189),(1680,7969961830873688367239),(1681,828762948696850567),(1682,563003285842878486),(1683,572025880273862718),(1684,186923352809557),(1685,1540278906820018231),(1686,7748648029807154386458399899836438),(1687,1126026915805282482),(1688,990910679573217413),(1689,544986138151632964),(1690,544758000333941088814342766726),(1691,1531277205324726301),(1692,12655038445049581330454),(1693,3136315825087490465842),(1694,42207694957195736802066763856689234070),(1695,9445881514501254799550),(1696,1067452079008948356),(1697,75564874335436931207626906),(1698,9335178530960543547549),(1699,1860034480363323447),(1700,436895897662857245),(1701,1148557009912340655),(1702,77379554490087314904318097),(1703,2809878),(1704,972895731106570390),(1705,1121518367436087446),(1706,3394471154680613543962),(1707,4501446951832616607794),(1708,1121520016703504534),(1709,972894631594926228),(1710,3726683693039764258852),(1711,279256165937201174),(1712,4611965271844411818006),(1713,1612420065151172678),(1714,175926021529617),(1715,572025878327255069),(1716,1720444884832075831),(1717,1153058409308528856),(1718,1148554809748234456),(1719,999917878962176135),(1720,130307430326444),(1721,999917878962151559),(1722,1121518367436087431),(1723,76775349875234927529214087),(1724,1040453574143393927),(1725,972895731106242695),(1726,71637304344289428509073540),(1727,9445746397716005191837),(1728,119311374647393),(1729,1396185707164614678),(1730,1396185707164639254),(1731,9408970018003512787175),(1732,9445881521098660233422),(1733,1616862088905768998),(1734,1720444884026638391),(1735,1130525566757953671),(1736,15385134050509878386741),(1737,3506297),(1738,990910679572709523),(1739,16913375373),(1740,8560329707622390735017),(1741,169328482099229),(1742,1387177408264028189),(1743,1153060608667254995),(1744,9408979015306290380975),(1745,8302034751047790600349),(1746,1396185709312139317),(1747,138554371571901),(1748,999919528296767623),(1749,1121523315305283753),(1750,4685968444013859700798),(1751,12684566590),(1752,69521425955105635693084806),(1753,70126220762165797121491079),(1754,999919528296767638),(1755,175926021627933),(1756,1148518522240155798),(1757,1148533915738488982),(1758,1648386740299874343),(1759,1148557009912266936),(1760,126457663250599),(1761,9335065929974743187652),(1762,1148557009039925461),(1763,8523224525002509721750),(1764,98967322140813),(1765,846777347407683732),(1766,1031424932129874068),(1767,175930249560117),(1768,15237433991081509568534),(1769,139654017433777),(1770,1837528577726980174),(1771,1153058409375604949),(1772,71335183677961894102401192),(1773,886453927976544622506294968326),(1774,1040457421293019305),(1775,9187437916045448609949),(1776,15385147560759206117436),(1777,9445881522748464226476),(1778,1860038328989499447),(1779,9445872513898734149806),(1780,16040902799),(1781,1603336999258464292),(1782,3800484194429417340950),(1783,563017030140936221),(1784,991240),(1785,828762948495523990),(1786,18790817809),(1787,950360688592978068),(1788,8449563661043385147557),(1789,12618144956902162350135),(1790,9335097462319832539309),(1791,619042261483807790925434208406),(1792,77077802650529023699435670),(1793,1148554809278390456),(1794,1148554809748234424),(1795,14093884498193632993367),(1796,1531292599292977237),(1797,131406002446470),(1798,75264155684703894810968198),(1799,1121523865061089449),(1800,1153060607592603709),(1801,1387164214124494853),(1802,75264192569184845861150889),(1804,1130524467044843668),(1805,544968543817842724),(1806,9445746396616225054880),(1807,1585336894333091927),(1808,105181121517887267174752284),(1809,945892588104301574292467490895),(1810,7748727289405614060789395989651478),(1811,71335183677961896250147013),(1812,1139534415213011092),(1813,1148557009174143198),(1814,1153058409375260841),(1815,187470759501860),(1816,1126026365982359730),(1817,1153060606586691772),(1818,1153058408301519029),(1819,42540427879313281804546336867707404456),(1820,1265559329550417975),(1821,463918595878346793),(1822,188023401275411),(1823,3320796782121629925382),(1824,51682885672982),(1825,1396149423549374502),(1826,108210298300736012535848998),(1827,1612349146651181143),(1828,1612349146651205719),(1829,153937466810376),(1830,1148557008368713906),(1831,1540282755446358035),(1832,4649011904371877331020),(1833,1540287703248683030),(1834,1396163716931960851),(1835,15385147574503235821645),(1836,9408884439712303276198),(1837,9482775003198496850098),(1838,9664471121),(1839,1148555359436914863),(1840,1148557009912447198),(1841,9335178530961348853917),(1842,9408852905719624155286),(1843,1139534415213011140),(1844,940944446718709457690255130700),(1845,1720444884026613847),(1846,8302034716959037333646),(1847,38386900045993434027507756),(1848,169328817692725),(1849,123709689569425),(1850,140204712927415),(1851,193520556818509),(1852,1121520016703504567),(1853,1121522215793647785),(1854,1121515066753359972),(1855,1121524411662123108),(1856,126452360929359),(1857,30829305680793252013326340),(1858,191870819483724),(1859,307037240588872628475169177628),(1861,16322195845417701916852228),(1862,71939646596753318401589398),(1863,1071983720276615337),(1864,75566055071195379098886291),(1865,30224768984008543076139012),(1866,17531416839961858464342022),(1867,75264413921088933163139126),(1868,1139547610023649464),(1869,436899197473169490),(1870,51682885673015),(1871,1819630175345106985),(1872,1477234009930588228),(1873,1387164214124494889),(1874,8560118009301034123397),(1875,1153060608667254963),(1876,8744747577974843482260),(1877,71939646596761015184359593),(1878,29017651170518961356374044),(1879,67103352950438941372235908),(1880,103915929854108),(1882,8560329705974398263431),(1883,1783478785128718412),(1884,1648378493358686257),(1885,9408965508355497320620),(1886,1477231810236170308),(1887,8117526774614708363397),(1888,1022421581635739802),(1889,1396163717401862197),(1890,117661570228361),(1891,11437445230550093045801),(1892,10920936392637465042952),(1893,1697904893777969159),(1894,4685909891719534927894),(1895,28715308994614063085436932),(1896,1697904892972613687),(1897,9187491977934352736390),(1898,9335065929974877429893),(1899,67103352950426848959185046),(1900,27203708975712865310138412),(1901,855785096552554662),(1902,47832917008437),(1903,224854221955118),(1904,15237582618667923464254),(1905,31131795439656287464644612),(1906,38386973868998523199995908),(1907,13909417045359224873001),(1908,4612091385279905505326),(1909,13134545706773861802025),(1910,824256599484260375),(1911,1711436585126027349),(1912,1153061709118447799),(1913,8191322751510926254246),(1914,162730942472228),(1915,544992185599803414),(1916,544992185599639607),(1917,1711437685778645052),(1918,572017632325853239),(1919,162179173105668),(1920,7261357683376656168054850616082436),(1921,169335864131637),(1922,4686036005155699957847),(1923,4026925064),(1924,572025878461734967),(1925,11363649245956354228265),(1926,126457663250575),(1927,186923755413586),(1928,169337474687026),(1929,141304359002208),(1930,1396149973305188390),(1931,14093884496543895789647),(1932,1878056575655444533),(1933,8302003224201131196573),(1934,1540300898462031959),(1935,25993897608793307228454916),(1936,7261357683376656186071449692422148),(1937,1333121018059104264),(1938,13134536697925339521029),(1939,13208332683068834127879),(1940,38386900045993431342825476),(1941,1585447395251560456),(1942,210015244632123),(1943,180325276221481),(1944,143617668984422448746939432964),(1945,1711436585126060123),(1946,855784546662424726),(1947,117661570228375),(1948,57732701861173651116753032),(1949,1477236208484065350),(1950,69827109027895),(1951,1585320400853270605),(1952,30829748429675369062522886),(1953,21476401212),(1954,1013431976379195575),(1955,222109872152620),(1956,4685909896117984157740),(1957,116561924366483),(1958,11363464594522871504902),(1959,1612356293946564646),(1960,193522435891277),(1961,1612345298024652847),(1962,153937466695687),(1963,1148557008301703358),(1964,123625283092460846325055492),(1965,123324527485169476584439867),(1966,15237452008780970213426),(1967,115465033918169381509677135),(1968,186923755429973),(1969,93098061459254595981475844),(1970,3320805793169309999122),(1971,229254953082962),(1972,29319882611912369523318788),(1973,9371986446864738533545),(1974,8560329705973257527431),(1975,7748786737422446591969367220011068),(1976,9445872506202152607909),(1977,12619104324228106330134),(1978,169331569106989),(1979,970634455073768626038872539142),(1980,169328347815972),(1981,169328347815977),(1982,7305658333200229924999),(1983,9335079391288017813558),(1984,1153061707440439475),(1985,180326282944580),(1986,115464222261428487344062511),(1987,102762015473036649898237970),(1988,1819488887966720044),(1989,1153061708313157854),(1990,886403153092120822377360343116),(1991,140200551858348),(1992,886453927976544622506294968343),(1993,1387176309222187044),(1994,314465485287508230436452188166),(1995,1040457421158686884),(1996,222105442885678),(1997,1603338098971279396),(1998,77380661330763831890411670),(1999,5132068668660404439587100711616657),(2000,9408979012007419560093),(2001,27203708975711765798494254),(2002,68727597416507),(2003,229253879316548),(2004,1040457421158785193),(2005,77075810226508335091646633),(2006,1148519072331612183),(2007,9335178527112722489501),(2008,1860056473280561207),(2009,100615448477828),(2011,9371990951566763212966),(2012,228703116754952),(2013,9408960999808268959913),(2014,1121522215793655977),(2015,1824005679384510468),(2016,702631369247465554),(2017,37480242601799905253564444),(2018,16643711061),(2019,702631369247481941)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2753263,get4 s2753263 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2753263 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x211a473c16115c1 0x56c00d82ad0552 0x211e7d3870e8037 0x2984353490d880e) (w 0x2b8c46d46a783c2 0x34aa4fcc4070846 0xecc29d43d587aa 0x19cc28687c90c7e)) (q (w 0x34e445c4a258c26 0xd044fc4b1989de 0x101c4828a7a964b 0x2d4e51b8f72920b) (w 0x1c3c38a89230d62 0x2dde2d581e096eb 0x33062c985c31999 0x158a353c6eb0d4d))) (q (q (w 0x385e2b28cc9956e 0x36ce73f8db31111 0x3a2620185b1128d 0x1d6a759c4b91041) (w 0x351e1b084231a8e 0x224c7dac4070682 0x3f26445801b10ae 0xc4c064890d0511)) (q (w 0x12c0bc81ce921b 0xc4c06480e3051a 0x108c3b286b30e2e 0x3f142c984070682) (w 0x3f2e7e4801b10ae 0x9e41208b750511 0x86c2c54fcd8192 0x9d40e5803d0dd6)))) (q (q (q (w 0x28ac12081791b66 0x2dd440e8289051a 0x3241898fcd0d06 0x164c7e58853111e) (w 0x6c2038fc90ad6 0x2c9442b4db39f8a 0x164c702889e9f93 0x39fc1b08af89f97)) (q (w 0x3f2442988911c0a 0x36ce7e2801b1b66 0x220444984ab1209 0x241642b889d0192) (w 0x11c430185931116 0x6c220841d1b66 0x17544864db39f8a 0x24361a0840712e2))) (q (q (w 0x3f2c06487671125 0x6c42b8fc5121a 0x1d9e4458db30286 0x6c30185931209) (w 0x11043b384711f8a 0x224a3b3c88b083a 0x101c6a38677116a 0x224a482c3411f8a)) (q (w 0x24142388dab1a8e 0x110420e834110ae 0x1d9c7e2801b080e 0x2ae42b147679116) (w 0x16542a38d990ea2 0x80c4e4475182ca 0x9f42b28563120b 0x24360b28595168e))))) (q (q (q (q (w 0x15942b18027156d 0x73c02580e29393 0x1acc3d5857302f2 0x32469587710eda) (w 0x101c449836110ae 0x24344e4854102ca 0x10743a881650b2a 0x180c4bf84710cee)) (q (w 0x110420e87670b2a 0x25fa00dcfc50036 0xc5445b47518ce2 0x9f4128893a8ecf) (w 0x24ee375890d84ee 0x131e26384d70731 0x194200dc01b1089 0xabc44d4ab78426))) (q (q (w 0x39200dc15b0036 0x171c3374ab9959a 0x351e30a8398959b 0x27b200dc01b1089) (w 0x88c17d4d9986aa 0x39fe3098b1a9b67 0x27ca7e4c4d91afd 0x22227e5c0bf16ae)) (q (w 0x394a7ddc8991f76 0x3f361a08407122a 0x90c18988470511 0xc547c24fcf880e) (w 0x3dd40aa87751f0b 0x1fcc3b2869d04d2 0x3f4678c84230e4e 0x31c7e9c04f01c5)))) (q (q (q (w 0xd0478c8fd10d56 0x227c7eac607080e 0x3f5e00d82e70cea 0x227c42b83131351) (w 0x3f662da858a9353 0x108a7edc1950f29 0x1d6a3aecb850eba 0x1f1e21189710f8e)) (q (w 0x22727eecd130721 0x3f5e4458fc51fae 0x2e543af833919c9 0x3c0c672c2e711a2) (w 0xb9c3b887690d3a 0x4dc6f4866e9e07 0x3f8647482649fbf 0x28dc3458e530e31))) (q (q (w 0xcec27a84f30bb2 0x3f3c4c2870f0e2a 0x181c12184070512 0x1a7413247198626) (w 0x1ac44bd8f72930b 0x3dce3808709118e 0x6547064fcf9186 0x1a441238d569c1b)) (q (w 0x35c1c8800d001e 0xd741b1854501a2 0xb9c2a58f030892 0x12d420380bf0c0e) (w 0x6c2ca8a910946 0xee475485b28a8b 0x151c4e485650ac6 0x394c13488550286)))))) (q (q (q (q (q (w 0x2a447818f730936 0x10744a18815027a 0x2fc1738595080e 0x6c30385450e32) (w 0x151644f80bf0a96 0x167c2118a810ebd 0x1c662b285630672 0x178c4a1cf430541)) (q (w 0x101c67287190e4e 0x28ea540c2e70c0e 0x165454081611312 0x3e3251dc01b055a) (w 0x1c6422287a70a82 0x12d42038f0319ca 0x1c661b08a910946 0x231c4c684830889))) (q (q (w 0x1c642e882650e02 0x209c5b48a9d02c2 0x3eec24b84b506c2 0x14b451d8fdb1522) (w 0x101c1568e0f0a66 0x165433a854b0a3e 0x2e52241c01b05ce 0xb9c4d447198032)) (q (w 0x3247e749a98036 0x151424189a89477 0x22747e286751fae 0x228455f88828907) (w 0x1516241801b02b6 0x371c152865f11b1 0x120c44049a9832a 0x2da668e8b5c9503)))) (q (q (q (w 0x2a0600d8abf1501 0x26a2344c6890019 0x25ac47c4ce58b26 0x355e1218a4912d7) (w 0x2a0420380bf0eb9 0xd0448a88a68ebb 0x13bc44b8915880e 0x221444788a51fb6)) (q (w 0x151415684831502 0x110c2b9475d8eba 0x1514563875c9d53 0x3dd44a5475d9502) (w 0xf2c186831112ce 0x233c3b786ab074a 0x236c4fc8af91d3a 0x223c3ae885b0192))) (q (q (w 0x221400d84071d36 0x11c23aec4831502 0x16547078441083a 0x151624185450eba) (w 0x34ba781c2170349 0x12a43084f8d8836 0x233c3b786a9061a 0x236c57c8e9b1632)) (q (w 0x151442d82430192 0x1d742a58a81110a 0x120e241801b080e 0x151625a84a31295) (w 0x16922a6c54d0845 0xce468046119836 0x25ae4b58a5c8ebb 0x3dac52ec323054d))))) (q (q (q (q (w 0x31ac1984a81832a 0x2c6606b8e0c95f3 0x222a60dc5951c59 0x6c173889f1faa) (w 0x248405f8fcc98d7 0x34ec12082ad1126 0x6c173888b0682 0xab460d88b5080e)) (q (w 0x306c63584831f8a 0x215a241c4831f8a 0x14346bf4c6b9476 0x6c1738c6a9a03) (w 0x34ee079810e98d7 0x22d2241c48318d5 0x120c44e48b5855a 0x31ae2c988928907))) (q (q (w 0xe626bfc35b1fb1 0xcec37e4e0d8b52 0x11227b5c4230842 0x23e421184210dd2) (w 0x1c544b38923146e 0x90c20382890e1e 0x17443e38fd08dd3 0xcc07147c78baa)) (q (w 0xce06386ab0ed2 0x3da27ddc68f1e8d 0x101c21184210692 0x3f467b386aa9f9f) (w 0x1e1c7098f690a4d 0x3f3c3b289230d3a 0x3f3e1bb858c9ed3 0x1ba27c4c30d1f11)))) (q (q (q (w 0x3e82374c4f30626 0x16ac49b4fa189b2 0x3da43888ea09fab 0xd0421187c70ec2) (w 0x13bc72080c7080e 0x390600982688f8f 0x139c2778bf71145 0x3da61e58fc29d43)) (q (w 0x90c47c8ad111b5 0x1bc417188c29f87 0x310c186831112ce 0x13b4467876f0d56) (w 0x12b43b74fd781c2 0x3f6e33b88809fb3 0x1ba27f1cfc50906 0x13bc54b46e98192))) (q (q (w 0x3f962418fc51fc6 0x10743e384711cf9 0x215c7f186770882 0x3f1400d8fe51d3a) (w 0x245456247c78906 0x383c6d585951132 0xab4220841d08e2 0x187c74e87c710ba)) (q (w 0x3f1424186710cee 0x38b442a47c79fca 0x38b442b4ac598d6 0x1f1c7e28c6b98d6) (w 0x101c6a78e529cfb 0x17542a18f629a9f 0x1a3c36686d71bb6 0x2634388838700aa))))))) (q (q (q (q (q (q (w 0x1d943ad87610d3a 0x30c0638e3f0846 0x101c73e83611a9e 0x13cc27a801b034e) (w 0x120c30f801b0dd2 0x1ba674e8c6a8d9b 0x215c635cc1b1115 0x248c21183411a9f)) (q (w 0x1ba41b084450ed2 0x3f1420386cd1d3a 0x245456246cd8f8e 0x1f1c42b88b518d6) (w 0x3a7436684ef1f8a 0x1802366c6cd09de 0x39d443f46e9855a 0xe6248ac8b51132))) (q (q (w 0x379c562c4c509aa 0x184c5cc85c11b42 0x21744288e9710aa 0x139c48a8c6b8c3e) (w 0x1e9c36b8f909cfb 0x3e9c06180c70d1e 0xd042a18fcd02aa 0x34661b084071a32)) (q (w 0x1b3473e81a71a9e 0x6c2418fc50f8e 0x21442868c6a9a9f 0x2c6a48ac91510ba) (w 0x21443098d4b1bce 0x126c7bf8c1b10ba 0x1da449184211a32 0x353c48a8361088a)))) (q (q (q (w 0x3f1400d81a7080e 0x245636687c70906 0x17f4156859310a9 0x110420e84710c02) (w 0x16542fe4c1b8a3e 0x11c43748d1910a6 0x107448a851f1836 0x3f1400d81a70882)) (q (w 0xbec32146e98f8e 0xf4e1e98264922b 0x27e260dc13b0111 0x50c2ed85650672) (w 0xb642ca89490c86 0x2c9451d88911ee6 0x3247e1882709b2 0x3a742038fd693f3))) (q (q (w 0x27e44434a3b8192 0x3da469549f99476 0x28dc21184211a52 0x3b0c38787151246) (w 0x28ec4fc8b990616 0x1ba474e8fc309ce 0x187c00d84070d9a 0x6e3e38fc50906)) (q (w 0x25ba241ca65088d 0x21f2366c14d0682 0x1082374c87f1a1e 0xf945cc47c792da) (w 0x32024b6c6130cd2 0x88453849f99c16 0x25c251bc5cb06ee 0x38a366c6cd0baa))))) (q (q (q (q (w 0x1dc44a486b30356 0x90c45c8f730906 0x22e2241c4070192 0x192c35448b995ce) (w 0x5140d586f101c6 0xc5c18c828b1292 0x90c76e8b751ee6 0x1b320d5c4070192)) (q (w 0x120a325c14d0682 0x2b9c72941ab8356 0x1b3626283988907 0x1e0251dc2210549) (w 0x12241cc42ef85de 0x13bc02f88b88913 0x299634e82688f03 0x2dd61348e110ea9))) (q (q (w 0xca44f98fd51705 0x2edc2b24c6b9732 0x10c2c44bb78ac2 0x353e2e185869a33) (w 0x230a2d8c5b10c89 0x9a2708c9491316 0x2ac46a74e7d95a2 0x2b4c0f04d4f83c2)) (q (w 0x3a5e3cf855295a7 0xcc476ec93f02e5 0x2f6a7b4c3131382 0x3b1c65b8e55061a) (w 0x1d940a2814b0e2e 0x90c20384210f8e 0x1c0b847c78302 0x35fe0bc8d7e97b7)))) (q (q (q (w 0x175412382451e41 0x193c1878b1e9cab 0x5340844ec78ca6 0xc861908f8e8213) (w 0xcc3ac8f290889 0x1d6c49186b3118e 0x3e52019c4070eca 0x101c2248445018e)) (q (w 0x231c13282471eca 0x39c35586a912ce 0x126c0844449894a 0x184c4a386430b3e) (w 0x1d662208d808213 0x2c226a5cd4b1f41 0x139c5fb4b098b92 0x187c7e1877a9b03))) (q (q (w 0x3c864c487228ef7 0x3e62794c059186d 0x185c5bb4f658d1e 0x16ac4c48ad296ef) (w 0x138431f4ad38c8a 0x1bfc7a34f738b52 0x18fc2ed8dd89f1f 0x31c02688b89f2b)) (q (w 0x100c2448642809b 0x224c67686a88913 0x11c402f8d6b01ce 0x222c7d0c51f0882) (w 0x3e9e203864b083a 0x27e2580c05f1601 0x16ac4454fc3800e 0x20841818109128e)))))) (q (q (q (q (q (w 0x215c1948d571706 0x101c44f8d81175e 0x252a084cfa709ce 0x42441a4d57848a) (w 0x381473a82b08213 0x101c325888b0b1e 0x3f561d987c89f4f 0x42444f8fa71101)) (q (w 0x190c5bb86469f4f 0x352c4404b7785f6 0x23e41a18e549faf 0x1a745ca87ab1ef6) (w 0xb943b887690eda 0xe5c2718de68edb 0x2ebc6c482230726 0x1db422284e71cc2))) (q (q (w 0x107440d887f06c2 0x215a271c613080e 0x379c24d87c71cea 0x139c7308baf0446) (w 0x20841b0876d088a 0x101c32586131126 0x1eae4b68b088edb 0x138a3e3c2c70609)) (q (w 0x3e9c44f8fd70eda 0x1dec40844e38212 0x20e408488311a96 0x3f5431f410989c6) (w 0x222c2778fa089c7 0x220420e84070c96 0x11434f476d8212 0x16a42e28a71146e)))) (q (q (q (w 0x3e544c48b230336 0x163c0d581db10ae 0x1924220888b16ee 0x16bc32341ab89b2) (w 0x297234fc2fb03c2 0xd545db477b8336 0x422584c007146f 0x1db4203864b0356)) (q (w 0x2ede02f8f068357 0x248c5ca844911e5 0xb9402f80e70d56 0x3dc457044499042) (w 0x6ac2244d4b8b56 0x192c44541ab8212 0x13cc676464b880e 0x23cc7a684bf0e02))) (q (q (w 0x2a240198f990eee 0x30c19d83430d1e 0x8242418b5f018e 0x224c5bb836100be) (w 0x3e4325861f080e 0x6ac224851f09b2 0xce41a81090eda 0xfb40618e3f15c9)) (q (w 0x1e040268e9b01ce 0x101c277805f1602 0xcc54b86771102 0x13645bb4033906a) (w 0xce0198844809b 0x2bf2084c5c31645 0x3b7449541ab8b82 0x192e2e088dc8893))))) (q (q (q (q (w 0x29e05384950835 0xb5e12a8a2d05ae 0x90c189892d04c9 0x1f41128fce892b) (w 0x85c0de407d8102 0x6f612789328103 0x11f23b6c4691da9 0xaa40f7447d8c42)) (q (w 0x1e0628d8a3883df 0x2fd2496c13d1e35 0xab4672493383d6 0x1f610f807c9473) (w 0x30fa572c1851c89 0xc044a64b5f8bbe 0x34d40038cae97eb 0x19142f2843d0abe))) (q (q (w 0x9f426f82770bbe 0xd5a61fc301016a 0x19dc5344ce59a62 0x2f2663e8bc894d3) (w 0x348a569c2fb15a5 0x33b60068c7d833e 0x27ca691cc85113d 0x1a6269ac24f193a)) (q (w 0x187c691858f1592 0x126c3b74e458066 0x20840648fd89cab 0x3243b74e9b9102) (w 0x2e646d08de69dab 0x1dbc273849b1b43 0x184c20380c91d3a 0x94424583989dbb)))) (q (q (q (w 0x27cc0f084030c86 0x379a245c6710c26 0x17c7254e559caa 0xd0402f8b8e9e0f) (w 0x3c6e4ae849b1116 0x3a6e2038e9b10ad 0x3c6c74d8edd10ad 0x122a74dc6710c26)) (q (w 0x37f466685c10b86 0x227c74d858f0a8e 0x250420186cc8917 0x17042e1847113e6) (w 0x163c2a38d6b199a 0x20e43388b251066 0x1074722848b1056 0xa82245c0330882))) (q (q (w 0x5ac05d89890136 0xaac55582d304ee 0xc9c68540bb849e 0x93c155867116aa) (w 0x1b362458033113e 0x226441c8e3b10b9 0x88c72a4833880e 0x3a742738e611732)) (q (w 0x3243388613080e 0x2496203892496ab 0x1b344198b5510ad 0x156c323448b8916) (w 0x1b3618084d91556 0x222a419c0430261 0x2d5607386ab1ece 0x33e2685c05f080e)))))))) (q (q (q (q (q (q (q (w 0x1aa4151889302f2 0x13bc45c80e7017e 0x180c685858f1102 0x11c442b82ab049e) (w 0x342e02f8441083a 0x17c203858f16a9 0x342c33b869916ab 0x120c7e580ba9c77)) (q (w 0x166436682ab1126 0x107415586991c76 0x342c33b805f080e 0x3e1c69540bb90ae) (w 0x248c46588c70196 0x22e435586a909e6 0x2ec18980c91e0e 0x2ee41a840700be))) (q (q (w 0x122a065c989053d 0x6e00d80330176 0x1c1a019c05b01cd 0x65469e40bb9d2e) (w 0x122e2ef82a68907 0x3cda00dc01b1f89 0x2d2c54e46cd87c2 0x32542b948b99312)) (q (w 0x26ae4d586a8953b 0xcc2099c0f30265 0x175457844498892 0x2ae21eac0c907aa) (w 0x19c46354ab980b2 0x146c1948acc9697 0x163c2e08ccc959b 0xfe429d4c6b8a8e)))) (q (q (q (w 0x24364f9890c8a77 0x1c7a64ac5c506ed 0x178c1504d0b845e 0xa9c18586549a7b) (w 0x16242c585e30b6a 0x2824223835b017e 0x282627788c711ea 0x2f1e4f98bc703c1)) (q (w 0x99271dc5db0c85 0x13fc1cc4e4585b6 0x3cac16d89329cab 0x1c443c882690eaa) (w 0x1acc1158967117a 0x39c61b86ab0d5e 0x27523aac05f029a 0x39dc45d864f1852))) (q (q (w 0x24ce2e787910ff2 0x275602f814d1495 0x5344b388bd16e9 0x238647080e09497) (w 0x30c4704b75817e 0x22fc07048e1881e 0x9a40aa8774917f 0x1d544454e979eea)) (q (w 0xcc274dc61f0eab 0x3a6c41a4e9d9e8e 0x375a76ec8451d37 0x219c4408f1b8cee) (w 0x3b7400d8f4d9136 0x13445258a8e9ecf 0x222c440805f0cee 0x3b742ce801b10ce))))) (q (q (q (q (w 0x16767b38845106a 0x195473b83ed1f1d 0x23d42778e6b1602 0x39c35987910d52) (w 0x8ac4a54a4b80be 0x7842508bb7056e 0x190c6a5882105b2 0x39dc1f6849b16ee)) (q (w 0x4246c08b010a4e 0x292c564889f0c26 0x1acc4b387911ef6 0x215c02f80e70d56) (w 0x16d42c785470c3e 0x163c00d8f4d1a1a 0xfe429b42b78b3a 0x20d415b889a8b3b))) (q (q (w 0x10544b042b7908a 0x22bc0704961815a 0x292e012843e915f 0x23c25bbc3530fde) (w 0x19ba3dfc6130f7e 0x139c0d548f18b82 0x249c70f8527104e 0x352e1cc85ef0fae)) (q (w 0xc2c1938db71095 0xade5fd82b69b03 0x20d24d1c30b1345 0x90415342b7856e) (w 0x3b765fd88349b6f 0x22a0c6c14b0319 0x49607981251ce6 0x1ec09b83d90121)))) (q (q (q (w 0x21a42c98e149ecf 0x36da70ac01b0882 0x24a41328db78616 0x22d44118ea105ca) (w 0x28e43ca4929832a 0xcc23cac195055a 0x1e5445582651b6e 0x228a455c1950e5a)) (q (w 0x13bc3ca83990356 0x22ac3c8852709ce 0x2fc49486310c72 0x137c26d84c90936) (w 0x22ae45a8ea08357 0xe644518d8111e1 0x22ac3188a971046 0x1e4429384e709de))) (q (q (w 0x38435886b30e56 0x137c26484db0356 0xab444d41ab8936 0x23c62ef80bf1b8e) (w 0x1aa446388f51c49 0x23c445a88a301c2 0x38ec32188ab0c26 0x8040bb48f1832a)) (q (w 0x2622494c1cb1d4a 0x191414f892903f6 0x2c642ed85e30a8e 0x11042c982ad0f2a) (w 0x10344994929832a 0x226a499c4ef088e 0x38540d588f11252 0x112445141ab856e)))))) (q (q (q (q (q (w 0x2dd41538db90616 0x24a613282410bae 0x24a254bcdd30399 0x24a60ca88ab116a) (w 0xb1c5bac21903c1 0x2c640fc85e3053e 0x164c15687950396 0x50c494889b032a)) (q (w 0x11040d582d904d2 0x4ec52a41ab856e 0x3a9c10181e1060a 0xc2c40682a704aa) (w 0xb6419b8331010e 0x2fc24d83eb11e2 0x38429385290096 0x65445588b501ce))) (q (q (w 0x226c54187949157 0x1ac449387271156 0xadc0d5870912ce 0x220c2c98f4c8357) (w 0x211415b801b0356 0x1acc46389328357 0x6ac42b48ab8d52 0x22d633b88b48357)) (q (w 0x23c665183d70b19 0x386245ac8b51135 0x306408b86450046 0x24a6268813d0166) (w 0x2134499c5931e35 0x6c0d588b510b2 0xc547d141ab856e 0x103445d82651852)))) (q (q (q (w 0x307c73b85d70b9e 0x1f6434e84ef1412 0x1f5c49387cd11ea 0xf4c29348b58bde) (w 0x2fdc6dc84e70482 0x2fc45a886d0c26 0x1acc34e892701c2 0x21842f787d90fae)) (q (w 0x209a1e9c01b107a 0x126c26f881b1c3e 0x3847768330907b 0x32d245ac2650482) (w 0x50c19b80e70452 0x2a0c2454a0984d2 0x161c3c78b1d0446 0x65441e86431c76))) (q (q (w 0x1f5c49387d90d66 0x2fde6a5881a94ab 0xef424d84df0992 0x295430989370c86) (w 0x17bc0ca83d305ca 0x1a7439681951412 0xf4e2f787d90d66 0xf4c49bc2d91411)) (q (w 0x1f6439686b30d3a 0xf4e42281950bde 0x191245ac2e51169 0x50c0e681fb162a) (w 0x23641338d4f0b82 0x65412085e304aa 0x24dc0ca8db90c26 0x39c05f804b10ce))))) (q (q (q (q (w 0x1acc34e819501c2 0x6c2f787d90e5a 0x151c0b387ee926f 0x19f449b884494ab) (w 0xadc0d583d30bd2 0x134426c881687a7 0x4ac2ed8482926f 0x7fc10081130c8a)) (q (w 0xcd411481cd02ee 0xa9c540830b1252 0x2a5a095c13d032a 0x99c3c7814307c2) (w 0x65412085e311b2 0x219c095882082ef 0xb640258177126e 0x38407380bf1412))) (q (q (w 0x1cb435988b50036 0x6542f787d90d3a 0xadc0d588451cea 0x13bc224412b87a6) (w 0x38cc40d882705b2 0x10dc69883570d3e 0xc2c18e8de70bba 0x3a9a0bbc2a70ef6)) (q (w 0x5dc2ef85e51306 0x5de2f4883d0cfa 0x137c26484db17ed 0x32bc32241ff8936) (w 0xb640ff84371a62 0x36e412085e504ca 0x65454181770c26 0x11d44338845116a)))) (q (q (q (w 0x6542f4801b0882 0x1f6434e86b30e5a 0x5de2f587d7124e 0xbec0368f390225) (w 0x1dec4c481c5038e 0x7fe0ca82a70546 0x39cc29b81290115 0x18c034811301e6)) (q (w 0x99416c8f9f017a 0x4f412085df04ae 0x1a409e81248253 0xbec1048774824b) (w 0x1a4092811305b2 0x340258055009e 0x2fc06b80d101c6 0x4f4401812903fe))) (q (q (w 0x11cc40b8f750066 0x4a649b859110c6 0x24dc09e81ff1015 0x6c34e872d116a) (w 0x1f6435981950066 0x3e6474b41ff8bd6 0x22d40ff882087a7 0x1f64359869d0e5a)) (q (w 0x202a0ffc1950bd6 0x370c0938531011e 0x16bc10283570226 0x4f42f2898903f6) (w 0x10403e8b9e824f 0x49c09b800d00fe 0x178c73a81950882 0x370c296813d04ae))))))) (q (q (q (q (q (q (w 0xcc2f28591195e 0x191432188211252 0x9042ef826505b2 0x22d449b859103fe) (w 0x1f64359869d0e5a 0x2a0c00d81950bd6 0x22d42f484410252 0x1f64359869d0e5a)) (q (w 0x6ac15b81950bd6 0x30c7df407d8036 0x1bba093ce1301c2 0x2112094c2dd05d2) (w 0xadc2c8817700fa 0x256a03ec1ab0256 0x4ae0aa8e13068a 0x15520bbc3af06ad))) (q (q (w 0x14346d041ab802a 0x215a0ffc6130ce6 0x954153407d80fa 0x178c14f42b7863e) (w 0xd6c2da830b0b1a 0x111c22589311176 0x308a241c8c711ea 0x1dee03e869f8192)) (q (w 0x1d3c0f682b91e81 0xa2c72588c30422 0x1acc34e88c71d86 0x17bc3ec87cd0e2e) (w 0xae6064824312aa 0x37ec6e88d7f1261 0x236646d807c907b 0x236435488cb1b09)))) (q (q (q (w 0x228a46cc07d0192 0x7fe268893303fe 0x21a443686771cfd 0x232c761830b03fe) (w 0x6c06480e10d52 0x24a63bd889a83ff 0x144c1cc8f110805 0x221c3388baf12da)) (q (w 0xd8c1d28384910f 0x1b541f8818b0a56 0x13a42768ac11296 0x9a40f283369263) (w 0x24c4421493385c6 0x1b540c580010e9e 0x15ac49980c91582 0xc3412180c90516))) (q (q (w 0x90c4438ec30622 0x24a43a7cec30616 0x231c388872b0f22 0x1ac435989671196) (w 0x236c35586a90d5e 0x1dec46c81ff034e 0x23d441e41ff80fa 0x20f627780c9118e)) (q (w 0x219a0ffc1ff1089 0xc2c443484394d2 0x259c4658ec31b0a 0x90c06486ab0d52) (w 0x1d52443c8311e0e 0x17fa3aac61f0b1e 0x187c3a787551592 0x1c4446386ab12ce))))) (q (q (q (q (w 0x1e44358872b0d5e 0x1aa44658d850d66 0x210c44380c901c2 0x1f413f82b11136) (w 0x211400d877b03fe 0x7fe2c982b080fb 0xe623a7c4df1229 0xd8c4604755869a)) (q (w 0x32542c4477b809e 0x263c18a8a98910f 0xfb468a840d1cd6 0x1a147bb48d989de) (w 0x24a605f8b60922b 0x1dea498c39d070d 0x1e54716477b818e 0x35ac3e547958b26))) (q (q (w 0x14a249bc67708de 0x1d1c4938f2b11b2 0x1aa455948d989de 0x260e00d886692b7) (w 0xcdc198830f189d 0x170428d8e609413 0x2a0e20684469503 0x4ec0884a9789e6)) (q (w 0x14a45dd8c168223 0x5ec50e4a999cee 0x1e942224ab38632 0x2d865b188348f4b) (w 0x1e9645d87a50ca9 0xe625cfc0750115 0x312a5fbc3af07b6 0xd5c6e14c178de2)))) (q (q (q (w 0x325605d8f0a9897 0x132465ac413086d 0x38456888c29a2b 0x259c4638fe09a97) (w 0x35fe07086ab0d52 0x3d9c0978493026d 0x104c2f3412f80f2 0x34c465784368927)) (q (w 0x2fc6f64d818c7e 0x368614f82a102f2 0x12365b6848d1239 0xb946dbce7d01cd) (w 0x37b606488be9ba3 0x1c324b4c9690711 0x174c54e470d8486 0xf542eb8af10516))) (q (q (w 0x177c5c9864087ab 0x177421b4a9d84fa 0x1e8e3d1826895e3 0x15560a783450aa9) (w 0x26342258b2d16d9 0x352a70ac361118e 0x34c46254d4b8192 0x3241ea4c4b89a2)) (q (w 0xf5270cc18107ab 0x16321eac18106c2 0x38962e2819d06e2 0x3ac43e385c90cd9) (w 0x38ee04d80b88f8f 0x312a725c14d1ba1 0x17746e14c4b8bba 0x346c3218caf1cc3)))))) (q (q (q (q (q (w 0x39fe13880b71cfb 0x39fa750cb631de9 0xec46254ea789a2 0x23b21d8c4d109c6) (w 0x3452271c46f09a2 0x398230ac61516fa 0x134468d86430ab2 0x38346cf8dc28ab3)) (q (w 0x3c6a476c4d10eaa 0x2f122acc46f0ab2 0x162c46588c706b6 0x2a7c07281790d52) (w 0x1fc1f44b7d8192 0x34561318e9480ff 0xa9268dcc250bae 0x4a474f4d9f856a))) (q (q (w 0xfc4258852a9b87 0x398611583348963 0x3c8a6e1cdc30622 0x1a7474b405780ae) (w 0x3982761c5ef0fb2 0xd845204e61862a 0x21145e488209ddb 0x3ce60fc823a9e23)) (q (w 0x1302578caf10c85 0x388c29444c19d0a 0x14a2711c8f5118e 0x8bc19b4e8587da) (w 0x8542de4f6785d2 0x1a0439845bd8c9e 0x174c7c8844a8e63 0x149a7b8c8a706c2)))) (q (q (q (w 0xa9a250c4e90942 0x2d8c19b40818102 0x1b4c3978e209eef 0x231c4538f71081a) (w 0x3c5c345472f931a 0x3dc42e7840d0daa 0x23d44c688c7114e 0x1bb41098cbe9c43)) (q (w 0xd2a65fce4916da 0x3e1e1c48383002a 0xe947c387331d6d 0x1f5c3a3878d0706) (w 0x3cec65f47338bd6 0x1d1c3e6898d06c2 0xb943ef4f3b8fae 0xbfc7d589f29f0f))) (q (q (w 0x1cba7c7c24f0552 0x187c46388a711f6 0x1a7c76e81a70036 0x14a43e687d90d3a) (w 0x17cc3eb89270a4e 0x5540d5472f908a 0x1cbc44941ab81ce 0x1d4c7c8472f80fa)) (q (w 0x39c2218d130026 0x1f6434e86b31846 0x1b642f887cd131a 0x3cec39944438722) (w 0x13a427684ef06c2 0xfc439785f30036 0x1a7c76e81a70886 0x211439784e909da))))) (q (q (q (q (w 0x3cd2221c07d1126 0x38405f8857064e 0x110c2f987d90d66 0x2172397cedd0d3e) (w 0x249c73b869f1c42 0x1cbc2f987cd0fae 0x27ca399cedd034e 0xb643ef830b12f2)) (q (w 0x19f43214e218552 0x3884555815d16b6 0x1ccc28f85e90552 0x149c611849b017e) (w 0x1cbc2f987d7124e 0x215a399c4431dba 0x262459d4f358d3e 0x2aac057815d001a))) (q (q (w 0x34147108dcb9b96 0x1cbc42e82a9037a 0x1a7c76e873309de 0x2fc611472f8886) (w 0x1cbc44981ef0e67 0x7be76e84431e6a 0x110e1d983af0ac1 0x31c749472f87fa)) (q (w 0x3844998269048e 0x1acc39682e504ca 0x38862f787d90d3a 0xb947108e4101cd) (w 0x17bc3ec869d0d66 0x2e5c3488f5a9c43 0x2db47918345197a 0x2e5e1ce85431e4e)))) (q (q (q (w 0x3941a580c70e61 0x29d41ce8b97180a 0xd8402f8e3d1dda 0x231c3ec86e50d66) (w 0x1d1c3e688f5131a 0x22025cbc5f30fae 0x1f042df4e4183de 0xd1465e817d0d1e)) (q (w 0x150c7938e4916da 0x38f47768a751efe 0x6c1b08b9707aa 0x1d1c3e6898d118e) (w 0x7bc41a85f30fae 0xd2c689873496db 0x29d41ce8c0501ca 0x1d1c41a805f1dda))) (q (q (w 0x17cc3ec87d70d66 0x2db42a5801b06c2 0x104c5654b6d9126 0x39243268b369597) (w 0x4f41c987c6966f 0x1efc512850d0f92 0x134430986731282 0xd847c88b368f8f)) (q (w 0x34b476847c98a86 0x1c5c0648313144b 0x2e5e3e688f50fb2 0x193c1b485d11a29) (w 0xc541878b5d1202 0x112c68d84449a2b 0x231c3ec869d0ada 0x3a5268dc7cd131a))))))))) (q (q (q (q (q (q (q (q (w 0x2d7448083691eea 0x34b618a830f0c9a 0x344bc80af1219 0xaa40de8b3b1a0a) (w 0x3094061870a92f3 0x5cc4d085b904c6 0x1f6434e8655183e 0x1f3447a898d118e)) (q (w 0x1f6434e81731c26 0x3eea4d0c7cd11ea 0x111c474840f04c6 0x1a3c7cc8ec284c7) (w 0x15cc1b482630186 0x1f6434e8d151a36 0x1f3447a898d118e 0xc3c2a185f3172e))) (q (q (w 0x3bfa131c1ab062a 0x38f459b87c9184a 0x2cde02a8c728f93 0x1f260d383610f92) (w 0x1b4c35282e304c9 0x1a744538f710bae 0x1f34463898d0fb2 0xda47454c738be6)) (q (w 0x393a68acb5d1202 0x91c0934d1b881e 0x49c0d58d14824f 0x24041b481890dae) (w 0x49e2a18f5316ba 0x6261b08e3d1e01 0x227c0938f1316a1 0x7bc44f86130616)))) (q (q (q (w 0x1a743598b6d034e 0x26343e788bd0fb2 0x49e34f85f30f9a 0x250442b8f8f1089) (w 0x25e442546d789a2 0x1a7c09386d710ba 0x49e5b68e410616 0x390412e87c7113d)) (q (w 0x13446d789408daf 0x1f7c16c8dca8f8f 0x212c4bcc2a9037a 0x1b5c77c87c710ba) (w 0x222c5b68e41024e 0x1acc6968262824f 0x1f3c45e87d90d3a 0x17cc5cb87cd131a))) (q (q (w 0x30c04c42638a86 0xc40724099881e 0x31c1b48b6b081f 0x26342dc8e488daf) (w 0x2623e3c5f30f9a 0x1aec347825f01d6 0x1f7c16d8f990fce 0x1acc39681ab066a)) (q (w 0x17cc3e788bd0fb2 0x1f1c36b8f870a86 0x13cc27a87d90d66 0x26340d382631342) (w 0x1f2204cc5f30f9a 0x2e5c3eb8747118e 0x3ae2f987cd131a 0x6ae42b89791089))))) (q (q (q (q (w 0x17cc5cb809901d6 0x31c1b489fa8133 0x2db404c888a81d7 0xa142ba4099824e) (w 0x112a093c98d13f6 0x3b4446389fb0c9a 0x97e06485f30f9a 0x19cc3a585a90f2d)) (q (w 0x98e268889f1b8a 0x98a326c2451c89 0x1aee04c8e410d3e 0x8c427388b91015) (w 0x193474a864f05c6 0x3ac2ba80bf0b9a 0x263447a89fb1c8e 0x8240ed885706c2))) (q (q (w 0x26141718e9481d7 0x15cc7e9869d0c9a 0x27ec2eb85d30b72 0x36944c686b31ca6) (w 0x231c1b087d90e2e 0x31ca36bc5f30f9a 0x36943e68ee1062a 0x1d2e2f987d90e2e)) (q (w 0x2b4c328830b0915 0x15d407585cd02f2 0xd8447a898d1c8e 0x5447bc40eb90ae) (w 0xd842b981891d2a 0xcfc02a838682a3 0x3e6458f868f067f 0x5442ea898505c6)))) (q (q (q (w 0x1d2c27980eb0b72 0x1b5c05f80c70c9a 0xd8471e8821027a 0x231c34e872d09a2) (w 0x152c71087d70e8e 0x26343ec87171b4a 0x69c35d85f30f9a 0x3ae5b680991c82)) (q (w 0x39443be833f0d09 0x112c20683d109f2 0x3240668d2b13f6 0x231c71e8361131a) (w 0x39040f78263019b 0x17cc3eb87470f9a 0x2bc59d800c82a3 0xc2c0de82a91b9a))) (q (q (w 0x2e5c0d58857108a 0x2642f980eb02a2 0x31c74b409996da 0x26604c889281d7) (w 0x2e4c13d415180fa 0x294c34741bd8c8a 0x6541548eda83df 0x1a7c0d5830b10ae)) (q (w 0x3b740a8825d0132 0x5462af827a8133 0x626463898d0311 0x14a402780550f0a) (w 0x226a0d5c36113c2 0x1a3437942638132 0x16647a6433f846a 0x211404c801b1d36)))))) (q (q (q (q (q (w 0x157e6eb826289f3 0x16642af86771135 0x1aee0648ecc8abf 0x348a36bce1513a1) (w 0xd8470c885709de 0x1d2c36b888a8e97 0x17c42b82ab049e 0x20d444083611c32)) (q (w 0x319227cc4f904c6 0x13e444946d787da 0x279c69c8ce689f3 0x13e23a5c4ef0192) (w 0x1f427cc0990abe 0x1df645580e48abf 0x31923e3cbc900f9 0x1f23e4ca5f0c1a))) (q (q (w 0x39843e4484b84ba 0xd743e4c72d11ea 0x27843c88785067a 0x22ae277852913ba) (w 0x1f263c887c90f09 0x25e673081290661 0x14a45dd822b0dad 0x249c0db8f230962)) (q (w 0x1ca439588f513ea 0x3d1c4bc46d78e4a 0xfc43e48bbb0dfe 0x1f2627788ab07da) (w 0x53c46c48ab9ece 0x1cac36b88c711ea 0x53e02f84ef0e4a 0x17c3be46d79156)))) (q (q (q (w 0x214c36b88149157 0x22ac02f80c30192 0x100c58886428daf 0x184c540882913e6) (w 0x13e4131807d113e 0x22ae36b88349053 0x10c454e48d98ad6 0x25e65cd8e3709b6)) (q (w 0x18044bc8d3511b1 0x22aa46cc4f90f8e 0x15ac2af88d90556 0x13e413187c71052) (w 0x25444fb455f9102 0x93c5bd829f0336 0x227a3e3c07d0556 0xc4c41546d78dae))) (q (q (w 0xee40de48299072 0x10fc2ee85e51a8a 0x30fc18085f917a2 0x20a20dec4df016a) (w 0x15ac18587c70dae 0x3243be47c789f2 0x2abc36b88391056 0x20840a787c88daf)) (q (w 0x1df411780c31116 0x20d4564805f179a 0x1f1c36b824f0556 0x15ac30f807d037a) (w 0x157c440867109f2 0x3a9c03e414f84c6 0x19dc2378a69126e 0x53e131814f09f2))))) (q (q (q (q (w 0x160c0dec3e10b91 0x177424584670442 0x17fa27cc66b0cda 0x157e2c982ad1472) (w 0xd046ae85d712e1 0x11b46b646d7829a 0x1f1e3e885ec8efb 0x2e4a3e4c0b7169d)) (q (w 0x2b0c4a384030ab6 0xa823e8c69916e6 0x1082415c30b01b6 0x5ec7984839939a) (w 0x22ae2cf875e82f7 0x19a2cec50b0b39 0x174c22243ad875a 0x2da246cccbd078e))) (q (q (w 0x68249bc319030a 0x25c62c38585008e 0x12e413289af0c55 0x25ec5a9462b85e6) (w 0xe5c1ff49798d62 0x14e409f8535072a 0x1e6c1c443ff898a 0x1f5c359874701ca)) (q (w 0x90c78f479b8fb2 0x37c43ed802f00aa 0x88c19549859846 0x268602382a68657) (w 0x17c48e820b036d 0xd0460a491d829a 0x27761eb839893a3 0xffa4f3c5031a99)))) (q (q (q (w 0x17c62643ff89fa 0x39c00a842693ef 0x1e1c49187910d66 0x294e2658aca9473) (w 0x2a062e0836d0b09 0x271e11782eb138d 0x2a7617582df1cdd 0x1e1407280870a51)) (q (w 0x2b2e0648de50d52 0x13b41c888af06b1 0xb7c11686f11596 0x3494198833505d6) (w 0x2b2e0648b050192 0x301a588c5051ead 0x331c07080e7005e 0x1914309867c9677))) (q (q (w 0x7c0e64b4f8c8e 0x16125a8c1670aca 0x356a5a9c5470b1e 0x2d1c3f74b5d8bca) (w 0x127c1c84b6982de 0xbc00a8b8a96db 0x38407384270842 0x255e05a89569727)) (q (w 0x2132481c90317e5 0x16625cbc84f0036 0x163c2b24599834e 0x1c8c1118e8c9737) (w 0x112a391c1db0336 0x27ee46389fb174e 0x32fa5d3c6751de1 0x26346558e530902))))))) (q (q (q (q (q (q (w 0x1aa41e388bd118e 0x230407289690d56 0x2fc5e6c3610a86 0x2e244a6800c980f) (w 0x7c4f74c4d8dd6 0x1744455856893df 0xb9c13482650286 0x231c47d8e529157)) (q (w 0x38435586a912ce 0x339e1738e1a98e7 0x3c3a68ac2f5105d 0xe62691c6d70ba6) (w 0x6c2696c5150a1e 0x1b940a4855303d6 0x5263e788bd0fb2 0x368a0d8c6710f55))) (q (q (w 0x11e4222455387f6 0xe9475e4d35881a 0x196632c84f69a9b 0xe0a6aec5051c55) (w 0x19621c1ccbd06be 0x16a460c4cbd8b6e 0x3802270c4e10c8a 0x306609b83e307ce)) (q (w 0x36be0c383650ae9 0xde2656c4e71959 0xe5c30e4dc587ae 0x311e18b8c469b97) (w 0x18862e886210fb5 0x2c5a575caeb1a55 0x35b458e4dcd8a0a 0x38062c78a710b0e)))) (q (q (q (w 0x39f270ac79f13a1 0xec405c853f020e 0x267a70dc4d10f96 0x36e24cfc4b91996) (w 0x134c4ab4ccb81b6 0x386e2348e1a92af 0x22e24c0c9810aa1 0x128c31448b981b6)) (q (w 0x38ae1758f889c43 0x358271bc67114b5 0x8842e54d618486 0x252a720c5890b0a) (w 0x3916257849f09da 0x337a680c6751a01 0x3f447834e4788de 0x17444da4e49880e))) (q (q (w 0x3246064e4f8fb6 0x13f46b74e5180be 0x124e30c84929cfb 0x248c4b3899711f1) (w 0x150c7a98c029d17 0x101c57588c29807 0x356c2ae843a95d7 0x3c2a749c27d0abb)) (q (w 0x28f64b388d1147a 0x14a4106830d1c89 0x391619b83310a56 0x1f2e23784e30f95) (w 0x62602a804f0311 0x3a6e276835d1181 0x222525c0291495 0x23aa753c09307ba))))) (q (q (q (q (w 0x392475c4ed07da 0x3af602781871356 0x117a761c5170ea9 0x1192766c58507ca) (w 0x31d276dc3e107ca 0xd40724c7580be 0x34646404ef1809e 0x2c361b68b0c9a33)) (q (w 0x10da66accd51495 0x7ac3ab4ef986ae 0x31460641f383e6 0xbcc1344eff809e) (w 0x339e1218ce69e03 0x43e08782c9022d 0x24ba164c39d0695 0x174c4c0434b8822))) (q (q (w 0x22f45ca842305b2 0x13f46da492f9246 0x2e6e2a38b9a9303 0x10e2288c5110ea9) (w 0x24aa789c415015e 0x3c9e1898f1f8486 0x39a43124f3185da 0x398464c86ee9cd3)) (q (w 0xe4c1cb84e49e6b 0x32462778c9089cb 0x32024fbc9f70a51 0x34745d24f3b86ee) (w 0x192e33a864a9a3b 0x17fa7a6cf8b0b19 0x249c3d04f538562 0x6045eb8d1c8f43)))) (q (q (q (w 0x2e965d287af0e2e 0x2b661fa8ad90065 0x115c3918b1d1d19 0x2f5e5f38c8c8e47) (w 0x286a05cc0070171 0x15ca50dc7170f52 0x38ea3d6c5430f5a 0xd2c3e58e1b015a)) (q (w 0xd2e23686770eda 0x14e25f3c1e70661 0xee44f74d1d8a0e 0x27be0b385630aca) (w 0x249270dc0550715 0x2d0c67d49258956 0x3d5e124817a9687 0x17742fe8cef08bd))) (q (q (w 0x5fc4d54cef8cd6 0x3d6e2eb8a33018a 0x19443fc8a1b0fe9 0x3c1c57188f29437) (w 0x2d965b288b691e7 0xde27b8c8af0a55 0x119a661ccc31b52 0x13c5444da981b6)) (q (w 0xd7c71f4f7980aa 0x23744624f7f86ca 0x3e3e1ed83d71f17 0x117a7cac05101cd) (w 0x252a7cfc46b0822 0xdc65c48a99152 0x32e62e78d68806f 0x3e862f2829b08cd)))))) (q (q (q (q (q (w 0x22e22dec5bd0ca5 0xfb429148b98276 0x3ad27d3c4f11f47 0x118a7d5c5470b22) (w 0x3541514fbb86e6 0x139c4f04fbf84ae 0x3f16231846106b6 0x273e6ba89cf1aa5)) (q (w 0x10447e5c0d91f75 0x2a607a80a89f9f 0x34ea05cc00b0171 0x326c54c40f58996) (w 0x3f4603a808e9a77 0x278a6c4c6191b11 0x184c3358de70446 0x34c44e7871c9fab))) (q (q (w 0xdba7ebc41108d6 0x2734524436f81b2 0x248c3c8869d139b 0x114c3374fd98f0e) (w 0x3f8e11185ca9fc3 0x239e2a3859111cd 0x3f9601183bb06a9 0x388a46cc3c511b1)) (q (w 0x7e45ba4e2389de 0x4c4aa4b75858e 0x174c7c84fe781ce 0x2634463844b088a) (w 0x9dc14b86929f23 0x88c1534693849e 0x16227f4c19b1646 0x106400585471c16)))) (q (q (q (w 0xb1c14982769c17 0x9bc70b4feb849e 0x242a382d71166 0x28c20c84150bba) (w 0x3fac70585868147 0x28e2a3809f0146 0xa9c1f080d506ed 0xb4400585890b0e)) (q (w 0x151c12780a30bce 0x105613989c885af 0x1a4c057809b1166 0xb5416582d105ae) (w 0x93c2a380a30bce 0xb2e17688168147 0x80c13d80af1391 0x66c0f0816b0ac6))) (q (q (w 0xb5e051824f0a8e 0xa9c2f386631fc5 0xf84127809b013e 0x151c16b85870b12) (w 0x158c101827a8137 0x3447f4409f82d6 0x28c04d809f03c2 0x172a04dc24f0a8e)) (q (w 0x161c02283711fd2 0x151c127819f0b12 0x2182051c09b001a 0x221c59142d782b6) (w 0x272413d89f30336 0x151c051800702de 0xbe40f040a3849e 0xd4404f827b0b66))))) (q (q (q (q (w 0x5bc2b285631392 0x161c591819f001a 0x1a4e04d824f0a8e 0xc7c05389f31a85) (w 0x28c72686130b86 0x1a4c12785471bfa 0x27b46fc85628147 0x179c20d83950b66)) (q (w 0x26c127854714c2 0x272404f48878146 0x22ce127854702d6 0x151c0cf8b1d0b11) (w 0x221c04d800d0d26 0xd442d948879166 0x221c0b785650ac6 0x28e45980a30a8e))) (q (q (w 0x17147f48f370b11 0x93c2a380a30336 0x1fbc00640a38d26 0x67c349c00d02de) (w 0x28c04d85470b0e 0x2c8e0b7800c910f 0x5ac04f842f0ac9 0x2c74331831f0bce)) (q (w 0x16240228fe9054e 0x93c2a38693033e 0x28e44380a30136 0x221e2a3809b0d25) (w 0x3db261cc05f1871 0xbe42d94d4386e6 0x26741a8827b0ac6 0x9e2a3800d004e)))) (q (q (q (w 0x7840138b230ac9 0x93c2c4819b1166 0x28c6a188870136 0x18dc2d940278a8e) (w 0x9ec1cc84170bce 0x15942b189c906a2 0x93c459800d02de 0x151c6a188870136)) (q (w 0x9e051802706da 0x39b204dc417148d 0x20d2051c0f30a02 0x2ba231bc72d1eee) (w 0xe5c2e548878c36 0x124c1cc48b38c3a 0x164476e44938b82 0x9c2c7889b004e))) (q (q (w 0x291e00d8874804f 0x2d8c0da4b2390ce 0xfe40464df980be 0xc9c7c0407b80f6) (w 0x133c1e085311b72 0x119c3328d9e9c17 0x29c470584750822 0x159c6e4819f0b1a)) (q (w 0x159e6ee80270a8e 0x198e2f38663054d 0x35c1cc87550acd 0x26447324567801a) (w 0x159c2398477056a 0x29c46ee802701ae 0xa7a2b3c00d033e 0x78418f8255056a)))))))) (q (q (q (q (q (q (q (w 0x16342e185670b5a 0x9c2a38ddd14e2 0x159e0068399033e 0x782332c7550ac1) (w 0x3e5c0848161056e 0xad448f42b78b22 0x9c2398755056e 0x26460cf8373008a)) (q (w 0x198c2ef828f1635 0x163c666841b1a1e 0x151c4c8846f0cea 0x159c0228373033e) (w 0x350467f428f801a 0x35063aa89919736 0xa3c23a84710f2a 0x159c0228373004e))) (q (q (w 0x6c43b428f801a 0x67c48f447590d2 0x264415a4567808a 0x21122b3c0270ace) (w 0x2646433840712de 0x20fc43c8abf10dd 0x9040a1899110be 0x35b43388e5b0ac6)) (q (w 0xad46b5858f199a 0xce4013841b0a8e 0x67c2b3891f0772 0x1141b9828f0732) (w 0x137405c4567801a 0x20fe2f28b5d086e 0xc7c15a85ad19fd 0x1d5441f82a70d12)))) (q (q (q (w 0xe640cf80270ace 0x159e0068045051e 0x353a4c8c755056d 0xee412a856302c2) (w 0x16442a382b70cc6 0x159c4c8841b1d1e 0xe640cf8373008a 0x35f45cd42b7801a)) (q (w 0x163c2a387550cca 0xefc1dd8cfe8acf 0x2c740ef861c877f 0xf4423c89d29323) (w 0xcbc3298651041e 0x1f3447a87d90e5a 0x2dc4303875f0756 0x2d763e788d105ce))) (q (q (w 0x18b410683a11295 0x2ffc5f283370662 0xe4c1ca851c9afb 0x30147aa8a888a3b) (w 0x176c30d8d4e9b3f 0x2dac6de89009c17 0x149c60e85289b7b 0x1fc41454c1d9cee)) (q (w 0x19cc7ea47f18512 0x358c3374e1789b2 0x29fa6b1c6050b9a 0x189a53fceb91206) (w 0x3936175832f03d6 0x353452183a1074d 0x1f5c3a387cf11a2 0x38bc21143a78bd6))))) (q (q (q (q (w 0xcbc4848b709c5f 0xa32484c31305da 0x196e20380c90cb6 0xeb252ac59114a9) (w 0x141c7a241f583ea 0x2a612c80a8875b 0x1562271c67709c5 0x2dc5b445598cee)) (q (w 0x39b620b8e7c96d3 0x192a3e5c6770f95 0x14547c7464b8a12 0x185626486149cfb) (w 0x30623e8c6710fa1 0xdb47664c198a36 0x3b3628a8f8a9d1f 0x3802443c5db110d))) (q (q (w 0x184c2704e018a8e 0x23ae1ae88ea89c3 0x2ae276ec2331e51 0xe7c7434ab98466) (w 0x3af60628ebc9d0f 0x8c20c4c05f0311 0x5946644f2985d6 0x2d32664c5471f52)) (q (w 0x11e43144b4d83b6 0x6c4314f378c12 0x3de40734f4590e2 0xfc479f4f6d9936) (w 0x13c5d586909e7f 0x45a7bbc0e700aa 0x34027c0c4d90602 0x286a7c5c4d308de)))) (q (q (q (w 0x14146b74f8f8626 0xc4c62e8d689adf 0x36560568d9498bb 0xcd26d5c2af1b55) (w 0x38ae6278e9f1c56 0x5ea74fc05301c5 0x9242e882811c9a 0xfec1cc417b8496)) (q (w 0xa0659589e70a7e 0x279e00d809910c9 0x14da595cd290cb1 0x3472694c3f90a06) (w 0x19dc68ec4d9027a 0x363c6d84f9788da 0xf327d4c5dd0726 0x5ec14643cb8796))) (q (q (w 0x324a0bdc3130512 0x35121e6c3c9078e 0x8542ba4c9385f6 0xb241c342158422) (w 0x39f429e42c98712 0x3fae1d6885a9cfb 0x32402f8de50d0d 0x170c53046878626)) (q (w 0x394c46f89ca9fdb 0x269c77648df880e 0x175457f49a7880e 0x53469186d70eca) (w 0x1cc639882c88daf 0x6a257fc3771c81 0x32020d4c7170e5a 0x3662691c5e10b1e)))))) (q (q (q (q (q (w 0x39046408393000e 0x144c3354fef8a8e 0xaac3014ff18c32 0x33e4494844a9fe7) (w 0xd8427788c71dc2 0x1cb46b2444b99fa 0x10242058e3e9253 0xa8a67cc4270842)) (q (w 0x3046114d65849e 0x30143968dc30d1e 0x3fd62f987d90d66 0x1bcc6f880510469) (w 0x240c094868d0d1e 0x30439687171426 0x1f6416e82e9018a 0x1462f98f3d1846))) (q (q (w 0x1427fbcfe71ec9 0x14661180c51fea 0x62c36c87c31d71 0xaf47218f2d188a) (w 0x311453f418b8e3e 0x1c5c3038d2705be 0x17cc3e688f50fb2 0x23d40c581e70626)) (q (w 0x3147fb81e70f9a 0x1cb450989031846 0x1acc18987171772 0x14479e85f30fb2) (w 0x29fe26f8c3c8317 0x109c78783ab1715 0x2e2a622c9d10682 0x174c7ad83c51e4a)))) (q (q (q (w 0x1c447878bd91482 0x1abc25b8923117a 0xd040738b8f0d56 0x12d41fb43c580be) (w 0x174c53d4bd98946 0x22c2792ccab096a 0x13bc3b348b180be 0x3de449883889e7b)) (q (w 0x16fc3dd87bd0dda 0x24c61ae8c2e8f77 0x357a617c4ef1e11 0x2f127adc2df0492) (w 0x3c225e2c8cb118e 0xd3c21f4ff589ce 0x2ca609e8b289fef 0x31ea668c5f719a1))) (q (q (w 0x1e427fcc411139e 0x314c3fc49299252 0x1c6a629cc651296 0x318e175822f18c6) (w 0x3cf27fdc93f1cc1 0x271a49fce61127e 0x1e1c79f4147828e 0x3ffe7bb83909ffb)) (q (w 0x157e2af84571bb9 0xd761f6835d13c1 0x30047fe4c5398a6 0xfb41af8aa89ffb) (w 0x13a42068a3e9553 0xe442d28eeea003 0x7cc77d4eef8f72 0x183423c8a5ea007))))) (q (q (q (q (w 0x17ac6058ce094bf 0x7845308a2c9817 0x119c2c1866e945b 0x4016309867e8b07) (w 0xbb4803cd7d0a55 0x83c2ba50098966 0x8544c3900b8416 0x40362f987cd131a)) (q (w 0x12bc29183a10c49 0x148e806868c8743 0x6047738c790519 0x31e63ec87170626) (w 0x3f4a0d2c03b0349 0xe5c6c44ee7818a 0x30266048f6a9b13 0x3c327b5cb8b0845))) (q (q (w 0xe945514f0d87c6 0x2a8e0608cba874b 0x1b9a7e9c6190cd5 0xc5e3078249062e) (w 0x10ce5a2843304f9 0x39ca307c4ad10d5 0x230a373c92d14a6 0x23a46af495392a6)) (q (w 0x28126afcd3909de 0x22220d4c69d0352 0x3d6c076488987aa 0xe4432c86bd0192) (w 0x1a5c2428d670976 0x1c9446588f51772 0x121618982ed0662 0x3fda6b3cfbb0019)))) (q (q (q (w 0xc244224fbb899e 0x92e1258f568613 0x10826c4c50f1b11 0x2b440734f578956) (w 0x20ba808cd9d201f 0x2c7c60b501394b6 0x24962778924a02b 0x13bc48785cf1445)) (q (w 0x260e04c8982921f 0x3b3a80bc50f1b69 0x102400a839d018a 0x38429580e70816) (w 0x12b45248d3715de 0x1f3c49187d90d66 0x2bbe2f787d7124e 0x227259dcc7f1675))) (q (q (w 0x15142104c7f9306 0x1f1e3e38efa8a8b 0x3b3e40c815b102d 0xee01d80390549) (w 0xbc477d81f104d1 0x12ac259881685e3 0xb5e16b886e9df7 0x21ca260ce770981)) (q (w 0x101c71749e793ce 0x158c1a685b2a033 0x406e2c785471736 0x26be3af89af04d1) (w 0x26a80ec1712035 0x76c6ec501f84b6 0x5bc6ec50218b96 0x27b42d983550ac6))))))) (q (q (q (q (q (w 0x76c0ce83770726 0x151c4b885870b0a 0x8940228136a047 0xf8458e8fe31da6) (w 0x33262c78cc8a04b 0x2c02505ca0b084d 0x398479a894b07da 0x3dec79f8bbd0c9a)) (q (w 0x1acc4b3872b0f22 0x17c07386ab0d62 0x39847cc8a08a04f 0xd4c1de8cfe9413) (w 0x163c2a38b771406 0x211455f88672053 0x2afc433502b804e 0x40be0138845205b))) (q (q (w 0x294c09c80b9091d 0x34240208045056e 0x40ac8178459001a 0x195c32f865d004e) (w 0x31ac2c7854719f6 0x123e28f8d6b0cf6 0x151c22c90290019 0x123e247889ca057)) (q (w 0x35023cacb190f29 0x1164459861918d6 0x40740ee81db0a8e 0x17e47e94619804e) (w 0xc9c48f8b198a26 0xdc40228b1d051e 0x1864006819f1a12 0x1e54238901d03b6)))) (q (q (q (w 0x151c67d851f004e 0x3762147c48f0b1e 0x17423346198b66 0xe4c2e586630cc2) (w 0x10647f485e71b32 0x350c5f4800d04ae 0x151c67d828f08d6 0x19aa147c48f0b1e)) (q (w 0x1134331c2a10bf2 0x298418f85e508a2 0x163c2a38109145a 0x1146816889c889b) (w 0x21142478d4188d6 0x6bc1834fe9804e 0x202c173805f16c6 0x59c0a1889d106a))) (q (q (w 0x5e401388451736 0xe4c1bb858906a2 0x3fa42a3858f000e 0x48c33141af851e) (w 0x6bc049808d023e 0x298418f8b6f0bca 0x1624720819b145a 0x59c00e8fe906ee)) (q (w 0x1cbc67f8b9b0b5a 0x151c1c983bf06a2 0x1c247851f0b1e 0xf6c1fe411f851e) (w 0x47c50184508247 0x2114147858f0a8e 0x424516411f804e 0x1e542af8722835f))))) (q (q (q (w 0xab40ca8e7b1bba 0x251a147c58f0a8e 0x113457085ab03fa 0x7f62c78547122e) (w 0x211414790271069 0xa5c76d43bf804e 0x7f41df889e891f 0x9c03e887510ce)) (q (w 0x320fec857023e 0x18bc31c845916ee 0x3a3c2e581db1bb2 0x11ac52d8d430822) (w 0x151c2c78027051e 0x157e03e8874877f 0xefa331c027023e 0x33ec0fe86631c6e))) (q (q (w 0x215c08f858f0a8e 0x95c20c8d2e823f 0x163c2a38d43133a 0x4ce289813283fb) (w 0x5c41c9800715fd 0x33fc5cd89ed0402 0x26ba1dfc58f0a8e 0x211444f82e70c0e)) (w 0x167c5cd8143113a 0x289c02719fe 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,220453289377796),(13,16979255381),(19,127008962437301),(25,2293777),(27,108210298300759652438523911),(29,855785096552194183),(38,9445872502354197463197),(40,69827108986909),(43,1333121018059104261),(46,1121523314164293729),(57,4422080338314117699579800034803847),(61,8301967175058919096456),(62,139103724535895),(63,8781650092566125265031),(64,69520245214845787398389897),(75,841827035181132539737149587460),(76,139102516093015),(77,1139534965237276850),(79,70126147164347284642439316),(81,8302021207809422663822),(82,100067639189659),(83,117661972979867),(84,118210050556051),(92,98966516703367),(93,1391671665398423588),(101,828762948696899750),(102,124833692506833000094949431),(103,3173083187703512612868),(111,1148557009912299708),(116,1270064574820999191),(117,93091014744475492269015063),(122,8080633258976881049740),(123,981889732597473426),(132,9408884439714383716527),(135,623988277361513036796581281932),(136,9335043388883103547537),(142,8228238752157111845004),(143,1121523316176986166),(145,131406673617100),(146,68007870329103000978653317),(147,124825649622825273462874167),(148,222105442828317),(149,1603450798913003525),(151,42207532655818064223487422742362464392),(153,9408825870374608806038),(163,562974695184465925),(164,13909308957866978517030),(167,1139536064345866327),(168,71637304308265030409142420),(171,881501563282706316697627066372),(173,8120885333),(180,828761848849604741),(182,1878069772278399068),(185,1720444882952634419),(187,125358352932996),(189,7708108024709214460584566936748036),(196,15237474529527617470473),(197,4686017986358740967464),(198,6004321182253595136336352428212229),(210,1035927981531652233),(212,15975159623998408925225),(213,255045270354460631542750691368),(214,9371909852130196578344),(215,631419546256508799318075302060),(216,9408979025202230313134),(221,1121523314164293758),(222,131407076188334),(223,136903762042976),(236,9335178538108174434461),(247,222669895254022),(249,8121065517),(250,1207024624592855044),(254,619045283798388352694890193061),(255,9187528014426543669428),(266,1612345296145604655),(280,175925887344657),(286,11879645328),(287,15034097808),(293,2029371555881054167044),(294,76169005104756330836492342),(303,4686017986907825815607),(304,27807507699143586621923340),(305,139104865656919),(320,633893310309008311799382253713),(327,1121523316177690793),(345,136351858475049),(347,5172586446448372684998147017162884),(348,4464571480832150511656),(351,19042574141505591390339090),(353,155039394127890),(354,126941712344346214680379418),(356,99143871148965503038455812),(357,954848891298807869),(361,1121499673590669445),(362,124258908332187),(363,1008923978503233632),(375,93089501958331363368345606),(376,14020912674531866746925),(378,1026920227353051177),(381,139100905914525),(387,175925887311889),(388,9408969982263881269300),(395,15385156547615750807578),(397,4648863265240792809516),(399,140200551833772),(400,17114325164),(405,1144045709810942134),(406,1585335794821480533),(415,2140043014223769698320),(419,107606942186589563183054925),(421,76473745596118427185619124),(428,1585335794821341201),(430,436900846740561928),(439,999917328870793351),(449,13209345994085242626116),(456,224306412503116),(464,114860939934234693262360653),(466,1711436586065436741),(467,572025880273592390),(470,123709488275639),(472,77380587534781988810170577),(479,5152356036371479817555846490390696),(482,454910295299923997),(485,1720444885033148487),(486,1720444885033164879),(487,68629144009654251201440942259461283910),(489,14906356375771442167814),(490,56630687752233),(507,3542180230654153293840),(511,9445872500154771898583),(512,1026939476591943827),(513,1148557009912176828),(519,153934245314567),(522,70126147164364327542497429),(530,27808430166961558508511244),(532,77380439978837199902269574),(537,574473397238435683150463410340),(545,1044961022799651021),(548,572008833883799605),(549,55617339782627599774916695),(550,631424684191242156544601022636),(552,138552692973621),(556,1126024165952250003),(558,32988570238984),(570,1139547059529613432),(574,1837537925454864445),(575,1585320401255923739),(577,8377207150223629689048501349703702),(578,38388006891171352557101083),(579,3449173),(580,633902378470293671466279485628),(581,1130507972356915350),(582,31133566489221897969254408),(583,72241287683801667469762727),(584,1333121018595975206),(585,77077839584555616085573810),(586,571990141716308016),(587,562997787881807901),(592,1585320401255981085),(600,193520556679197),(608,7139715218935050295962471324303388),(611,123709890871453),(614,1153060607526084765),(624,77078355976275195363303572),(625,9335174023513430990996),(626,1135030266232430748),(636,77380661294731186580938902),(637,4649007398023202455628),(648,8449613206687674122437),(649,76776087826065418385653943),(654,1144037465621446861),(657,14352111881530489913388),(669,77379554490089513927573649),(674,841837008782237374678028369964),(678,12544240888116390019109),(681,8302034751047588880529),(682,1603336999258103813),(683,1603336998922854436),(684,9335174023513430991036),(686,8597155632980245651604),(687,139103724814516),(691,41376907172466382389112919395623305348),(696,574468863360720706075104714918),(704,117110270566547),(705,5172633488774476053746941877870742),(716,128108541542441),(718,8302025743848468381841),(728,76473782489603825087250604),(734,115465919361883271307444302),(748,1878068121400131634),(773,208915598770235),(775,9298113844446847803421),(776,4021840609816753848364),(778,77380587557302186171629781),(780,623991905946996018478318977192),(784,563017581507354677),(789,37783433354946639397535773),(793,13909417040410885677094),(795,238055542882364),(797,636377653938286083874718392489),(805,9408961000907780808911),(806,20670013493),(812,3542202753600629358668),(813,3210116313280856645670),(818,71335183677961896652873934),(832,213856219611140),(833,572025877857714205),(834,216055242866692),(835,572008835561480233),(836,7342632904285098229892),(837,217709342736460),(838,213858904293420),(839,222652312633348),(840,224851335888900),(841,70126147164364877029589126),(842,76169374120719644240347284),(843,1720444885033271351),(844,1153058409375260853),(845,8560118009300698333224),(846,3547445),(847,8120885303),(850,216057927548972),(851,1148517422460141725),(854,3449113),(856,3514649),(857,3547417),(858,3186971),(861,572010484829044791),(862,3350811),(863,3416349),(865,3514653),(866,3547421),(868,3219749),(869,3252517),(870,131406002446487),(871,3350821),(872,3186983),(874,3252519),(875,55531041890345),(876,3350823),(877,1585335794821480477),(879,572025878327296055),(880,8302025743849005645984),(881,4464575975086398824489),(882,3547433),(883,9408852905719825146001),(884,77380439942792452984569952),(885,103915996954781),(886,216060075294796),(887,222105241501740),(888,224854020571180),(891,14811038588914363713847305),(893,3350833),(894,37480242601799905253621788),(895,222657145061452),(897,279253416688271382),(898,8560320698774472663204),(901,2140029502323630850052),(902,30240126771222),(904,3481929),(907,3547447),(908,15384967396430998446085),(909,1711436586065633325),(910,1121517267924459668),(911,37478951172067865758367772),(912,2031657),(918,3547457),(919,8560320698775747829966),(920,812118892016068092316455321604),(921,1237113),(924,1130504673687797908),(925,3285319),(926,15053002578593220976646),(929,12545173125541533229092),(930,2695449),(931,3514697),(933,572013784035156023),(934,3318111),(935,9445872513898264248477),(936,9408979025202364457129),(937,169331434889252),(938,1031444175731146949),(939,8120664112),(940,119311239487575),(942,1121523316177084485),(943,1711436586065690677),(945,37783433323425291303231529),(947,1720444885033271343),(949,3449175),(950,1139534415213011077),(951,50583239802902),(953,1387177408666705956),(954,93089501958331363569483780),(957,6308945927),(958,1148554809748234455),(960,1148531716178313370),(961,68915560935102388437680265),(965,1148536114828992690),(966,66526963794000),(967,8560329705973257527465),(969,38388006882169101574660118),(970,9187519004480456024233),(971,140202833862860),(973,13909844948905871671304),(974,3449189),(975,3481957),(976,2924897),(977,196266852524068),(978,7748727289405614060789395989651518),(980,3449191),(981,9445881522747927412910),(982,3800484181234002763814),(986,2990429),(987,4021840617514677665836),(989,812126751030109872368464019474),(991,1153061709319733421),(994,1121523316177961144),(995,572025880273846332),(996,8449568153646822473861),(997,1139547610023633044),(1000,9408979025199143248053),(1001,9335065929974743187604),(1002,544961945942671368),(1005,66524480446514),(1006,9408668240540568223894),(1007,8120680508),(1008,1031427681043259561),(1010,68010194893611054185111712),(1011,7220787912409933663545093641322532),(1015,8560320698775009263749),(1016,767611684168060962188527058950),(1023,175930249486384),(1033,423386198426591254),(1044,1144014372185038888),(1045,968375087236792383),(1049,8191106557836077940871),(1052,12545173129390964834357),(1053,1148522921024987293),(1054,124830151204862002941583415),(1055,65289853495511063534657671),(1056,4026925078),(1057,1139547610023395412),(1059,170979763044420),(1060,141304358969440),(1061,139103723774005),(1091,9408970008105223291046),(1092,8486529149602854527017),(1107,1540287703718486098),(1108,56826586148181901351099326660969087020),(1109,114859317102700197466578997),(1110,972895731307806868),(1111,2891798),(1112,53332622934057),(1113,9372081034555299414190),(1114,96725430024628251178475549),(1115,1720444885033271358),(1116,8191322743263783526545),(1117,1720444882952806462),(1118,3416421),(1119,51682885550102),(1120,423386198426435592),(1121,169328817659957),(1122,9408812373322977894598),(1123,3383639),(1124,3210102802482377187369),(1125,3383607),(1126,2547993),(1127,34088551882774),(1128,3416445),(1129,4612235510914550038588),(1130,1589839396126687324),(1131,4612235513113774637133),(1132,13209409044479287631951),(1133,18791194679),(1134,1153061708313116883),(1135,463918596079558678),(1136,6308945939),(1137,1860056471401062422),(1138,12655038443398636167190),(1139,1139537714687090857),(1140,1540282755446104086),(1141,53332153065494),(1142,633901773121827541580049457358),(1143,1396149973036736534),(1144,76775312959219435050483878),(1145,414379000178597929),(1146,3383679),(1147,38386863152508585411797014),(1148,169328347856925),(1149,169330361147421),(1150,549711270910469350301679886478),(1151,1148557009912430812),(1152,1612349146651205702),(1153,11437553349376742924335),(1154,138554371514557),(1155,2531613),(1156,4686035995256873680925),(1157,1144039658134085701),(1158,9334881263145949929620),(1159,4685909894469454905366),(1160,3137889),(1161,210562987049040),(1162,6003845798770920023015486570676228),(1163,1148557009912398040),(1164,3449141),(1165,2941271),(1166,1333121018596024361),(1167,1148519072331514006),(1168,1148519072331612310),(1169,3416405),(1170,572025878663061589),(1171,3514721),(1172,194067963387921),(1173,34088887427122),(1174,1013428127954239645),(1175,1032519373351505834279147438133),(1176,1477234009930588168),(1177,175942530408493),(1178,1544804499364626526),(1179,38387896273771052065546287),(1180,141304358772860),(1181,6789217066326523355284),(1182,1720444884831944759),(1183,4686035998007800225833),(1184,1148557008301686972),(1185,11806744970122809753660),(1186,571987392601653286),(1187,1148557009912430780),(1188,169328482099236),(1189,3320765255823988736044),(1190,846777897163399315),(1191,959370087072440467),(1192,117110136283270),(1193,66524480462901),(1194,66524144902180),(1195,1013428127954018461),(1196,1121523864994226360),(1197,27650228246),(1198,9445872513898734067869),(1199,9445872497403912134830),(1200,1139529467276009619),(1201,121510330744989),(1202,1044962122310688903),(1203,3416373),(1204,43985162911752),(1205,4612068869479248314397),(1206,1153061709319626942),(1207,3136315825087020679204),(1208,71939646596776408078729384),(1209,436899747094724676),(1210,8781695141206178586793),(1211,9334881264245931221125),(1212,235851083325462),(1213,3514709),(1214,1148557009912398008),(1215,1153058409375244457),(1216,1013430327178879126),(1217,16979533911),(1218,66526225334325),(1219,8120680496),(1220,12819292332),(1221,10773348932546904498180),(1222,3383655),(1223,1720444883154198590),(1224,9372081034555299676359),(1225,9335052421375286984858),(1226,139103053660317),(1227,186922681532467),(1228,9335178538108174377117),(1229,8043753310768959438996),(1231,563016479579537437),(1232,7342659925882862485639),(1233,828762946816958515),(1234,10478313637150787346444),(1235,463918596079779881),(1236,636378257774015576790543966358),(1237,1265541735216627734),(1238,1391642524783001622),(1240,4612235510911798231069),(1241,8449599696438547423365),(1242,563017031751532604),(1243,21476286524),(1244,8523404687681584226503),(1245,1157563659545469103),(1246,162730942472230),(1247,1396185707164614694),(1248,571990141716283430),(1249,563017029805129788),(1250,828761849185280148),(1251,562974695184695304),(1252,8560320698774942154901),(1253,18790817814),(1254,102770058298488782059905053),(1255,9187478466036428349572),(1256,1603340847884836949),(1257,4095636601008770613294),(1258,55528894382121),(1259,1612349146651058246),(1260,1724930340168548422),(1261,3449161),(1262,119860794851527),(1263,436899746759098376),(1264,436900846270726152),(1265,1153061709319880926),(1266,1400689311288770615),(1267,1139537163924217958),(1268,3320765255821304053764),(1269,1711498158918287452),(1270,9298203974172413624516),(1271,76170886956420411069636741),(1272,42706581388693543860147165085721600169),(1273,139100905971886),(1274,3449129),(1275,436900846270488598),(1276,591805464999363113123472277638),(1277,1022615853111144877463259627542),(1278,175930249560093),(1279,4612235510914415722556),(1280,1711436584052219964),(1282,1387141674270367780),(1283,828762948898160788),(1284,1819630179841384489),(1285,180875837481028),(1286,62870636653085369849487502),(1287,139102919516317),(1288,99517816225964),(1289,175930383720496),(1290,9335097462319832735908),(1291,1531292598621872157),(1292,1139534964633067667),(1293,38387896273771049448300582),(1294,1396149973036736550),(1295,71333560125763488272449669),(1296,13134545706772720951337),(1297,4686022487209388245054),(1298,63478284034711521827191134588122882070),(1299,1720444882952609847),(1300,828762948898046100),(1301,99516339626118),(1302,9408857406568660320428),(1303,1153058408905760952),(1304,229254349103172),(1305,153935319212039),(1306,3121495),(1307,5132024103121443089840328007811204),(1308,194069977014277),(1309,8818399452329718177942),(1310,126035128835757662777286697),(1311,3579091739247999860806),(1312,180324605132841),(1313,1711437685778645084),(1314,1396185707164639270),(1315,16980295765),(1316,1531277205324840989),(1317,990910679572848773),(1318,169333179736117),(1319,235303877402677),(1320,563017030878871612),(1321,140202431127709),(1322,1040457422299537541),(1323,68723637919794),(1324,68723637936181),(1326,824256600089084054),(1327,115457101705610103800578092),(1328,140204578291884),(1329,1878069770264739893),(1330,238048294379556),(1331,1724939137335443526),(1332,1139547610023633080),(1333,1044962122512515238),(1334,136903762026582),(1335,1265580222016356412),(1336,1121523316177813670),(1337,120411020517526),(1338,180325276237865),(1339,18791718920),(1340,186923755470933),(1341,1531279404817883218),(1342,136901614182452),(1343,9335020892328060952733),(1344,9408884439714182652111),(1345,1540282755714834454),(1346,14021056788618216644668),(1347,66497856833787026402869393),(1348,218254266122244),(1349,209463743840341),(1350,563000536660934709),(1351,3407880),(1352,68725651447861),(1353,136901614297140),(1354,2293801),(1355,1540300897656692758),(1356,14611406643272297988125),(1357,1144052860663316653),(1358,38388006886672702141603886),(1359,279253416017051656),(1360,1026920776303419446),(1361,6287802010311564371225781291114500),(1362,7010591510958058078358),(1363,1153061709319880919),(1364,463924094107770948),(1365,846777897297813668),(1366,15385147558010427047996),(1367,1376265),(1368,1040433780048076967),(1369,11437553313092724973609),(1370,8449437548707872874653),(1371,14093884496541143916583),(1372,34087612104721),(1373,1153058408234655928),(1374,1121496924677243028),(1375,68725986992181),(1376,217707194990636),(1377,1121499673590669476),(1378,139103322218702),(1379,141304358969468),(1380,141303955308668),(1381,4612122915424159850513),(1382,140204511453359),(1383,436895898468384797),(1384,2531609),(1385,76473782494107423305220253),(1386,11275468809),(1387,1878047778421514276),(1388,6510313489),(1389,53332488617992),(1390,66525822763076),(1391,1121500773102297238),(1392,9335097462319832473764),(1393,2793753),(1394,13209264929289064030255),(1395,23018520584),(1396,77077544414117043620905126),(1397,3210116313280722427957),(1398,12988039205702968508501),(1399,544988886930481181),(1400,77380587498748243787415740),(1401,3481897),(1402,216195324652470280),(1403,1265559329550417942),(1404,4161241096),(1405,187472101801992),(1406,1148555359906676919),(1408,53332622835753),(1409,2629913),(1410,2629654),(1411,4161142806),(1412,5132024103121443089840328007811207),(1413,1396146124611698710),(1414,8523409190731657134287),(1415,1013430327178879174),(1416,1148557008301646014),(1417,968374535333134468),(1418,139103053717710),(1419,1013431976379195542),(1420,9408960994310173999289),(1421,1153061709118447806),(1422,139654017376430),(1423,38387490413869084560539692),(1424,1612345297018077222),(1425,16980295892),(1426,55531176370231),(1427,1265570875697807428),(1428,9445746394416664912029),(1429,102762236869994881389019212),(1430,828762948695810071),(1431,8523251547150365376687),(1432,572025880273715260),(1433,161082346160172),(1434,1477227411719389189),(1435,180326685523973),(1436,1612398074918617126),(1437,106398017173120917380497493),(1438,572025880273731646),(1439,5172633490890096238072543470485671),(1440,14362140743),(1441,633902378322665666335762530401),(1442,1022420481855627428),(1443,1022418282630906004),(1444,75264192600716641195188359),(1445,9408979025202163466421),(1446,138551150108828),(1447,9335169523762027266236),(1448,70126147164344535259332741),(1449,1121527164602982598),(1450,9187528014419966205993),(1451,828762948898250902),(1452,572017632124321840),(1453,76473819184913246393303190),(1454,13909417057456000319541),(1455,115461676867485035196833886),(1456,11275468849),(1457,9664077865),(1458,4686035996356855169072),(1459,828762948696850495),(1460,8560320691626237665413),(1461,1612345298226036774),(1462,15053106167432971141196),(1463,97318457376933),(1464,1711437685778513980),(1465,77380661434328480975610037),(1466,12819341489),(1468,116558702747783),(1469,1121500773102297223),(1470,71939646596699983966560264),(1471,1720444885033402430),(1472,1135033560404377661),(1473,1153061707238981804),(1474,1135032458745126981),(1475,125355601207437),(1476,846777897163571333),(1477,3136320334185749331972),(1478,50583239688214),(1479,50583239688200),(1480,436895897662758920),(1481,12545047028601398607948),(1482,1878047778421571637),(1483,1139528367697477686),(1484,1153061709319749822),(1485,1121523316177797284),(1486,1787959290179403780),(1487,7674566190327542120583),(1488,9335083946570597949613),(1489,1130522268155822230),(1490,38387453520386983515840553),(1491,1148555360644898999),(1492,118209647976595),(1493,18790932499),(1494,1148536114828992693),(1495,1148557009912316094),(1496,4686035998008270356542),(1497,572010485097603134),(1498,1531277205727518788),(1499,4026925097),(1500,170428463505427),(1501,1585336894333083677),(1502,1585336894333083733),(1503,1153061709319692478),(1504,130307430523052),(1505,4685909895568832315421),(1506,15237402456538739040278),(1507,9445872497403442348204),(1508,1153060607123431581),(1509,13208332681418425950249),(1510,38085775467805539186163720),(1511,8117540287063797440669),(1512,9335025395928627847325),(1513,1878056575655616589),(1514,8117540287063797440645),(1515,1040453574210543748),(1516,37782474056700813969571856),(1517,810742502202318983),(1518,218256749289476),(1519,3137817),(1520,13023973324872827199510),(1521,1585335794821406800),(1522,208915598639163),(1523,175926021595181),(1524,118209782145156),(1525,1720444884831576111),(1526,7139722654736088710976728262606892),(1527,180333262274568),(1528,4575283473772683313201),(1529,14094708658021262041135),(1530,1139511872942481555),(1531,131406270963909),(1532,38386715538020300621201452),(1533,991273),(1534,167681563672652),(1535,1711543788650594349),(1536,1878069770868924493),(1537,1612464595372122159),(1538,18790817797),(1539,45641598832965411201015816),(1540,487340844135878574727275553860457715089436),(1541,8120352785),(1542,8120352776),(1543,1153061709319692471),(1544,70126220933327874010955926),(1545,1135029716073300092),(1546,1603340847884836932),(1547,4095636594410358423596),(1548,9408807865323961450646),(1549,6493961058811382956168),(1550,106390084249006639556182060),(1551,210015244501051),(1552,13134536697925876686916),(1553,991254),(1554,1612345298225651719),(1555,990910129817288852),(1556,14094897809210108289103),(1557,175930384293947),(1558,1004420926618452022),(1559,572025878663061559),(1560,180326417072145),(1561,18791718953),(1562,77078319285482020820205758),(1563,26391030824968),(1564,66525151658025),(1565,14094897809208564785231),(1566,8117535783463230546077),(1567,1139527816062607517),(1568,968378385771675814),(1569,1837521980522930254),(1570,881516070466342188689037246468),(1571,1720444884026351671),(1572,623989487689483388551901184148),(1573,76473819383094722090934476),(1574,6789217068525882155142),(1575,222105241526313),(1576,175930383663151),(1577,21104029974474776640081435824226664456),(1578,572024229194088508),(1579,279249567927812104),(1580,4685743240939995267094),(1581,1148548762098712766),(1582,572024230267813943),(1583,999917329072046230),(1584,13208332681418425835527),(1585,563017030408970281),(1586,945824576877196547209141010476),(1587,1531292599561445461),(1588,4161241110),(1589,1148554809681158351),(1590,1860056472475123774),(1591,9335115471767049961629),(1592,572010484828921904),(1593,463918593931976726),(1594,1333122118241820708),(1595,7674638251220450508936),(1596,933473892974127122781447839785),(1597,8412688192243149996164),(1598,1040432681274720391),(1599,8322490455),(1600,70126220951332925597876358),(1601,2924552),(1602,77078356174455570743861416),(1603,4161085457),(1604,131407076245695),(1605,9445881522747927675086),(1606,8523395679932774531204),(1607,4686022494356415168604),(1608,4686035998008136097852),(1609,9335178530960543432861),(1610,267426182052009764086845087780),(1611,563017030140674077),(1612,1824027674583752780),(1613,1783495277937418316),(1614,1040432681274720431),(1615,7859141737249454276765),(1616,6493974569610130817159),(1617,139654017458350),(1618,1585447395251576900),(1619,68727597301805),(1620,66526963810396),(1621,1603350193599430733),(1622,972895731105652807),(1623,130307430326404),(1624,99143944944950097314693188),(1625,13209454080476299665487),(1626,990912329042010308),(1627,1396172513025081391),(1628,1720444884026548279),(1629,6287802010311564371225781291073540),(1630,314470321470442572765213671500),(1631,886403153092134329877170602060),(1632,9408961000907847622825),(1633,77077507502626044578029774),(1634,563016480653582421),(1635,1531279404817883141),(1636,75264155698213594986782852),(1637,1148536114761842854),(1638,9408961004756541432034),(1639,131407076188294),(1640,631424987086797864001653383302),(1641,1013431426489106636),(1642,8302007727800624390277),(1643,193520556818449),(1644,175930383761463),(1645,828762947890700311),(1646,1139547610023657656),(1647,1148554809278398648),(1648,18790662161),(1649,1477236208819552264),(1650,68916889258320926755881157),(1651,563016477566214180),(1652,1603411766250586180),(1653,4612122919274464043068),(1654,8523224525002509533316),(1655,5192928283219313987066473135718574),(1656,69521204589670402033369222),(1657,1049447026616762533),(1658,68915560935102388437680260),(1659,9335178527112722612397),(1660,1531274456545738758),(1661,9187550532977523703905),(1662,3375225),(1663,1121526065091354820),(1664,9408960997608910422173),(1665,100615448576132),(1666,12282159236),(1667,972895731307823254),(1668,9187519006128649724039),(1669,307027568001579957941950554140),(1670,1121527164602982497),(1671,1153058409308528824),(1672,4575283472122610548773),(1673,224855966539780),(1674,8412679167448890220630),(1675,8265136760400524206236),(1676,70126220951332925597876375),(1677,188022797295635),(1678,9445872500154570563741),(1679,8449437547608159789189),(1680,7969961830873688367239),(1681,616563963479761275878819299462),(1682,563003285842878486),(1683,572025880273862718),(1684,68010194893611054184792209),(1685,1540278906820018231),(1686,140202699579596),(1687,1126026915805282482),(1688,990910679573217413),(1689,544986138151632964),(1690,1540282205959020614),(1691,1531277205324726301),(1692,12655038445049581330454),(1693,14611406643272297840669),(1694,1022421581367271574),(1695,9445881514501254799550),(1696,9298280528768270082101),(1697,8560329705974398378119),(1698,9335178530960543547549),(1699,139105066926284),(1700,436895897662857245),(1701,47832782790709),(1702,180326148710470),(1703,77077581330138582339649705),(1704,972895731106570390),(1705,1121518367436087446),(1706,3394471154680613543962),(1707,27203708975707367282163756),(1708,1121520016703504534),(1709,972894631594926228),(1710,1148557009174143191),(1711,38386973832962032418611222),(1712,562984041973194774),(1713,108208269694890482143649862),(1714,828762948898177174),(1715,69823436044574056038678660),(1716,1720444884832075831),(1717,1153058409308528856),(1718,1148554809748234456),(1719,9408852906269715611783),(1720,130307430326444),(1721,999917878962151559),(1722,1121518367436087431),(1723,76775349875234927529214087),(1724,1040453574143393927),(1725,972895731106242695),(1726,940931148534558578333876600892),(1727,423386197755600918),(1728,633901773896604304574244364498),(1729,1396185707164614678),(1730,1396185707164639254),(1731,9408970018003512787175),(1732,1153061707776221399),(1733,1616862088905768998),(1734,1720444884026638391),(1735,1130525566757953671),(1736,15385134050509878386741),(1737,3506297),(1738,990910679572783251),(1739,16913375373),(1740,76170886956420412948971652),(1741,169328482099229),(1742,1387177408264028189),(1743,1788082989532782610),(1744,470472832268456805746699124823),(1745,8302034751047790600349),(1746,1396185709312139317),(1747,138554371571901),(1748,999917328870719671),(1749,1121523315305259177),(1750,4685968444013859700798),(1751,1612349146650828807),(1752,69521425955105635693084806),(1753,1139542110183596189),(1754,999919528296767638),(1755,32988905897992),(1756,1148518522240155798),(1757,1148533915738488982),(1758,110629920931005530200719430),(1759,1148557009912266936),(1760,126457663250599),(1761,1819630175009447965),(1762,126457864577158),(1763,8523224525002509721750),(1764,98967322140813),(1765,1144052860663226554),(1766,1148541614467752086),(1767,175930249560117),(1768,29139474292744),(1769,139654017433777),(1770,1837528577726980174),(1771,1153058409375604949),(1772,71335183677961894102401192),(1773,886453927976544622506294968326),(1775,9187437916045448609949),(1776,15385147560759206117436),(1777,9445881522748464226476),(1778,1860038328989499447),(1779,9445872513898734149806),(1780,16040902799),(1781,1603336999258464292),(1782,51682885550135),(1783,563017030140936221),(1784,991240),(1785,828762948495523990),(1786,18790817809),(1787,950360688592978068),(1788,162737384923174),(1789,12618144956902162350135),(1790,9335097462319832539309),(1791,619042261483807790925434208406),(1792,75264155698220744161214630),(1793,1148554809278390456),(1794,1148554809748234424),(1795,14093884498193632993367),(1796,1531292599292977237),(1797,9408970008657193697449),(1798,1139541013222342862),(1799,1121523865061089449),(1800,93098061459255695694430212),(1801,1387164214124494853),(1802,1914089222173401173),(1803,1148557008301703325),(1804,463918595073040425),(1805,180325276221445),(1806,9445746396616225054880),(1807,1585336894333091927),(1808,14020088513048997437500),(1809,15238595941778422685775),(1810,1040455772629491847),(1811,71335183677961896250147013),(1812,1139534415213011092),(1813,14906410432161445765161),(1814,1153058409375260841),(1815,3136315825087490465828),(1816,1126026365982359730),(1817,1153060606586691772),(1818,1153058408301519029),(1820,1265559329550417975),(1821,810733704968315012),(1822,188023401275411),(1823,3320796782121629925382),(1824,9371990951566763475142),(1825,1396149423549374502),(1826,7140200499893041555769981328089132),(1827,1148554809278374072),(1828,454911396824932393),(1829,454892702174257160),(1830,14020966716627682312237),(1831,563016480049299509),(1832,66526292402217),(1833,1540287703248683030),(1834,1148541615004565708),(1835,15385147574503235821645),(1836,9408884439712303276198),(1837,9482775003198496850098),(1838,9664471121),(1839,1148555359436914863),(1840,175930383654953),(1841,9335178530961348853917),(1842,9408852905719624155286),(1843,1139534415213011140),(1844,114861382656092462492909644),(1845,1720444884026613847),(1846,1013430327178879111),(1847,38386900045993434027507756),(1848,169328817692725),(1849,123709689569425),(1850,140204712927415),(1851,193520556818509),(1852,1121520016703504567),(1854,633902377437149884406499500192),(1855,42540427879315699914566099890743976085),(1856,126452360929359),(1857,30829305680793252013326340),(1858,193520556818511),(1859,37480131907821365780660252),(1860,9408979025202096079020),(1861,1878047778421514269),(1862,71939646596753318401589398),(1863,70126220951342823417462991),(1864,75566055071195379098886291),(1865,576945348160505232766885339284),(1866,17531416839961858464342022),(1867,11363649245956354195462),(1868,1139547610023649464),(1869,436896997912526856),(1870,1819630179841441836),(1871,153934379532293),(1872,162737384923172),(1873,1387164214124494889),(1874,8560118009301034123397),(1875,7637744768020833730696),(1876,108202661326193491427246103),(1877,71939646596761015184359593),(1878,29017651170518961356374044),(1879,67103352950438941372235908),(1880,103915929854108),(1881,85770296336469),(1882,8560329705974398263431),(1883,1783478785128718412),(1884,1648378493358686257),(1885,9408965508355497320620),(1886,56628540227591),(1887,8117526774614708363397),(1888,1022421581635739802),(1889,8449613208337075839173),(1890,117661570228361),(1891,945824577910272770929064509484),(1892,10920936392637465042952),(1893,1697904893777969159),(1894,77380661366789332052598982),(1895,963886878959804444),(1896,1697904892972613687),(1897,9187491977934352736390),(1898,414379000178819127),(1899,67103352950426848959185046),(1900,27203708975712865310138412),(1901,1076479072627450006),(1902,2751758353),(1903,224854221955118),(1904,15237582618667923464254),(1905,31131795439656287464644612),(1906,38386973868998523199995908),(1907,18790932487),(1908,4612091385279905505326),(1909,13134545706773861802025),(1910,1477237308465381417),(1911,1010273924621870119213886701612),(1912,18790801415),(1913,8191322751510926254246),(1914,162730942472228),(1915,544992185599803414),(1916,68916889258320926755881092),(1917,954848891298914397),(1918,572017632325853239),(1919,8120623111),(1920,1387177408263913501),(1921,1035927981732978822),(1922,4686036005155699957847),(1923,153937466810409),(1924,572025878461734967),(1925,11363649245956354228265),(1926,15436669071),(1927,186923755413586),(1928,1153060607122374684),(1929,990910679572979859),(1930,1396149973305188390),(1931,14093884496543895789647),(1932,1878056575655444533),(1933,1139547610493493461),(1934,1540300898462031959),(1935,34088887443509),(1936,1040432681274671254),(1937,1333121018059104264),(1938,13135613073080762146893),(1939,69823015346229),(1940,175930249420817),(1941,1585447395251560456),(1942,210015244632123),(1943,180325276221481),(1944,572025875844210717),(1945,1711436585126060123),(1946,792320012116512374461324165161),(1947,1711436584253612092),(1948,103915728519336),(1949,574474002033391397286920388742),(1950,14093884498192760496175),(1951,193520556744781),(1952,30829748429675369062522886),(1953,21476401212),(1954,1139536064413335652),(1955,222109872152620),(1956,4685909896117984157740),(1957,116561924366483),(1958,77380661366797578859495590),(1959,1612356293946564646),(1960,193522435891277),(1961,9445854489602069790888),(1962,153937466695687),(1963,1531292599292960850),(1964,123625283092460846325055492),(1965,562984042241646614),(1966,15237452008780970213426),(1967,115465033918169381509677135),(1968,186923755429973),(1969,93098061459254595981475844),(1970,2250741493062791380996),(1971,175924880678941),(1972,572008833749540902),(1973,102761830965058567414005764),(1974,10330748691762714869778),(1975,7748786737422446591969367220011068),(1976,53332488618006),(1977,9445872513899338244253),(1978,169331569106989),(1979,27449819191),(1980,26642366473),(1981,169328347815977),(1982,7305658333200229924999),(1983,3800434649884640452626),(1984,76472859940697968619978892),(1985,180326282944580),(1986,14094753694022032130095),(1987,66524614664221),(1988,222105577119788),(1989,1148554809278374045),(1990,619039843558363570424115511442),(1991,4686022494356817502246),(1992,1022627332297918447693611843624),(1993,1387176309222187044),(1994,18790621189),(1995,1139547610023649437),(1996,222105442885678),(1997,1603338098971279396),(1998,77380661330763831890411670),(1999,1121518367436087494),(2000,8191322751510859112615),(2001,1585320401457348687),(2002,68727597416507),(2003,1585336894333091919),(2004,9261301474976778084557),(2005,1040457422433755271),(2006,1148519072331612183),(2007,9335178527112722489501),(2008,1860056473280561207),(2009,100615448477828),(2010,463926292795531319),(2011,9371990951566763212966),(2012,228703116754952),(2013,8302007727800557142149),(2014,1121522215793655977),(2015,968375087236694163),(2016,702631369247465554),(2017,591805464999363113123472277637),(2018,65289927304980062171430920),(2019,702631369247481941),(2020,9445872500154973225117),(2021,1040450275608510599),(2022,463926292795531286),(2023,1040450275608535175),(2024,7674638256168252833927),(2025,1153061707239350462),(2026,1153061709319749852),(2027,1121518367771648213),(2028,13023838211936069525533),(2029,141304224751712),(2030,3320805789321354469380),(2031,77078245408419437501218966),(2032,77078245444445487419154622),(2033,139654017433791),(2034,14228693133),(2035,1261074419808641029),(2037,9298172441277567565878),(2038,1148555909729673388),(2039,5152356031233545084192573120495784),(2040,140754602909886),(2041,1121523865061089461),(2042,1004372544281305143),(2043,8117540287063461625989),(2044,75264044986226156643197060),(2045,210564999929897),(2046,563005485268770893),(2047,1261057378922102839),(2048,436899747497435206),(2049,14020097521899532681261),(2050,1157565308813115616),(2051,7708187255893969360901993266790460),(2052,940940827135494306750597283869),(2053,1612345296145489967),(2054,66527366266927),(2055,2531336),(2056,562979093835128840),(2057,77380439978837197351206952),(2058,314470320990746151607964385324),(2059,1148538315999994006),(2060,3210116312181210783780),(2061,76171514154727767662756004),(2062,5111783784083700717107889122377860),(2063,626465972267852926118792691858),(2064,5152323846001486377415899455324328),(2065,5111756549705141752698081893597352),(2066,628948804407801289524559536288),(2068,76171514154727767864418437),(2069,5111786265404019335187953043824774),(2070,116556621946933)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2753263 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xffe33b846d07fd 0x33fc2d483991102 0x116c153466386da 0xc7c0dd87238bca) (w 0x144c3248109145a 0x8042c785470cc6 0x11920ddccff1736 0x35ac3e2865d052e)) (q (w 0x163c2c28589089a 0x3b74403444d8a8e 0x1f12289c46d1062 0xf9c0468513091e) (w 0x2dbc2268e411946 0x6ec2c485850336 0x37241008171003a 0x151c67f8b9b0286))) (q (q (w 0x19ea0ddc58f004e 0xe62226c09b1302 0x3f6c30e435186a2 0xee42f38dd903ba) (w 0xd4400683550832 0x1f14148844d0eaa 0x6ec0138d431ad6 0xdb4666858701b6)) (q (w 0x6fc2a3858f0b0a 0x2e8c32b8b1c889b 0x158c6ec81fd03b6 0x35ac013858f0a8e) (w 0xee4539839883fb 0x11340df8edb03fa 0x215c08f81bb01b6 0x179c05381388377)))) (q (q (q (w 0xa4c1f283e72056 0x172c4598d090522 0x76c0ee8b1d1c02 0x151c33b8619014f) (w 0x35ac013858f0f8a 0x21bc03e867a83fb 0x7f61dc81fc889b 0x19dc0fe80a71bb1)) (q (w 0x1f146b58547089a 0x1d7a053c0270b1e 0x9942cf81fd8ba2 0x50c34e87eb0ac6) (w 0x108c717876512f6 0x29a226c2e7080e 0x29c2053cd6b1092 0x1f1405382970d9a))) (q (q (w 0x106c0d783be814f 0x151c4f69029072a 0x8040b880090b1e 0x5c65cd802719fe) (w 0x6be03e867710dd 0x40ac20d80091b31 0x18640ee861d0bce 0xa441bb8393072e)) (q (w 0x161c2c28ccd033e 0x1f140d78171014e 0x9c2c785471ad6 0x343c2998136814f) (w 0x5c6148829b0532 0x77420d861d0bce 0xf7c1aa86190012 0xefc1c9839707c6))))) (q (q (q (q (w 0x1614013846f1da6 0x151c2c78587033e 0xa5e54d8d2e835f 0xe4c1cb842b0c32) (w 0x163c2a38429077e 0x19ec374829108e2 0x29c2a5856b035e 0x161c0cf8585004e)) (q (w 0x3b4a0cfc5470b1e 0x5c469741af87c2 0x77400488b30836 0xf941f386191b32) (w 0x39040cd8393072e 0x9c2c785470b12 0xee430c417188de 0x5c458e81db1bb2))) (q (q (w 0x9c2c78547077e 0x18641dc83be82e3 0x151c58e81db1bb2 0x10ac2f342998b1e) (w 0x77422688b310c2 0xe4c4f686190672 0x1624720819b0522 0x5c433d86e90532)) (q (w 0x151c2a5856b033e 0x211444e80a70b1e 0xe5415b4171804e 0x6bc00580071b32) (w 0x163c2a38ccd18d6 0x13fc7e9419b88de 0x219c1739018833f 0x158c19c8143108a)))) (q (q (q (w 0x19ac53085ad0ac2 0xe64286867508de 0x66c2c48293033e 0x4244408e050cea) (w 0x163c2a3817118d6 0x47c44e81bb014e 0x6ec43a8857004e 0x215c01381bb0abe)) (q (w 0x1e52053c857051e 0x47e2f1878f08ae 0xab44d4865f053e 0x164c7168e0f032a) (w 0xa7c08f82a482e3 0x164c7078195055a 0xf940ca8ef2823f 0x47c1118b1d1fc6))) (q (q (w 0x19ea0cdc2ad02e2 0x7dc2d8419f8abe 0x67c48682750862 0x26220cfc4710cf6) (w 0x178c5ba827503ee 0x5c41118b1d0f1e 0x6be2c982ad023e 0x371c05f830b18d1)) (q (w 0xb9c08f82ad0bc6 0x38b433b889d108a 0x2dd40cf81af0b26 0xe4c7078e2d055a) (w 0x1e3c2f185db1fc6 0x5c408f8223163a 0x66e0cd8593014e 0x3a940e880391f65)))))) (q (q (q (q (q (w 0x178c6e381950336 0x47c1118b1d0f1e 0x5c6156859302e2 0x2fc1858229160d) (w 0x3a947d9411f823e 0x164c0ca82ad023e 0x5c44ba8e8d008a 0x47e2c982ad032a)) (q (w 0x11c20b8c1911cb1 0x3ac070419b993e 0x47e08f885681d7 0x67e2e0836d1d99) (w 0x1b820d7c3fb0a7d 0x6ee0a083fb09ae 0x2c3423285e11a31 0xac2147c36d0a06))) (q (q (w 0xbac378429184ba 0x7f60fe82648527 0x134c05a8a4b19e9 0x93c155846f1bbe) (w 0x93c1558c7c8533 0x11bc71a834a8537 0x21d436b88670cee 0xade422888b00fa)) (q (w 0x20d444586d71089 0x1a7478043bf90ce 0x134c5b888210fda 0x3ab21f1c2e70936) (w 0x3c8c5b88a5f0aae 0x2bcc3cf87ed1ebe 0x1c1c34e88c711ea 0x53444f82690e02)))) (q (q (q (w 0x392c20282e7083a 0x10a602f841110ea 0x10ae0a6896704d1 0x147c2b58ba70851) (w 0x1d403244298bba 0xebc1dd808f0126 0x10dc6988357027e 0x8a4750846f07c6)) (q (w 0x222c0a686dd1dea 0x3e2c4104065906a 0x23e41a805f1c96 0x10a40478065113d) (w 0x20d415b889d077e 0xb9c215888b108a 0x222c42282b7113a 0x2d8c57a4065906a))) (q (q (w 0xa7c03d8179011f 0x1e0c5c38cd5017e 0x3ce455e8a290d2a 0xb4c05b805f169a) (w 0xa64200829b001a 0xaac127846f14d2 0x2e3a03dc83500ca 0x253467642998972)) (q (w 0xa6e64e86eb05a6 0x337444e82991042 0x17c4458341049e 0x219c03282ab106a) (w 0xaac14d42b780f6 0x227414c8821049e 0xadc23688750036 0x20d402f888b0682))))) (q (q (q (q (w 0x29c03d886700ca 0x149a032c857023e 0xc94597407b915e 0x1cac3c890088537) (w 0x1ac435982b791a2 0x1ec27689cb0d56 0x220444e8d250966 0x1ec626882080f7)) (q (w 0x3eb414d832716f6 0x321417a82ab049e 0x220214dc8351102 0x20821dfc83505ea) (w 0x19ec6f786010336 0xaac440861f0c0e 0x219a0cdc89f049e 0x66a1f1c01b029e))) (q (q (w 0x13bc1f1889d193a 0xa6c44f83bf0882 0x66e44082ab049e 0x24fc46b849f18a5) (w 0xa6e27786071922 0x19ea155cbe91acd 0x1b5c43343e38f16 0x30ca214c8451116)) (q (w 0xb9c2158d510d56 0x208426f8963113a 0x222c698805f1c96 0x2082218c41108d6) (w 0x31ec02f80ad1c96 0x11ac20884310556 0x17543f340ad9116 0x127c498891d1dea)))) (q (q (q (w 0x276c4fa87731e16 0x1ca44b388bd147a 0x10c602f814d0e4e 0x8ac18d900f0ee5) (w 0xa6c21883371b9e 0x2274173805f138e 0x10a4056887500fa 0x20d40cd8845029a)) (q (w 0x47c053888b1102 0x1c72032c06510ae 0x32b44b440a789be 0x17c7e280bf13ee) (w 0x47e17a8844815b 0x205a0cdc9631a61 0x25e4527431b9456 0x6c704889c8853))) (q (q (w 0xe64004901e8863 0xe4c584444d946e 0x151c58e85cb1902 0x135e33b85fc891f) (w 0x117602c823308b9 0x13fe12980af04f5 0x3e7a289c4e91505 0x10da2abc36d0a2e)) (q (w 0x33022d8c41108d6 0x186605a893b168e 0x2e6c1a68da70865 0x15c2331c5470ac6) (w 0x6440b88acd046e 0x2d40ae893b1c16 0x19ba0b8c5930c32 0xabc0b845719b0e))))))) (q (q (q (q (q (q (w 0x18660cd8c7a82e3 0x1a561cc89631fed 0x15c62e0851b0ae1 0x1c408b811b0229) (w 0x294c1cc411589ba 0x97403e889c822f 0x3843558967149a 0x8d208dc0650192)) (q (w 0x1a3472286f307ea 0xc3418886b30f22 0x194358872b0662 0x3240708841034e) (w 0x178c66046cd80ca 0xabc05a893b04ee 0xb6417687591042 0x2082366cdab0d9a))) (q (q (w 0x219c40589a502e2 0xbac118884103d2 0x248c39584310d9a 0x38435586b10d7e) (w 0x5c603280c90882 0x21120f4c30d1eb5 0x21143a8889d02e2 0x46e44f85930236)) (q (w 0x164c2a389ef1991 0x8c628c8bd682e3 0x143c04d82cd175d 0x185c12c8d2e859b) (w 0x1fe465c841e84b3 0x291438787171246 0x35ac73f82b08863 0x19dc26887cb14d2)))) (q (q (q (w 0x1b36237806504fe 0x2344556875d0c59 0xa24125828c8c5b 0x1b762e589708497) (w 0x170469f46e183b6 0x13441d8853e8dd3 0x17041eb8f4c8763 0x124c1ca85668a7f)) (q (w 0x123a2b3c1dd04b6 0x19413f8c6b0b8a 0x2b34375448f8b1e 0x33342e086188de7) (w 0x396a30cc5e30bca 0x2e6a3acc5c31422 0x12ac51847058e0a 0x1dce0ce8ae88ebb))) (q (q (w 0x3f523c1c6711fa9 0xca409a478b8a32 0x1b4353413580f2 0x4e23c7c135021a) (w 0x3a7c0bd479581de 0x1f8c354871702f7 0x34ac5e287710e4a 0x1f9e20383130192)) (q (w 0x1c0a403ce9f0495 0x1aa2381c31316c2 0xbb462e48419f62 0x22be30388211093) (w 0x2082459c313121d 0x2fdc2c2490d85da 0x10e421f85e10826 0x20c4464886e921f))))) (q (q (q (q (w 0x227c35d8d149193 0xf844648cfb19a2 0xddc19c835307be 0x1784208843f1bee) (w 0x2dc52585dd080a 0x1941ad800d17aa 0x6821bbcf131b56 0x1704334858d043a)) (q (w 0x13bc69c844687bf 0x20d435dc2f50192 0xe641ef889f1102 0x37dc640834f0bee) (w 0x17842098d23087e 0x2dc52585dd080a 0x36ac032827f17aa 0xdde789800d06ee))) (q (q (w 0x20a40d680c911ed 0x104444086bb105e 0x163c6d5827f080a 0x4e20d6c065113e) (w 0x35ec021803f0a3a 0xb5416885cb0b1a 0xe54719861d03be 0x9c41ab85e70726)) (q (w 0x6b463d843704da 0x18042c78377000e 0x17c74d82b68087 0x208435586b10d66) (w 0x20d417a8d2501c2 0x32468a42b7913a 0x19842c642d1856e 0x22021efcf9f1af6)))) (q (q (q (w 0x179c20183df05a2 0x9b413880b506ae 0x36ac0328c7b086e 0x18042c78377000e) (w 0xbdc3b942d18086 0x19aa17bc6eb05fa 0x9ec6798115023a 0x10fc1ab83bb05ee)) (q (w 0xada08ec007016a 0xade41a82f50192 0xade15b814f1a29 0x17942088881023a) (w 0x19402182d10bba 0x10e2c783771b56 0x4766d582b700c9 0x179467a42d18b1e))) (q (q (w 0xb4444042f798f6 0x3f3c17b80b505a3 0x1c6d580430bee 0xb42021c58f06ee) (w 0x178463d80b51f96 0x163c1bb80070086 0x349476c8aca8087 0x20dc3fe81e911d6)) (q (w 0x2bcc6fc42d18192 0xb4402f808e87bf 0x5d40fb81e3011a 0x67401f86eb04f6) (w 0x16244b2839b02f2 0x17942f083570776 0x2d463d843f121e 0x34540a780c9023a)))))) (q (q (q (q (q (w 0x1c6d580651102 0xddc7e7804306ee 0x158c317867a811f 0x9b41398e5b1a5e) (w 0x151c30185fd0872 0x179421781508a3b 0x10fc1398b9a82a3 0xbe40a886448cc3)) (q (w 0x27c24981e10cf6 0x1794330842f069a 0x29c40ce851d0bba 0x17f4047854716a6) (w 0x10e1bb80430c06 0x23e3e287550cc1 0x234072805f05a1 0x9ec0ba81f703c6))) (q (q (w 0x170c33d41518192 0x161c08e81510dd6 0x11c01e80410bfa 0xeec1d7839b0bc2) (w 0x1c2f2842f0732 0x34ac3b886b3029e 0x23c19c88c91a2a 0xddc1b983710826)) (q (w 0x36ac202804306b6 0x20ec33441f780ca 0x17dc15b81ad02a2 0x1dc435981f70af2) (w 0x33d468a814f1a56 0x10bc1d783bb1192 0x1c6d580650672 0xdcc01e804106b6)))) (q (q (q (w 0xe6c20285e50bba 0xdc4209808f0732 0x3c1a0a8c3770086 0x474418886f1c72) (w 0x23c0a8843f016a 0x36ac03284050826 0x10c1b9837106b6 0x1d14520408f86ee)) (q (w 0x474418886f1e0e 0xdcc1ad8dab00ca 0x10dc19c83770086 0x4760478439016a) (w 0x151c2c7851d0b0d 0x10c023808f023a 0x9cc80d404386ee 0x380420981db0872))) (q (q (w 0x1a4c1b880470eaa 0x1f143308f130a8e 0x406a047c58f09ae 0x10e4139826d052e) (w 0x212440c411d8f8a 0x32438141518c0e 0x8ec09e807302a2 0x4742f2842f013e)) (q (w 0xf6c2da81790a6e 0x29c46bb83971c4a 0x227c0478e4116a6 0x259426b8d6d113a) (w 0x1f14330834d1692 0x1942a3858f0d26 0x1ce0218dab1e26 0xb646b486370ff1))))) (q (q (q (q (w 0x76c046817504f6 0x161c7db85b51ba6 0x25947208041008e 0x1c44f80650bee) (w 0xe4c1d783bb1652 0x10fc2f285e106ae 0x181c03980b518f6 0x36ac366889d113e)) (q (w 0x21d2020c0070086 0x14d47e784e71e12 0x36ac366889d00ca 0x23e44f88450086) (w 0x208204fc3730b15 0xc4c3fc872d13fa 0x139c0a8c697023b 0x227c366889d035b))) (q (q (w 0x17c5be41f780ca 0x31742da883510ea 0x2084189860705da 0x17dc0fb8ff90477) (w 0x22740398065011e 0x227c0218dab0d9a 0x23e4228041000e 0x19429a85f70475)) (q (w 0x129c00b89e883ef 0x1afc5dc80fd01f6 0xcc439287271196 0x5e18982ed090a) (w 0x20643fd80c91571 0xe6c1fd80171022 0x21d200bc3130a3e 0xfe40bc87030192)))) (q (q (q (w 0x5c1cc8e2511e2 0xce421b8cb50bc2 0x181c6b483d1005a 0x47434b84e71ff2) (w 0x194366889d113e 0x3244174017800e 0xfe40bc87031bf2 0x17841cc8e2511e2)) (q (w 0x1941ab8437196a 0x1962016c007113e 0x121407e84a711b6 0x27d4356802d0736) (w 0xcc439387290d7e 0x35a41e8831305da 0x1a5c2738ff90c0e 0x1b3444e889f023a))) (q (q (w 0xb600380650a3e 0x206478387451e5d 0x3fe41f5802d1022 0x227c08e869709ce) (w 0x1c03286cd113a 0x1cc020808f002e 0x5e42280431b56 0x68429c813d1699)) (q (w 0xf6c2c2858d0bee 0x36ac13f83d707b2 0x274a016c065108a 0x294479b8d690756) (w 0x1c9c47a88e311a2 0x181c19886df0e4a 0xb6437582090626 0x3fd40fb40418786)))))))) (q (q (q (q (q (q (q (w 0x1942b580c90082 0x227c43a889d1b56 0x3eec13d8399005a 0x17942f084130822) (w 0x345ea80b71496 0x36ac3668f13002e 0x3be200bc8450086 0x10c1c9864b1a62)) (q (w 0x81c5c1402d80e6 0xfec1da83b3047a 0xe6413982710b86 0x10dc65a843f11ba) (w 0x1cc6d5853502ee 0x1434021802d0cea 0x3eec1cc40418086 0x1045ea80b70826))) (q (q (w 0x21140218017005a 0x2dc5258df6802f 0xfe41ef402d97aa 0xfc14683e90e26) (w 0x139c2da858d02f2 0xc4c08e8f090ca2 0xfe06483710c0e 0x1bfc3e08b051edd)) (q (w 0x47478484f309ea 0x10606486070626 0x21d401f83990736 0x1044486856b106a) (w 0x21d201fc5e10826 0x3f2c2b5890d0082 0x227c17b80b5007e 0x36ac66e8cdf113a)))) (q (q (q (w 0x10dc1ab839b00ca 0x3417b80b5007e 0x337c44e889f005a 0x10c039801719ba) (w 0x21146d580651e26 0x10b421a8e92802f 0x2274269890c807f 0x1b7c032404189a2)) (q (w 0x19d444f849b0082 0x227a020c4d1113a 0x1942da85c1115e 0x24244104043913a) (w 0x23e1fc807396c6 0x20d404781ad00fd 0x10c44e8065113e 0xf7441940fb86e2))) (q (q (w 0x1fc07b852f0a7e 0xdc407d87970dd2 0x270a03fc49b0086 0x177c302827b05b2) (w 0x1ba4333855d0616 0x10c2fe889d0c96 0x35ac200800d016e 0x14f409f80728087)) (q (w 0x10c44f8835011e 0x10e44e8dab00ca 0x139c2848151113d 0x126c032807f0086) (w 0x134c26784c31b56 0x35ac20084d1113a 0x133c26183990082 0x10e68a886e8083))))) (q (q (q (q (w 0x3a4c05b8517139d 0x136c31e80430732 0x192433d814f0992 0x18043e28dab0082) (w 0x32403d40738c06 0x194440882105ea 0x1f1400b804100f7 0x36ac41a8dbf108a)) (q (w 0x1044021407f908a 0x227c33d8073029e 0x5c0208dab00fe 0x1ce42286010f8a) (w 0xe6203dc07b1069 0x132426d80430aae 0x36ac020807b029e 0x1fe020888080f7))) (q (q (w 0x158c216826b1a5d 0x151c318863919fe 0xef4332408f8b1e 0x9ac3ac84930826) (w 0x39207bc54702d6 0x17c17680c914de 0x19444e882110ea 0x126c07b85630b3e)) (q (w 0x3434047858f0a8e 0x341298d2e81ef 0x195c07b8d750822 0x139403f8d0d0cba) (w 0x23c81480410cf6 0x36ac41a807b1ad6 0x1ce422801700e6 0x27b433d8c6b0ea9)))) (q (q (q (w 0x1ee2a3858f1ad6 0x10ec01486f304f5 0x33342ed85e118f6 0x17f433d86190b82) (w 0x1ce4379407f816a 0x17dc17b8029007e 0x36ac03d839900fe 0x2d426584dd0cf6)) (q (w 0x327a014c04109be 0x10ec2ee85e5159a 0x1fc2fb867b0052 0x132c26e807b0732) (w 0xa602084df016a 0x9ec082810b0f01 0x2b342ee85df0aba 0x2d403d839900fe))) (q (q (w 0x10426f84cb09ba 0x177c2ae827a807f 0x1bac28d866711ba 0xa42e0807f007e) (w 0x137405a807b0732 0xa602084df0996 0x10c44080c91165 0xa444f855700ca)) (q (w 0x132c26e807b0732 0x126c020807309be 0x5e4228dab002e 0xa622082f51069) (w 0xfe22083bf1089 0x1064228dab0b1e 0x222c53d8ae301c9 0x6c44e84070956)))))) (q (q (q (q (q (w 0x2204433805f0192 0x1940208043106a 0x163c00b88451b56 0x10e724888a8083) (w 0x1ce00b8b5510cd 0x1ee33685c319dd 0xf1441084c71a01 0x1940cf88671116)) (q (w 0x2ca203fc6750b1e 0x177458683990766 0xc044cc84d90c8e 0x6ba047c67707fe) (w 0x321c40540f78282 0x50414040fb8626 0x1acc468817a820b 0x1d243a0872d0e2e))) (q (q (w 0x36d41ad80bf070e 0x42e02f84fd161e 0x50469481bb0731 0x1c5c3598806823b) (w 0x119420f80bf0eca 0x2c341b68503080a 0x47424d84c70ec6 0x227430380fb0216)) (q (w 0xd041e28821011e 0x222c032889f0626 0x1fc047c86710ea 0x5c039858f10ea) (w 0x36ac41a8041108a 0x3f0c6cc4041908a 0x23ca039c5472046 0x220443388750956)))) (q (q (q (w 0x21146d5883500ca 0x5c5918017113a 0x3ee00b886680ff 0x1f9c1ad8fef0085) (w 0x36ac41a806504fe 0x22744228d6d113e 0x5c020807f09ae 0x1192021c87501f6)) (q (w 0xd445cd407f9a32 0x405c64680fb82de 0x39741c2410b98d6 0x220407286af0e22) (w 0xce400f8c7715aa 0x2e6c0068d9703f6 0x396c0b582530ac6 0xdcc05f845b0eb2))) (q (q (w 0x197403f810b06b6 0x19d46358ccd0e5e 0x17f4032827f1b56 0x26444b8407f8a8e) (w 0x94c20c8d2f1376 0x260407d800d1d5e 0x19413f828f0bfa 0x42e2a38b491b56)) (q (w 0x264430e81df12e1 0x366412983951a5e 0x9fc7f78547001a 0x1b842d9411d80ca) (w 0x5bc07d8563072a 0x2d24085845b023a 0x1fc33d8fef051e 0x36ac032827f0a8e))))) (q (q (q (q (w 0x1104047407f8bfa 0x1fc6b68dab106a 0x36ac03f80291102 0x211400b80410086) (w 0x10c6d5803e80ff 0x1fc42285fd0cee 0xfb46d6403f8082 0x2ecc7bb8f6d0722)) (q (w 0xcd41178f348087 0x23d43958c470caa 0x23e18986a90d62 0x23c4e580c10085) (w 0x311c68540438626 0x23d419a83311cc2 0x1e443c28d490e5a 0x219c0218f3f0676))) (q (q (w 0xfc30f8d0d0b6a 0x227c0328313002e 0x2204020807f122e 0x10403f85fd0cee) (w 0x5e4228dab106a 0x1c1201fc3d10cb1 0x3fba020c58f0a8e 0x9ac6978fed1322)) (q (w 0xe5420d804102d6 0xabc4fc800b00e6 0x19413f858f0a8e 0x1354137864680e7) (w 0x351a03fca150b52 0x23e5e386430b8a 0x23c26286351f19 0x2e6c67f826b04de)))) (q (q (q (w 0x1cc6fe807f06aa 0x9fc4fc800b000e 0xabc2c7854700ca 0x1cc591902280e7) (w 0x19413f82af0bf2 0x5c238858f108a 0x3fbc812902280e7 0x19dc299852d02e2)) (q (w 0x11c40398d0f1c0a 0x5c422806504fe 0x6fc00b40738b1e 0x1c2a039c07300ff) (w 0x39845dc8a33180a 0x1cb438b86b31856 0x2c94032408f8626 0x291c44e40fb90ea))) (q (q (w 0x1cc07d888a8217 0x278a039c86700fe 0x155203fc5c10a2a 0x3ee144824b0baa) (w 0x5c039846f1101 0x4762a389f080e7 0x227a0a7ce5d0a55 0x111c27384ef0cd6)) (q (w 0x32403985dd080a 0xc4407d415180ca 0x7a47918d251296 0x23ac44e88351116) (w 0x1c443c88f2b01f7 0x1acc45e88cb15e6 0x39435586a90d5e 0x1cc68780650192))))))) (q (q (q (q (q (q (w 0x3244ad417b955e 0xe6c07d419f80ca 0x22f457983990eaa 0x10f435586af1fe2) (w 0x20d44b1805f1396 0x20f444f8b430b82 0x54446580650192 0x5ec2fd819f118e)) (q (w 0x11042388bc9016a 0x2114039851f002e 0xe6c37f8e2a81f7 0x294c35883990e56) (w 0x7a441a89cb0ae2 0x227c06488eb1a4a 0x147c2388065107a 0x5c07d85f500e6))) (q (q (w 0x17e461f889d0882 0x1104238884501f6 0x256c039851f002e 0x2f2207dc0650192) (w 0x19ea0a8cc3f0bf2 0x164c4bf811b0c92 0x147c220847102a2 0x3ec422801700e6)) (q (w 0x28cc39e838481f7 0x1e2435989db1eee 0x3cfc1f8833b0f22 0x16d44338043071a) (w 0x20d417a805f1a1a 0x1cc03288450ad6 0x5ee00b884502a2 0x181c79f89111ad1)))) (q (q (q (w 0x16d444e88670086 0xbd443a8d0d08d6 0x1cc0328017108a 0x3ec0bd8835033f) (w 0x100c2668398835b 0x2c641cc41af8ce2 0x5ac4e4804104fa 0x1bac43a846b0d4e)) (q (w 0x163c6868c6b0b86 0x211441a82f50a8e 0x227c07d8073002e 0x18b435541ad835a) (w 0x340cb809e8377 0x139c636409f8b26 0xe40738c110d52 0x65c1b981d10096))) (q (q (w 0x28ac75a8470837f 0xc0433d41f7816a 0xdcc5fa800c8477 0x16240e88ec50cf6) (w 0x86c2e285c31d4a 0x7de0fb893b0322 0x24ec13b85c30475 0x8f606c8dfe8477)) (q (w 0x92e28f867b0cba 0x2c1c1f380bf0091 0x6fc11481c11ba6 0xc0444f82750626) (w 0x28ac238824b0ce2 0x15fc2be823b016a 0x7dc2ed85e30bc2 0x147c00b80650b6a))))) (q (q (q (q (w 0x164c422897f055e 0x11c2024c073035a 0x2d405880ab013e 0x1cc28f8017108a) (w 0x19ec7f08874813f 0x9dc0ef8eab0602 0x178c04f893b138a 0x5c0248cfb0bb6)) (q (w 0xabc07d80730a3e 0x6b42c9884512fe 0x28ac1f2823c8093 0x88c11d865f0b96) (w 0x2ae2f085e30bb6 0x24ec05580b508e1 0x19ea055c22303ee 0x24ec13b83010652))) (q (q (w 0x2ac67d809f0bc6 0x21142c982af12fe 0x124039851f002e 0x21140148470813f) (w 0x27c039851f002e 0x34545578b7c8053 0x2114686802908d6 0x1241858073002e)) (q (w 0xe62055c065013e 0x3ee1908a53022a 0x345477e889f0b82 0x5c014846b016a) (w 0x16d4032809f00e6 0x211402482230dd6 0x1bac05a80fa822b 0x1242e088450446)))) (q (q (q (w 0x24a40a740fb8156 0x3cc086813b1016 0x1042b18399040a 0x219c255832102d6) (w 0xc2c41a81af113a 0x170411186eb013e 0x197c6878547082a 0x211405581150092)) (q (w 0x404a079c07301f6 0x5ec0cf8fef0cf6 0x4ec56a8a9f0192 0xf9468c81790262) (w 0x2c747db82cf07ce 0x3cc44f832b1fc6 0x2ac11181150a8e 0x12418580730a3e))) (q (q (w 0x2ae032827f013e 0x32427787931139 0xd6c2738f4c81e7 0x1aa40bc8bc51bca) (w 0x17c06489cb153e 0x3454079889f106a 0xa408a846b02a2 0x2114055858f0bea)) (q (w 0x1241858073002e 0x1bfa014c065013e 0x20846e184b10a26 0x1acc463872b0f22) (w 0x272c74d86a90d62 0x324039802900be 0x12643a883500ca 0x12ac17681bb01cd)))))) (q (q (q (q (q (w 0xa44338821113a 0x227a04fc07300be 0xcec27380431696 0x20842568b911162) (w 0x11ac014809f10ce 0x34342da805f002e 0x2114024844105ea 0x10e41a807300ca)) (q (w 0x1e1c7bc8c9b0a4d 0x25cc49180c107e2 0xd0453c8b8d171e 0x27e35480e08093) (w 0x2ae43a80c9107a 0x222c43384ad0091 0x227c055846b1042 0x1cc01480430b26))) (q (q (w 0x11c2055c01700ca 0x2ac2a3811d0c76 0x1cc28f80170cf6 0x164c422897f055e) (w 0x198c0b840ab8086 0x2114157801702ca 0x19c21240f38b26 0x2e2c35187eb17fe)) (q (w 0x3de44bd83ed0e4e 0x378406080c500aa 0x2e3c56c8a79159e 0xd041768ffd171a) (w 0x222c4338ac7095a 0x21d4235897f00ca 0x1d44324811b01e6 0x211402185930156)))) (q (q (q (w 0xa4410801700e6 0x184c3388488802f 0x10e2568b3a8053 0x157a039c2e51e3d) (w 0x33fa055c01704ba 0x3ce2c785471c4e 0x29c40dc8bdb0341 0x19413f83e10b8a)) (q (w 0x3cea07dc01704ba 0x4362a3800714aa 0x114c2d58ab114e1 0xe544c980f3146e) (w 0x163c2a380ab08d6 0x96c00480a50bca 0x19413f801704ba 0x89422981388013))) (q (q (w 0x23fc2e58fe31c82 0x28400483990b52 0x97413f80a504b6 0x151c0558065002e) (w 0x3d02004cd0d0b1e 0x26fc0f382db1de2 0x1cb438b8a130662 0x90c1898d690ff2)) (q (w 0x113c69786051082 0x172c72081a70412 0x16a447f9021113e 0x15ac004809b0732) (w 0x16d400b825d00ca 0x2ac2c785471a1a 0x26e4918cf88013 0x227c18980731041))))) (q (q (q (q (w 0x1944738d4f0143 0x244ca858f0a8e 0x18e48104115802e 0x9fc1588f5312fa) (w 0x151c00b825d00ca 0x343400481150b1e 0x343ca881a8013 0x2d4422b845300e6)) (q (w 0x3f8c72082250626 0x7842c3889f1ba6 0x239c7d58d4f1562 0x242c7854700ca) (w 0x2600b80ab08da 0xedc0ed88ff0db9 0x11342d48cff1bb2 0x974032827f0012))) (q (q (w 0x151c055846b002e 0xb341cc40098b1e 0x37644b885a90b96 0x5c12e806504fe) (w 0x77c0ee858f0a8e 0xc4c039881a822b 0x114c6868499132a 0xb5444f8e410b96)) (q (w 0x5c0328417059a 0x77c2c7854708da 0x47605580090c2e 0x59c006841904b1) (w 0x3eac08e83990082 0x260558009022a 0x8a432185f903a5 0x90c4e0894505b2)))) (q (q (q (w 0x16ac11081e10c2e 0x2e6c00f839301e6 0x3eac20c800d02ce 0x19444f8a7102f2) (w 0x11b44dc8585091e 0x2ac235858f0a8e 0x24635801704ba 0x126c218886681e7)) (q (w 0x59c5cd833901e6 0x227c0328419001a 0x16d4538817918d6 0x26e42c2848f1f56) (w 0x11ac2c7854708da 0x2ac004801704ba 0x1c5435880e081e7 0x3cc23380bf0516))) (q (q (w 0x29c42c2817907ca 0x151c2c780091372 0x11b403280170486 0x219a004c0ab08d6) (w 0x45605580f388d6 0x1540738ad11c25 0xfb42dd8dac823b 0x2f7464d868b1582)) (q (w 0x233c024811d0952 0x24ac17182db1766 0x12644582430626 0x4540048065002e) (w 0x456055846d1102 0x25ec53c849b0f15 0x19c405588c30e12 0x19400b8115113e))))))))) (q (q (q (q (q (q (q (q (w 0x190c4ca8820823b 0x184c08e82d905ca 0x45444f867100fe 0x2444580170156) (w 0x26055846b10ce 0x2ae544833d0d15 0x10446988fcb0019 0x97403e88750012)) (q (w 0x137c0048961002e 0x17f40ff8600822b 0x5c12e806504fe 0xb6c495411d8012) (w 0x45608a88668263 0x45408e86710141 0x472050c065002e 0x139c6a941159fb6))) (q (q (w 0xc4c0398016829f 0xce4423407380ca 0x2fc5cd81790516 0x3b6c07d8a71080a) (w 0x284121836d1d1e 0xac4473858f0a8e 0x5c12e806504fe 0x1c0207dc0090f8a)) (q (w 0x25bc4a485cf1f62 0xce47a580410286 0x227c2da841d0486 0x1746e98b51001a) (w 0x28468680fb1c82 0x3eac2a3858f122e 0x974032827f0562 0x10600487c5002e)))) (q (q (q (w 0x126447a84e71b19 0x34bc4a480a50e02 0x18e431781430732 0x10467f8b9b0b52) (w 0x1745a8800d0832 0x3eac07d8e411ba6 0x227c68685b50a8e 0x35ac158858f122e)) (q (w 0x5c12e806504fe 0x3eda004c0090f8a 0x15ac0bc8f410412 0x1f400488748083) (w 0x227a004c01704ba 0x19408e86710092 0x45400480a1002e 0x181c4f28d848013))) (q (q (w 0x1ae416189b08093 0x3040628011000a 0x39c07089a501fa 0x12cc38486b10d86) (w 0x1941218d9d05e6 0x249c576405d802e 0x23e203ec6b112f6 0x21ac256807d0e12)) (q (w 0x24032824300ba 0x404444e407d802e 0x19400b82430012 0x1647418a1c8143) (w 0x3b40fa81d70582 0x3f407f86a30d6e 0x232c17980c517ba 0x367438486c30e02))))) (q (q (q (q (w 0x5431580e10486 0x109c2e784090816 0x1ac42b584b912d6 0x90c6ce870912f6) (w 0x227a02cc065002e 0x20b42c98f311ada 0x218442f846d00be 0x1f444e80a100b2)) (q (w 0x16603280170012 0x19203ec4cf0731 0x337a050c0171e62 0x28444f8d6d03fe) (w 0x19400b825d04fe 0x286004889d1102 0x284237846b10dd 0x17443c40a180b2))) (q (q (w 0x354a052c0a10012 0x19438680bf1826 0x1cc004805d002e 0x16602c80a1014a) (w 0x104423585570335 0x1ce004889c80bb 0x1142050c24313a9 0x8c2052c0170012)) (q (w 0x227c235882100ba 0x29449580650626 0x1cc032824305ce 0x296202cc01700b2) (w 0x2444e80650626 0xc2c52b405d802e 0x227c33a850500f6 0x19400b824300ba)))) (q (q (q (w 0x2204004889d08da 0x3d0202cc87500b2 0x1aa4465828b0422 0x90c00188cf01c2) (w 0x14e470e8e5480bb 0x2c2b3407b81ee 0x31ac0868f3b203a 0x3de2c98834814b)) (q (w 0x274c3af83ab16e1 0x13cc27a820f11a2 0x369478480490e1e 0x181c06482e718b2) (w 0x227c03280170ad6 0x222a024c05900e6 0x5c2c780f70142 0x28441a40f780ca))) (q (q (w 0x5c02486490236 0x3432050c05900ca 0x2844458547014a 0x2412e827f10ce) (w 0x5c55f80f70882 0x192408d807300ca 0x219a004c0590092 0x220433a8dd70852)) (q (w 0x16406480f70012 0x12400b807300ca 0x2e5419c88aa8013 0x1262618cb4802f) (w 0x118202cc4d31b29 0x3f22032c41901a6 0xc4c6b040738cee 0x2963aa84368143)))))) (q (q (q (q (q (w 0x3de58a87550b61 0x145446283e113c5 0x4365c4884481f7 0x17542e9854d04cd) (w 0x1f3c49187d90d3a 0x22401e8dc4822b 0xf6786806d141a 0xe6208dd0031e8d)) (q (w 0x1a4613834f01ea 0x35f207ac13b12c6 0xd847c8411d9e6e 0x5c64ab884482a3) (w 0x400205ac0b51089 0x13b4742417b893e 0x91410688a88337 0x127c6e783370bae))) (q (q (w 0x231c39582651266 0x1aa4358896714c6 0x21120cfc2e70d56 0x12bc53141a195be) (w 0x330a0d6c6ab033e 0x28fa0d7c3970a1e 0x67c07341b999d6 0x24cc6ab8264833f)) (q (w 0x6ee1988337041a 0x6fe304849f11a5 0x97a0e0c2d31089 0x7947c941d386c2) (w 0xb8c0f983370ebe 0x1d943f68a8483af 0x77436280fe83bb 0xbf442241dd8972)))) (q (q (q (w 0x5760ae884483e7 0x21120fac2751089 0x5a442241f784f2 0x7fe13b884482d3) (w 0x2112102c27b1089 0x97405e421184fa 0x2c60588844817b 0x2112057c0af1089)) (q (w 0x2dc422422384e2 0x58e0b18844816f 0x2112112c2a91089 0x974182423b849e) (w 0x92e1368844847b 0x2112127c2511089 0x5ac422416582ca 0x5be0b7884482d7))) (q (q (w 0x2112128c25d0569 0xbfc42242538602 0x96e4ae884484b3 0x211212fcaab1089) (w 0x28a4422426b9586 0x9be4bb884484db 0x2112138c6eb1089 0x1a644224273957a)) (q (w 0x9de4e2884484eb 0x211213cc9f31089 0x2d5c422427b96e6 0xa065a2884484fb) (w 0x2112147cb471089 0x2ea4422429797a2 0xabe61e88448553 0x2112158c4011089))))) (q (q (q (q (w 0x254442242b5993e 0xb065bd8844856f 0x2112161cbad1089 0x2ad442242cd9456) (w 0xb4668f8844859f 0x2112169ca071089 0x2f2442242d59bbe 0xbde75f884485eb)) (q (w 0x211217cc25d1d61 0x93442242fd96b6 0xbfe3538844849b 0x2112180c94d1089) (w 0x30fc42243058fc2 0xd465a588448657 0x21121b8cbf51089 0x1f44422437796d2))) (q (q (w 0xe4e12e8e3a871b 0x2112087c25d021d 0x9741a54395929e 0xebe12e883e8697) (w 0x211205cc25d0171 0x9c422425d8f92 0xed67c08844804f 0x21121dbcd651089)) (q (w 0x29fc42243bb8e72 0xefe6fb8844877b 0x21121e2cff31089 0x13fc42243d78866) (w 0xc6e18d884487b3 0x21121edc78f1089 0x2f3c422402d805a 0xd244cb8e1287bb)))) (q (q (q (w 0x5400987428693 0x21a4004886487bf 0x194401f88b687cb 0xf2c1c4403f8c0e) (w 0x1c6413443e7879a 0xfe63ec869d0f9e 0xfee33790050cd9 0x176c2f08b3f0b15)) (q (w 0x145454085c112ea 0x6c439440186da 0x93c2f3441587ca 0x2a1c17f424f8c36) (w 0x1044052441b84e2 0xa3c2b240a588d2 0xa4e16f8292883f 0x4d61ed813504e1))) (q (q (w 0x37ba1edce7718c9 0x23440fe44298b9e 0x2cdc2d241fd92ce 0x1bbc79987b10d1e) (w 0x9241d38b1f0d1a 0xa34144856d030e 0x1f3c4688d270b72 0x1c5c5dc87d70e8e)) (q (w 0x1f3447a88b70fb2 0x129c65e442d8bde 0x2cc46938b3d085f 0x10c425d8b308863) (w 0x17545e5443185da 0x21e2219c98d050e 0x10d643588851fd6 0x1d5221bc01b1139))))))) (q (q (q (q (q (q (w 0x11a47338d511302 0x9c08f443b8822 0x111e2828e7c887b 0x11364b389231071) (w 0x1692227cf950469 0xb9c314875f0756 0x115e64c8c1c88a7 0x3d3a22dcc291295)) (q (w 0x121650d85d11b16 0xbea244c1811f1d 0x18fc3208995159a 0x1e7c7cd448f8c26) (w 0x130e0a18dea8927 0xcc47308f6717f1 0x132e5c58f0e8993 0x133617984b314c5))) (q (q (w 0xe62267c98d0aed 0x1144d044138826 0xbbe0be82ee808b 0x46a1c6ca930719) (w 0x1cb419887cf11a2 0x116a08dc5ef0fb2 0x12bc24f81eb1856 0x2dc43af8f850eae)) (q (w 0x1f64396860705ce 0x1f5c49387cd11ea 0x127c293445b8bde 0x139c3cd44db89d6) (w 0x3ec07b44dd99ae 0x7840b5826a81ef 0x5ae549827d04f2 0x5a272cbe7130d)))) (q (q (q (w 0x37c200bc8d105ce 0x1a7400b44ff9ef2 0x17bc00bc7d90f9e 0xce40a187428a13) (w 0xde228ac5610ac6 0x146e2368b0f1cda 0x117c29a8fa913b9 0xf44796451d8bba)) (q (w 0x3d3a296c7b70c22 0x10da297cbeb0416 0xe5c28d4497892e 0x35423343978012) (w 0xd4477451b8832 0x11dc232453d943a 0x109c1ce8b928a7f 0xf1c173811c8a9b))) (q (q (w 0x2c446d98646823b 0x155e26c86731aba 0x19122afcf831f45 0x158630285cd19d2) (w 0x159e7bb8f3f0721 0x4009836b19c5 0x1bb4367873702ae 0x174c6f584090722)) (q (w 0x15c626c892e86d7 0x3b522bbc623084d 0x15e621b84b9080e 0x36246458d170f05) (w 0xe622bec0090ce2 0x131467c857f8786 0x14ea262c49b09aa 0x308426544d58a16))))) (q (q (q (q (w 0xd0408a81551462 0x142e3e788bd1246 0x17742818b0d0a39 0x25241c1850a8a3b) (w 0x1f5c3a3869d0682 0x150c3ec8717006e 0xde3e6898d0486 0x312a285c53d1e81)) (q (w 0x134457886431c66 0x1eac17c86428a77 0x124c3b042f98c26 0x190a249ca790682) (w 0x28722c2c6411782 0xc6446588f5156e 0x30143478a088633 0x3d605980f48b13))) (q (q (w 0xf3a2c5c7ff1139 0x231c1e685b709ea 0x66452e43cf91ea 0xc1441a419981ba) (w 0x163e3048e20860b 0x141414a88dd08c1 0x164e33a846d1c06 0x164c14a8edb1911)) (q (w 0xa56004846d1c06 0x1a022c9c31316b9 0x1fc22ddc0c1018a 0x16ec58580e30062) (w 0xc670886c70da2 0xf922ddc69d1b35 0x15ac00488a10956 0x3bec30788248b8b)))) (q (q (q (w 0x1acc34e80308b97 0xc62f787d90e2e 0x17bc2e7816d0f9d 0x56c427416d9a66) (w 0x56c43745f5909a 0xc612180308bf3 0x2a3a2fdc5d70edd 0x14c6db4601889a)) (q (w 0x1545ee8d3a8c13 0x249c07380e10962 0x3dcc11e460f8d62 0x76c0ef80290732) (w 0x6c44b68baf1fe2 0xa633886130012 0x6c61608fb30341 0x23443ec872d200d))) (q (q (w 0x77e3eb89270f9e 0x46c1498beb18a1 0xd6426d86ff0722 0x23d43ec872d0c0e) (w 0x17bc3eb89270f9a 0x5960b288348237 0x20d211ec5df03fd 0x73c41a46179f7a)) (q (w 0xc3c11786f0839f 0x398476f8331066e 0x35a41e88c168c33 0x1dd20b9c5d102e6) (w 0x1a741988933041a 0x1d5c3ec802f0e5a 0xb942f78df11846 0x186e25989fe8ba3)))))) (q (q (q (q (q (w 0x391a30ec8f5007d 0x56c40146239526 0x3b3a315c805101a 0x13da316c8190132) (w 0x2e1421a438f871e 0x213c04c8b96886b 0x18c679b81be8c5f 0x136e61484db18c9)) (q (w 0x12218dc2b70635 0x145c6b9404988de 0x18de50b84368c6b 0x10da20ac9e70829) (w 0x2cc34a4639924a 0x167609f859c8c77 0x10da26ac13f09a9 0x2461a463d9cae))) (q (q (w 0x19062dc89368c7f 0xd72321c3131abd 0x50403d435d89da 0x14be107852e80f7) (w 0x7f21fdc00907f5 0x12ac5ec41fd85ce 0x195e3038f848c97 0x106a09ac13b0269)) (q (w 0xd9c1e7441b8276 0x19760f587b6879f 0x20d211cc2391069 0x57441a415f82be) (w 0x16562ca883482bb 0x20d22c8c5911069 0x8dc41a42ad855a 0x7160e28834846f)))) (q (q (q (w 0x20d2031c0631069 0x58c41a406180c2 0x896112883482c7 0x20d20e3c1c71069) (w 0x63c41a41c38386 0x6460c88834831f 0x20d20cbc1971069 0x58441a4195832a)) (q (w 0x59e0b3883482c3 0x20d20c9c1931069 0x72c41a465f94fa 0x7260e488348397) (w 0x20d20e8c1d11069 0x69c0d141cd839a 0x5d60d381748347 0x9422cdc1a70b35))) (q (q (w 0x69c1484251834e 0x176060805c834f 0x15920d6c2e70359 0x15dc78c429182ca) (w 0x22f4491834113a2 0x198617386de8aef 0x3a72331c2e71c9d 0x6247dc46659e52)) (q (w 0x2cb43d646678eb6 0x1a365f5833e8cd3 0xa34124821302e5 0x3cdc0ef41738512) (w 0x14ac1e387cf11a2 0x1f0a0efc7d7124e 0x32fc6de840d1eb2 0x231c71e8361131a))))) (q (q (q (q (w 0x35a438d81728d27 0x103a0b9c6070626 0xb6c74b440f984a 0x2404109840f1d2a) (w 0x1f344c686b316d6 0x17c43ec869d1eea 0x20941be8e8a881f 0x203c3e781411be2)) (q (w 0x17c43ec86b30066 0x108c1be8df08d2b 0x33e41cd86fd0812 0xd942f887cf1246) (w 0x148c363437d86be 0x1d4c3ed8f6303da 0x91c7b145238baa 0x376a342c6c90d0a))) (q (q (w 0x103c34286d30a46 0x37c402a804f0c9a 0x26343ec869d04fe 0x103e42d85f10f9a) (w 0x1f6434e83df1669 0x1f5c3a387cf1246 0x32dc5998f628a47 0x230c121803705c6)) (q (w 0x1a7438b864d081e 0x103e2f885230fb2 0x1ac11c80630125 0x1f640098a648a47) (w 0xb942f785d11be2 0x4dc29180828ba3 0x9442988373001a 0x11846d4853307c2)))) (q (q (q (w 0x18fc58d866f145a 0x178c2f282571cbe 0x247c153824d0916 0xc9c324800904fe) (w 0x10f401384348107 0x177c1508c3904a2 0x9fc6d4858306b6 0xc9c22080091142)) (q (w 0x2c6a041c083032a 0x20c2ee863f1272 0x170c1fd4083864e 0x2b3417f424d8652) (w 0x2c605881690776 0x1ae4076838108fd 0x3b604a802f000a 0x75429283ef00cd))) (q (q (w 0xea45c580ed1936 0x1c244bd8d371492 0x1a0454488c30d42 0x1aac073802f019e) (w 0x19e04a8fd9089a 0x33c07f89071185 0x1aac073802f00ce 0x1092033c095089a)) (q (w 0x5400882610bae 0x24644e640118026 0x19c07e86c1090e 0x113435580e70022) (w 0x4e2db89008023 0x19e0c782190549 0x6dc0c180190e61 0x1dac4fa8e3d137a)))))))) (q (q (q (q (q (q (w 0x276c776805f06c2 0x3f65908ef681db 0x110442580990829 0xc2c2f187a481ff) (w 0x120c05f82a50546 0x6de47a88c7032a 0x1a940eac2e11ce1 0x28540b08c6e8433)) (q (w 0xd448a42618b52 0x4ac07182471dc6 0x1a74359814d1d46 0x124402f87cf117a) (w 0x99a01ac7d90dca 0x104407b4267848e 0x2d340d1829e81ef 0xca66788d0685c3))) (q (q (w 0x16442a381670fdd 0xd4e1a988ac82cf 0x18ca109c2131e81 0x5ca1d4cc7909ce) (w 0x1f3438b88d111ea 0x3baa0b9c7d90f9e 0x321f7c14d0f46 0x2c7a20ac6891a42)) (q (w 0x109625d84a70b46 0x258421ac0b30019 0x104419440a7814e 0xa8410e81a28653) (w 0x10f612b80d51f7e 0x11fe34d8f03039d 0xa94241c18f03c1 0x122e3ee831f04aa)))) (q (q (q (w 0x247c12b81930019 0x59416945319242 0x6600c894885a7 0x8bc6278f891e29) (w 0x168e1d586108a67 0x574006831f0581 0x184650463382c6 0xa7c5ba81ca8c7f)) (q (w 0xc542dc8b7e8d03 0xe00187748d0b 0x3d52344ce3d1ef1 0xda6063836915ee) (w 0xde61bc8c5f0a7d 0x27447cd83831a21 0xdcc443453f8a86 0x2a84497419d833a))) (q (q (w 0x2b147ea469990a6 0x33e203fc07f0d43 0x35bc6d846a3830e 0x236434946a58a0a) (w 0x1d1c6558b370712 0x22f4463898d0312 0xd843e787cd0fae 0xdc2f846938a86)) (q (w 0x225c435885b111e 0x10e46ad8cd2806f 0x8e41034439856e 0x158a2f8c16100da) (w 0x1a6a353c5ab02c2 0x97a100c1fb0402 0x1141bc46b782ba 0x2bf423285e507c2))))) (q (q (q (q (w 0xde628c832708c2 0x36c2f484770c26 0xf8642b85e90cfe 0xf8435cc98310e9) (w 0xeda1f0c5e90cfe 0x376112819301ba 0x96611282590d6d 0x9ec12c83050b09)) (q (w 0x16160ad887484f7 0x146419380db09f1 0xf8642b83e109f3 0xf8416b86b908a1) (w 0x894309827a85af 0xd840bc80fc84f7 0x219442f829f017e 0x26342c283271242))) (q (q (w 0x8ec1f085eb0f9a 0x3f642b82d7044a 0x165a16bcedf0721 0x7460e481d102ca) (w 0x32dc4998b9d1581 0x193477f8fe701c2 0x1c5c39682431126 0x17b43ec869d0d66)) (q (w 0x8122cbc0fd07c3 0xb34006824102c6 0xaa405f80d90512 0x1ae6019880a8d6f) (w 0x1aee2f987d90d66 0x138403481230115 0x3034166800d0096 0x3f7c6f480bf01b2)))) (q (q (q (w 0xaa412986130cde 0x1192045c13b0a32 0xc8435b8239007a 0x1aec09d808b0616) (w 0x2bbc41082530a32 0x17a423b889d10ea 0x17cc3ec87170b2e 0x3bba045c15b01fa)) (q (w 0x2ffc1e384270682 0x3ddc1968be31e7e 0x1acc396808b0956 0x1f3c46889230fb2) (w 0x3f42f987d7124e 0x333c22f408b90ce 0x19ac33685dd1b1e 0x22e045888081fb))) (q (q (w 0x48e60c81330731 0x3d72099c9331545 0x1a74526432d88f6 0x385c7b98796878f) (w 0x1a6422fc6130ce6 0xc2c7c3881509b2 0x11ee42d86731622 0xdf406d83270245)) (q (w 0x147c22f840f0d2a 0x3e42f987cf08f6 0xd7c1a48c448247 0x1a74207888f06ca) (w 0x1f3c45e89230fb2 0x274444543498be6 0x48c1a485570b3e 0x22c2f987cf117a)))))) (q (q (q (q (w 0x39d42e888248247 0x17cc3e7847b0246 0x39d444b41238116 0x1f3c045847b0246) (w 0x117c44e41238be6 0xd2470b80368693 0x366c410827f0a0a 0x48c2f987d90d3a)) (q (w 0x136403d40378116 0x1744316407b8ce6 0x2274019862b00f6 0x22c2f4803708e6) (w 0xde2f987d90d66 0x56436787b908a5 0x188413481f100f7 0x1f6434e8a9103fa))) (q (q (w 0x1f3c46882e707f2 0x17cc3e785770be6 0x2c4201bc0371126 0x1f64396889d1e86) (w 0x36bc26241238be6 0x215c6ae89410b6a 0xb6449c889d04f6 0x26343e789230246)) (q (w 0x21d444985f30f9a 0x48e01b808b02b6 0x24403780770731 0x399203bce731fa2) (w 0x3f7c09b85dd1e1a 0x18c09240918a0a 0x141406c800d026a 0x36404841258552)))) (q (q (w 0x3384092880a826b 0x24409a80bf059a 0x1cb47a18091827a 0x20842f987d90d66) (w 0x150c2614125933e 0xc14166888b0422 0x215c41080dd044a 0x17cc3e788bd1126)) (w 0x9ac2ed05b2 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,93089501958331363569590276),(2,220453289377796),(4,2040039),(8,2576106207839850581570737636876311),(9,13208440770560342483014),(11,13909889992593022558261),(12,1387146622072692741),(13,16979255381),(19,127008962437172),(20,9408979025202163204149),(22,8117540287062052216884),(24,36573769629523772147302404),(25,2293777),(26,13909299924829737418793),(27,77077507457536163441975336),(29,855785096552194183),(30,69520577224711166858862737),(31,945824578020921707974638534718),(32,5152306513329556976429276904873990),(33,106398017173120917380440093),(34,896320791733747847),(36,1121520016971964612),(38,9445872502354197463197),(40,69827108986909),(43,1333121018059104261),(44,1013428677709635731),(46,30829748470212713779626003),(48,79723788034088),(49,79723788017704),(50,122060287959187),(51,6789226075175448133672),(57,9335174021314206433437),(59,557138910629564697202163515527),(61,7707625171273383191944584199708676),(62,1013431426824708302),(63,77380661434351573471576279),(64,69520245214845787398389897),(65,631425590885575341217431076988),(69,9408875428665696919592),(71,15975452393708315836457),(72,5679706107964039893698159783084072),(75,841827035181132539737149587460),(76,139102516093015),(77,1878051627853266950),(79,3375126),(80,572025875844210710),(81,8302021207809422663822),(82,69219305198682468769243342),(83,76473745542069733964357766),(84,118210050556051),(85,30528697710521359674687492),(86,7969961829217642086441),(87,117107988783156),(88,77076658781231627568717876),(90,117108525670452),(91,117107988668468),(92,85771907293237),(93,1391671665398423588),(94,954845044417790005),(101,828762948696899750),(102,124833692506833000094949431),(103,3173083187703512612868),(110,968374534258720808),(111,1148557009912299708),(116,1270064574820999191),(117,93097618741919118948474926),(118,127243242994126701935853609),(121,136903762042964),(122,7933059331675972051077),(123,5192928284428608773088873471992021),(125,77380661434343326463181007),(126,77380661330763833635692734),(127,1139477233024032821),(130,77379554481080116186423441),(132,9408884439714383716527),(133,14362312789),(134,846777896961876020),(135,623988277066311086771828523061),(136,9335043388883103547537),(138,1697912591500353589),(139,1148535016793931933),(141,4686036011202611101713),(142,114859759342599132108431413),(143,1026874047126208553),(145,77077507457537815125598248),(146,42373807876991035386462768652548997160),(147,124825649622825273462874167),(148,222105442828317),(149,1603450798913003525),(151,42207532655818064223487422742362464392),(152,34088820318258),(153,435612943490875089827455563927134002143236),(154,4665486560840173268888580895703080),(163,562974695184465925),(164,13909308957866978517030),(167,1121514519010656351),(168,124832438024648248009343016),(171,881501563282706316697627066372),(173,8120885333),(174,95118829191208),(175,95118829854760),(176,125905692565544),(177,90718635196456),(178,125905154768936),(179,1040457422299242536),(180,828757449729155124),(181,76473745600600584188248116),(182,4612231013362102345796),(183,125905155432500),(184,1013428127953821748),(185,113945944534679557234941974),(186,1026915284114505769),(187,125358352932996),(189,563003285842878534),(196,15237474529527617470473),(197,4686017986358740967464),(198,6004321182253595136336352428212229),(199,100617059360808),(200,127005338427432),(201,100616522227752),(202,127005875298344),(203,127004801294376),(204,968374537145409671),(205,193520556761167),(206,77078282306407335250460807),(207,37782732329133343588655112),(208,1121500773102043188),(209,1035923583015108649),(210,1035927981531652233),(211,101717039816745),(212,15975159623998408925225),(213,255045270354460631542750691368),(214,10367633176009548423221),(215,1148544363515281623),(216,1121500773101895732),(219,1022608294705032899583736995880),(220,37782510954696409709330492),(221,96725429168886591577882677),(222,131407076188334),(223,563003286044237884),(224,1121499673590276148),(225,128105521127464),(226,128105521225768),(227,128105520898088),(228,6789194543930004275240),(229,8560118009300832780328),(230,8560081975006121230376),(231,8560118003803140194344),(232,614087779509371001455635759144),(233,572023680042459191),(234,169333179768885),(235,114859760166774358537576493),(236,9335178538108174434461),(238,562996686692261900),(239,13909408034863113273404),(244,68723436609558),(247,222669895254022),(249,103915459944500),(250,846777896962129972),(251,828760198978109492),(254,229256563884085),(255,846777896961998900),(256,8744801627218558124072),(258,846774597487591476),(264,846777896022474804),(265,33551454891329966674599942),(266,1612345296145604655),(268,14500528019343971565612),(273,103916265185332),(274,101717106917416),(280,1148544913069760644),(283,97318524297256),(284,97318390079528),(285,12282388532),(286,1130506872912248884),(287,15034097808),(293,101716839276596),(294,1148544913606688943),(295,1148542163887808564),(296,136351857418281),(297,139100905775156),(300,1139511322648936488),(301,9445872513898733871156),(302,8449568153646620778548),(303,846777897297674292),(304,5132024103121443125869674379845672),(305,139104865656919),(307,169328347742227),(309,1121499673590530100),(310,828762946817654836),(311,9334881264244320411700),(312,103915527053364),(313,1121496923536261172),(314,1153058409375260724),(315,828760199582089268),(316,139100905914420),(318,828762948495392820),(320,1022420481855488052),(327,1022418281489924148),(328,8560320698773867495464),(329,224858516987950),(330,9408960997608574673079),(331,9335025395928627650612),(332,562996687229132808),(333,2576175535202539494375867891916808),(340,118208037281844),(341,69823436044574058253271172),(342,136901614297128),(343,8117535783463230349364),(344,1026939476591665204),(345,136351858475049),(346,7859141735599918260276),(347,117107988676660),(348,4464571480832150511656),(351,19042574141505591390339090),(352,1121500773101920308),(353,1148536114828992564),(354,126941712344346214680379418),(356,99143871148965503038455812),(357,954848891298807869),(358,86321663098932),(359,8449437548707335872564),(360,8449437545957482864692),(361,8449437548705657290792),(362,9187437916044307701812),(363,3320765255824190119982),(368,41875347291908033343314801680727457833),(375,762602196253497328207111888902),(376,14020912674531866746925),(378,1153060607123234868),(379,8117526774614707970100),(380,633902378470203583528598470709),(381,139100905914525),(382,76473819184913245789143092),(383,1148513574035103796),(384,846777895552704564),(386,1031427681042202664),(387,175925887311889),(388,9408969982263881269300),(395,15385156547615750807578),(396,15237582629110666403887),(397,671110017394835484),(399,140200551833772),(400,17114325164),(404,8486475169637701173382),(405,1139527816062410804),(406,1860040528415645746),(415,2140043014223769698320),(419,107606942186589563183054925),(421,76473745596118427185618997),(424,9408979025202163466292),(425,8449581681490282053765),(428,1585335794821341201),(430,53332153065480),(436,463918595878232071),(437,3969979112753556873036447491515774464250249256),(439,999917328870793351),(440,1139511871331786804),(443,8560320691626237272116),(444,5172633493912705975549992082268310),(449,13209345994085242626116),(454,1148557009911996468),(455,12913153249393488019533),(456,224306412503116),(457,702644564997996597),(458,959370087072161844),(459,136904298946775),(464,114860939934234693262360653),(466,1711436586065436741),(467,572025880273592390),(468,7647003275658099775292760694005798),(470,123709488275639),(471,65289853495511063467188277),(472,77380587534781988810170528),(474,76472859846120726573711412),(475,828762947891413044),(477,1130504672546816052),(478,9335020892328060756020),(479,950360687451996212),(482,1121523865061089332),(483,238052656472117),(485,1720444885033148487),(486,1720444885033164879),(487,15237582630763155349583),(489,14906356375771442167814),(490,56630687752233),(491,574473397238435683150463270964),(492,959370085729984564),(493,7748752016769568874164003155591212),(494,8117540287063797243956),(495,12545173125540526235653),(496,126451957817397),(497,77682782078177600469393586),(498,116556286443604),(499,14094789722819252576264),(503,3800484189479803199529),(507,3542180230654153293840),(509,9408911461311812714686),(511,1139547610023682263),(512,9408884439713444389047),(513,1148557009912176828),(521,117112150016204),(522,534855084593230303423527796868),(525,77077138351537698848776244),(527,70126147029240944149037108),(530,2576175538225296837350347172691997),(532,563003286044172317),(533,1878056573977665577),(534,314474553374925517673969582102),(535,21104030009139818044563183467112267805),(536,314474553374925536367747776541),(537,1022632168001088806074351689766),(538,959353042293112966),(539,8322211925),(540,68010047306144916779876404),(541,9335083949321189236886),(542,69521167556555819269013545),(545,1044961022799651021),(547,77380661308242536896782496),(548,572008833883799605),(549,55617339782627599774916695),(550,1878051627853119541),(551,91888692688094768088285189),(552,138552692973621),(555,8215247437654590325086018628599852),(556,1126024165952250003),(557,14020097521899532984373),(558,32988100476945),(570,1139547059529613432),(573,69291181851875675207467815299166158901),(574,1837537925454864445),(575,574473698252265853157117050920),(577,837770147548946472),(578,4685968447310246895654),(579,3449173),(580,4686022494356817502249),(581,9408668240540165390376),(582,31133566489221897969254408),(583,1153061709319864477),(584,1333121018595975206),(585,463926293131075620),(586,571990141716308016),(587,47834460495901),(592,1585320401255981085),(600,193520556679197),(608,7139715218935050295962471324303388),(611,123709890871453),(612,792320011858181396235859337245),(613,102762421292395223559749636),(614,1878069770600226845),(615,15237506057474526461990),(618,1153045214430617745),(619,1139547610493493464),(621,63477776521384771730938018378058940460),(622,933513183026348575589851602952),(625,9335174023513430990996),(626,175929981124653),(636,140754602877111),(637,4649007398023202455628),(639,26643210258),(644,8560320643243497398325),(645,51509653795967158870557896596041039911),(648,8449613206687674122437),(649,1540284404982276118),(650,841892322710077077191563845685),(653,999917328065290387),(654,633901168511321263677648855247),(657,7674624745369370665000),(662,7748194938311834949742509013975084),(663,14094924830806597050415),(664,9408668240538688847912),(665,14906365357681660993574),(669,77380587534781988810170556),(670,1396149973036736519),(671,59490174161320031579217997237504802884),(674,841837008782237374678028369964),(678,12545047028601398632526),(681,8302034751047588880529),(682,1603336999258103813),(684,9335174023513430991036),(686,8597155632980245651604),(687,12987985061901790470212),(688,107603732989098573951705156),(691,106395802739667292306128951),(696,8458398706495720514065889275445301),(699,15385147564058814881845),(700,47834460512285),(702,631425893781122042577962041500),(703,14631403599),(704,117110270566547),(705,5172633488774476053746941877870742),(706,14362288213),(708,96724396317837903811198982),(709,175938772312112),(711,1711436583985127484),(712,128108608659496),(713,13909417057456000262197),(714,136904835899432),(716,128108541542441),(717,136355080093737),(718,1013430876934627473),(721,4021840619162602684460),(728,1121517267924459716),(733,238047958835229),(734,115465919361883271307444302),(738,9298199461219823001693),(741,1135023664799686749),(744,8120606749),(748,1878068121400131634),(760,71335072812820728521039912),(762,963886880704634934),(764,1008923972396122197),(765,50583239548950),(768,414377898989232136),(772,270245117452124165),(773,208915598770235),(775,1932114065640316957),(776,4021840609816753848364),(778,77380587557302186171629781),(779,1121522215793655848),(780,1842148177978236969),(781,4612235510913610252317),(782,1022576860456615285018384236606),(785,9408960997608440389684),(791,1139528365683712054),(792,1711436584387829820),(793,77078208303230768560635944),(794,118761685901447),(795,186922815889437),(796,69825498636373),(797,8043753310768690602117),(798,1878068120661958733),(799,6493974569610130808872),(800,4686022490508392587311),(801,4685909891718863839254),(805,4612104899927413997584),(806,20670013493),(811,14094753694022233456687),(812,3542202753600629358668),(813,3210116313280856645670),(814,4021840617514677665841),(815,136901613223976),(816,572025878327255093),(817,68727597662261),(818,14906410433265453727761),(819,1030069177412029215634318983222),(820,3732416506927285264219139593281559),(832,574461306762619314506298589224),(833,572025877857714205),(834,1720444885033345071),(835,572008835561480233),(836,1788117075467362313),(837,217709342736460),(838,945824577910070084203733909520),(839,222652312633348),(840,224851335888900),(841,113945907641191959571914806),(843,1720444885033271351),(845,8560118009300698333224),(846,3547445),(847,8120885303),(848,9445881522747592130766),(849,102762495110900564214865959),(850,77077507516135194125549774),(851,9335097462319832473640),(854,3449113),(856,3514649),(857,3547417),(858,3186971),(860,2293904),(862,3350811),(869,3252517),(874,3252519),(875,55531041890345),(876,3350823),(877,1585335794821480477),(879,572025878327296055),(881,4464575975086398824489),(882,3547433),(883,9408852905719825146001),(887,222105241501740),(888,224854020571180),(891,14811038588914363713847305),(893,3350833),(894,37480242601799905253621788),(895,222657145061452),(904,3481929),(907,3547447),(909,1711436586065633325),(910,1121517267924459668),(911,37478951172067865758367772),(912,2031657),(913,7933050320630641516710),(918,3547457),(921,1237113),(925,3285319),(931,3514697),(933,572013784035156023),(934,3318111),(935,9445872513898264248477),(938,1031444175731146949),(939,8120664112),(942,1878069770600489028),(943,1711436586065690677),(947,1720444885033271343),(949,3449175),(950,1139534415213011077),(954,93089501958331363569483780),(957,6308945927),(958,1148554809748234455),(961,1148557009912316124),(966,66526963794000),(969,38388006882169101574660118),(973,13909844948905871671304),(974,3449189),(975,3481957),(976,2924897),(980,3449191),(986,2990429),(989,812126751030109872368464019474),(991,1153061709319733421),(995,572025880273846332),(997,1139547610023633044),(1001,9335065929974743187604),(1002,544961945942671368),(1006,9408668240540568223894),(1007,8120680508),(1010,68010194893611054185111712),(1033,423386198426591254),(1045,968375087236792383),(1057,1139547610023395412),(1092,8486529149602854527017),(1107,1540287703718486098),(1112,53332622934057),(1114,96725430024628251178475549),(1115,1720444885033271358),(1116,8191322743263783526545),(1117,1720444882952806462),(1118,3416421),(1119,51682885550102),(1120,423386198426435592),(1121,169328817659957),(1123,3383639),(1125,3383607),(1126,2547993),(1128,3416445),(1129,4612235510914550038588),(1130,1589839396126687324),(1131,4612235513113774637133),(1132,13209409044479287631951),(1135,463918596079558678),(1136,6308945939),(1137,1860056471401062422),(1138,12655038443398636167190),(1140,1540282755446104086),(1141,53332153065494),(1142,633901773121827541580049457358),(1143,1396149973036736534),(1146,3383679),(1149,169330361147421),(1150,549711270910469350301679886478),(1151,1148557009912430812),(1152,1612349146651205702),(1153,11437553349376742924335),(1154,138554371514557),(1157,1144039658134085701),(1161,210562987049040),(1165,2941271),(1167,1148519072331514006),(1168,1148519072331612310),(1169,3416405),(1171,3514721),(1173,34088887427122),(1174,1013428127954239645),(1177,175942530408493),(1178,1544804499364626526),(1180,141304358772860),(1182,1720444884831944759),(1185,11806744970122809753660),(1187,1148557009912430780),(1189,3320765255823988736044),(1193,66524480462901),(1194,66524144902180),(1196,1121523864994226360),(1199,9445872497403912134830),(1200,1139529467276009619),(1201,121510330744989),(1202,1044962122310688903),(1203,3416373),(1204,43985162911752),(1205,4612068869479248314397),(1206,1153061709319626942),(1209,436899747094724676),(1214,1148557009912398008),(1216,1013430327178879126),(1217,16979533911),(1218,66526225334325),(1219,8120680496),(1220,12819292332),(1221,10773348932546904498180),(1222,3383655),(1223,1720444883154198590),(1226,139103053660317),(1229,8043753310768959438996),(1231,563016479579537437),(1233,828762946816958515),(1235,463918596079779881),(1237,1265541735216627734),(1238,1391642524783001622),(1241,8449599696438547423365),(1242,563017031751532604),(1243,21476286524),(1246,162730942472230),(1247,1396185707164614694),(1252,8560320698774942154901),(1253,18790817814),(1255,9187478466036428349572),(1256,1603340847884836949),(1257,4095636601008770613294),(1258,55528894382121),(1259,1612349146651058246),(1260,1724930340168548422),(1261,3449161),(1262,119860794851527),(1263,436899746759098376),(1264,436900846270726152),(1265,1153061709319880926),(1267,1139537163924217958),(1269,1711498158918287452),(1277,1022615853111144877463259627542),(1279,4612235510914415722556),(1280,1711436584052219964),(1282,1387141674270367780),(1285,180875837481028),(1287,139102919516317),(1289,175930383720496),(1290,9335097462319832735908),(1292,1139534964633067667),(1295,71333560125763488272449669),(1296,13134545706772720951337),(1297,4686022487209388245054),(1298,63478284034711521827191134588122882070),(1299,1720444882952609847),(1302,9408857406568660320428),(1303,1153058408905760952),(1304,229254349103172),(1305,153935319212039),(1306,3121495),(1308,194069977014277),(1309,8818399452329718177942),(1311,3579091739247999860806),(1313,1711437685778645084),(1314,1396185707164639270),(1318,169333179736117),(1320,563017030878871612),(1321,140202431127709),(1329,1878069770264739893),(1331,1724939137335443526),(1332,1139547610023633080),(1333,1044962122512515238),(1334,136903762026582),(1338,180325276237865),(1339,18791718920),(1340,186923755470933),(1341,1531279404817883218),(1344,9408884439714182652111),(1348,218254266122244),(1349,209463743840341),(1350,563000536660934709),(1352,68725651447861),(1353,136901614297140),(1354,2293801),(1355,1540300897656692758),(1356,14611406643272297988125),(1358,38388006886672702141603886),(1359,279253416017051656),(1362,7010591510958058078358),(1363,1153061709319880919),(1364,463924094107770948),(1369,11437553313092724973609),(1373,1153058408234655928),(1375,68725986992181),(1376,217707194990636),(1379,141304358969468),(1380,141303955308668),(1383,436895898468384797),(1385,76473782494107423305220253),(1387,1878047778421514276),(1388,6510313489),(1389,53332488617992),(1390,66525822763076),(1392,9335097462319832473764),(1394,13209264929289064030255),(1395,23018520584),(1397,3210116313280722427957),(1399,544988886930481181),(1401,3481897),(1404,4161241096),(1405,187472101801992),(1406,1148555359906676919),(1408,53332622835753),(1409,2629913),(1413,1396146124611698710),(1414,8523409190731657134287),(1417,968374535333134468),(1418,139103053717710),(1419,1013431976379195542),(1423,38387490413869084560539692),(1427,1265570875697807428),(1429,102762236869994881389019212),(1432,572025880273715260),(1435,180326685523973),(1436,1612398074918617126),(1437,106398017173120917380497493),(1438,572025880273731646),(1440,14362140743),(1446,138551150108828),(1447,9335169523762027266236),(1452,572017632124321840),(1455,115461676867485035196833886),(1457,9664077865),(1458,4686035996356855169072),(1459,828762948696850495),(1462,15053106167432971141196),(1464,1711437685778513980),(1466,12819341489),(1468,116558702747783),(1471,1720444885033402430),(1472,1135033560404377661),(1479,50583239688200),(1482,1878047778421571637),(1484,1153061709319749822),(1487,7674566190327542120583),(1488,9335083946570597949613),(1490,38387453520386983515840553),(1493,18790932499),(1496,4686035998008270356542),(1497,572010485097603134),(1498,1531277205727518788),(1499,4026925097),(1500,170428463505427),(1501,1585336894333083677),(1502,1585336894333083733),(1503,1153061709319692478),(1505,4685909895568832315421),(1506,15237402456538739040278),(1509,13208332681418425950249),(1510,38085775467805539186163720),(1513,1878056575655616589),(1518,218256749289476),(1519,3137817),(1520,13023973324872827199510),(1521,1585335794821406800),(1522,208915598639163),(1524,118209782145156),(1525,1720444884831576111),(1526,7139722654736088710976728262606892),(1527,180333262274568),(1528,4575283473772683313201),(1529,14094708658021262041135),(1533,991273),(1534,167681563672652),(1536,1878069770868924493),(1537,1612464595372122159),(1538,18790817797),(1539,45641598832965411201015816),(1540,487340844135878574727275553860457715089436),(1541,8120352785),(1543,1153061709319692471),(1545,1135029716073300092),(1546,1603340847884836932),(1547,4095636594410358423596),(1549,6493961058811382956168),(1551,210015244501051),(1553,991254),(1555,990910129817288852),(1556,14094897809210108289103),(1557,175930384293947),(1558,1004420926618452022),(1559,572025878663061559),(1560,180326417072145),(1563,26391030824968),(1565,14094897809208564785231),(1568,968378385771675814),(1569,1837521980522930254),(1571,1720444884026351671),(1572,623989487689483388551901184148),(1575,222105241526313),(1578,572024229194088508),(1579,279249567927812104),(1581,1148548762098712766),(1582,572024230267813943),(1583,999917329072046230),(1584,13208332681418425835527),(1585,563017030408970281),(1587,1531292599561445461),(1592,572010484828921904),(1593,463918593931976726),(1594,1333122118241820708),(1597,8412688192243149996164),(1599,8322490455),(1601,2924552),(1604,131407076245695),(1607,4686022494356415168604),(1608,4686035998008136097852),(1609,9335178530960543432861),(1610,267426182052009764086845087780),(1611,563017030140674077),(1612,1824027674583752780),(1613,1783495277937418316),(1618,1585447395251576900),(1619,68727597301805),(1620,66526963810396),(1621,1603350193599430733),(1623,130307430326404),(1624,99143944944950097314693188),(1625,13209454080476299665487),(1627,1396172513025081391),(1629,6287802010311564371225781291073540),(1631,886403153092134329877170602060),(1634,563016480653582421),(1635,1531279404817883141),(1637,1148536114761842854),(1643,193520556818449),(1644,175930383761463),(1645,828762947890700311),(1646,1139547610023657656),(1647,1148554809278398648),(1648,18790662161),(1649,1477236208819552264),(1650,68916889258320926755881157),(1651,563016477566214180),(1659,9335178527112722612397),(1660,1531274456545738758),(1662,3375225),(1664,9408960997608910422173),(1665,100615448576132),(1666,12282159236),(1673,224855966539780),(1677,188022797295635),(1678,9445872500154570563741),(1683,572025880273862718),(1686,140202699579596),(1688,990910679573217413),(1690,1540282205959020614),(1691,1531277205324726301),(1694,1022421581367271574),(1696,9298280528768270082101),(1698,9335178530960543547549),(1701,47832782790709),(1702,180326148710470),(1706,3394471154680613543962),(1708,1121520016703504534),(1713,108208269694890482143649862),(1716,1720444884832075831),(1719,9408852906269715611783),(1720,130307430326444),(1722,1121518367436087431),(1724,1040453574143393927),(1725,972895731106242695),(1727,423386197755600918),(1728,633901773896604304574244364498),(1729,1396185707164614678),(1730,1396185707164639254),(1736,15385134050509878386741),(1737,3506297),(1739,16913375373),(1741,169328482099229),(1742,1387177408264028189),(1743,1788082989532782610),(1744,470472832268456805746699124823),(1745,8302034751047790600349),(1747,138554371571901),(1748,999917328870719671),(1750,4685968444013859700798),(1751,1612349146650828807),(1755,32988905897992),(1756,1148518522240155798),(1757,1148533915738488982),(1759,1148557009912266936),(1760,126457663250599),(1761,1819630175009447965),(1762,126457864577158),(1765,1144052860663226554),(1766,1148541614467752086),(1767,175930249560117),(1768,29139474292744),(1770,1837528577726980174),(1771,1153058409375604949),(1777,9445881522748464226476),(1779,9445872513898734149806),(1782,51682885550135),(1783,563017030140936221),(1784,991240),(1785,828762948495523990),(1786,18790817809),(1789,12618144956902162350135),(1793,1148554809278390456),(1794,1148554809748234424),(1795,14093884498193632993367),(1798,1139541013222342862),(1802,1914089222173401173),(1804,463918595073040425),(1805,180325276221445),(1806,9445746396616225054880),(1807,1585336894333091927),(1809,15238595941778422685775),(1812,1139534415213011092),(1816,1126026365982359730),(1822,188023401275411),(1823,3320796782121629925382),(1825,1396149423549374502),(1827,1148554809278374072),(1828,454911396824932393),(1830,14020966716627682312237),(1832,66526292402217),(1833,1540287703248683030),(1838,9664471121),(1839,1148555359436914863),(1840,175930383654953),(1841,9335178530961348853917),(1844,114861382656092462492909644),(1845,1720444884026613847),(1847,38386900045993434027507756),(1849,123709689569425),(1850,140204712927415),(1851,193520556818509),(1852,1121520016703504567),(1856,126452360929359),(1858,193520556818511),(1859,37480131907821365780660252),(1860,9408979025202096079020),(1864,75566055071195379098886291),(1867,11363649245956354195462),(1868,1139547610023649464),(1875,7637744768020833730696),(1876,108202661326193491427246103),(1878,29017651170518961356374044),(1881,85770296336469),(1883,1783478785128718412),(1884,1648378493358686257),(1885,9408965508355497320620),(1886,56628540227591),(1888,1022421581635739802),(1889,8449613208337075839173),(1891,945824577910272770929064509484),(1892,10920936392637465042952),(1893,1697904893777969159),(1896,1697904892972613687),(1899,67103352950426848959185046),(1902,2751758353),(1904,15237582618667923464254),(1905,31131795439656287464644612),(1906,38386973868998523199995908),(1907,18790932487),(1908,4612091385279905505326),(1910,1477237308465381417),(1911,1010273924621870119213886701612),(1914,162730942472228),(1918,572017632325853239),(1919,8120623111),(1922,4686036005155699957847),(1924,572025878461734967),(1926,15436669071),(1927,186923755413586),(1928,1153060607122374684),(1931,14093884496543895789647),(1932,1878056575655444533),(1933,1139547610493493461),(1934,1540300898462031959),(1936,1040432681274671254),(1938,13135613073080762146893),(1939,69823015346229),(1940,175930249420817),(1947,1711436584253612092),(1950,14093884498192760496175),(1951,193520556744781),(1952,30829748429675369062522886),(1954,1139536064413335652),(1955,222109872152620),(1956,4685909896117984157740),(1960,193522435891277),(1962,153937466695687),(1963,1531292599292960850),(1967,115465033918169381509677135),(1968,186923755429973),(1970,2250741493062791380996),(1971,175924880678941),(1972,572008833749540902),(1973,102761830965058567414005764),(1976,53332488618006),(1977,9445872513899338244253),(1978,169331569106989),(1979,27449819191),(1980,26642366473),(1981,169328347815977),(1982,7305658333200229924999),(1983,3800434649884640452626),(1989,1148554809278374045),(1995,1139547610023649437),(1996,222105442885678),(1998,77380661330763831890411670),(2000,8191322751510859112615),(2002,68727597416507),(2003,1585336894333091919),(2007,9335178527112722489501),(2009,100615448477828),(2010,463926292795531319),(2015,968375087236694163),(2016,702631369247465554),(2019,702631369247481941),(2022,463926292795531286),(2024,7674638256168252833927),(2027,1121518367771648213),(2030,3320805789321354469380),(2031,77078245408419437501218966),(2034,14228693133),(2035,1261074419808641029),(2045,210564999929897),(2046,563005485268770893),(2047,1261057378922102839),(2053,1612345296145489967),(2054,66527366266927),(2058,314470320990746151607964385324),(2059,1148538315999994006),(2070,116556621946933)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2753263 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xcd457284ff1581 0x2ee43e6898d0e5a 0xc2c2f987d90e2e 0x4d444988210122) (w 0x49417582ed05be 0x22c2f987d90d66 0x56c43a8123006e 0x171c706403790ce)) (q (w 0x40c0808ad3169e 0x184c28c8afd141e 0x24633f84f88117 0xd640ea861103f9) (w 0x83410c86f5046a 0x1f5c49387570662 0x1f3c468869d03ae 0xb9c2f787d90e5a))) (q (q (w 0x40e2d585f08203 0xa7c086818f04f1 0x9643ee831f17d2 0x267a091c23b044a) (w 0x48c42b412585da 0xce42134135913a 0x5662cf81378ad2 0x248c4688a011ead)) (q (w 0x2dd40e441d78956 0x11c23f41c9853a 0xecc1fe4219839e 0x1b40498ea7040e) (w 0x11842028d90840f 0x2fc062869108fa 0x1934070805d1676 0x8c202ec9230c92)))) (q (q (q (w 0x146402e400f801e 0x1acc4aa895303da 0x1f5c49387d90d3a 0xc42f787cf022a) (w 0x15ac2f48477001e 0x3e42b8881006e 0x3c2fa82b910e9 0x982007c0370ad6)) (q (w 0xe642288821132a 0x1acc34e9017116a 0x308c3ec80bf0e5a 0x164420081090be6) (w 0x17601b8547032a 0x1a9c18f87231459 0x164453581090a8e 0x14244424109832a))) (q (q (w 0xdc2c8810900ba 0x132a02ec5e908ee 0x222c79f8341194a 0x37c461183df005e) (w 0x1f3c49187d90d3a 0x17cc3eb89270e8e 0x3e007888100ba 0x3c2fc8abf0215)) (q (w 0x1f3c00b847a801f 0x1747f3803080bb 0x152c2f987d90d66 0x2082018c5910ad6) (w 0xd0449c889d0ae2 0x215c4458a4d1b36 0x17cc3ec87cf0d3a 0x21d400780370062))))) (q (q (q (q (w 0x36c041403182b6 0x9941208cca80bb 0x1a7473a805d05ce 0x65428285f30fb2) (w 0x21d40078031006e 0xc609a800f82b6 0x5a402ec1251041 0x37414f800d063e)) (q (w 0x8ec11281951f7e 0xc4007803710ae 0x167c19c816c8063 0x151c0b285630aca) (w 0x2ed465285668107 0x1f64359888b0682 0x1f5c49387471246 0x164409ac5eb0f9e))) (q (q (w 0x9340f0416d9102 0xe642878417049e 0x5943538a81142a 0x4d444041ed8a8e) (w 0x3c018816d03da 0x24a09ac89d006e 0x24e09d806d0472 0xdaa041c5910105)) (q (w 0x3c9453d83410abe 0x22f449184411116 0x1f3c3eb89270e8e 0x15ac04184ab0bde) (w 0x4d4255800f006e 0xc9c14f40839102 0x20c2c24135832a 0x141433986a08107)))) (q (q (q (w 0x1414339807e82db 0x18406c8f7c80ff 0xbfa0cbc373032e 0x1fc44e41ed9cbe) (w 0x160a127c0370106 0xa1c145830b017e 0x5e42f787d90e2e 0x73412085df0bca)) (q (w 0x80c1aa801f040a 0x27241dc85b303f6 0x16440b285630aca 0x7b20e6c0370a8e) (w 0x7b6108823d02ba 0xb3401981971015 0x6740b1800c832f 0x7cc1388e5f0776))) (q (q (w 0x174154819703da 0x1762f587d90d66 0x161c2ef81c30409 0x170c0c88e5f18b6) (w 0x1ae20cec2ff0642 0xdaa0e1c1db0836 0x126c2638a7b0786 0x6720f6c34102b6)) (q (w 0x1e4405419d8386 0x714671822700b6 0x316c2c6858706b6 0x9c419085c30322) (w 0x65c0f6819d03e6 0x222c0928c011042 0x1f6435985050ad6 0x22f43eb87471246)))))) (q (q (q (q (q (w 0x141402e85eb0f9e 0x1fc1278031039a 0x20c00780370a0a 0x3e433815b10ea) (w 0x76c1928a3b1d75 0x19bc0de8fa08063 0x177c01882a50542 0x3e5fd800e8063)) (q (w 0x24201bc0db06f1 0x272202ec61f0bd2 0x12d430840798502 0x216a03fc6290c4e) (w 0xfb404d4083864e 0x6465d5868e8137 0x3820cbc22f194d 0x4ce1218cb70266))) (q (q (w 0x4cc18682db0fbd 0xf8442b41339fce 0xee42e38398833b 0x94c20d8a531a8a) (w 0x6f630983bd016a 0x179c613824b03a1 0x150419c821b0442 0xf0c6598ca50b92)) (q (w 0x6f441084b109f6 0x11e4025805b1016 0x14a43c6879b0936 0x104422086490bd2) (w 0x1f344c6800f0c26 0x17cc3eb89270e8e 0xa1407041bd9126 0x19bc0e1c5b50aea)))) (q (q (q (w 0x29dc62f41cd8616 0x7340e8c35b06fe 0x184c185866f037a 0x1f344c686b3001e) (w 0x6f62f987d91126 0x37c40e6c05b0ded 0xcd42728ae503db 0x67444981bd1772)) (q (w 0x1cb42f4867f10ae 0x1f344c687d90e2e 0x6f644085190be6 0x7ce6528339055d) (w 0x80e03080630019 0x36bc0f78ae50251 0x20845dc87df066a 0x278c17a830b0b6a))) (q (q (w 0x1c5c396800f1732 0x1f344c687d90d66 0x7cc410421b8be6 0x126c23c84b309f6) (w 0x3c324878d0a52 0x249c7a887470882 0x19b20f9c5f30fae 0xcfa0e1c30b0386)) (q (w 0x403419a84e51f4a 0x7cc1fa81d10386 0x14640ce821b113a 0x6f4007889310ae) (w 0x26343ec86b30e5a 0x67644085f30f9a 0x4e4480808b1115 0x3f7c1ad8f0d0b6a))))) (q (q (q (q (w 0xc9c06d8da915fa 0x48c44985d11042 0x3c20885e90c26 0x6742f987cd131a) (w 0x14640ce85e90122 0x1b6c25981de8117 0x2463eb892705da 0xe64006806f0c7d)) (q (w 0xc0e640f581ea 0x1a74652879b002a 0x1f5c49387470fb2 0x1ccc6e6400387da) (w 0xa8200ac00f0116 0x286421a40318062 0x309c1b980f11d82 0xee4233832103c2))) (q (q (w 0x324c1cc80bf0b5e 0x397c52980e105f6 0x1f6435986130822 0x3c58a80150be6) (w 0x3c62e888148117 0x1a740788d9b1041 0x215a091c5f30fb2 0x119c18580bf11de)) (q (w 0x22c2e0836d07f6 0x1f6438b84110246 0x22e00a800f0be6 0x3d4418680031295) (w 0xb9c10681e50c62 0x22742c58ce71b9e 0x1f64396800f0822 0x1f3c46887d7124e)))) (q (q (q (w 0x220404588570be6 0x200437380f08007 0x3c6e680bf1816 0x294c31d408b8006) (w 0x293400788250462 0x11a4586816d1b36 0x3c00180150822 0x22c2f687d90d3a)) (q (w 0xdcc12b800c8007 0x6545f48467054e 0x309c74883988117 0xb645a78caf0b5e) (w 0xc7c1b987df001a 0x2fa404584670616 0x42430984110bd2 0x22e0078b15002a))) (q (q (w 0x2cc613834f022d 0x22d40458b151042 0x1cb400a8195113a 0x17cc3ec869d0d66) (w 0xa045c00f0006 0xdb46d4405d80ba 0x54208805d0116 0xc1d68003001e)) (q (w 0x5740f04003801e 0x17605780a907b2 0x22e29181190119 0x22c4058c311101) (w 0xe641fe81fb0932 0x8c00f83391ae2 0x340b382f7069e 0x35e413c8b4f00ba))))))) (q (q (q (q (q (q (w 0x5420885e9049a 0x17cc3eb87470006 0x7e0078b150c26 0xabc006834f0731) (w 0x8e1548a5312c6 0x208444080911139 0x542088d790046 0x7c00785f30006)) (q (w 0x1ac11c8088803f 0xfa4006823f00c6 0x484096832101a6 0xdb423385c106de) (w 0x5400f85c107f6 0x10e200fc00f0822 0x10442348d6f161a 0x3c00a8003003e))) (q (q (w 0x565ee8b0a8007 0xc2001cbfb0005 0x1464001401f81b6 0x99a011c89f0007) (w 0x132c3658f791316 0x13c1ef84f11936 0xfb41c08f6a8063 0xf7c02780310a52)) (q (w 0x219c79f8df1130a 0x1f6434e84410046 0x1f5c49387cf1246 0x145c45c405d8be6) (w 0x16a42d58a0f0732 0x68c0238da880c7 0xa8415184e70646 0x11e2ee85df16be)))) (q (q (q (w 0xe42044c6191885 0x22e27583f10c32 0xc4c0d4853d1ec9 0x4c2046c7171566) (w 0x115424540a9848a 0x1e0c06f8dbf0606 0x36c0ca891e81a7 0x184c0698477006e)) (q (w 0x11840ca8dba81a7 0x11dc28c803701b6 0x147c30980d3055a 0x2f201bc49b083a) (w 0x16bc089809d143e 0xc8c4c482fb0222 0x120a04ec06f0276 0xa8415281e304aa))) (q (q (w 0xde01b889e817b 0x216442e8c2d0f05 0x7a01bc49b006e 0x216c45280831826) (w 0x228442d85c5055a 0x7e255841d006e 0x1ea4073837f2015 0x1fe43fa894b0d66)) (q (w 0x36b45ac865507da 0x2a422482e3163e 0x146c1018ea6806f 0x274036803d0732) (w 0x252c116880b0276 0x8a4507898903c6 0x23f4116880a8107 0x3e844958f0d1f32))))) (q (q (q (q (w 0x20c15082a50482 0x20e0548a0f01b6 0xc47bc824704c9 0x259c49186ad01ce) (w 0x20c19a87270e52 0x139c2788c991936 0xc6449841d006e 0x19144a585af0afd)) (q (w 0x63c0f082fb03c6 0xa8415285df04aa 0xc4185830f062a 0xab400480db141e) (w 0x12a424e849b1136 0x1e0a00fc27f003e 0x233465b40318a32 0x32646218f991eee))) (q (q (w 0x127401b8f2709e2 0x227c18982430952 0x226c00488930062 0x7e00f849b10ae) (w 0xc6396869d1265 0x13c41f685b71b59 0x1fe461d8cb28107 0x14fa04ec7910f5e)) (q (w 0x1c1c3a087a70f3e 0x2a61a08265172a 0x335c17182db067d 0x1cb44938331066a) (w 0x13ac4c787f90fee 0x7e00f886681a7 0x184c6968f731b01 0x104430f889f1592)))) (q (q (q (w 0x299a078c46b1fae 0xdc069898f0b72 0x215c15682a4806f 0xd6c01b830b0626) (w 0x36444584630a86 0x35ec273839b069a 0x24449841108d6 0xd5c5078ec2806f)) (q (w 0x104469880f1006e 0xde2d88fd708d6 0x226c00f846b014e 0x183c395401f8936) (w 0x3df206cccd901a7 0x2082030c0610326 0x3c600f8867095a 0x34c41c980b90651))) (q (q (w 0x2e6208846b0e3a 0x7c44d800901e2 0x16442b1401f8936 0x227c793885681e3) (w 0x146433d8abb055a 0x126c1738fd70a3e 0x16542ff4109913a 0x4242558866822f)) (q (w 0x7c44e801f1136 0xc2c05e8f46803f 0x4264c48aa4817b 0x1ac44b3872b0375) (w 0x2c0407383ed0d56 0xb9c7eb84e700be 0x126c257849f205a 0x144208cc01f1136)))))) (q (q (q (q (q (w 0x1acc2c441238a2e 0x3dcc696412d8e5a 0x4c630987830ce2 0x226c09cc0091125) (w 0x48c510888a82db 0x17c07386ab117a 0x126c7eb85b10672 0x2405c412390ce)) (q (w 0x226c091801e8173 0x2ec134412382da 0x167c16c888b029a 0x227c47f80df0262) (w 0x22205dc49b113a 0x1ac4359872b013a 0x12b441080bb152a 0x226c08c801f0246))) (q (q (w 0x166426b401f82da 0x3f5c28388808113 0x2ee00f849b10ce 0x81a081c3030205) (w 0x3bc101800d004a 0x4ec08881130c7e 0x1b411c830303b6 0x1b600f8880804b)) (q (w 0x764323851d1c19 0x26f40c1877505b2 0x5140a5896715e6 0xcc76e86ab0d5e) (w 0x2d8c1ff804d0412 0x19dc23681051016 0x3be7cb806c809b 0x4166fa8b03060d)))) (q (q (q (w 0x2e004800b0879 0x1c0203dc34300f5 0x17dc22141118c3a 0x1f946e089dd1dae) (w 0x35644c084650bc2 0x14dc29c800901b6 0x2002089c50708da 0x39cc5b18495020a)) (q (w 0x14dc1738113072e 0x224a082c50708da 0x222a089c2e707de 0x4f4089889f020a) (w 0x126c23680091a02 0x1b405d80ef113a 0x11943f28dc0820b 0x2415680db1dae))) (q (q (w 0x230a089c46d0a0e 0xb9c42b83130222 0x44609e81130882 0x4442368d01113d) (w 0x128c25a806d020a 0x126c05d80ef113a 0x2e4433406d803e 0x1a9c0c781088173)) (q (w 0x379a05dcd3d054a 0x17946e280450332 0x14d423084650bba 0x11b4004850701b6) (w 0x227474c81a70cee 0x11675988810936 0x12dc17282430151 0x208442b888b094a))))) (q (q (q (q (w 0x135c15685951126 0x11b4004889d1d32 0x2e475980451102 0x7e036801f0936) (w 0x24c01e851b0405 0x226a01ec8b90472 0x17c641401f803e 0x244c78b40459442)) (q (w 0x140c052406d87da 0xd0c70d409389fa 0x102c2048f7e814b 0x2e60c982a28153) (w 0x3d411b82fb12bd 0x283c01288b90a2e 0x25a077c13b09be 0x25e3c38a391246))) (q (q (w 0xcc429384b11e91 0x259c39587911266 0xb9435586b10d66 0x91c04a8d5481eb) (w 0x39c0178055019e 0xbe17280f501c2 0x3e9c10583f105ad 0x263c1988a130a56)) (q (w 0x23d43958791148a 0x1aa435886b31196 0x47429540958626 0x234439587910a4e) (w 0x33e35586b10d66 0x113400886ab01c1 0xd0c50580a48023 0x3d628388b8814b)))) (q (q (q (w 0x3ee6c080fb1629 0x1e1c1f88bed1829 0x248c4b98aa90f3e 0x29e41a081530ec2) (w 0x20c35141058926 0x42088c313148a 0x2204433882105ca 0x3cc44d4011913e)) (q (w 0xab406d80ba81e7 0x13c04b41139312 0x1acc491811101ce 0x14ac3c887870e2e) (w 0x2ecc1c8404f9ee2 0x25618980951eee 0xfb404a811310ad 0x1654081804f07e2))) (q (q (w 0x41456c888b1016 0x7c22080f31126 0x220430f889b0012 0x4444f889b08da) (w 0x11b4235801f0882 0x350444d40119136 0x2a4444240978022 0x7c04b886101e7)) (q (w 0x4444d846d08d6 0x5f429781b48023 0xfb4581808a812f 0x3b92045c8b101ce) (w 0x29d4292840b06ca 0x248c38887910842 0xcec35586af0d66 0x29402f8b8f01ce)))))))) (q (q (q (q (q (q (q (w 0x33e42e98c60814b 0xfb4491898d0842 0x2941bd86ab0d52 0x224c02f8b8f01ce) (w 0x242358867014b 0x44e57d84268223 0x248c4c689d70841 0x39c1bd86ab0d52)) (q (w 0x4444404119971e 0x2a453a411188da 0x1abc49187110842 0x2a602f81130d56) (w 0x7c0088111113d 0x385444540119136 0x33e42cf85ab0ec2 0x32242be83c3091e))) (q (q (w 0x2efc55385190642 0x224c33882431d7a 0x303c42b41118012 0x44633888670222) (w 0x226c236846b003e 0x226c23584510022 0x15f42d5848e8227 0x19c45df85190642)) (q (w 0x230c6078850823b 0x27442cf894705b2 0x1d943b0869d0f3e 0x47443e8341084e) (w 0x2184004887f0ce2 0x2184079846d08d6 0x11b4235801f0226 0x2a2008c0111136)))) (q (q (q (w 0x34b44f185b50232 0x1aac22682d90806 0x224c02f867101ce 0x2f2a079c00910ce) (w 0x174c42b80a906f6 0x1aa4491898d0842 0x17c0738b8f0d56 0x44e2ca85fc8153)) (q (w 0x226c05384df006d 0xb9406c802e806f 0x7c22080371042 0x185c1568856805f) (w 0xfc41f6888b012a 0xbc433804f020a 0x4e4220861f113e 0xbe00f889b0022))) (q (q (w 0xb9c15686df10ad 0x227c228889d1576 0x226c00f802f0cf6 0x104407d402f8a3e) (w 0x19c408981110c26 0x147c008889b003e 0x53c293402f805e 0x298c0708787017e)) (q (w 0x227422882e7019e 0xbe44d801f005e 0x3da01bc6350019 0x22c056404f8ce2) (w 0x22e44f841100be 0x22c027c1af009d 0x24052408b8012 0x254079889e812b))))) (q (q (q (q (w 0x313a045c08b10ce 0x36dc19e8c990576 0x11445889d5186e 0x222c2fe814d1592) (w 0x187c449808b0b32 0x39a045c05f0012 0x22c44e805f019e 0x4444d801f005e)) (q (w 0x135c2ca834a805f 0x16ec3b2408b9102 0xd0468e84271042 0x1654156888b10ae) (w 0x219c26b8cdd0cee 0x226c00f808b1102 0x215a045c02f0022 0x227c3308095875a))) (q (q (w 0x3f2052c89d1102 0x141433a84470242 0x2944408dcd0d4a 0x226c004801f0822) (w 0x296045802f0022 0x7c053ca9110cd 0x22e052808b113a 0x273a052c2ad0c2d)) (q (w 0x2b63b684d10126 0x36620888810fa6 0x1f6281807d0125 0x25400f8661113d) (w 0x4406c889d1102 0x69a049c89b005e 0x16643018881075a 0x22c01780110126)))) (q (q (q (w 0x1802049c89b0012 0x1364026409585ca 0x224c43380951042 0x17c00484d70b32) (w 0xbc04580931102 0x13644d801f0022 0x7c02680a71139 0xbc440401f8126)) (q (w 0x28bc14a81a6805f 0x24282867501fa 0x44045801f005e 0x69434d40119136) (w 0x2bcc248401f8396 0xd140f386af1dc6 0x36dc61b80e713aa 0xbe02f814d008a))) (q (q (w 0xe22022c76519f1 0x16b41e0404d8d12 0x151c078407180e2 0x24e0d680e08117) (w 0x25675b8f79033d 0x1e9c34e82ef0ae5 0x25ac22687650baa 0x101c17984b90c6e)) (q (w 0x23ec45340a7886e 0x1aac3548967118e 0xc47a38ee081b3 0x3de454c87910f0a) (w 0x13bc06c80e703de 0xc663980c3018e 0x344c02a81ad01cd 0x1b425783911afe)))))) (q (q (q (q (q (w 0xb9c30384ef1922 0x36674388b080ab 0x36478e812d0ee1 0x1dec46089e10186) (w 0xd741b0843709de 0x148406740d980be 0x33e02f89cb12d2 0xcdc6ea81eb0de1)) (q (w 0x2dc431386851856 0x1ac446888f50e56 0x3c630386ab0d52 0x1cac4998e970b45) (w 0x1ac44b38a6303fa 0x3ce17380e70d56 0x3c6413481f100f5 0x259c46881fd172a))) (q (q (w 0x83419b407b85ce 0x1a3c4b3872b07a6 0x2be40aa86ab0d62 0x3de1728dd101ce) (w 0x323a07dc9d90c9d 0xd3c1fe4105982e 0x1ac0af8ea70056 0x28fa015c2390a46)) (q (w 0xa92035c4b30852 0x195c03f41118326 0x4660648c7280ff 0x21d400480311125) (w 0x227c410889b0022 0x46442b40319102 0x226c43a80091126 0x25b458a41198022)))) (q (q (q (w 0x464433832705f2 0x6c01886710012 0x2084008889b10ea 0x47600888748063) (w 0x30c3c384b10129 0x2d04639806b099a 0x226c00488930022 0x2084018811d113a)) (q (w 0x52c30440319102 0x476156884280d7 0x1c0419889a31b39 0x3da090c2e50e4a) (w 0x23b207bc5430312 0x2d8c2cc861509aa 0x2edc6eb846f09a2 0x10dc33b8867023a))) (q (q (w 0x226c00482e5113a 0x222a08ec01110ea 0x219c23780a501ee 0x2fc13f84970242) (w 0x224c63980c70186 0xb2207bc2ad0012 0x344c35787350e22 0x17c03580a701ce)) (q (w 0x31c08e80f7005e 0x224c43a8b4118e6 0x226c00480110232 0x26b2017c2e50062) (w 0x90c0c088c30192 0xbe01788208063 0x2cc034802b021d 0x1a626085268057))))) (q (q (q (q (w 0x1e0c16c84e71afd 0x324053c89f01be 0x227400488930e96 0x29c27788be8167) (w 0x10dc433889d09be 0x2b842ed8ad2814f 0x2ec4c4832302c2 0x4ba05dc2ad0b2a)) (q (w 0x94084898900ce 0x6ac72e82030276 0x122a012c64909de 0x9444f8ac90f7e) (w 0x160405d888b0a86 0xab45a080a7017e 0x2cc42b80091126 0xbc21b886709be))) (q (q (w 0x4443a8881113a 0x3e406c40259136 0x204a033c0091126 0x227c3c184e71682) (w 0x137c004889300ce 0xbc21b8867113a 0x2204008889b10ea 0x90464a40a7804a)) (q (w 0x88444582a7029a 0x1d3c16c859f0052 0x23fc19387bf1bc6 0x227c564861301be) (w 0x9405380bf00ce 0x2444980b310ae 0x219c44e84df1102 0x4444d8875086e)))) (q (q (q (w 0x41c1d84025805e 0x11bc33b81130a76 0x387447640298f96 0x13642ac8615020e) (w 0x3c6c2cc846f0cee 0x227401487cb0012 0x219c44d802f004a 0x960088875086e)) (q (w 0xaa014cd030a61 0x4ec2c080290406 0xab4012861f005e 0xb9c6a540299136) (w 0x2404988928057 0x16d42e684ce80cf 0x3d4457e89ff0f0a 0x5e42ef84af07e2))) (q (q (w 0x30c48f8921012a 0x215c1568067017e 0x227c17384e70056 0x945a0817b00aa) (w 0x21d444d80091126 0x16c4f0402b8022 0x215c014880b1cba 0xac0dc8ded0936)) (q (w 0xb9c0bd8055113e 0x2444980251682 0x220400888751136 0x12bc1f889de8053) (w 0x33c06180950057 0x156004889300be 0xd7446084af1fb9 0xb9c0df806b0372))))))) (q (q (q (q (q (q (w 0x945a0805f00aa 0x21d444d80091126 0xa601488810022 0x227a02ac0c90141) (w 0x39a02ac0551f16 0x16c17384f501e2 0xc5418780f280cf 0x16c033877b18aa)) (q (w 0x122033c60705ce 0x154c739841319ca 0x126269846f0a6e 0x18ec00680d700c1) (w 0x16741ba80490a02 0x227c09e80671016 0x215c15680a519be 0x11bc02c84d300aa))) (q (q (w 0x4443a80091126 0x9444d802f0052 0xc1c07687288093 0x262404040558466) (w 0xebc0388fd1173e 0xe64739875500de 0x202c2ce80750146 0x107409e80d700aa)) (q (w 0xf5442b82e709a6 0x3202ac88b1126 0x134c44580551366 0x3c7400980aa80ab) (w 0x60c7768b371c7a 0x12343a087690f4e 0x3e2c44f80550856 0x224c237805900be)))) (q (q (q (w 0x2d0402482e70012 0x224c0178029004a 0x4443a889b0012 0x35c7d985308027) (w 0x114444040298a62 0x12600980250c3e 0x15628683271f39 0x1a2c71f8f790709)) (q (w 0x394c7af864b018e 0x1da43f980331c7a 0x2d0403d86ab0e82 0x128c25a8607080e) (w 0x224c1738875151a 0x4400988670012 0x229a02cc89b004a 0x38fc27a8e81126a))) (q (q (w 0x101c46f89a70186 0x2a34251805906d2 0x101c00488930c0e 0x21d4009886705ce) (w 0x16644d80250022 0x3d82030c189070d 0x150c1a085770cce 0x215c15681171116)) (q (w 0x244498b4115d6 0x21d4009886705ce 0x227c33a80250022 0x19e024889b00b2) (w 0x237c05f813d00a9 0x19d4033803110ae 0xbc1738059113e 0x4c4338049004a))))) (q (q (q (q (w 0x21d444d80091126 0x13c403640118022 0x16dc1b380fa8027 0x13b465f402589ea) (w 0x3d0400a402f89d2 0xc3477f80159582 0x281419881e5041a 0x1a7438b872d0eae)) (q (w 0x17bc3ec86b31fce 0x2fcc28540318022 0x1cb41898a451426 0x1f3447a87d90e2e) (w 0xb6c44f80110bde 0x4ca018c03105c6 0x1a7435987170e5a 0xc400885ef0fb2))) (q (q (w 0x397402d84dc8063 0x10442c080ef1016 0x20844c1887500ba 0x174433e8857113a) (w 0x1f3c46885e908b6 0x442f587d7124e 0xc64408031113e 0xc4024cbfb0021)) (q (w 0x40410680ea8063 0x1cb42c582e71b9e 0x17bc3ec869d0d66 0x2274018800310ea) (w 0xc43a80ff0022 0x225a02ac0110062 0x12402a405993ce 0x21d404c889c8093)))) (q (q (q (w 0xc4001800f00ab 0x1a24073405b8022 0x3d440cd817b0d16 0x1f3446387d90d66) (w 0x442f587d7124e 0xc02d887506c2 0x220400880490062 0x3614060808c8063)) (q (w 0xc0c5d040498e2e 0x5a02dcf210546 0x63c14f40178b22 0x11941f58bee80bb) (w 0x19e2838469125a 0x1ae36a818d1511 0x102037c5d10021 0x230c77382e305b6))) (q (q (w 0x1acc38b8243137e 0x442f787d90d3a 0x215a020c5910a8e 0x2084081804101ea) (w 0x1acc019880b00de 0xc44f85ef0fb2 0x173c78740418022 0x5458b831910ce)) (q (w 0x361416d80bf0a0e 0x1f3401888c31dce 0x1f3c49186b30e2e 0x17bc3ec869d1eea) (w 0x560088003113e 0x1f3c78c83ad10cd 0xaaa038c0110bde 0x11a4208876d12c2)))))) (q (q (q (q (q (w 0x12fc3da85a680eb 0x102421385510756 0x219c7878341022a 0x3dd400a885700ea) (w 0x147c020888b0256 0x248c3ec869d1126 0x20842f787cf117a 0x44018889d00de)) (q (w 0x222c00b8866802b 0x164c42b8071075a 0x224c018801505ce 0x44001889f0bde) (w 0xd0c0a58ad6802b 0x17742bd8466802f 0xc0c67b805b0a2a 0x151c28384d900c6))) (q (q (w 0xb9c03f404181ea 0x215c020889d0c0e 0x193400b888b0092 0x2fc03388670dae) (w 0xcc0718f7b1016 0x1f6434e86b30e5a 0x23d43e788d11246 0x17bc3eb87470f9a)) (q (w 0x227c037882100be 0x5412880110006 0x224c00880310bd2 0x12f479b88e8802b) (w 0x146dc8779017e 0x153c32b8ecb113e 0x22c445812b01d6 0x175c1238143032a)))) (q (q (q (w 0x215c2cf83ab0482 0x198c0fe826504d2 0x1acc39688930572 0x234445e87d90d3a) (w 0x1f3447a88c70f9e 0x2274173806f0bde 0x56c28f80111306 0x4400a88750062)) (q (w 0x5e7288010800b 0x1694061806b0f65 0x7f407180350756 0x1f3c7aa86631ef6) (w 0x1f6434e86e50d66 0x5c02f80110bde 0x21d44c1889d000a 0x22ea002c011002a))) (q (q (w 0x109c1af839f1656 0x219c1c3838b0846 0x32ec4968f790032 0xb6c5dc8e731582) (w 0x230c1898a0f05c6 0x1c5c28f8243196e 0x23d43e789230d3a 0x227c3eb87470f9a)) (q (w 0x202c03788210006 0x1acc01888750066 0x4400285eb0fb2 0xf45078e72802b) (w 0x5442b81410a0e 0x1acc2b580331016 0x1bc41085eb0fb2 0x44002803110ea))))) (q (q (q (q (w 0x11a403d8866802f 0x126c283813d0a72 0x19e430382e71662 0x1bc4108017113a) (w 0x17a443a8003113e 0x442f587cf0062 0x252c10a8d26802f 0x3c741d382f1163e)) (q (w 0xd844c688c7079e 0x1f6434e801103aa 0x17ac3e687cf11a2 0x236402640198022) (w 0x34d425e8ead0eee 0x358c3af89b50756 0xb9c42b83270a1a 0x6444f80cd00de))) (q (q (w 0x260c0ad8361113a 0x2344018851f002e 0x1f344c688c70f9e 0x142f587d70e8e) (w 0x11c7d740178022 0x2fc26c80f51116 0x38c410880b006a 0x1bc44f80331ef6)) (q (w 0x21d412888570006 0xc42f48983002a 0x1f6434e86b30ad6 0x142f587cd11ea) (w 0x5600b805f0022 0x9043428921113d 0x9941d58611017e 0x7f4071803514c6)))) (q (q (q (w 0x1acc3e78f7b03aa 0x17c3e688f50d3a 0x1f641e3885705ce 0x227412880110bd6) (w 0x17a40028017002a 0x2fa421d40058022 0x326c2de40118eda 0x3de454c40158f7a)) (q (w 0x66317885a802f 0x2eec64c8e850dfd 0x8c43a40318962 0xd64c48c408047) (w 0xf641380031031 0x2db2020c00f10d9 0x23642944047895e 0x168460a404989da))) (q (q (w 0x1244a5404d874a 0xf2c1e68adc8093 0x12d4251803e80b7 0x19e1e88b2a80c7) (w 0x1d1c3e688f507cd 0xea42f9406b8fae 0x1322037c3130302 0x1eea038c0310252)) (q (w 0x49c3a38e3d0a26 0x1f343eb8311118e 0x23ac1b085eb1da2 0x64c66d40758192) (w 0xb6415b83311846 0x1cb4112830505a6 0x3c4203dc5f30fb2 0x17a428f807f8cfa))))))))) (q (q (q (q (q (q (q (q (w 0xbd440d4081800a 0x2082046c0050cfa 0x204046809382e2 0x1400185e900a2) (w 0x20644e80990046 0xb4c12e80af0019 0x1411d822501ba 0x20602a808110ae)) (q (w 0x3d9c0948f470fbd 0x39843eb89270062 0x1fc2f987d90e5a 0x1428f80030bd2) (w 0x20444e80990046 0xacc195881a8007 0x1413f85e900a2 0x14028809300ff))) (q (q (w 0x2060018081113a 0x20442b80111101 0x264011889d0006 0x185a001c055113a) (w 0x1052008c0050cbe 0x11ac008400b8016 0xd4a040c89b00ab 0xc040408d816e)) (q (w 0x13e004804e8103 0x1c2049c0ad1c51 0x27404b8bbb0962 0x23d4579872b0f22) (w 0x1abc35886b3131a 0xc44d40718d52 0x1c603880e68007 0x17c410889f1126)))) (q (q (q (w 0x11ac0278411052e 0x2202027c0050012 0x2274001804f0126 0x64c15b404f8102) (w 0x8ec18282d30d02 0x142ca865f02ca 0x29a411185588103 0x1a02049c00509c6)) (q (w 0xc140d88279043a 0x165432f81650476 0x1e1400b4095800a 0x37ec06488c71182) (w 0x13bc470836110ae 0x25444088211126 0x197c2ca832b06ee 0x24c02788750012))) (q (q (w 0x5e002889d0006 0x2a4c19580711041 0x1402f83d510ae 0x5aa04ac0091126) (w 0x97468281a1063a 0xf54428823b1526 0x2400b809510fe 0xc049804f10ea)) (q (w 0x227a00bc005113a 0xf5432f859512fa 0xe3442b4093800a 0x227400b8093113e) (w 0x14001804f10ea 0x1432f8116802f 0x2400b8892809f 0xa042b140038006))))) (q (q (q (q (w 0x22c4828564802f 0x594001861f0b22 0x232c2194093800a 0x46c7d2868c812f) (w 0x1cb418989871c9a 0x23d43e788d10fb2 0xc30385ef0f9a 0x17bc3e688f51e2e)) (q (w 0x62c44080030c0e 0x26634f80231102 0x208204ec63f0019 0x8c43a817100a2) (w 0x232050c099000a 0xd8c109408d800a 0x2f14726828d0492 0x74c1898d691b06))) (q (q (w 0x1c5c39680c90c0e 0x23d43e788d10fb2 0x272051c5ef0f9a 0x365c2d983d903f6) (w 0x59c04982910772 0x224c2a385910116 0x28c40580cd027e 0x147c0b2861f19c2)) (q (w 0x1f6435987cd0192 0xc2f787d70e8e 0x22e04c80a1000a 0x263c1988f511dd1) (w 0x23d439587910d0a 0x4c35486b10d66 0x22c44d40938c0e 0x12ec521408b97f6)))) (q (q (q (w 0x17c04980e68133 0x197452840938626 0x315c1e884bb08f2 0xc4c24486df1ed2) (w 0x276303818105da 0x274a045c08b1135 0x11c24f86d902a2 0xe84293819b1e7a)) (q (w 0x1f3c46884ef1c0e 0x1f5c49387cd11ea 0x22c42b40a18c0e 0x73c5ba803a8117) (w 0x140c982250396 0x2fec002807a8077 0x3203dc89b0116 0xe5c03e8d7500ca))) (q (q (w 0xaa401b896280cb 0xde002841107ba 0x24c01b8c97103d 0x206a03ec3130c0e) (w 0x1f443f809d006e 0x1c440a407d80be 0x2154428805f006e 0x154004854b00fa)) (q (w 0xc03d846b011a 0x1ec235808d00ca 0xdc4e78c4880ab 0x2444f81af0a32) (w 0x19430f846b0822 0xc235808d00aa 0xd346d3403780f6 0x4403d40558ac6)))))) (q (q (q (q (q (w 0xde01b887480cb 0x187c20f828f00a9 0x26da02ac0050006 0x2d34358801f0e56) (w 0x32402a80b501c2 0xdc00480030c3e 0x1940b283d705b2 0x1403d865f0b2a)) (q (w 0xf54449401f90ae 0xf5400f40558012 0x1ec0048893006e 0x31540a38f46803f) (w 0x1bfc1c88d130526 0x5ec01588c10b72 0x17c2778f050026 0x215a009c60706c2))) (q (q (w 0x20403d401f803e 0xde160800c8057 0x14549823b0015 0x8ec12e802b10ea) (w 0x1400f807b1526 0xda032c07b14da 0x8ec193892101a2 0x227c01bc0051526)) (q (w 0xc00488930026 0x194015823b04ba 0x1403d801f1526 0x8ec235800a80e3) (w 0x252a005c0051526 0x23641ce83f71e52 0x1a1453a83871856 0x23d4388872b1e3a)))) (q (q (q (w 0x1abc35888c7131a 0x188c44f80e70d52 0x224c4408b4100be 0x19403ec0050012) (w 0x2a4c11d825d0016 0xac001807b00e2 0x290a001c005003e 0xc46e1400b82b2)) (q (w 0x1e1c19d8a30803f 0x12b46e1801f0dfe 0x5a00fc3131766 0x59434d81f90402) (w 0x30a475c4017800a 0x14cc15e8c470302 0xc4c5098331189e 0xc433402b8f82))) (q (q (w 0x2a2437c844e80cb 0x1c7c5138c9b1932 0x140f384ab0952 0x1ee37c823480e3) (w 0x20629584f10a99 0x240c06280711952 0x308c1988bb915de 0x1c5c39683131426)) (q (w 0x1f3c49187d90d66 0x1f5c49387cd11ea 0x3c44f80718bde 0x227a045c00300ca) (w 0x28cc60281910056 0x1acc47a89270116 0x1f343eb872d0e2e 0xc00785ef0fb2))))) (q (q (q (q (w 0x2ef47ff408b90ae 0x23444f58136811b 0xfcc80a40939246 0x2f8c6b48bf30d1a) (w 0x1c3c3c387f31426 0x2ecc27880930e4e 0xc4c16f82eb1762 0x1430381650dbe)) (q (w 0x23d4395802a8127 0x326435486b11196 0x149c7d38f3f011a 0x22e045889a8057) (w 0x27607085fb1355 0xb6403cc0790421 0x3ddc46685328147 0x2962548c430dfe))) (q (q (w 0x249c046cf3f0119 0x29e394872b0d5a 0x20c05380a30661 0x16540278ac90626) (w 0x1400181650cbe 0x1c7c38b8e428147 0xac00f83310f22 0x8ac11780a5014e)) (q (w 0xc4c62b8bb30106 0x7e002818100be 0x7c44f851906a1 0x227400488930146) (w 0xc433843710ea 0x26c355401f800a 0x12c015c0e715b6 0x26e0bc8187039e)))) (q (q (q (w 0x28e04e80c50055 0x119c17f8b79077d 0x1a6c00b8219046e 0x202c05f804b08fe) (w 0x26c56c809d0146 0x180c44f84710a32 0x59432f85950126 0x12ac00488930a3e)) (q (w 0x215c00f800310ce 0x224c05480050116 0x215c00f84ab0012 0x5e00188670116) (w 0x7e002800300f1 0x7d2025c5190af9 0x140fb4079800a 0x24e00281688117))) (q (q (w 0x81204dc00503fd 0x14108409d800a 0x29600280b48147 0x88a054c005015d) (w 0x1405b40ab800a 0x2be002823a815b 0x94a059c00502dd 0x1412d40b5800a)) (q (w 0x2ee002825e816f 0x682060c00504d5 0x1413640c7800a 0x346002826e819f) (w 0x9ca06bc00504e1 0x140e040d9800a 0x386002827481bf 0x9e2071c00504ed))))))) (q (q (q (q (q (q (w 0x1413e40eb800a 0x3be00282a881db 0xac2078c0050611 0x1415f40f3800a) (w 0x3de002811e81eb 0xb0207dc0050569 0x1408640ff800a 0x40e00282c28203)) (q (w 0xb42083c005059d 0x1416a410d800a 0x44e00282fc821f 0xdc208ac0050601) (w 0x141c64117800a 0x47600281708233 0x55a08fc0050729 0x140134121800a))) (q (q (w 0x48e00283b4804f 0xf12093c005076d 0x1415b412b800a 0x4be002831a825b) (w 0x2a4a098c0050655 0x140164133800a 0x4de00282cc805b 0x197a09cc0050521)) (q (w 0x140b2413b800a 0x5060028162827f 0x5720a2c0050449 0x141824147800a) (w 0x53600282d28297 0x18ca0a7c00504b1 0x140584151800a 0x1600280dc8163)))) (q (q (q (w 0x25a037c06f1105 0x163c29640978302 0x234477782930f8e 0x17b43e688f50f9e) (w 0x175c124854481bb 0x14cc1974153850e 0xfc3fc872d0e2e 0x16dc37f83910526)) (q (w 0x128c18981810b72 0x5c4404155896a 0x183423c865282af 0x15b46a686fc82b3) (w 0x173c604415d8b6e 0x57432886550b9a 0x18c005415d82b2 0x1f3449188d111ea))) (q (q (w 0xc43385ef0f9e 0x1ec2005c313002e 0x18e2d280e90d6a 0x1bbc308874d071d) (w 0xb120afce4d0c4a 0xb7c305828900c6 0x23c02240638492 0x315c54f822f018a)) (q (w 0x39ba022c05f0626 0x1c5c31e8e4d00c6 0x1dac0c287250fc6 0x196c5e287710ed2) (w 0x181c18983611ca6 0x13cc2bc84070192 0x12d459540639e12 0x54a047c17f19f2))))) (q (q (q (q (w 0x1f540d98bf303ca 0x1b9438b8b3d011e 0x23d43e789230fb2 0x17bc02f806b0f9a) (w 0x1b8c1af815280d7 0x2b940c087cf1246 0x7943e6898d0e2e 0x1b9463a805f1d92)) (q (w 0x4e2047c5ef0fb2 0x48c04e8fe50bc6 0x48e05a813f0006 0x1784731836f1c19) (w 0x48c09b89c90bb6 0x2c44e80b5141e 0x4f4283813f0882 0x1ae2005c1570006))) (q (q (w 0x71c0e2813700ee 0x24f40338d688247 0xe6c2d48e630c0a 0x33e2033c0b5002e) (w 0x9044df818702ba 0x248c38b80510626 0x1f3447a898d0f9e 0x17bc3ec87d70e8e)) (q (w 0x27409180788273 0x19c1cc83c30272 0x5c44e80b5141e 0x248c359813f0882) (w 0x4f43e688f50f9e 0xc43385ef0fb2 0x144410800b02ae 0x12d45f2815e80cf)))) (q (q (q (w 0x1a147268e8101ba 0x19c3038d27167a 0x1f3439688d111ea 0x152c2f787d90f9e) (w 0x15ac1898441002e 0x42033c00310ce 0x19c04ec89b08da 0x50c00f406782ae)) (q (w 0x208437280b518ea 0xacc2cd87d9113a 0x17a42f7808f00a2 0x15ac00188670626) (w 0x11941ad8096811f 0x2a7c07380bf0d52 0x226c23680978302 0x19c02f8507011e))) (q (q (w 0x732033c31302ae 0x261c07382e91206 0x164400588210662 0x1c5c5dc86b30e5a) (w 0x2444d85ef0fb2 0x2e18980671126 0x8a45b1896500ed 0x50c0598ef5001a)) (q (w 0x35e200fc547003e 0x28c03c81370bca 0x398c2ee8d7880ef 0x1dc059855b001a) (w 0x2d4077813d003e 0x14444e8821141e 0x141c00582b300d6 0x226c2f787d90dca)))))) (q (q (q (q (q (w 0xc4c03388930012 0xc4338157002e 0xc2c04b400b8882 0x4407e889300be) (w 0x19d4282800908da 0x2c011889f1136 0x18a005c1570882 0x226c00488930a96)) (q (w 0xc433843702b6 0x19d41ea804e802f 0x244498017113e 0x2c43a815b1136) (w 0x2e001815710ce 0x1ee41c884a31cd1 0x344c5738e3c802f 0x28d478e401f8d22))) (q (q (w 0xcec00f8391002e 0x941b489a70686 0x5e02f84070c0e 0x42005c00b10ad) (w 0x3a62008c00308e2 0x3a46c1401f8276 0x92416f83170d7a 0x21a2012c94b0722)) (q (w 0x3c43d40418082 0x1cb44a1404f90ee 0x17bc61187d9017e 0x5140a582d9015e) (w 0x3ac44e40638016 0x226c2ca8681031e 0x51409f80af00c6 0x382033c00b0296)))) (q (q (q (w 0x2bc44d859507c6 0x18c033861f028a 0x1ae031809d0016 0x1ac03180111135) (w 0x18e031889a8023 0x21d444f81371f8d 0x18c2ca8e050076 0x19c032806b0022)) (q (w 0x5140a6814b027e 0x226c5fd80118016 0x2de408389888077 0x3b40d1800b0006) (w 0x36c06380cf024e 0xec0998011004e 0xf6a001c8750016 0x23d42778e230942))) (q (q (w 0x442a5801680c7 0x3c44d4017886e 0x9c00b889280cf 0x5e00180650016) (w 0x1c06f810d05c1 0x5c44f8037064e 0xec09980650036 0x2c01380af0006)) (q (w 0x79c0f640038022 0x23d41988bb917e6 0x1f643e6872d0e2e 0xc4c07b89870bde) (w 0x115c7a3400b8006 0x46c3468987062a 0x3d44615871b1852 0x23443ec872d0c0e))))) (q (q (q (q (w 0x249c3e688f50f9e 0x215a008c5ef0fae 0x45ee400b8016 0x73456081ef01ca) (w 0x1acc5dc8bf30252 0xb7450981e70e2e 0x1c52000c3130662 0xc40948bf30c1e)) (q (w 0xcc450980010f22 0x2c44d40018626 0x221403f81ec8017 0x79c38b89031772) (w 0x1cb418989870662 0x5e43085ef0fb2 0x305c2a1855503d9 0x349c37783d10d1e))) (q (q (w 0x31400b8c2b0d2e 0xcc4611890303ce 0x1f3c45e872d130e 0xc4c5dc87cd11ea) (w 0x21f42f787d90e2e 0x2c42888830006 0x47c080800c8017 0x1409680ce802f)) (q (w 0xc06d80f7028a 0x21ac048812e8037 0x51c0a782d90146 0x1cb4084830b0662) (w 0x143ec80ed0542 0x6c07b85ef028a 0x6e00180af01b6 0x9e05681410115)))) (q (q (q (w 0x2fa400680a9019d 0xc60a28005004e 0x2bc00d886901ee 0x5a00dc0030016) (w 0xa940c7819301d6 0x514057814f1312 0x5c0088878802f 0x3dc0a280271a0a)) (q (w 0x6c42f887710e2 0x46001800b015e 0x2fec00dc0af0061 0x44430888310de) (w 0x300401f400b8016 0x32c2008c92318ce 0x1bf43bf8bd30e76 0x24f46b483d109ee))) (q (q (w 0xc4c24d81590ac2 0x215a018c341117a 0xde00180f700e2 0x284c272890303d9) (w 0x1f6438b8bb90e5a 0x109a01dc5ef0626 0x2d401d806f0062 0xd04008881b110a)) (q (w 0x2144189847700a2 0x248c20e803710fa 0x23d43eb87470f9e 0xc00585ef0f9a) (w 0xcd404380e48063 0x2f8439286a90a52 0x2faa01bc31311c6 0xe444a58f7717be)))))))) (q (q (q (q (q (w 0x79c3038ffd1856 0xc4c0538331066a 0xc6018889a80a3 0xa8400680931311) (w 0x51405780db01de 0x2042934065800a 0xa844c4814f0b96 0x248c49380db00ca)) (q (w 0x1f643e787d70d66 0x107407b85ef028a 0xc018800b015e 0x45c068800c80d7) (w 0x1ae035888080df 0x1ea03bc0af1055 0xccc3428c99010a 0x27fc39387f30746))) (q (q (w 0x181c17681d703ba 0x78c0a788951142 0xa840938989032a 0x12b403b8bc301b6) (w 0x3dc0a280651046 0xc4057806b1106 0x2272018c0030016 0x3dc038406b998a)) (q (w 0xc443b800b10de 0x341408840718006 0x53c068806f1312 0x10c40c806b028a) (w 0x249c038884f01ee 0x1f3c3eb86b31246 0x21c443785ef0fb2 0xc005803110ee)))) (q (q (q (w 0xc60a080a28017 0x2b40184043801a 0x4dc0214031801a 0xc608f80308087) (w 0x1ae65587a11ea1 0x1be2d088d51ea1 0x36406781411625 0x1c609d8005026e)) (q (w 0x28c435587870119 0x3fc09b809a80ef 0x288c469830b05b2 0x31a03dc0af0c0e) (w 0x37c0a38d051312 0x2eec29f407f8182 0x2634388879f0f0e 0x1d6c3b0892307e2))) (q (q (w 0x3702040cd37159e 0x31c09382c71b96 0x36c03f8da90bce 0x37bc34184e7080a) (w 0x218c429881d015e 0x4ec00485490c92 0x1d7203fc0030c0e 0x149c40b87870682)) (q (w 0x78c11a40859bde 0x23d44c483330d0a 0x31c05e86f90e5a 0x32641fa87ed0fc6) (w 0x1bc30d8b7101b6 0xf9442688170596 0x4ec30380850bd2 0x1e74663812080df))))) (q (q (q (w 0xa4c5b887e9090e 0x13ac64d83910d96 0x1fcc342408789e2 0xd042a1875d010e) (w 0x2e045458b70810f 0x2140378ffd010e 0x181c2e5800900fe 0xa8c0c9812c80df)) (q (w 0xc445407f819e 0x2ec42788050810b 0x21443384ab1766 0x215c028c89d0626) (w 0x21d409d80711576 0x144037889c810f 0x21d4043813b1576 0x14600586490cf6))) (q (w 0x1ea438d83830049 0x1fd438b88d113b6 0x12d401f87f90fe6 0xc4c1a085430946) (w 0x1fc6070c82 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,115464222261414742978789405),(1,229),(2,118209782013992),(4,2040039),(5,136354475270230),(7,17114497145),(8,8458710629300767511015275096612926),(9,4686036001307006525481),(10,980563968215816864764659351628),(11,1139527815995244584),(12,963870384137904182),(13,118211795673128),(15,1139547610023649320),(17,8456708182),(18,567642498185137554424276332338267392671772),(19,959367887646138408),(20,1148519072331235368),(21,436899747094134790),(22,990910679573004421),(23,886403153092134333725998243916),(24,959370087072055336),(25,2293777),(26,968374537145385126),(27,4685909895566818721809),(29,69827108986920),(30,702630819223224348),(31,21104029989332172953078280706526208028),(32,136353669955668),(33,6936804520367689351208),(34,314474552304933305401615917094),(35,1837537373954220110),(36,487342842399437545394696210122511695069228),(37,77078356174453373868343452),(38,114861087508187283341484109),(39,1117010369560166486),(40,9298167889291643633704),(42,136895036579881),(43,1333121018059104261),(44,1035945570361876582),(45,14093884498194371043396),(46,7010591510958326538280),(48,1022637608167403186440106442806),(49,1022644862607760086151974977565),(50,118209782194216),(51,17114792148),(52,871547267936407505181686218780),(53,563005485335978061),(54,4686022490508124471375),(56,1121514516997447720),(57,9335174021314206433437),(58,4649124498761077940279),(59,38386973855492676147249207),(60,103366442500260),(61,5050775608557872052538336653066332),(62,616558824954605962418608332841),(63,7859141738348965707816),(64,314474250479378839407344255005),(65,572013784035090494),(66,100),(68,76473745605127276378914857),(69,101167016476820),(74,76473745528510548785422377),(76,14020097521898660405277),(77,103366442500244),(79,3375126),(80,113945944534676807516340264),(81,103366442385556),(82,14295474325),(83,11843381705806227030071),(85,12685090965),(86,14295408773),(87,1499315),(88,9408771823880813912197),(90,16980091037),(91,1153060609606779037),(92,6789226075723526103080),(93,103366442541220),(96,136901815623844),(99,136901949841558),(101,828762948696899750),(102,124833692506833000094949431),(103,101167351906452),(105,1445725305884303389),(107,12685000861),(112,140754200363191),(113,101167016550548),(117,16980091054),(118,101167352111254),(120,1148555906038071444),(121,125358822826131),(122,2324532975707915386898),(123,125350835830825),(125,959367887646474397),(128,103366442500229),(129,140202162454711),(130,21103969139626272919885149391475294252),(133,14362312789),(135,1121513417485877405),(137,9335183005970855198870),(138,103366442328211),(139,139100570230931),(140,140204713124023),(142,123709488275613),(146,68727597604893),(149,136904768684215),(150,14295408774),(152,139102516609181),(153,16711622839),(154,9408879910273146044456),(155,10537312390),(157,16711622696),(160,11074052136),(162,12416639016),(163,11611185192),(164,13909308957866978517030),(167,139100503253032),(168,9408960974515474677800),(170,21104030009139818044554172419499548713),(173,8120885333),(185,113945944534679557234941974),(186,1026915284114505769),(187,125358352932996),(189,563003285842878534),(196,15237474529527617470473),(199,100617059360808),(201,100616522227752),(202,127005875298344),(203,68727597277225),(209,1035923583015108649),(213,255045270354460631542750691368),(215,1148544363515281623),(219,1022608294705032899583736995880),(228,472950223541218124266982146088),(244,68723436609558),(305,139104865656919),(329,224858516987950),(332,562996687229132808),(333,2576175535202539494375867891916808),(399,140200551833772),(406,1860040528415645746),(419,107606942186589563183054925),(430,53332153065480),(439,999917328870793351),(456,224306412503116),(464,114860939934234693262360653),(470,123709488275639),(490,56630687752233),(498,116556286443604),(513,1148557009912176828),(530,2576175538225296837350347172691997),(534,314474553374925517673969582102),(535,21104030009139818044563183467112267805),(536,314474553374925536367747776541),(539,8322211925),(549,55617339782627599774916695),(556,1126024165952250003),(558,32988100476945),(570,1139547059529613432),(578,4685968447310246895654),(621,63477776521384771730938018378058940460),(669,77380587534781988810170556),(686,8597155632980245651604),(704,117110270566547),(716,128108541542441),(741,1135023664799686749),(748,1878068121400131634),(775,1932114065640316957),(795,186922815889437),(796,69825498636373),(800,4686022490508392587311),(801,4685909891718863839254),(811,14094753694022233456687),(812,3542202753600629358668),(818,14906410433265453727761),(820,3732416506927285264219139593281559),(833,572025877857714205),(834,1720444885033345071),(835,572008835561480233),(836,1788117075467362313),(837,217709342736460),(838,945824577910070084203733909520),(841,113945907641191959571914806),(847,8120885303),(856,3514649),(857,3547417),(879,572025878327296055),(882,3547433),(893,3350833),(895,222657145061452),(904,3481929),(907,3547447),(909,1711436586065633325),(912,2031657),(918,3547457),(931,3514697),(942,1878069770600489028),(947,1720444885033271343),(949,3449175),(958,1148554809748234455),(969,38388006882169101574660118),(980,3449191),(997,1139547610023633044),(1092,8486529149602854527017),(1115,1720444885033271358),(1118,3416421),(1123,3383639),(1125,3383607),(1128,3416445),(1131,4612235513113774637133),(1137,1860056471401062422),(1138,12655038443398636167190),(1141,53332153065494),(1146,3383679),(1157,1144039658134085701),(1165,2941271),(1168,1148519072331612310),(1169,3416405),(1171,3514721),(1189,3320765255823988736044),(1196,1121523864994226360),(1222,3383655),(1223,1720444883154198590),(1226,139103053660317),(1229,8043753310768959438996),(1253,18790817814),(1255,9187478466036428349572),(1277,1022615853111144877463259627542),(1289,175930383720496),(1298,63478284034711521827191134588122882070),(1304,229254349103172),(1320,563017030878871612),(1332,1139547610023633080),(1340,186923755470933),(1348,218254266122244),(1355,1540300897656692758),(1358,38388006886672702141603886),(1364,463924094107770948),(1373,1153058408234655928),(1376,217707194990636),(1379,141304358969468),(1419,1013431976379195542),(1427,1265570875697807428),(1429,102762236869994881389019212),(1436,1612398074918617126),(1438,572025880273731646),(1440,14362140743),(1458,4686035996356855169072),(1459,828762948696850495),(1468,116558702747783),(1471,1720444885033402430),(1490,38387453520386983515840553),(1497,572010485097603134),(1506,15237402456538739040278),(1510,38085775467805539186163720),(1520,13023973324872827199510),(1521,1585335794821406800),(1528,4575283473772683313201),(1533,991273),(1534,167681563672652),(1536,1878069770868924493),(1537,1612464595372122159),(1539,45641598832965411201015816),(1547,4095636594410358423596),(1549,6493961058811382956168),(1551,210015244501051),(1557,175930384293947),(1559,572025878663061559),(1569,1837521980522930254),(1572,623989487689483388551901184148),(1578,572024229194088508),(1582,572024230267813943),(1585,563017030408970281),(1587,1531292599561445461),(1592,572010484828921904),(1597,8412688192243149996164),(1599,8322490455),(1631,886403153092134329877170602060),(1662,3375225),(1665,100615448576132),(1666,12282159236),(1677,188022797295635),(1683,572025880273862718),(1686,140202699579596),(1737,3506297),(1743,1788082989532782610),(1744,470472832268456805746699124823),(1745,8302034751047790600349),(1751,1612349146650828807),(1771,1153058409375604949),(1783,563017030140936221),(1784,991240),(1785,828762948495523990),(1793,1148554809278390456),(1794,1148554809748234424),(1804,463918595073040425),(1807,1585336894333091927),(1809,15238595941778422685775),(1816,1126026365982359730),(1827,1148554809278374072),(1828,454911396824932393),(1830,14020966716627682312237),(1840,175930383654953),(1845,1720444884026613847),(1847,38386900045993434027507756),(1851,193520556818509),(1852,1121520016703504567),(1856,126452360929359),(1860,9408979025202096079020),(1876,108202661326193491427246103),(1891,945824577910272770929064509484),(1904,15237582618667923464254),(1910,1477237308465381417),(1918,572017632325853239),(1922,4686036005155699957847),(1924,572025878461734967),(1950,14093884498192760496175),(1954,1139536064413335652),(1962,153937466695687),(1971,175924880678941),(1972,572008833749540902),(1979,27449819191),(2010,463926292795531319),(2015,968375087236694163),(2016,702631369247465554),(2022,463926292795531286),(2045,210564999929897),(2046,563005485268770893)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2753263 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x1fcc50980330d19 0xbac51887270d56 0xd0430386df05be 0x1444404033807e) (w 0x183c3fb8000807f 0x4ec098882101a6 0x21d400d800b10ae 0x2c9c7bb4001807e)) (q (w 0x1dc1a08c4317e2 0x20c5d980a71426 0xc4c2a188670682 0xfc00080850c3e) (w 0x2c43a807110ae 0x6e00580091126 0x219c41083410101 0x21430f80091126))) (q (q (w 0x6c005803f0002 0x600180f71102 0x2e0768b790345 0x10ba000c0011101) (w 0x1b7c2428f690b42 0xc4c30382ed14a2 0xf245fe401b8302 0x14a411a8e77152e)) (q (w 0x79c1078be111ca 0x3bf41898643006e 0x406484ef18e2 0x5140c78df2806f) (w 0x1460a2844a807f 0x14402c81b719f9 0x13bc2208019028a 0x64c075803080a3)))) (q (q (q (w 0x11d2018c145031e 0x34140008441002e 0x11d40a280af004e 0x228442c80010882) (w 0x5e000803700a2 0xdc00080a10bdd 0x27a00bc89b002e 0x14606484ef11c6)) (q (w 0x53c06540598002 0x227442b80af0062 0x219c00b80590276 0xc600084410216) (w 0x1f8c5b2871b0469 0xe4477086fb0526 0x5ec18585b907ea 0x3c140d5806b00da))) (q (q (w 0x150c0578b411b42 0x1104445889310ae 0x4ec004800109de 0xdc0188607002e) (w 0x18e442640178006 0xc31c88628063 0x15b40a480f4806f 0x263c735832d088a)) (q (w 0x23d446384ef081a 0x1a2a02cc5430f9a 0x2a22036ce771b3e 0x16400a8c1700ae) (w 0x1b400ac60d1cd6 0x307c7118e1f1cee 0x249c7308f551a36 0x1acc37288c711ea))))) (q (q (q (q (w 0x1f643e687d70e5a 0x13bc450888f0bde 0x402882630006 0x39840314051802e) (w 0x5403440579ece 0x387c7308e231cee 0x15c34f8f551a36 0x231c47a8927183e)) (q (w 0x1f5c39686b30dca 0x21a42f687d90f9a 0x10dc028889d1e8a 0x400b84ef0882) (w 0x65c26d40158006 0xe843e688f51e7a 0x234430387d7124e 0x427785ef0f9e))) (q (q (w 0x15e7fd876680a3 0xb7c14980470209 0x17c009829b06ba 0x1444468c6300ae) (w 0xc000860709de 0x1a1a00ac015002e 0x1aa2023c00109de 0x3684073830b1dc2)) (q (w 0x216c057813300be 0x24277888f112e 0x402380950006 0x2152023c015002e) (w 0x207a028cc2f0026 0x181c2778def0026 0x306c009880880b3 0xc2c14f8217043e)))) (q (q (q (w 0x3154010801d08ba 0x33c16c8175017e 0x43c07d809b01c6 0x2bc0998059014a) (w 0x5c00084ef00a2 0x11c30380150012 0x42c43340138006 0x30ac024401d8882)) (q (w 0x1cb43b587a9124e 0x3b1c3fc87f50fee 0xf9440b807b093e 0x318c02b81330c72) (w 0xc46f7803711ae 0x17a400084ef185e 0x5c000801d0c0e 0x2162000c013002a))) (q (q (w 0x31fc44d40138032 0x5e06189ca802b 0x22da00cc0af00fd 0xa8c18581791d52) (w 0x4cc05780bf018e 0x220200ec8f5131a 0x340c01f40018002 0x2bc01380fb0b02)) (q (w 0x147c6008b2a8043 0x248c59e83d10002 0x2142f687cf1a4e 0xa0c59c40318626) (w 0x120405f85d908ca 0x1a140268025085a 0x139c28f85430862 0x22f438b8b3d07a2)))))) (q (q (q (q (q (w 0x349c3e688f5131a 0x23443ec872d1c9a 0xc4c30385ed0f9e 0xc44338469010a) (w 0x2fc58b40258002 0xc4433802502e6 0x42f68b3d09ce 0x38c2012c313010a)) (q (w 0x3547df8113032a 0x53c080800d0832 0xc0578145000a 0xd40c780ea800b) (w 0xc6057814f000a 0xd618a805b1295 0x21d4018803b10ad 0xd2018cbfb113a))) (q (q (w 0x4463383411802 0x215c1d68c2b10ce 0xc430380250e36 0x1cb443a80010a3e) (w 0x1f3c46889230fb2 0x2142f687cd11ea 0x19401988568023 0x2444980850a3e)) (q (w 0x227408e886701f2 0x226c283846d00e6 0x9643a80010022 0x227408e804510cd) (w 0x4283846d00e6 0x2444988570302 0xc4c5d28e8102aa 0x24449851f10ae)))) (q (q (q (w 0x227408e8867010a 0x226c283846d00e6 0x9443a80010022 0xc42cc812a8063) (w 0x226c2368009004a 0xc00088750022 0x129c7408658804b 0x1b7c62e8c550976)) (q (w 0x181c000851f0626 0x1a0c433403185da 0x215c73c83ad080a 0x400f889d0062) (w 0x4444d800910ea 0x22200fc0251042 0xc43a800908da 0x33c00582a28063))) (q (q (w 0x2bc09983ad01b6 0xc444e801b10ae 0x147c0128821003e 0x226c0048893010a) (w 0x2e43a80010022 0x3241898a2502e5 0x1f3447a87d90e2e 0x46042800b0bde)) (q (w 0x150c13f81891be1 0x21400585ef0f9a 0xa342b68b7e8037 0x7e46588f5178a) (w 0xcbc37c86650469 0x1c6c1a38a9d0dfe 0x1c943f1875b0f32 0x2142a18641003e))))) (q (q (q (q (w 0x101c30383130192 0x2c78484f309ea 0x9605c8136803f 0x5c54480531be1) (w 0x1f643598f551582 0x1cb47308c2b0bda 0x2344303871b0fb2 0x2c04285ed0f9e)) (q (w 0xc62d08098802f 0x3f34776801d0e7d 0xd0400584370a86 0x39bc0db401d810a) (w 0xbb401888930cae 0x30ac38d88210036 0x1cb446888f50042 0x1f643e787cd028a))) (q (q (w 0x5c00885ef10ae 0x219c00a8607010a 0x46005889b02b6 0x29a43e580ab0a75) (w 0x4008846f0cee 0x15400840158006 0x109462e40178016 0xbb40f48a510dbe)) (q (w 0x181c00880091126 0xc4c00580c9010a 0x368c27387928037 0x10fc016835702ee) (w 0x6c41084d3014a 0x32418980170276 0x5444e846f0016 0x5e00180110002)))) (q (q (q (w 0x9c00c80f31a05 0x4cc057800108de 0xc008801710ae 0x110428f807c8037) (w 0x400a889d0016 0x6c00b88570022 0x7c5a08e188003 0x4400488930882)) (q (w 0x2c0008867086e 0x2fc01280ce802b 0x224c042801d1f9a 0x215c09980af0012) (w 0x44338011002a 0x101c21b8fc10016 0x6005800110ce 0x1d4066400b8046))) (q (q (w 0x2c22080130023 0x17b43eb87470f9a 0x226a009c89b0002 0x443e640158016) (w 0x42f687d70e8e 0x4434985ec8023 0x400a80850026 0x3c422c40119136)) (q (w 0x51400c400d801a 0x2bc0a280271a0a 0xc9402e40138022 0x3200ac145015e) (w 0x444f400d825a 0xcc40c78b66802f 0x2bc00282d901d6 0x19401e4005828a))))))) (q (q (q (q (q (w 0x1cb400288a5024a 0x17bc0ad87d910f6 0x440098041001e 0x72405d40058002) (w 0xa7c01c831f028e 0x3ec00681930546 0x540a280af004e 0x4dc06b80a2801b)) (q (w 0x514081804e8027 0x152400888a3001a 0xc00080050ad6 0x228c0a280288033) (w 0x6e0008011000a 0x1c441b0834100c1 0x208c31b875b0ec2 0x6c00381410026))) (q (q (w 0x5400680410032 0x1444688a30a86 0x1524008827f028a 0x1600180010ad6) (w 0x226c42b869f0015 0x2264006800e800f 0x2e00180010a92 0x22c0e480390259)) (q (w 0x3c18f814700f2 0x654151829f002e 0x51405780050016 0x4d444a400b800e) (w 0x2bc0a2800b1146 0x160008005000e 0x31ec62480b11335 0x27ec04f40078aba)))) (q (q (q (w 0x2aec43a8b410192 0x224c44e8ac70c26 0x1a005c00910ae 0x11ac0d789590822) (w 0x5a003c0030012 0x219c002813b0016 0x2b428c89ce8017 0x1e28f861f000e)) (q (w 0x1a2c65f891b0d11 0x3240bd88eb179a 0x1ac00388751682 0x2444588930a86) (w 0x4ec00b80030002 0x1e42b800b000a 0x5c0038e471101 0x1e43380050276))) (q (q (w 0x34b403c85e506dd 0x100c0218995028e 0x2d408b80b71d12 0x1433886130276) (w 0x107444e804b0006 0x5c003810b0a3e 0xdfc015400b800a 0x1f0c2df8daf0ade)) (q (w 0x1e9c7bb8be31806 0x1d7439386ab0f0e 0xd0444985431552 0x215c00084ab010a) (w 0x1c00280090016 0x2244702887c8017 0x21d2007c0010006 0x224c4408e031f6a))))) (q (q (q (q (w 0x21409d8009002e 0x14003800b10ae 0x30408a8150800f 0x54002813b01ae) (w 0x34433400b800e 0x140048549002e 0x21d2006c003000e 0x1e9c293802f0206)) (q (w 0xd047fe8a310f0e 0x172c00480851126 0x3420e800b113a 0x1c00b81190276) (w 0xa62008c001000a 0x29e443a875b0312 0xd0470185430972 0x21444088931042))) (q (q (w 0x2c09d827f0012 0x1c00b8119113a 0x160068011000a 0xf5407b400797f6) (w 0x3da005c003000a 0x364c44d400d8882 0x224c4e580090d62 0x220407b800b0192)) (q (w 0x2482005c003000a 0x464449889d180e 0x1c44d80090266 0x2bc445889f01ee) (w 0x2204005805f10ae 0x1e00180050002 0x2433a85991bad 0x219c39080050006)))) (q (q (q (w 0x40028007113e 0x5a008c41d0017 0x12008c01100ce 0x364408003001a) (w 0x343be80090b31 0xc0028011002e 0x24444400d90ea 0x14001800d0022)) (q (w 0x2c002800d1c92 0x3f341b086688027 0x217448580af0266 0xc000800b000a) (w 0x214c099800e8017 0xc003851f0022 0x19d40708856801f 0x242cc800f0016))) (q (w 0x4c00680070022 0x17fa005c003000a 0x215433a81330b32 0x24009800b1132) (w 0xc00280070022 0x2 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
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
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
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
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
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
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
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
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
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
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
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
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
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
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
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
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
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
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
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
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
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
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h10 h12 h16 h28 h32 h33 h36 h44 h52 h56 h58 h59 h64 h79 h100 h120 h122 h123
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z4009 u56 56) u120 120)
  have u81 := (R (R Z4010 u56 56) u120 120)
  have u97 := (R (R Z4096 u56 56) u120 120)
  have u53 := (R (R Z4154 u56 56) u120 120)
  have u117 := (R (R Z4155 u56 56) u120 120)
  have good : Claims4 f s2753263 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3902,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u85 Z1109 85),(R (R Z2062 u100 100) u120 120),(R (R Z3101 u122 122) u123 123)⟩,⟨⟨(R u79 Z346 79),(R (R Z4137 u56 56) u120 120),(R u79 Z346 79),(R u79 Z346 79)⟩,Z1352,(R u37 Z2287 37),Z3317⟩,⟨Z700,Z1545,(R u79 Z2412 79),Z3563⟩,⟨Z945,(R u36 Z1831 36),Z2636,Z3755⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z3957 u56 56) u120 120),(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1168 85),(R (R (R Z2140 u10 10) u44 44) u58 58),Z3168⟩,⟨⟨(R u65 Z446 65),Z4165,(R u65 Z446 65),(R u65 Z446 65)⟩,(R Z1390 u123 123),Z2333,Z3372⟩,⟨(R u79 Z756 79),(R u79 Z1595 79),Z2437,Z3610⟩,⟨(R Z983 u81 81),(R u37 Z1908 37),Z2770,Z3782⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4041,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1235,Z2170,(R Z3206 u122 122)⟩,⟨(R u12 Z515 12),(R u21 Z1461 21),Z2354,Z3454⟩,⟨Z818,(R u36 Z1726 36),Z2488,Z3653⟩,⟨Z1027,Z1957,Z2849,Z3824⟩⟩,⟨⟨⟨Z173,Z4115,Z173,Z173⟩,(R (R Z1309 u10 10) u28 28),(R Z2219 u123 123),Z3251⟩,⟨(R (R (R (R u12 (R Z588 u10 10) 12) u16 16) u28 28) u44 44),Z1507,Z2375,Z3512⟩,⟨Z922,(R u36 Z1773 36),(R Z2588 u122 122),Z3712⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u101 Z1996 101),(R u121 Z2942 121),Z3872⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3911,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1129,(R u57 Z2070 57),(R u57 Z3111 57)⟩,⟨⟨Z400,Z4141,Z400,Z400⟩,(R (R Z1364 u28 28) u59 59),(R u101 Z2304 101),Z3321⟩,⟨Z712,(R Z1550 u96 96),Z2416,Z3569⟩,⟨(R Z957 u17 17),(R (R (R u36 Z1843 36) u44 44) u52 52),(R Z2644 u123 123),Z3760⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4017,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1182,Z2144,(R (R Z3181 u58 58) u64 64)⟩,⟨Z455,Z1422,Z2340,Z3432⟩,⟨(R u79 Z765 79),(R u79 Z1599 79),(R (R (R Z2460 u16 16) u44 44) u64 64),Z3616⟩,⟨Z990,(R u37 Z1912 37),Z2796,Z3787⟩⟩,⟨⟨⟨Z139,Z4048,Z139,Z139⟩,(R u57 Z1248 57),(R (R Z2194 u44 44) u59 59),Z3211⟩,⟨(R u12 Z522 12),(R u85 Z1481 85),Z2361,Z3489⟩,⟨Z896,Z1732,(R (R (R Z2537 u81 81) u97 97) u117 117),Z3660⟩,⟨Z1036,(R u37 Z1961 37),(R (R Z2855 u117 117) u120 120),Z3835⟩⟩,⟨⟨⟨Z284,Z4121,Z284,Z284⟩,(R (R (R Z1314 u10 10) u28 28) u58 58),Z2250,(R Z3259 u123 123)⟩,⟨(R (R Z640 u5 5) u15 15),(R u32 Z1514 32),Z2383,Z3519⟩,⟨Z926,Z1785,(R Z2593 u122 122),Z3718⟩,⟨(R u21 Z1079 21),Z2009,Z3052,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3943,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u21 Z1140 21),(R u121 Z2093 121),(R Z3129 u53 53)⟩,⟨⟨Z404,Z4147,Z404,Z404⟩,Z1369,(R u101 Z2316 101),Z3327⟩,⟨Z720,(R u32 Z1558 32),(R u79 Z2421 79),Z3575⟩,⟨Z969,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2677,Z3764⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4025,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u32 Z1196 32),Z2156,Z3187⟩,⟨Z502,(R (R Z1441 u76 76) u96 96),Z2344,Z3437⟩,⟨(R u79 Z772 79),(R (R u32 (R (R Z1629 u16 16) u28 28) 32) u64 64),Z2478,Z3632⟩,⟨(R (R Z1011 u28 28) u52 52),(R u101 Z1933 101),(R (R Z2802 u117 117) u120 120),Z3810⟩⟩,⟨⟨⟨(R u12 Z152 12),Z4056,(R u12 Z152 12),(R u12 Z152 12)⟩,(R u121 Z1268 121),Z2200,(R (R Z3233 u59 59) u64 64)⟩,⟨(R u79 Z550 79),(R u85 Z1488 85),Z2367,Z3498⟩,⟨Z900,Z1757,(R (R Z2562 u52 52) u58 58),Z3666⟩,⟨Z1040,(R u37 Z1972 37),(R u57 Z2925 57),Z3860⟩⟩,⟨⟨⟨Z293,Z4125,Z293,Z293⟩,Z1326,(R (R Z2271 u76 76) u100 100),Z3291⟩,⟨(R u79 Z647 79),Z1518,Z2390,Z3525⟩,⟨(R Z930 u81 81),Z1810,(R (R Z2616 u52 52) u59 59),Z3724⟩,⟨(R u21 Z1083 21),(R u36 Z2022 36),(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59),Z3881⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3951,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1157 85),(R u121 Z2106 121),(R u121 Z3143 121)⟩,⟨⟨(R Z429 u10 10),Z4153,(R Z429 u10 10),(R Z429 u10 10)⟩,Z1378,Z2325,Z3335⟩,⟨(R u79 Z752 79),Z1571,(R u79 Z2427 79),Z3591⟩,⟨Z979,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R (R Z2696 u100 100) u120 120),Z3775⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4033,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1220,(R Z2166 u122 122),Z3198⟩,⟨(R Z506 u76 76),(R u21 Z1449 21),Z2348,Z3446⟩,⟨(R u79 Z776 79),Z1712,Z2484,Z3645⟩,⟨Z1017,(R u101 Z1937 101),Z2824,Z3817⟩⟩,⟨⟨⟨(R u12 Z158 12),Z4062,(R u12 Z158 12),(R u12 Z158 12)⟩,(R u121 Z1280 121),Z2207,Z3240⟩,⟨(R u79 Z556 79),Z1500,Z2371,Z3506⟩,⟨(R Z906 u17 17),(R (R Z1762 u97 97) u100 100),Z2579,Z3689⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u101 Z1986 101),(R (R (R u57 Z2929 57) u58 58) u59 59),Z3864⟩⟩,⟨⟨⟨(R u79 Z334 79),Z4131,(R u79 Z334 79),(R u79 Z334 79)⟩,(R Z1338 u122 122),(R u37 Z2278 37),(R (R Z3312 u96 96) u120 120)⟩,⟨Z671,Z1533,(R Z2406 u15 15),Z3550⟩,⟨Z936,(R (R Z1814 u97 97) u100 100),Z2626,Z3746⟩,⟨(R u85 Z1104 85),Z2046,Z3097,Z3886⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3907,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u85 Z1111 85),(R (R Z2063 u100 100) u120 120),(R (R Z3102 u122 122) u123 123)⟩,⟨⟨(R Z349 u69 69),Z4138,(R Z349 u69 69),(R Z349 u69 69)⟩,Z1355,(R u37 Z2290 37),Z3318⟩,⟨Z701,Z1546,Z2413,Z3564⟩,⟨Z946,(R (R (R u36 Z1839 36) u44 44) u52 52),Z2639,Z3756⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3958,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1170 85),(R (R (R Z2141 u10 10) u44 44) u58 58),Z3178⟩,⟨⟨(R u65 Z447 65),Z4166,(R u65 Z447 65),(R u65 Z447 65)⟩,(R Z1391 u123 123),Z2335,Z3375⟩,⟨(R u79 Z759 79),(R u79 Z1596 79),(R (R Z2456 u44 44) u64 64),Z3613⟩,⟨(R Z985 u81 81),(R u37 Z1909 37),Z2771,Z3783⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4043,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u57 Z1239 57),Z2188,(R Z3207 u122 122)⟩,⟨(R u12 Z516 12),(R u21 Z1467 21),Z2356,Z3456⟩,⟨Z883,(R u36 Z1727 36),(R u57 Z2490 57),Z3654⟩,⟨Z1030,Z1958,Z2850,Z3825⟩⟩,⟨⟨⟨Z179,Z4116,Z179,Z179⟩,(R (R Z1310 u28 28) u58 58),(R Z2220 u123 123),Z3252⟩,⟨(R (R (R u12 (R Z589 u10 10) 12) u28 28) u44 44),(R u32 Z1511 32),Z2377,Z3514⟩,⟨Z923,(R u36 Z1774 36),(R Z2589 u122 122),Z3713⟩,⟨Z1076,(R u101 Z1997 101),(R u121 Z2943 121),Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z3914 u56 56) u120 120),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u21 Z1130 21),(R u57 Z2074 57),(R u57 Z3112 57)⟩,⟨⟨Z401,(R (R Z4144 u56 56) u120 120),Z401,Z401⟩,(R (R Z1365 u28 28) u59 59),(R u101 Z2307 101),Z3322⟩,⟨Z713,Z1553,(R u79 Z2417 79),Z3570⟩,⟨(R Z959 u17 17),(R (R (R u36 Z1844 36) u44 44) u52 52),(R Z2645 u123 123),Z3761⟩⟩,⟨⟨⟨Z87,Z4018,Z87,Z87⟩,(R u32 Z1187 32),Z2145,(R Z3183 u58 58)⟩,⟨Z491,Z1424,Z2341,Z3433⟩,⟨(R u79 Z766 79),(R Z1601 u96 96),(R (R (R Z2461 u16 16) u44 44) u64 64),Z3618⟩,⟨Z992,(R u37 Z1913 37),Z2797,Z3789⟩⟩,⟨⟨⟨Z141,Z4049,Z141,Z141⟩,(R u57 Z1251 57),(R (R Z2195 u44 44) u59 59),Z3227⟩,⟨Z528,(R u85 Z1482 85),Z2362,Z3491⟩,⟨Z897,(R Z1737 u33 33),Z2541,Z3661⟩,⟨Z1037,(R u37 Z1969 37),(R (R Z2856 u117 117) u120 120),Z3854⟩⟩,⟨⟨⟨Z285,Z4122,Z285,Z285⟩,Z1316,Z2252,(R Z3260 u123 123)⟩,⟨(R (R Z642 u5 5) u15 15),(R u32 Z1515 32),Z2385,Z3521⟩,⟨Z927,(R Z1791 u33 33),Z2594,Z3719⟩,⟨(R u21 Z1080 21),Z2011,(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),Z3878⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3944,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u21 Z1142 21),(R u121 Z2096 121),(R u121 Z3132 121)⟩,⟨⟨Z405,(R (R Z4150 u56 56) u120 120),Z405,Z405⟩,Z1372,(R u101 Z2317 101),Z3328⟩,⟨Z721,(R u32 Z1560 32),(R u79 Z2424 79),Z3577⟩,⟨Z970,(R u101 Z1889 101),Z2682,Z3769⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4026,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u32 Z1199 32),Z2158,Z3188⟩,⟨Z503,(R (R Z1445 u76 76) u96 96),Z2345,Z3439⟩,⟨(R u79 Z773 79),(R (R u32 (R Z1630 u16 16) 32) u64 64),Z2480,Z3635⟩,⟨(R (R Z1013 u28 28) u52 52),(R u101 Z1934 101),(R (R Z2803 u117 117) u120 120),Z3813⟩⟩,⟨⟨⟨(R u12 Z155 12),Z4057,(R u12 Z155 12),(R u12 Z155 12)⟩,(R u121 Z1271 121),Z2201,(R (R Z3234 u59 59) u64 64)⟩,⟨(R u79 Z551 79),(R u85 Z1490 85),Z2368,Z3500⟩,⟨Z901,Z1758,(R (R Z2563 u52 52) u58 58),Z3668⟩,⟨Z1041,(R u37 Z1974 37),(R u57 Z2926 57),Z3861⟩⟩,⟨⟨⟨(R Z298 u69 69),Z4126,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1328,(R (R Z2273 u76 76) u100 100),Z3293⟩,⟨(R u79 Z648 79),Z1519,Z2394,Z3545⟩,⟨(R Z931 u81 81),Z1811,(R (R Z2618 u52 52) u59 59),Z3742⟩,⟨(R u21 Z1085 21),Z2026,(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64),Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z3952,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1159 85),(R Z2112 u97 97),(R u121 Z3144 121)⟩,⟨⟨(R u65 Z434 65),(R (R Z4162 u56 56) u120 120),(R u65 Z434 65),(R u65 Z434 65)⟩,Z1381,Z2329,Z3337⟩,⟨(R u79 Z753 79),(R Z1579 u15 15),(R u79 Z2428 79),Z3593⟩,⟨Z980,Z1905,(R (R Z2698 u100 100) u120 120),Z3776⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4034,(R u65 Z117 65),(R u65 Z117 65)⟩,(R (R Z1230 u96 96) u120 120),(R Z2167 u122 122),Z3199⟩,⟨(R Z507 u76 76),(R u21 Z1452 21),Z2349,Z3447⟩,⟨(R u79 Z805 79),(R u36 Z1723 36),Z2485,Z3647⟩,⟨Z1020,(R u101 Z1938 101),Z2826,Z3820⟩⟩,⟨⟨⟨(R u36 (R u12 Z159 12) 36),Z4063,(R u36 (R u12 Z159 12) 36),(R u36 (R u12 Z159 12) 36)⟩,(R Z1282 u81 81),Z2211,Z3241⟩,⟨(R u79 Z557 79),(R u32 Z1501 32),Z2372,Z3508⟩,⟨(R Z908 u17 17),Z1765,Z2580,Z3707⟩,⟨(R u85 Z1060 85),(R u101 Z1987 101),(R u121 Z2939 121),Z3866⟩⟩,⟨⟨⟨(R u79 Z335 79),Z4132,(R u79 Z335 79),(R u79 Z335 79)⟩,(R Z1339 u122 122),(R u37 Z2281 37),(R (R Z3314 u96 96) u120 120)⟩,⟨(R (R Z692 u10 10) u16 16),Z1536,(R Z2408 u15 15),Z3551⟩,⟨Z941,(R u36 Z1819 36),Z2630,Z3749⟩,⟨(R u85 Z1106 85),Z2052,Z3098,Z3896⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z3908,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,(R u85 Z1112 85),Z2064,Z3105⟩,⟨⟨Z369,Z4139,Z369,Z369⟩,Z1358,(R u37 Z2291 37),Z3319⟩,⟨Z707,(R Z1547 u96 96),Z2414,Z3566⟩,⟨Z954,(R (R u36 Z1840 36) u44 44),(R Z2641 u123 123),Z3758⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3959,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1171 85),(R (R Z2142 u10 10) u58 58),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨(R u65 Z449 65),Z4167,(R u65 Z449 65),(R u65 Z449 65)⟩,(R Z1392 u123 123),Z2336,Z3410⟩,⟨(R u79 Z761 79),Z1597,(R (R Z2457 u16 16) u44 44),Z3614⟩,⟨(R Z988 u81 81),(R u37 Z1910 37),(R (R Z2776 u53 53) u56 56),Z3784⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4046 u56 56) u120 120),(R u65 Z129 65),(R u65 Z129 65)⟩,(R u57 Z1242 57),(R (R Z2191 u44 44) u59 59),(R Z3209 u122 122)⟩,⟨(R u12 Z520 12),Z1470,Z2358,Z3458⟩,⟨Z894,(R u36 Z1728 36),(R (R (R Z2511 u17 17) u33 33) u53 53),Z3656⟩,⟨Z1033,(R u37 Z1959 37),Z2851,Z3830⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),Z4117,(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,(R (R (R Z1311 u10 10) u28 28) u58 58),(R Z2221 u123 123),Z3257⟩,⟨(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44),(R u32 Z1512 32),Z2379,Z3515⟩,⟨Z924,(R u36 Z1775 36),(R Z2591 u122 122),Z3715⟩,⟨(R u21 Z1077 21),(R u101 Z1998 101),(R u121 Z2944 121),Z3874⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z3915,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,(R u21 Z1131 21),(R u57 Z2076 57),(R u57 Z3117 57)⟩,⟨⟨Z402,Z4145,Z402,Z402⟩,(R (R Z1366 u28 28) u59 59),(R u101 Z2310 101),Z3323⟩,⟨Z718,(R u32 Z1554 32),(R u79 Z2418 79),Z3572⟩,⟨(R Z962 u17 17),(R u37 Z1873 37),(R Z2646 u123 123),Z3762⟩⟩,⟨⟨⟨Z88,Z4023,Z88,Z88⟩,(R u32 Z1190 32),Z2148,(R (R Z3184 u58 58) u64 64)⟩,⟨Z492,Z1429,Z2342,Z3434⟩,⟨(R u79 Z767 79),(R u32 (R (R Z1627 u16 16) u28 28) 32),Z2467,Z3619⟩,⟨Z1001,(R u37 Z1915 37),Z2798,Z3791⟩⟩,⟨⟨⟨(R u12 Z149 12),Z4054,(R u12 Z149 12),(R u12 Z149 12)⟩,(R Z1256 u17 17),Z2197,Z3231⟩,⟨Z532,(R u85 Z1484 85),Z2365,Z3495⟩,⟨Z898,Z1755,Z2551,Z3663⟩,⟨Z1038,(R u37 Z1970 37),(R u57 Z2923 57),Z3858⟩⟩,⟨⟨⟨Z287,Z4123,Z287,Z287⟩,Z1317,Z2255,(R Z3262 u123 123)⟩,⟨(R (R Z644 u5 5) u15 15),(R u32 Z1516 32),Z2387,Z3522⟩,⟨Z928,Z1808,Z2613,Z3721⟩,⟨(R u21 Z1081 21),(R u36 Z2016 36),(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64),Z3879⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3945,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u21 Z1144 21),(R u121 Z2100 121),(R u121 Z3137 121)⟩,⟨⟨(R u1 Z417 1),Z4151,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1373,(R u101 Z2320 101),Z3331⟩,⟨Z722,(R u32 Z1562 32),Z2425,Z3578⟩,⟨Z971,(R u101 Z1891 101),Z2688,Z3773⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z4030 u56 56) u120 120),(R u1 Z102 1),(R u1 Z102 1)⟩,(R Z1205 u56 56),Z2161,Z3192⟩,⟨Z504,(R (R Z1446 u76 76) u96 96),Z2346,Z3441⟩,⟨(R u79 Z774 79),(R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64),Z2482,Z3641⟩,⟨(R (R Z1014 u28 28) u52 52),(R u101 Z1935 101),Z2806,Z3814⟩⟩,⟨⟨⟨(R u36 (R u12 Z156 12) 36),Z4058,(R u36 (R u12 Z156 12) 36),(R u36 (R u12 Z156 12) 36)⟩,(R u121 Z1274 121),Z2203,(R (R Z3236 u59 59) u64 64)⟩,⟨Z554,(R u85 Z1493 85),Z2369,Z3501⟩,⟨Z903,(R (R Z1760 u97 97) u100 100),(R (R Z2565 u52 52) u58 58),Z3670⟩,⟨(R u21 Z1046 21),Z1983,(R u57 Z2927 57),Z3862⟩⟩,⟨⟨⟨(R u79 Z331 79),(R (R Z4129 u56 56) u120 120),(R u79 Z331 79),(R u79 Z331 79)⟩,(R Z1336 u122 122),(R (R Z2274 u76 76) u100 100),Z3296⟩,⟨(R u79 Z656 79),Z1525,Z2399,Z3546⟩,⟨(R Z932 u81 81),(R (R Z1812 u97 97) u100 100),(R (R Z2619 u52 52) u59 59),Z3743⟩,⟨(R u21 Z1086 21),(R u36 Z2029 36),Z3095,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3953,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1166 85),Z2117,(R Z3155 u117 117)⟩,⟨⟨(R u65 Z437 65),(R (R Z4163 u56 56) u120 120),(R u65 Z437 65),(R u65 Z437 65)⟩,Z1384,Z2330,Z3339⟩,⟨(R u79 Z754 79),(R u79 Z1591 79),Z2429,Z3601⟩,⟨Z981,(R u37 Z1906 37),(R (R Z2699 u100 100) u120 120),Z3778⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4039,(R u65 Z118 65),(R u65 Z118 65)⟩,(R (R Z1233 u96 96) u120 120),(R Z2168 u122 122),Z3200⟩,⟨(R Z509 u76 76),(R u21 Z1456 21),Z2351,Z3449⟩,⟨(R u79 Z807 79),(R u36 Z1724 36),Z2486,Z3651⟩,⟨Z1021,(R u101 Z1939 101),(R (R Z2829 u53 53) u56 56),Z3821⟩⟩,⟨⟨⟨(R u36 Z160 36),Z4064,(R u36 Z160 36),(R u36 Z160 36)⟩,Z1288,Z2214,Z3245⟩,⟨Z558,(R u32 Z1503 32),Z2373,Z3509⟩,⟨Z920,(R u36 Z1770 36),Z2583,Z3708⟩,⟨(R u85 Z1062 85),(R u101 Z1988 101),(R u121 Z2940 121),Z3868⟩⟩,⟨⟨⟨(R u79 Z343 79),Z4133,(R u79 Z343 79),(R u79 Z343 79)⟩,(R Z1340 u122 122),(R u37 Z2284 37),(R (R Z3315 u96 96) u120 120)⟩,⟨(R (R Z694 u10 10) u16 16),Z1543,Z2409,Z3557⟩,⟨Z943,(R u36 Z1822 36),Z2632,Z3752⟩,⟨(R u85 Z1107 85),(R (R Z2058 u100 100) u120 120),(R (R Z3099 u122 122) u123 123),Z3900⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3909,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1128,(R u57 Z2067 57),(R u57 Z3106 57)⟩,⟨⟨Z372,Z4140,Z372,Z372⟩,(R (R Z1363 u28 28) u59 59),(R u37 Z2296 37),Z3320⟩,⟨Z709,(R Z1548 u96 96),(R u79 Z2415 79),Z3568⟩,⟨Z956,(R (R (R u36 Z1842 36) u44 44) u52 52),(R Z2642 u123 123),Z3759⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3960,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1180,(R (R (R Z2143 u10 10) u44 44) u58 58),(R (R Z3180 u58 58) u64 64)⟩,⟨(R u65 Z450 65),(R Z1393 u123 123),Z2339,Z3427⟩,⟨(R u79 Z764 79),(R u79 Z1598 79),(R (R (R Z2458 u16 16) u44 44) u64 64),Z3615⟩,⟨Z989,(R u37 Z1911 37),(R (R Z2777 u53 53) u56 56),Z3786⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4047,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u57 Z1245 57),(R (R Z2193 u44 44) u59 59),(R Z3210 u122 122)⟩,⟨(R u12 Z521 12),(R u85 Z1475 85),Z2359,Z3488⟩,⟨Z895,Z1729,(R u121 Z2516 121),Z3658⟩,⟨Z1035,(R u37 Z1960 37),Z2852,Z3833⟩⟩,⟨⟨⟨(R Z270 u5 5),(R (R Z4120 u56 56) u120 120),(R Z270 u5 5),(R Z270 u5 5)⟩,(R (R (R Z1312 u10 10) u28 28) u58 58),(R Z2222 u123 123),(R Z3258 u123 123)⟩,⟨(R (R (R (R u12 (R Z591 u10 10) 12) u16 16) u28 28) u44 44),(R u32 Z1513 32),Z2382,Z3517⟩,⟨Z925,Z1782,(R Z2592 u122 122),Z3716⟩,⟨(R u21 Z1078 21),(R u101 Z2000 101),(R (R (R u121 Z2945 121) u122 122) u123 123),Z3875⟩⟩⟩,⟨⟨⟨⟨Z35,Z3916,Z35,Z35⟩,(R u21 Z1133 21),(R u57 Z2080 57),(R u57 Z3118 57)⟩,⟨⟨Z403,Z4146,Z403,Z403⟩,Z1368,(R u101 Z2311 101),Z3325⟩,⟨Z719,(R u32 Z1557 32),Z2420,Z3574⟩,⟨Z967,(R u37 Z1875 37),Z2675,Z3763⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4024,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u32 Z1193 32),Z2152,Z3186⟩,⟨Z495,Z1435,Z2343,Z3436⟩,⟨(R u79 Z771 79),(R (R u32 (R Z1628 u28 28) 32) u64 64),Z2476,Z3620⟩,⟨(R Z1010 u28 28),(R u101 Z1932 101),Z2799,Z3792⟩⟩,⟨⟨⟨(R u36 (R u12 Z150 12) 36),Z4055,(R u36 (R u12 Z150 12) 36),(R u36 (R u12 Z150 12) 36)⟩,(R u121 Z1265 121),Z2198,(R (R Z3232 u59 59) u64 64)⟩,⟨(R Z538 u15 15),(R u85 Z1487 85),Z2366,Z3496⟩,⟨Z899,Z1756,Z2560,Z3665⟩,⟨Z1039,(R u37 Z1971 37),(R u57 Z2924 57),Z3859⟩⟩,⟨⟨⟨Z288,Z4124,Z288,Z288⟩,Z1325,Z2261,(R Z3263 u123 123)⟩,⟨(R u79 Z645 79),Z1517,Z2388,Z3524⟩,⟨Z929,Z1809,(R (R Z2615 u52 52) u59 59),Z3722⟩,⟨(R u21 Z1082 21),Z2020,(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),Z3880⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3950,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u85 Z1156 85),(R u121 Z2102 121),(R u121 Z3138 121)⟩,⟨⟨(R u1 Z421 1),Z4152,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1375,(R u101 Z2322 101),Z3333⟩,⟨Z723,Z1566,(R u79 Z2426 79),Z3579⟩,⟨Z972,(R u101 Z1895 101),(R (R Z2694 u100 100) u120 120),Z3774⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4032,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1214,(R Z2164 u122 122),Z3193⟩,⟨Z505,Z1447,Z2347,Z3445⟩,⟨(R u79 Z775 79),(R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64),Z2483,Z3644⟩,⟨(R (R Z1015 u28 28) u52 52),(R u101 Z1936 101),Z2823,Z3816⟩⟩,⟨⟨⟨(R u36 Z157 36),(R (R Z4061 u56 56) u120 120),(R u36 Z157 36),(R u36 Z157 36)⟩,(R u121 Z1277 121),Z2205,Z3239⟩,⟨(R u79 Z555 79),Z1496,Z2370,Z3505⟩,⟨(R Z904 u17 17),(R (R Z1761 u97 97) u100 100),(R (R Z2567 u52 52) u58 58),Z3680⟩,⟨(R u21 Z1050 21),(R u101 Z1985 101),(R u57 Z2928 57),Z3863⟩⟩,⟨⟨⟨Z333,Z4130,Z333,Z333⟩,(R Z1337 u122 122),(R (R Z2275 u76 76) u100 100),Z3302⟩,⟨(R Z669 u69 69),Z1532,(R Z2404 u15 15),Z3547⟩,⟨(R Z934 u81 81),(R (R Z1813 u97 97) u100 100),(R Z2620 u59 59),Z3745⟩,⟨(R u85 Z1103 85),(R Z2035 u56 56),Z3096,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3954,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1167 85),(R (R Z2138 u44 44) u58 58),Z3158⟩,⟨⟨(R u65 Z441 65),(R (R Z4164 u56 56) u120 120),(R u65 Z441 65),(R u65 Z441 65)⟩,(R Z1389 u123 123),Z2332,Z3341⟩,⟨(R u79 Z755 79),Z1592,Z2435,Z3602⟩,⟨Z982,(R u37 Z1907 37),Z2753,Z3780⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4040,(R u65 Z126 65),(R u65 Z126 65)⟩,(R (R Z1234 u96 96) u120 120),(R Z2169 u122 122),(R Z3205 u122 122)⟩,⟨Z512,(R u21 Z1458 21),Z2353,Z3452⟩,⟨(R u79 Z812 79),(R u36 Z1725 36),Z2487,Z3652⟩,⟨Z1023,(R u101 Z1941 101),(R (R Z2830 u53 53) u56 56),Z3823⟩⟩,⟨⟨⟨(R u36 (R u12 Z161 12) 36),Z4114,(R u36 (R u12 Z161 12) 36),(R u36 (R u12 Z161 12) 36)⟩,Z1293,(R Z2217 u123 123),Z3246⟩,⟨(R (R (R u12 (R Z587 u10 10) 12) u16 16) u44 44),(R u32 Z1504 32),Z2374,Z3510⟩,⟨Z921,(R u36 Z1771 36),Z2586,Z3710⟩,⟨(R u85 Z1066 85),(R u101 Z1995 101),(R u121 Z2941 121),Z3871⟩⟩,⟨⟨⟨(R u79 Z344 79),Z4134,(R u79 Z344 79),(R u79 Z344 79)⟩,Z1341,(R u37 Z2285 37),(R (R Z3316 u96 96) u120 120)⟩,⟨(R (R Z697 u10 10) u16 16),Z1544,Z2411,Z3560⟩,⟨Z944,(R u36 Z1825 36),Z2633,Z3754⟩,⟨(R u85 Z1108 85),(R (R Z2060 u100 100) u120 120),(R (R Z3100 u122 122) u123 123),Z3901⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
