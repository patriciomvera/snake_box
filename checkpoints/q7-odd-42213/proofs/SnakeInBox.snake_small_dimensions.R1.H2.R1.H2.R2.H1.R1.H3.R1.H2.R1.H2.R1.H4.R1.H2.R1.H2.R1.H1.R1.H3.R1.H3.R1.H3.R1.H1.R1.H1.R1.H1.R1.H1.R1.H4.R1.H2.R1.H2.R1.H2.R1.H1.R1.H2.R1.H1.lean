import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def s2714537 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 14362001475) (lf 57349) (lf 57349)) (lf 62125695688721) (lf 9076798001593970114710) (lf 141304224751841)) (node (node (lf 11745239183) (lf 16913358972) (lf 11745239183) (lf 11745239183)) (lf 4094124085) (lf 12913288357932669026382) (lf 3473717)) (node (lf 12684894357) (lf 15503909063) (lf 1108012517094375590) (lf 3440993)) (node (lf 127005338427527) (lf 14966972615) (lf 811059) (lf 117657408552976))) (node (node (node (lf 4630585349) (lf 16913031292) (lf 4630585349) (lf 4630585349)) (lf 12148170899) (lf 8255168603) (lf 3547567)) (node (lf 1812111379) (lf 1564735) (lf 1585320401457250336) (lf 3473729)) (node (lf 14966513807) (lf 114362498449544) (lf 2056427) (lf 3506535)) (node (lf 876603) (lf 123709085573265) (lf 16577781975) (lf 14227767331))) (node (node (node (lf 2617319431) (lf 14362173526) (lf 2617319431) (lf 2617319431)) (lf 103915996881045) (lf 105181121531399715726983244) (lf 3326229)) (node (lf 5704687637) (lf 175925887369248) (lf 6913040483) (lf 3244363)) (node (lf 417827) (lf 1794253) (lf 1135037413930401964) (lf 3391859)) (node (lf 7315365933) (lf 14430134419) (lf 2056315) (lf 16912769148))) (node (node (node (lf 92918464454791) (lf 15772450916) (lf 92918464454791) (lf 92918464454791)) (lf 1531963) (lf 15101305037) (lf 3211559)) (node (lf 18790645768) (lf 15369609413) (lf 125909249589412) (lf 3424599)) (node (lf 125906229469349) (lf 14832738501) (lf 62129856946257) (lf 3441021)) (node (lf 7449468967) (lf 990909030104334484) (lf 141304224768237) (lf 1376382)))) (node (node (node (node (lf 1106053) (lf 15301640259) (lf 1106053) (lf 1106053)) (lf 7583703057) (lf 15101272279) (lf 3162371)) (node (node (lf 44533509398537) (lf 16912449648) (lf 44533509398537) (lf 44533509398537)) (lf 8389107765) (lf 123710025162959) (lf 3408183)) (node (lf 14832607373) (lf 118211393151111) (lf 66527500755045) (lf 3539297)) (node (lf 101716168335525) (lf 8781650092566125265038) (lf 2023651) (lf 9664552976))) (node (node (node (lf 9463472261) (lf 123159530176596) (lf 9463472261) (lf 9463472261)) (lf 33538661834789) (lf 14832853147) (lf 3227913)) (node (lf 12013707411) (lf 1040447) (lf 141302345490641) (lf 3178821)) (node (lf 999903581619536014) (lf 647245) (lf 62129722662957) (lf 3309933)) (node (lf 1925293) (lf 15101206673) (lf 3080313) (lf 15033172003))) (node (node (node (lf 11208302727) (lf 138552827412566) (lf 11208302727) (lf 11208302727)) (lf 846776247694688404) (lf 12839492372788973043788) (lf 3473689)) (node (lf 14295408787) (lf 680003) (lf 1876069) (lf 3178833)) (node (lf 1466531) (lf 1679437) (lf 62129856897071) (lf 3375481)) (node (lf 12684992677) (lf 1531274456545771588) (lf 8523833435) (lf 1376323))) (node (node (node (lf 9731907717) (lf 15301853284) (lf 9731907717) (lf 9731907717)) (lf 4228341787) (lf 16980353237) (lf 3162411)) (node (lf 155037179535378) (lf 15369543813) (lf 61029942616135) (lf 3391835)) (node (lf 6641602578041397330052) (lf 15906480269) (lf 62129722695761) (lf 3359103)) (node (lf 12819243183) (lf 1540282755446358086) (lf 139104127525053) (lf 117659824472116)))) (node (node (node (node (lf 1335431) (lf 876611) (lf 1335431) (lf 1335431)) (lf 97318457409680) (lf 136904298930389) (lf 3252619)) (node (node (lf 114908697043081) (lf 16912466044) (lf 114908697043081) (lf 114908697043081)) (lf 12685107381) (lf 14967038159) (lf 3522871)) (node (lf 990895282853200012) (lf 14027382981) (lf 1925227) (lf 3424613)) (node (lf 101716168319113) (lf 62128917192781) (lf 2056403) (lf 9664708624))) (node (node (node (lf 10000375941) (lf 15772319828) (lf 10000375941) (lf 10000375941)) (lf 1387141674136125476) (lf 1810525) (lf 3522833)) (node (lf 12013756563) (lf 12819316910) (lf 141302345474209) (lf 3342661)) (node (lf 794657) (lf 647235) (lf 68726792429645) (lf 3309935)) (node (lf 1925307) (lf 6107603027) (lf 141303956299961) (lf 15436374118))) (node (node (node (lf 11208417415) (lf 15033262176) (lf 11208417415) (lf 11208417415)) (lf 20804255794) (lf 15101305051) (lf 3195163)) (node (lf 14295670933) (lf 1728707) (lf 13134568226422340206660) (lf 3375445)) (node (lf 55528894341157) (lf 6241755205) (lf 69826438291503) (lf 3473785)) (node (lf 15906349229) (lf 1531274456545656852) (lf 16846119099) (lf 15033761888))) (node (node (node (lf 9731940485) (lf 136354877866086) (lf 9731940485) (lf 9731940485)) (lf 12685107355) (lf 53332690034775) (lf 3309867)) (node (lf 1794203) (lf 1630279) (lf 61029808136231) (lf 3162463)) (node (lf 1368103) (lf 6376005711) (lf 13577312605488510992432) (lf 3473791)) (node (lf 11745419407) (lf 1540282755446358086) (lf 1139548160517701820) (lf 12080472116)))) (node (node (node (node (lf 873787397950718084) (lf 1597552) (lf 873787397950718084) (lf 873787397950718084)) (lf 3557187603) (lf 6376104027) (lf 3350935)) (node (lf 7674638247921714299016) (lf 139100905971885) (lf 53332690051105) (lf 3350935)) (node (lf 14966546583) (lf 14027366537) (lf 1007723) (lf 3359079)) (node (lf 828759099802173576) (lf 12396644407632502292496) (lf 1728691) (lf 12080930868))) (node (node (node (lf 13221666949) (lf 14228111444) (lf 13221666949) (lf 13221666949)) (lf 101716973740181) (lf 53332555767885) (lf 3522835)) (node (lf 5704425491) (lf 4094042145) (lf 9445746397716005126304) (lf 3293511)) (node (lf 15100813457) (lf 876635) (lf 139104127590605) (lf 3457393)) (node (lf 4094042157) (lf 14430150867) (lf 140754200477880) (lf 1335408))) (node (node (node (lf 1122313) (lf 138553498501216) (lf 1122313) (lf 1122313)) (lf 136901614280873) (lf 123709890928845) (lf 3195173)) (node (lf 14429642887) (lf 55531042021381) (lf 13134568226422339960868) (lf 3490133)) (node (lf 10773348923200854310916) (lf 14027432133) (lf 131407143362735) (lf 3219847)) (node (lf 3288719399) (lf 121510330671253) (lf 1711436586065690684) (lf 1925288))) (node (node (node (lf 918828891648401540) (lf 1925232) (lf 918828891648401540) (lf 918828891648401540)) (lf 16845889723) (lf 69825498701903) (lf 3326257)) (node (lf 12684845205) (lf 12027736546106338197510) (lf 127008828350631) (lf 3318163)) (node (lf 10847144907794593103878) (lf 7449862223) (lf 1007715) (lf 11275468816)) (node (lf 8781505959783715618958) (lf 8191327264458147414166) (lf 1720444884832075870) (lf 138550545711156))))) (node (node (node (node (node (lf 155653) (lf 14362894422) (lf 155653) (lf 155653)) (lf 3288702993) (lf 123709622509781) (lf 17249042680)) (node (node (lf 13892722831) (lf 1032299) (lf 13892722831) (lf 13892722831)) (lf 8389107771) (lf 12913288357382577635406) (lf 3506485)) (node (lf 12684796045) (lf 14430036103) (lf 1108016365720617126) (lf 3473761)) (node (lf 783718705347707014) (lf 16040714439) (lf 679987) (lf 123154966773776))) (node (node (node (lf 2483200005) (lf 1032259) (lf 2483200005) (lf 2483200005)) (lf 12550824083) (lf 104576584825608357357961242) (lf 3383707)) (node (lf 10109185075051814354963) (lf 516155) (lf 1585320401323032608) (lf 3506497)) (node (lf 855771900466610318) (lf 118760544960648) (lf 1941613) (lf 3539303)) (node (lf 10994736881380318609442) (lf 15101206733) (lf 2039929) (lf 14228414548))) (node (node (node (lf 4764803079) (lf 15772336214) (lf 4764803079) (lf 4764803079)) (lf 846777897163571364) (lf 12839366271999406669900) (lf 3375385)) (node (lf 46732801122309) (lf 1597507) (lf 106993846205060452603936802) (lf 3260747)) (node (lf 811043) (lf 1695939) (lf 1957999) (lf 3506547)) (node (lf 11879686309) (lf 14698569875) (lf 8523849851) (lf 1032227))) (node (node (node (lf 9731907719) (lf 15301738596) (lf 9731907719) (lf 9731907719)) (lf 4228358203) (lf 16980386013) (lf 3227943)) (node (lf 18790744072) (lf 13758931077) (lf 1062975421309026468) (lf 3473751)) (node (lf 125905424130181) (lf 15906480325) (lf 62129856946225) (lf 3473789)) (node (lf 4228243471) (lf 990910679573102740) (lf 141304224653533) (lf 12080144436)))) (node (node (node (node (lf 1204357) (lf 15302418532) (lf 1204357) (lf 1204357)) (lf 11216124826914795126800) (lf 136904298930391) (lf 3187075)) (node (node (lf 82209907429036952849072140) (lf 1032304) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 8389107757) (lf 15101321431) (lf 3424567)) (node (lf 846764701211852940) (lf 127007486173319) (lf 66528037642343) (lf 3228003)) (node (lf 101716705222823) (lf 1712209) (lf 2023635) (lf 9664593936))) (node (node (node (lf 10000343173) (lf 125358553464916) (lf 10000343173) (lf 10000343173)) (lf 33538661834773) (lf 16846151899) (lf 3293449)) (node (lf 10403111059) (lf 8523341871) (lf 123710025113761) (lf 3227973)) (node (lf 1318945) (lf 630851) (lf 68727060930637) (lf 3342701)) (node (lf 1433763) (lf 1008921229322190992) (lf 25233924200) (lf 15033720928))) (node (node (node (lf 13355786375) (lf 14362329174) (lf 13355786375) (lf 13355786375)) (lf 846777897163456660) (lf 12839492374438441812044) (lf 3490073)) (node (lf 117110136283283) (lf 811075) (lf 59930430971973) (lf 3211601)) (node (lf 1859747) (lf 5436448837) (lf 69826572574799) (lf 3408249)) (node (lf 11611185293) (lf 1531274456545771540) (lf 8523833403) (lf 1597608))) (node (node (node (lf 11342520453) (lf 15435915366) (lf 11342520453) (lf 11342520453)) (lf 94905178124558541550665754) (lf 16980353229) (lf 3195179)) (node (lf 155037179789339) (lf 125908377247941) (lf 61029942616103) (lf 3178845)) (node (lf 8412490009117514285188) (lf 8707854109071898083468) (lf 62129722499121) (lf 3383707)) (node (lf 11879702671) (lf 188022797295698) (lf 1153060609606910172) (lf 123157382692916)))) (node (node (node (node (lf 1597575) (lf 1925187) (lf 1597575) (lf 1597575)) (lf 1466419) (lf 16711885013) (lf 3260675)) (node (lf 114910844559501) (lf 139100906021045) (lf 1008928926708973774) (lf 3391803)) (node (lf 990895282853150860) (lf 14564253893) (lf 893035) (lf 3457381)) (node (lf 828759099802173604) (lf 53331750395921) (lf 2056371) (lf 1376291))) (node (node (node (lf 11074117765) (lf 14227996756) (lf 11074117765) (lf 11074117765)) (lf 1387141674136125460) (lf 53332555817045) (lf 3358995)) (node (lf 7748434236364146507923) (lf 4228358193) (lf 9445746397716005191888) (lf 3162439)) (node (lf 6509830161) (lf 745551) (lf 68726792429613) (lf 3342703)) (node (lf 1053944579064430754) (lf 5704933395) (lf 136905775325369) (lf 1335403))) (node (node (node (lf 13355901063) (lf 15772418144) (lf 13355901063) (lf 13355901063)) (lf 20804157478) (lf 139103053766869) (lf 3293467)) (node (lf 117110136283269) (lf 1859779) (lf 13134568226422340206628) (lf 3391829)) (node (lf 55528357404677) (lf 7315497029) (lf 110620845065368920025317422) (lf 3506553)) (node (lf 15906218125) (lf 121510330785989) (lf 2072701) (lf 15302197348))) (node (node (node (lf 11611021453) (lf 138553901154406) (lf 11611021453) (lf 11611021453)) (lf 16845873339) (lf 69825498701915) (lf 3326251)) (node (lf 14698111123) (lf 56630687948871) (lf 13208364209916567371846) (lf 3211615)) (node (lf 3154436103) (lf 7449747535) (lf 13577312605488510795824) (lf 3506559)) (node (lf 16040452263) (lf 119311441649815) (lf 1153060608667254972) (lf 15772057652)))) (node (node (node (node (lf 1089541) (lf 16643981379) (lf 1089541) (lf 1089541)) (lf 483379) (lf 6241869907) (lf 3416479)) (node (lf 7674638256168252850316) (lf 16980091061) (lf 53332689952801) (lf 3375425)) (node (lf 12819062927) (lf 14564237449) (lf 1941739) (lf 3408231)) (node (lf 828759099802157192) (lf 12396716465226540220432) (lf 1126035161941164210) (lf 548899))) (node (node (node (lf 13221798021) (lf 123159664394326) (lf 13221798021) (lf 13221798021)) (lf 103916265447589) (lf 68725987057749) (lf 3227925)) (node (lf 46732801122323) (lf 175926021685296) (lf 9445746397715736690848) (lf 3342663)) (node (lf 15100813457) (lf 12175328519692063703106) (lf 139104127590573) (lf 3482023)) (node (lf 7315267629) (lf 14698586323) (lf 1153058410315055288) (lf 16643981347))) (node (node (node (lf 1140924423) (lf 15033417824) (lf 1140924423) (lf 1140924423)) (lf 12416614568) (lf 139103322218709) (lf 3227941)) (node (lf 117657878806662) (lf 11953868503918561476612) (lf 130307497435301) (lf 3539285)) (node (lf 99517413531813) (lf 14832771277) (lf 131407344877774) (lf 3375485)) (node (lf 4228259887) (lf 990910679573217476) (lf 1711436586065559612) (lf 1376368))) (node (node (node (lf 1216014783430647814) (lf 16643981419) (lf 1216014783430647814) (lf 1216014783430647814)) (lf 12550824091) (lf 69825364451415) (lf 3375413)) (node (lf 12684845197) (lf 14430101703) (lf 1108016365720846534) (lf 3342687)) (node (lf 96218610196615) (lf 14027448519) (lf 1007699) (lf 98965710602256)) (node (lf 1450033) (lf 9076798002144061571222) (lf 1720444884832075838) (lf 12080627764))))) (node (node (node (node (node (lf 155655) (lf 15033172035) (lf 155655) (lf 155655)) (lf 7583703085) (lf 14564384981) (lf 17249042656)) (node (node (lf 11745222791) (lf 1925246) (lf 11745222791) (lf 11745222791)) (lf 68723570860085) (lf 123710025195735) (lf 3522869)) (node (lf 14832279693) (lf 15503777927) (lf 9076870067985174806694) (lf 3490145)) (node (lf 1035923583015338118) (lf 16040845519) (lf 1666398938913718322) (lf 125353990062096))) (node (node (node (lf 4630683653) (lf 1597566) (lf 4630683653) (lf 4630683653)) (lf 837768498751226002) (lf 14967087323) (lf 3178761)) (node (lf 10134659219) (lf 8523341883) (lf 141302345490653) (lf 3522881)) (node (lf 999887088542466190) (lf 118761216065672) (lf 68727060930661) (lf 3178857)) (node (lf 1433773) (lf 14027432081) (lf 25233924200) (lf 14362001443))) (node (node (node (lf 4765048839) (lf 14362214486) (lf 4765048839) (lf 4765048839)) (lf 846777897163571348) (lf 12839492374438441861204) (lf 3408153)) (node (lf 10182981059645083369476) (lf 565315) (lf 15504023779) (lf 3293515)) (node (lf 1351843) (lf 1794243) (lf 69826572574823) (lf 3539315)) (node (lf 12685025453) (lf 1744981) (lf 8389615707) (lf 1335422))) (node (node (node (lf 11342520455) (lf 136354743648356) (lf 11342520455) (lf 11342520455)) (lf 4094124083) (lf 139103053717709) (lf 3309863)) (node (lf 153933775536136) (lf 15369674949) (lf 129757741613220) (lf 3490135)) (node (lf 125906229502117) (lf 13758931085) (lf 62129856913457) (lf 3506557)) (node (lf 7449600047) (lf 1761367) (lf 141304224653501) (lf 13087703092)))) (node (node (node (node (lf 1335429) (lf 15435874371) (lf 1335429) (lf 1335429)) (lf 97318524493969) (lf 16711885015) (lf 3195139)) (node (node (lf 82209907429036952849055752) (lf 138555109113976) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 68723570810925) (lf 15101321423) (lf 3473719)) (node (lf 990879889287708812) (lf 127008023044231) (lf 66528037642341) (lf 3375461)) (node (lf 101716168335497) (lf 62128917192783) (lf 2023603) (lf 136349106503696))) (node (node (node (lf 11074084997) (lf 126458065109076) (lf 11074084997) (lf 11074084997)) (lf 29140480991253) (lf 14967070875) (lf 3326217)) (node (lf 12013723795) (lf 8523341883) (lf 141302345490593) (lf 3260741)) (node (lf 270353) (lf 745549) (lf 68727060930605) (lf 3211631)) (node (lf 1532079) (lf 1728595) (lf 25233924200) (lf 15302156388))) (node (node (node (lf 11208351879) (lf 125359358771296) (lf 11208351879) (lf 11208351879)) (lf 4228276263) (lf 123709890978005) (lf 3522841)) (node (lf 12147925125) (lf 1614019) (lf 57731139018789) (lf 3293521)) (node (lf 1351717) (lf 6241787981) (lf 69826572574767) (lf 3424633)) (node (lf 15906218149) (lf 1531270608053633044) (lf 16980599003) (lf 14228455508))) (node (node (node (lf 11342585993) (lf 15772467302) (lf 11342585993) (lf 11342585993)) (lf 12819341499) (lf 9298167940976811344076) (lf 3244331)) (node (lf 1269907) (lf 125908377182341) (lf 57731273252903) (lf 3277149)) (node (lf 8412526037914533249156) (lf 1695823) (lf 62129454063665) (lf 3408255)) (node (lf 16040468655) (lf 188022327492678) (lf 1153060609606910140) (lf 125356405981236)))) (node (node (node (node (lf 1335443) (lf 1597547) (lf 1335443) (lf 1335443)) (lf 434227) (lf 16711950553) (lf 3293443)) (node (lf 6493974569610265067656) (lf 16980091067) (lf 1843297) (lf 3277117)) (node (lf 10403111055) (lf 13356277897) (lf 909419) (lf 3506533)) (node (lf 792726454291169416) (lf 62127843418129) (lf 1859795) (lf 1376419))) (node (node (node (lf 13221601413) (lf 136353669906516) (lf 13221601413) (lf 13221601413)) (lf 1387137825643986964) (lf 68725987057755) (lf 3391763)) (node (lf 1220629) (lf 4228358177) (lf 8302034753247350751392) (lf 3211591)) (node (lf 1319057) (lf 876623) (lf 110016382146554406048989228) (lf 3375473)) (node (lf 1417261) (lf 6107619411) (lf 141303956054201) (lf 1925283))) (node (node (node (lf 13356032135) (lf 15033303136) (lf 13356032135) (lf 13356032135)) (lf 20804255782) (lf 14832853205) (lf 3326235)) (node (lf 954862087049461892) (lf 1613893) (lf 13134550210374361710628) (lf 3424597)) (node (lf 55528894275589) (lf 5167947789) (lf 110621361578709332567638062) (lf 3539321)) (node (lf 8707709976289488437388) (lf 117112149942421) (lf 68726792364093) (lf 15436415078))) (node (node (node (lf 13758505101) (lf 15436071014) (lf 13758505101) (lf 13758505101)) (lf 12819325107) (lf 53332690001999) (lf 3211569)) (node (lf 12550627475) (lf 56630687883271) (lf 13208364209916567371814) (lf 3277151)) (node (lf 6912598055) (lf 6375989319) (lf 13577312605488242360368) (lf 3539327)) (node (lf 16040583343) (lf 122609976631495) (lf 69827243532351) (lf 12080513076)))) (node (node (node (node (lf 1409359877) (lf 16644595832) (lf 1409359877) (lf 1409359877)) (lf 417811) (lf 8255152219) (lf 3449251)) (node (lf 7674638256168252850312) (lf 16980091053) (lf 1585320401457348688) (lf 3408193)) (node (lf 14966841499) (lf 118761216065732) (lf 1958123) (lf 3424615)) (node (lf 385069) (lf 15101206735) (lf 16712130791) (lf 1335363))) (node (node (node (lf 7231862348606289805445) (lf 125358687682646) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 103916265447573) (lf 68725987057741) (lf 3277077)) (node (lf 3556941829) (lf 175926021685280) (lf 9445746396616225063072) (lf 3162443)) (node (lf 303139) (lf 1695949) (lf 130307497500845) (lf 3539313)) (node (lf 4094009381) (lf 14295916691) (lf 136905708208312) (lf 16644333688))) (node (node (node (lf 1140924421) (lf 126459138850916) (lf 1140924421) (lf 1140924421)) (lf 16644513972) (lf 15101305045) (lf 3309861)) (node (lf 153933775536136) (lf 11953940561512599404548) (lf 129757741859012) (lf 3359063)) (node (lf 125905692598437) (lf 15906513101) (lf 131407344877742) (lf 3391869)) (node (lf 7449485359) (lf 990910679573217428) (lf 14020088513050138345532) (lf 16644374648))) (node (node (node (lf 9731956871) (lf 16644923512) (lf 9731956871) (lf 9731956871)) (lf 9224227824150620029082) (lf 69825364418639) (lf 3391797)) (node (lf 14832328845) (lf 15503843527) (lf 1108016365720846502) (lf 3375457)) (node (lf 127005338443943) (lf 14966989007) (lf 1007667) (lf 13087408144)) (node (lf 3288719377) (lf 9076770979996205891734) (lf 1720444884831944766) (lf 14227767363))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 15033983072) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 62125695672337) (lf 136903762043093) (lf 17249009888)) (node (node (lf 13892706439) (lf 16643981424) (lf 13892706439) (lf 13892706439)) (lf 4094074925) (lf 15101321435) (lf 3359031)) (node (lf 14832607381) (lf 127008023109831) (lf 62129454243941) (lf 3514795)) (node (lf 97318121824421) (lf 16040714383) (lf 2056439) (lf 126453501706256))) (node (node (node (lf 4630814725) (lf 117661971955796) (lf 4630814725) (lf 4630814725)) (lf 1482805) (lf 16846135515) (lf 3211529)) (node (lf 10403094675) (lf 516143) (lf 123710025212065) (lf 3547567)) (node (lf 999903581619568782) (lf 118761216049288) (lf 62129722662989) (lf 3178861)) (node (lf 1417379) (lf 123709085556881) (lf 25233924200) (lf 14362632278))) (node (node (node (lf 10134560903) (lf 136353804124246) (lf 10134560903) (lf 10134560903)) (lf 828761849185206420) (lf 12839492374438441861196) (lf 3424537)) (node (lf 12147925139) (lf 581699) (lf 8634112179769926238370) (lf 3342667)) (node (lf 1368227) (lf 1053962173398220994) (lf 62129856897103) (lf 3252619)) (node (lf 15906250925) (lf 51132995510293) (lf 8389615675) (lf 12080971828))) (node (node (node (lf 92918464454789) (lf 138553766936676) (lf 92918464454789) (lf 92918464454789)) (lf 8254890043) (lf 14832804045) (lf 3326247)) (node (lf 155035032051730) (lf 14295801989) (lf 1892455) (lf 3539287)) (node (lf 125906229436549) (lf 15906611405) (lf 62129856716849) (lf 3539325)) (node (lf 11879702695) (lf 52232641470535) (lf 141304224522429) (lf 116560312827956)))) (node (node (node (node (lf 1597573) (lf 15436636262) (lf 1597573) (lf 1597573)) (lf 97318390276241) (lf 15101272277) (lf 3227907)) (node (node (lf 97316510998665) (lf 16644030584) (lf 97316510998665) (lf 97316510998665)) (lf 11658900734477227950124) (lf 14967070935) (lf 3506487)) (node (lf 990895282853200020) (lf 8486466157489704943750) (lf 1621361843598311524) (lf 3391845)) (node (lf 101716705222821) (lf 62127843434513) (lf 2056419) (lf 138548129792016))) (node (node (node (lf 13221568645) (lf 14227955796) (lf 13221568645) (lf 13221568645)) (lf 33538661720085) (lf 9224371956933029675162) (lf 3293455)) (node (lf 14161207443) (lf 8523341871) (lf 141302345474257) (lf 3293509)) (node (lf 6509830161) (lf 876621) (lf 62129722466349) (lf 3285391)) (node (lf 1925295) (lf 5839167571) (lf 141303956299993) (lf 15435874339))) (node (node (node (lf 13355835527) (lf 126458870415456) (lf 13355835527) (lf 13355835527)) (lf 170428463464486) (lf 139103322218715) (lf 3162395)) (node (lf 14295408773) (lf 1630403) (lf 59930162274341) (lf 3342673)) (node (lf 29140078338053) (lf 7315529805) (lf 69826438291535) (lf 3449251)) (node (lf 12684992653) (lf 12544200348022960848916) (lf 16980598971) (lf 14362673238))) (node (node (node (lf 756683911430455428) (lf 15435956326) (lf 756683911430455428) (lf 756683911430455428)) (lf 12685107379) (lf 1826911) (lf 3260715)) (node (lf 1532059) (lf 8412670172895966150788) (lf 56631493189671) (lf 3293533)) (node (lf 8412526040113556504708) (lf 5436465223) (lf 13577312605488510992464) (lf 3441023)) (node (lf 12819226791) (lf 188022797295686) (lf 1153060609606779068) (lf 126455917625396)))) (node (node (node (node (lf 1597587) (lf 917571) (lf 1597587) (lf 1597587)) (lf 3959857203) (lf 1794139) (lf 3326211)) (node (lf 7674566190327676371080) (lf 12685058221) (lf 53332690051153) (lf 3326269)) (node (lf 12819062935) (lf 14564335813) (lf 876643) (lf 3539301)) (node (lf 828755251310133384) (lf 62128917192721) (lf 1859763) (lf 12080021539))) (node (node (node (lf 11074183301) (lf 138552693194836) (lf 11074183301) (lf 11074183301)) (lf 1387141674136010772) (lf 68725718605909) (lf 3490067)) (node (lf 3556941843) (lf 4228259873) (lf 9445746397716005191840) (lf 3227975)) (node (lf 1843361) (lf 745539) (lf 110016824868412175078228012) (lf 3408241)) (node (lf 3288703013) (lf 5839151123) (lf 140754200477912) (lf 917539))) (node (node (node (lf 7305658333200028598407) (lf 136354475212896) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 170428463464486) (lf 16980353243) (lf 3178789)) (node (lf 14429642899) (lf 55531042086981) (lf 13134568224772871192612) (lf 3473749)) (node (lf 10773132750418740527108) (lf 7315628109) (lf 110621361574202983892762670) (lf 3187075)) (node (lf 1433647) (lf 121510599237781) (lf 1711436586065690716) (lf 1376363))) (node (node (node (lf 13758472325) (lf 917611) (lf 13758472325) (lf 13758472325)) (lf 12819325083) (lf 69825498701911) (lf 3309873)) (node (lf 10403094669) (lf 12027664488512300269574) (lf 13208337187768711561254) (lf 3293535)) (node (lf 6912532487) (lf 7449731143) (lf 13577312604388730732592) (lf 10939924496)) (node (lf 16040452239) (lf 9076798002144061571270) (lf 69826438225983) (lf 136351522422836)))) (node (node (node (node (lf 2483101701) (lf 16912449603) (lf 2483101701) (lf 2483101701)) (lf 12550840499) (lf 6376087635) (lf 3514795)) (node (lf 7674638256168252833928) (lf 1135011022429913260) (lf 1585320401457348640) (lf 3440961)) (node (lf 12819030159) (lf 972891882010476680) (lf 1925347) (lf 3457383)) (node (lf 483373) (lf 14027448465) (lf 16712130775) (lf 1597603))) (node (node (node (lf 1105927) (lf 126458199326806) (lf 1105927) (lf 1105927)) (lf 101716973625493) (lf 68725718556749) (lf 3293461)) (node (lf 5704425477) (lf 175926021586976) (lf 1859683) (lf 3195211)) (node (lf 319523) (lf 1679555) (lf 1067481769849749676) (lf 3359091)) (node (lf 7315234853) (lf 14698602707) (lf 140754200232120) (lf 16912449571))) (node (node (node (lf 1188959098322862084) (lf 15301697636) (lf 1188959098322862084) (lf 1188959098322862084)) (lf 16644513960) (lf 139103322218701) (lf 3326245)) (node (lf 18790744084) (lf 14295867589) (lf 129757741858980) (lf 3408215)) (node (lf 99517145063557) (lf 14027432077) (lf 131407344681134) (lf 3416479)) (node (lf 4228243495) (lf 972894631594852500) (lf 1711436585126035516) (lf 16912810108))) (node (node (node (lf 113809185431687) (lf 16912449643) (lf 113809185431687) (lf 113809185431687)) (lf 1548349) (lf 12913153249393756520526) (lf 3424565)) (node (lf 10805747853) (lf 13893165191) (lf 1071983720075411622) (lf 3408225)) (node (lf 127004935774343) (lf 16040730831) (lf 811091) (lf 116557896908816)) (node (lf 7583703087) (lf 9076798002144061472918) (lf 1720444884026638398) (lf 14228676692))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x224e179847507d1 0x1c0244ac4690be1 0x92a44bc6470e9e 0x17f244cc0cd02be) (w 0xebc1f5489b8b86 0x7240e5810a913b 0x175c2bd83c8913f 0x228e2bd85fc9143)) (q (w 0x123409480530711 0x1c3a452c1e903da 0x22a639b88a78ebe 0x8ca455c36500f1) (w 0x22be10a88ad8182 0x1a1a458c76b0db9 0x22d632188b38ed6 0x85445bc0df04a2))) (q (q (w 0x1d7245dc0c11173 0x22fe37f88bd8ebe 0x1824305865702b1 0x165c27e48c1800e) (w 0x15142fd48c38b1a 0x231e4588642918b 0x17f4464c57d04a1 0x187c3b7868f1197)) (q (w 0x233637086e50c3a 0x233e2468487068d 0x62468c58307d5 0xf6c1ee80390192) (w 0x23562c883dc91a7 0x85412848d78bd6 0x236e1d783ca91b3 0x1d6c46ec76b0ed1)))) (q (q (q (w 0x9240c8824491bf 0xfe42c583fe91c3 0xffe24482fb07f3 0x34c471c2e707bd) (w 0x239e45e873691cb 0x16f2474c56f0bae 0x130427948eb84b2 0x1fdc20987e691db)) (q (w 0x1da43b5874891df 0x1b42479c5a911e3 0x161247ac6dd0ed6 0x1a7239fc6230e7e) (w 0x1d6435f48f78ebe 0x23ee3b586fc91f3 0x23fe25088fd8ed2 0x16fa480c74f0cfd))) (q (q (w 0x142c2ba490384b2 0x187c38284a0920b 0xc0c02b49078d46 0x1c7c39d86e29213) (w 0x2436459867a9217 0x1bfc487c75f0da5 0x186c33e82349223 0x18743a685a89227)) (q (w 0x1b7248bc701122b 0x1da42ff48fb91f6 0x140248cc6fd0c46 0x1c1c382491b8602) (w 0x19f248ec6a30e0b 0xc041fe491f91ee 0x248e2e185f89243 0x8d2492c74f0da9))))) (q (q (q (q (w 0x249e36c861f0d06 0xc92494c57b0bf1 0xb7c1ed492b86fa 0x186c3a585a8925b) (w 0xf34498c6d3125f 0x17ea49ac3af1267 0x21840d949378b86 0x24e60a2815b02c2)) (q (w 0x17f249dc30307f1 0x24fe2e1893d8552 0x15a4a0c45b0965 0x1dac34d494382fe) (w 0x251e48a869e928b 0x1d643284949857e 0x252e34d82be8ca3 0x1d6a4a6c7690c46))) (q (q (w 0x22cc34d494f8ed6 0x254e2c6824492a3 0x8d4497c92f0cf9 0xb7c1f14955842a) (w 0x25661b485f092af 0x212a4adc2150469 0x1dac39a495d8b3e 0xafa4b0c71912bf)) (q (w 0x22a42bb496392a2 0x19c437c86c492cb 0x16ea4b3c1a30676 0x88412249698b3e) (w 0x25b6181801892d7 0x19ce0d186190ce5 0x25be33e875f0e95 0x65a4b8c3b907b9)))) (q (q (q (w 0x228c1f4497380aa 0x25de14d85ee92eb 0x17fa4bcc5cf0365 0x11a41ee497b8a8a) (w 0x1154233834692fb 0xc8c1ac832492ff 0x260e3af867c9303 0x20763de881d0031)) (q (w 0x1b644c2c7070d05 0x85449383cc930f 0x1c4c39d86d6924f 0x262e26a83cd1313) (w 0x1da24c6c30307f9 0x25342ff4945928a 0x264648f82c0931f 0x264e124859907c1))) (q (q (w 0x1b624cac16105ca 0x261c1e649978e0e 0x266e12c85b89333 0x17ba4b6c2cf12d9) (w 0x51c0cb499d895a 0x1d3c3a6499f828a 0x169c4d1c69f1343 0x1d2a4d3c2bf134b)) (q (w 0xaa44a449a9921e 0x26b63b587189357 0x10ba4d7c5c90bf9 0x160c1e649b18b9a) (w 0x19c633881a29367 0x17ec4afc95f0ed1 0x26de0bf8198936b 0xf0c079c0f3085d)))))) (q (q (q (q (q (w 0xf344d485a49373 0x25364a688c49377 0x952451c8a307d5 0x254415e49bd8552) (w 0x188c3438252937f 0x240648087609383 0x1d82469c97f11a5 0x24042ed497f8e9e)) (q (w 0x2716213859a9387 0x119c16f80cf07c5 0xeec1de83470032 0x119c4ab49c791a6) (w 0x272e1dd83471393 0x21124e6c91f0465 0x16419349cf8a4a 0x22cc3ad49d18716))) (q (q (w 0x2756154824e93a7 0x275e15489bf049d 0xaf447bc8f70eb9 0x276e1b1854093b3) (w 0xe04249c42d0925 0x13824eec1290246 0x18843b349df85ca 0x234c06889ca93c3)) (q (w 0x271a469c413028e 0x23e439649cb8826 0x27962a989e38676 0x187c3b786e512e9) (w 0x93c345868f0c3a 0xf6a4bac2a908ee 0x1d3c37049e78862 0x27a61f4876f0dc3)))) (q (q (q (w 0x25d42be8583127a 0x27842ec497588ee 0x1d3c34549e18d22 0x93c4f5c76f0d17) (w 0x1d1c30749ed8bfa 0x27c6003866d13df 0x137427081cd0a81 0xa6614c81b293e7)) (q (w 0xa624fac43107c1 0x27bc36042938526 0x176a14cc33b000e 0x85411849ef917e) (w 0x27e63a386c093ef 0xfa24fdc57909a5 0x115c21749fd88ee 0x14e426e49ff81e2))) (q (q (w 0x280e15482be9403 0x166a502c53909bd 0x93a503c2230b9e 0x8541274a098b02) (w 0xa5414e81b29417 0x283647e85fc852b 0x4a409282770561 0x185e30c861684ef)) (q (w 0x66c27081c713b5 0x186612c816109be 0x1c3c1e4857f09a1 0x1b92387c61b0da6) (w 0x283e34789db8e0e 0x644b5c0c712d5 0xbc44ba4a119132 0x28605080e69427))))) (q (q (q (q (w 0x282a073c5c30bad 0xaa44f64a158552 0x28662e185da942f 0x128a50dc14d0469) (w 0x247415e48bf917e 0x89c12d4a1d893e 0x27664ec85da943f 0x8cc510c91f0579)) (q (w 0x188c34382549447 0x27be4f7849e944b 0x16da513c8fb093d 0x104c4194a298826) (w 0x79c0c581829457 0x28be2098826945b 0xb04518c8f70bb1 0x5f43e74a338512))) (q (q (w 0x28de5078252946b 0x28e623b821507de 0x176251dc52d0bb1 0x18843264a3d8ac6) (w 0x28fe1cb84a08c9b 0xf44520c9250ec1 0x138429182d50bae 0x15ec1e54a4389be)) (q (w 0x187c3b086d90bb6 0x19fe33f86830c3a 0x1a36cc58304a5 0x222a307c6110c1e) (w 0x1b541e546118a4a 0x8cc3b085830c3a 0x20f230ec67f0bb6 0x1b56291852509ba)))) (q (q (q (w 0x2112522c27f0bb5 0xa2430e46d58daa 0xd4c2eb461d8182 0x292605a83d0948f) (w 0x62348c6210d21 0x292e12288990442 0xa44526c17d0365 0x3044ad4a4f852e)) (q (w 0x294e310868494a3 0x175a4f8c9f10345 0x19fc1194a558a46 0x187414480c10afa) (w 0x68a33fc7c70c3b 0x29041e5466d8cda 0x15ec2eb4a578bae 0x1b443ad8a598796))) (q (q (w 0x15f42c18a5694b7 0x297e2bc84d094bb 0x6ca360c6c10675 0x292c530c2970522) (w 0x23dc2ef4a4b84b2 0xf242bd85da91ef 0x1b4e30d86d30eba 0x1c0c39cc73b0e71)) (q (w 0x922531c4a30aee 0x3c42174a658b26 0x29a612c87de94cf 0x281a527ca4f0fbd) (w 0x1d7c3224a078782 0x26cc11a4a6b8cfa 0x15dc310873c94db 0x30411a46218d4a))))))) (q (q (q (q (q (q (w 0xaa44b189d494df 0x2c6058822492c7 0x1da44ea857d1279 0x9223b4c6230d0e) (w 0x1a7c15f4a718426 0x9f6077827c94e7 0x17f253ac53b09bd 0x243c3224a778afa)) (q (w 0x182c304800694f3 0x284612c8a108c13 0x37c05a8a4f0489 0x29a444081470262) (w 0x190c34782530426 0x1b7437286230c3e 0xebc0b882f107da 0x19ea527c3011092))) (q (q (w 0x231c1f64a699162 0x4c453dc3af01be 0x29fe06082f114fb 0xc044248a4f0ff2) (w 0x2a0651b83ec949f 0x176c28981c112cd 0x15f410d82a70bae 0x11d4238834b0282)) (q (w 0x128c1298255058a 0x1d6c34783c9093e 0x188c30f86d10dfa 0x10ec1f686dd0dca) (w 0x5c41788131075e 0x2a0e53c80de8c3f 0x5045374a858796 0x10ec30e4a87827a)))) (q (q (q (w 0x1b544e08a5a9513 0x1b5452e49c18876 0x9642de83131382 0x10ec27c81710b3a) (w 0x293c30f8a890fd2 0x293c30f87cf0602 0x292c0c144f98602 0x13e405a8a35028e)) (q (w 0x187c4218a890fd2 0x293c1808055059e 0x188c36e83ec89f3 0x182c312805e8c3f) (w 0x188e0608a7c8c17 0x191a36ac2a91175 0x1b7634f86478e9e 0x28d615f89c181be))) (q (q (w 0x4c453f86d51095 0x1fa44ba87fa9497 0x1f82527c17105e2 0xb3c14d8a111426) (w 0x293c02a8171028e 0x284e18084f91496 0x182e19d860b0d79 0x284c14d8a110f9d)) (q (w 0x51c1678a4b149e 0x13e618084f900aa 0x17e2509c1471459 0x8541294a2d8afa) (w 0x25d418088269497 0x13e441c817105e2 0x293e02c80e292eb 0xc9a463c8c701c5))))) (q (q (q (q (w 0x159c2504a5b8716 0x186c33e823294bb 0xb3c17e88d294fb 0x104c2de48d380aa) (w 0x234e3ec88d294ff 0x2a2e2ce825914fd 0x234a546c6d907d9 0xbb427048d39516)) (q (w 0x2a3e2c183ec9517 0x27662e182a913b1 0x51c0be8a611421 0x15416787cd1423) (w 0x234e27c88d31062 0x271a548c0bd01c9 0x1540a382cf145e 0x3b40874a2f9086))) (q (q (w 0x28e417e8a2e9527 0x5c4180897509f2 0xb3c4e544f985e2 0x176a4e5c055028e) (w 0x19f43ae82330afa 0x1d5c327461b8c36 0xbf444289ca8c9f 0x8ca27cc4f912ea)) (q (w 0x19f606f864b130a 0x1d761f788fb0941 0x23ee3e784770fc1 0x234c27c87f31395) (w 0x128a27cc97505fa 0x3c408748d3923a 0x2616053812492eb 0x175a4e5ca210461)))) (q (q (q (w 0xa342ec4a218a4a 0x15ac1604a2f8a5a 0xcec47c86f29473 0xfb254ac48311f3) (w 0x95e12b8a0f941e 0x15c254bc7651441 0x8ca54cc5f912be 0x254412a4a9b921a)) (q (w 0x10542db4a9d857e 0x216c550c59d153f 0x122c25a4aa389f2 0x22bc4e38838954b) (w 0x94c343876b0cf6 0x51c0b882fd082a 0xa244428055059e 0x13e442d86011122))) (q (q (w 0x137a343c2151546 0xf8a4e3c4e106c6 0x28443f04aa385aa 0x15416786870ff6) (w 0x29041e44687910a 0x2a9e4e082c09423 0x134a554c12b0579 0x1c4411a8aab8b02)) (q (w 0x1d84353874f0d0a 0x101c2de46858ece 0x26d64da8570955b 0x2abe1f6857f09e5) (w 0x2724b4c40b12d1 0x15142fc4ab18102 0x2ad63a7876e9567 0x2ade2ce84c50a01)))))) (q (q (q (q (q (w 0xfda55cc97f0e21 0x12141fb4abb8912 0xf041fe4abd877e 0x227447a83ca957f) (w 0x17644a7871891eb 0x1c66260852509ea 0xfb24a7c4150b79 0xe0c2af4ac19216)) (q (w 0x153c2a889669587 0x2b1e2bf84f6958b 0x2b262e185450e31 0x13da565c8a90ae1) (w 0x1b942c087070e42 0x2b362bc84f28dcb 0x95e1f686e504ad 0x1b9622f83a30979))) (q (q (w 0x14c41e78a410bb9 0x1d3c38845dd85ae 0x26264c484d08e23 0x233a520cab50e39) (w 0x138a467c7e50fe6 0x1cec38f42418482 0x2ad624584ba8e3f 0x2b3e2428451096d)) (q (w 0x1c4a568c5250bb1 0x16742de47138e76 0x1d364bf874c8e77 0x170c2d2897f8bb6) (w 0x2b1e56383ec95a7 0x169256ac8b10e91 0x2b541f54ad791e2 0x2b6e1d78ad98b4a)))) (q (q (q (w 0xc7a56ec4630bdd 0x2b5c44d4adf85aa 0x16944d483ca95c3 0x20cc2a2882c9353) (w 0x20b41d7883e95c7 0x2b9e025850095cb 0x90a574cad50b49 0x165c1234aeb8b2e)) (q (w 0x2bbe2d0850495db 0x140230bc617000d 0x1d342d24af18b42 0x2bd639b856e95e7) (w 0x13d257bc07d0139 0xc141924af98982 0x2bf63a585a495f7 0x1a9257fc5450ae1))) (q (q (w 0xcc08946a58d4e 0x2c0e26084f69603 0x17fa582c0830711 0x1d3c38e4b079482) (w 0x1d3e22d83dc8e3b 0x13ea584c37b064d 0xebc47a4b0b898a 0x2c3620a85be91eb)) (q (w 0xb7419d89f90d55 0x2c3e292852b13f3 0xce01981cb02d5 0xca455c0351155) (w 0x5241124033828a 0x156e28e855a844b 0x1572187c2cf061d 0xb4c263455d8a3a))))) (q (q (q (q (w 0xbbe16682ee898f 0x60a1ffc40907fd 0x51c0c24183828e 0x157e28e855e830b) (w 0x150229fc51b0a7d 0x5140b545418a36 0x5a60a2816882d7 0x5ba0b6c14502d9)) (q (w 0x9ec058416f828a 0x9ee2cf8aac8163 0x14da556c51d1585 0x144c29a45378a26) (w 0x5e609f81788a6b 0xbda16ec2c505b9 0xb1c17c42f7858e 0x55e09e815685f3))) (q (q (w 0xb6a2aac5150aa9 0x14542ab42db858a 0x154e28a85528aaf 0x562261c5170985) (w 0x1944db4159827a 0x2b0e2ce894e936f 0x1772564c5071591 0x144c58745dd887e)) (q (w 0x2b1628a8ac4961f 0x1c620f5c1eb1149 0x4f446047198a0e 0x185630a8006914b) (w 0x1a306c60d000d 0x18cc05140078c26 0x18ce31a80a28c27 0x28a31ac6370145)))) (q (q (q (w 0x19a40d140a38c72 0x18e633581a28c6f 0x9aa0d1c66f0345 0x1af419d426b8d26) (w 0x19ae35f833a8cd3 0xcea337c6c30675 0x1b1c19d46938d8a 0x108e37484228677)) (q (w 0x1612261c70b0985 0x1d142c246bd8e82 0x16163a185848d7f 0x18ca309c76b0c25) (w 0x1d7c13546338ebe 0x108e3af842284d7 0x192a35ec75f0d79 0x1c1c31a464b8e0e))) (q (q (w 0x18c635386308c6b 0x1aca051c6a70145 0x1d5c37846a78eae 0x18de3ab86368d67) (w 0x1962334c7570cd1 0x1d6430646598eb2 0x18e63ac86388c1b 0x18a2335c7590cd5)) (q (w 0x1d1c31d46298e8e 0x196e3a3865a8c77 0x1aaa331c7470cc5 0x1d1c35b46ab8e8e) (w 0x130e3a384c28d6f 0x1a356c72f0d59 0x1cbc0d140078e5e 0x19be397866e8347)))))))) (q (q (q (q (q (q (q (w 0x18ba315c6f90c55 0x1be431f462f8df2 0x194e37c86528c7f 0x1ae2357c6f90d5d) (w 0x1be436646b98df2 0x1b1637c86ee8d87 0x1852363c6f90ded 0x1be434946158df2)) (q (w 0x197e34c865e8d27 0x199a32ac6990ca9 0x1a6431646678d32 0x190634c86408c5b) (w 0x19e234bc6990d2d 0xd0c00c46798d32 0xb4616880188687 0x62166c2cd0031))) (q (q (w 0xb0c00c4699902a 0xb3e16780188587 0x62169c2d30031 0xd1400c433f867e) (w 0x1b363e58018868b 0x62374c80b0031 0x208400c46ef8ffe 0x1bde41280188de3)) (q (w 0x6237cc8190031 0x203c00c47079006 0x1cbe40380188e17 0x623a0c7e50031) (w 0x5c1a340198efa 0x1d0e3cf8346802f 0xd1a007c00f068d 0x1ed43a140138026)))) (q (q (q (w 0x131e0a584c6868f 0x1a62058c1490161 0x1e7416146998f66 0xb4e0a582d28587) (w 0x1b320a1c1430985 0x1eb437444c38f2a 0x1ba63d186ee8d9b 0x1bda377c7c10de1)) (q (w 0x1ee437c46f18f8a 0x1be63d387068def 0x1cba383c7b10e15 0x1e643a0470b8f56) (w 0x663bb80188e5f 0xb023a0c2c5161d 0xb9c1684743934a 0x116c1ee83e3077a))) (q (q (w 0x86410b89f08e8b 0x4c00b881c8e8f 0x9423abc87d001e 0x1d7e3ba87598d22) (w 0x1dae29f81d10bdd 0xf741f183630b22 0x5ba3bbc45b11ae 0x5fc4db81970386)) (q (w 0x169c4b782328387 0x884123477d842a 0x268c15e479f82c2 0x15143f747b58b4e) (w 0x8244d347cb8fea 0x1ffe0af82468fcb 0x200e3fa850d0fd9 0x201e434850d1115))))) (q (q (q (q (w 0x202e433850d1111 0x203e415850d1065 0x2056284850d10dd 0x22723b5c76b0bd5) (w 0x1c4c2694819919a 0x8c2410c5790d02 0xe9404f48259322 0x150c2fd48c180ea)) (q (w 0x235e2c785c10a0a 0xf7a4b7c21304a1 0xdc12149a3880a 0x269e35482da934b) (w 0x175a019c0330225 0x229c45e84d30af2 0xecc1d88298961f 0xece53c83d08533))) (q (q (w 0xd9c588c1cd0a7d 0x16342f685ef0486 0x26cc1194b138b0e 0x25e24d9c983121e) (w 0x25e62f985ef038e 0xcea4d7c473135d 0x1ba258ac38d0722 0x149c2b74b17818e)) (q (w 0x2c6e10d89f09633 0x2c7628985150ae1 0x173424783bf13fd 0xf0406b80b293ff) (w 0x3b4590c221163f 0x25bc1244b23818e 0x14da593c0b5164b 0x17c2594c6930e52)))) (q (q (q (w 0x23f424f4a6594ca 0x10cc23989af1657 0x2cb610e8250935f 0x127a597c0b50799) (w 0x14fa598c43308e6 0x160c1284b3386ce 0x2cde2e785ee966b 0x1a5614781a30d29)) (q (w 0xf72003c0070c79 0x2cee0688b39880a 0x2cf606580d30585 0x11a459fc0d107b9) (w 0x2d0e232892c9683 0x2d16248848f0ead 0x2d1e260854509e5 0x93a5a4c4cf0aed))) (q (q (w 0x4c3784b4b8afa 0x27a5a6c885001e 0x2bda5a7c07100d2 0x1cc04a4af780c6) (w 0xe442514b5180fa 0x2d56269886896a7 0x94a4fac0b513e9 0x24ea5abc13f0282)) (q (w 0x2374465493b81b2 0x1c2437e86911197 0x207c29284d096b3 0x2d6e16282cb1012) (w 0x21fa5aec43b0945 0x2d7e28985190bb2 0x2c3a5b0c5c315a1 0xf725b1c5250876)))))) (q (q (q (q (q (w 0x14642eb4b65816a 0x2cee1dc8b3a96cf 0x1af24c6c0d91319 0x171c2ed4b698436) (w 0x2d3c57b881c96d7 0x35c06c881c95ef 0x76c0ee85fa96db 0xb2416283c896df)) (q (w 0x2dce12f824a96e3 0x76c0ec8b4b16dd 0x2dd633486c89697 0x2dde2d0830107ed) (w 0x2de61dc840507f5 0xcea5bdc51709a5 0x76412a46798cf2 0x144c5b34b7d83b6))) (q (q (w 0x2dfe0dc85de96cf 0x2e0629882d70e1d 0x175a5b5c28316d5 0x2e0e298834b14be) (w 0x2be2003c0070189 0x1d425c2c1dd03b2 0x16ac2698b878e26 0xde42794b898982)) (q (w 0x19343aa4b8b86ea 0x2e3e2d580e3171b 0x1342578c30115e1 0xd5c26c4b918982) (w 0x2e42244b9386a2 0x1b04337860f0dda 0x2ce61dc8b38972b 0x2e5e12485930bdd)))) (q (q (q (w 0x2e6628c85150bf1 0x16b25cdc35709a1 0xc0427d4b9d971a 0x12841b985f8973f) (w 0x144c5bd4ba188f2 0x14cc0dc85d896f7 0x2e9615282bc9747 0xb325d3ca5f0bb1)) (q (w 0x27ec5d14ba98076 0x4c3664ba38a66 0x2dfa5d5c00f002e 0x10144904b7f8376) (w 0x192c06f4bad8772 0x2ec606883e0975f 0x2ea2019c03316e5 0xd3c3874ba9828a))) (q (q (w 0x145c268470f8696 0x172c2fd4bb38a26 0x16ac38f8750976b 0x2ee606c86cc976f) (w 0x22825ddc017059d 0x14d25dec34b069e 0x154a5dfc6930e52 0xa2c4f84bc18e66)) (q (w 0x2f0e44b80e293e3 0x1be25d2c2831749 0x210c00b800f0026 0x2bde09a8af6978b) (w 0xaf25e3c3b10791 0x3925e4c6470d3e 0x173c2f846dd8dba 0x232e45988ca9797))))) (q (q (q (q (w 0x13425e6c64d01c5 0xd2c2eb8bcf9572 0xee45bb4bd18a62 0xc041924b77880a) (w 0x2cae595889a97a7 0xaf25eac6910e45 0x11cc3494a319462 0x22d412a4bd788f2)) (q (w 0x11cc36048b581c6 0x10642414bd988f2 0x221400b8b4c97b7 0xee420383dc969b) (w 0x2f7e3ba85fe97bb 0x128a5f0c43b093d 0x5141214be38726 0x16542804be58292))) (q (q (w 0xc0c5dd4be78802 0x4c37b4bbb85f6 0x9425f4c879002e 0xb3a5f5c69b1166) (w 0xee44724bed8196 0xe94171832697df 0x2fce2e285d697e3 0xa2c29688f70581)) (q (w 0xbec24883f691ef 0x2fde1cf832497eb 0x2fe64c082ef0645 0x60a5fdc2a91195) (w 0x2ff628084fb03e6 0x2fc2539c64714e5 0x147c2634bf180d2 0xc94017831c898f)))) (q (q (q (w 0x3006177831c97ff 0x252e1548bfb1295 0x177a601c0cb07bd 0x24441e54c0584fe) (w 0x26941224911893e 0x301e023831e934b 0x1a417183a5063d 0x25362e1894c80d3)) (q (w 0x17e2604c3c105a1 0x25ba47ec49f11fa 0xbc41924c0b8d22 0x303e2c583dc981b) (w 0x157a608ca7f01a2 0x245c24f4c1386fe 0x245e48b84a2982b 0x2e1415f4c178716))) (q (q (w 0xa2c1604c19854e 0x30765b887fc9837 0xbda5c5cb8b0941 0x1abc3944c1f808a) (w 0x704012853505ba 0x265c1e447298796 0x13442bd8c218e2a 0x308e1a5853117a2)) (q (w 0x243c29882d71141 0x1640ca48a1917a 0xa9c0ba824e984b 0x309e0bb8252849f) (w 0xbda614c6710c2a 0x13ca615c4f302ee 0x2e2c616c37306de 0x5c40fd81989717))))))) (q (q (q (q (q (q (w 0x30c60a68246985f 0xa604e80290135 0x1d0a619c2030581 0x35c36642038406) (w 0xb6405f83d0986b 0x30e64d085a4986f 0x30f624f8c3b8e02 0x13ec343c68709f9)) (q (w 0x310614485d8987f 0x5aa621c7050ea5 0x104c2df416b85ca 0x311e1ce84ba988b) (w 0x1af43b64c49891a 0x15142e18a989897 0x16ee30085ba9533 0x31363b688bd15a1))) (q (q (w 0xc3a627c105012d 0x170c4da4c518702 0xebc4d449b58a4a 0x129e253899c98a7) (w 0x2bf24cec45b07c5 0x1dcc2fd4afd914e 0x1245734c5593b6 0x315e45883ea95cf)) (q (w 0x15ec1f54c598dfa 0x14945e785de98b7 0x316424f4bcf8512 0x310e62184a098b3) (w 0x31763e9850d0fb5 0x15da62fc8b11139 0xe5c5314c61872e 0x11bc49d4c638412)))) (q (q (q (w 0x30ee61d84a298cb 0x5aa55ccab90bbd 0x2bb4270416b85ce 0x31a61c5832098cf) (w 0x1aa630486a905b9 0x1f6a45fc8bf0bbd 0x31b63ea8c6b8a16 0x13f2637c59d0b71)) (q (w 0xff227cc4fb09f2 0x31c2614c718772 0x5ae0b583e298e7 0x31d606980cb0985) (w 0x13e2506ca0d093d 0x13ca63bc59d098a 0xc72485c3ef1216 0x15ba63cc40d0602))) (q (q (w 0x1514559895f92be 0x31f61dc83da98f7 0x175a63fc40d0b79 0x1d362e185a50e9a) (w 0x320620782e507b5 0x25c20b5c40f02d5 0x26b455749718806 0x317c3214aaf9162)) (q (w 0x321622d85f29907 0xf32643ca410bf5 0x141c2694c899312 0x3346394c8b8982) (w 0x11c41da8c5898e7 0x2dfc1604c8d886a 0x23cc2fd4b7f8516 0x5d458d4c8f8b86))))) (q (q (q (q (w 0x2c6e12a8251165a 0x4c1ce8c0707fd 0xc0c22683d908b2 0x106420f83ca980f) (w 0xfb456a85a89923 0x324e16482c715ab 0x20242868afd16b5 0xb24060893296b7)) (q (w 0x22cc3a44c95858a 0x94464cc5a9192f 0x8ca64ec2151937 0xaa44114c9f842a) (w 0x2ebe5d786829943 0x328e1ed803907b9 0x1f8c652c2590f91 0xece1d980de994f))) (q (q (w 0x37a654c43b16e1 0x187c34d4cab8262 0x32b605382c28c3f 0x32be23b82a91199) (w 0xb1c16483ed1046 0xaec51e85fa9963 0x1a743b6875b147b 0x85414486bd0e7e)) (q (w 0xaa42e182cb0592 0xb2416383ec9967 0x261e4c38232996b 0x205a498c9311951) (w 0x16a265bc5d316b6 0x324c4004cb98e92 0x32f61f688009977 0x32fe06782e707c5)))) (q (q (q (w 0x32f2522ca450491 0xb1c3a488b1080a 0xf742d48cc18592 0x29c06782c29987) (w 0x1342663ccc3198b 0x14345c3c5a7170e 0x922664c2cb058a 0x4e425a4ccb82c2)) (q (w 0x333e1d484b4999b 0x92a668c5251991 0x1d542d44cd382c2 0xb241338b6899ab) (w 0x2d44994b698596 0x12d41d1800e9267 0x12241ce84b499af 0x336e2d08b9e99b3))) (q (q (w 0x337600b800f0585 0xf7a66fc15f0f91 0x1d4c2d44ce185ca 0x33962d083fc99c7) (w 0x2482673c1cd02d1 0x136c1f049218b42 0x2ba657483ec99d3 0xc8a66fccdf0585)) (q (w 0x2ffc6004ceb8602 0x33b632d81589803 0xee44d1c2ed1345 0x102466c8cd699df) (w 0x10c4402848b026e 0x33bc3fe8c1d1262 0x1d2c076890f0586 0x324c40088130b52)))))) (q (q (q (q (q (w 0x29c06682c299af 0x268c1614cd799ae 0x1ff41dc8cc501da 0x200466b87e3192a) (w 0x207c0788cb71926 0x324c20488009347 0x15145db84f2996f 0x2ede2d0880d0a16)) (q (w 0x277a66bc7590dcd 0xb942724cd9898a 0x33c62078ca299df 0x33c465dc3b91975) (w 0x2c9a678c2c308b6 0x1f240af88230552 0x1a4448783cd0536 0x16a43f187550e96))) (q (q (w 0x1ff416282c9192a 0x3b416189a319e2 0x9242cb84e0964f 0x2da40dc869499e3) (w 0x2d2e15e8b4b16d3 0x237441182a91292 0x1d2c3a486a50d22 0x1e6c64a85a90eaa)) (q (w 0x33ce09885d31022 0x1ff42348cbb198d 0x268c593880519e6 0x27f423b88cc9347) (w 0x328a593c2c9058e 0x200420383b908d2 0x208c15482c3164e 0x10446628744964f)))) (q (q (q (w 0x2c9c4024cc78f3a 0x32944d24b27998e 0x170439f4cc78536 0x1f22679c2cb0592) (w 0xafc0b881fb032a 0x16441182a9142a 0x1a94348864d01ca 0xf3449386db029a)) (q (w 0xb1416481310182 0xb0c66387e3124f 0x268c40d8b270ffa 0x12341ae800e998f) (w 0x26644574cf5897a 0x1f8c16282c90182 0x12da4ccc27f0536 0x2c041244cf599ea))) (q (q (w 0x8541e687e3016a 0x1b7c348890f04a2 0x102c4008cb50dce 0x208c154813719ea) (w 0xb2440984630be6 0x20144cc8601058a 0x3c459387fd198e 0x266616189a31036)) (q (w 0xa6c65288990f91 0x268c40d89990162 0x294c38b40b18586 0xfec1c083fc9333) (w 0x167c20383fa964f 0x2b763008adc998f 0x33d639f867b0465 0x16da67bc6bd0dbd))))) (q (q (q (q (w 0x10443a74cf98b3a 0x2c607680b099f7 0x33f61ee836107bd 0x33fe1618cc511c5) (w 0xf8c2188a5b0945 0x1bf4071805905ce 0xfb437388b10c9a 0x4c467f83b91002)) (q (w 0xb0c66282c9058e 0x268c40d8413100a 0x26946564a5b81da 0x9fc3e48259048a) (w 0x84c10a85db0fc6 0x32b65f582bc934b 0x269439f4cc58512 0x207c16582c90b86))) (q (q (w 0x26964cb87650da2 0x208a67fc1310945 0x2014654843b134a 0x268c40d87fd103e) (w 0x205a4d2c0b114b6 0x312c49f4a5b9966 0xb2423788230b86 0x13ca654c2150596)) (q (w 0xb1c2a288c51482 0x102c65e4d018596 0x167c65a8800997b 0xb1c65e4d038b7a) (w 0xb1c1f84cbd8592 0x122c40043f18592 0x276c683c3f11a0b 0xb2c16482150b0a)))) (q (q (q (w 0x1612684c46f0b86 0x170c16582c9042a 0x342e4ed8ca70b0b 0x205c40682a91189) (w 0x91a686c5bd0b3a 0xf3405a80ed19be 0x342c68684110ffa 0xb1416486bd0426)) (q (w 0x1b7c48785c30596 0x276c2c287e30ee6 0x268c652881a8b0b 0x207c2c28cbd1a06) (w 0x268c40d89a50162 0x161452d87e28b0b 0x25a2058c0b1103e 0x208a2c2c801194a))) (q (q (w 0x14c1fd40b18162 0x167c4c6496987ee 0x14fa4d1c4070772 0x249c40249a586c6) (w 0x266c20587e3124f 0x249a65ec59f0b6e 0x31fa493ccbd0c02 0x337e3f18cbd84b2)) (q (w 0x16da681c59f124e 0x101c4b44d0b881a 0x1f22686c59f0772 0x340e68687fd1a06) (w 0x294c687c289115d 0xb2406083cd0db6 0x167c2de8ca7058a 0x1ff4681881f081a))))))))) (q (q (q (q (q (q (q (q (w 0x32a466f4ca79a1a 0x337e65387c90b3e 0x15141548b0709e5 0xb2c16388171046) (w 0xb9403283229a07 0x249c40487fd0606 0x16f440b825b0a0e 0x1f22688c7e30b3e)) (q (w 0x344420387fd124e 0x34463f1846f1a06 0x1034689cca50b79 0x337c40f8d110b3e) (w 0x4a653c0b1194e 0x1034192898106fa 0x204c21687c900ca 0x10344b44cdf861a))) (q (q (w 0x1f22688c59f0b2a 0x337c688850102fe 0xdf41df801299bf 0xc944c083fd07f2) (w 0x124028859f081a 0x345606c84009a23 0x329c406830d19bd 0xff2653c59f0162)) (q (w 0x22a42b74cdf80a2 0x32bc4fe48a989a2 0xc9268bc2c9058e 0x344c3f14d199826) (w 0x180440f88171966 0x208c2ce8d17100a 0x346e09b84b69a2f 0x345c2db4d1d88de)))) (q (q (q (w 0x345e2ce8ca71002 0xb1416480c10799 0x329c65888009a3f 0x348e20a88049a43) (w 0x16da68bcd171a42 0x162430c4d258b16 0x19412c88090b7a 0x1f8c68087c90a0e)) (q (w 0x205c2e18cb30552 0x204c3008823103e 0x349e48187c89967 0x34a634789db1969) (w 0x1f8c10a82a904a2 0x20146918cb31a4e 0x329c4008d17101a 0x1372653c8230162))) (q (q (w 0x34846534cb385ca 0x345e23b893e994f 0x8ca690c2a90bfd 0x324c40d4d23816a) (w 0x319424f4d27994e 0x10141dc83dd0862 0x2df45b44d2b8262 0x20443cd82bf057a)) (q (w 0x347c65086910d4a 0x1c1469587fd1262 0x16a43a58753121e 0x4c469388010162) (w 0x206c3268cab016a 0x329c40d8cd5194e 0xee42028b4296d3 0x28fe0978a3e99ab))))) (q (q (q (q (w 0x326a68fc2df0639 0x16442f74c9b8afa 0x34ae248893a9a4f 0x34b63fe8c950fc5) (w 0xafa0f5c1eb0139 0xaa4408879b1696 0x1acc23f88ca8f37 0x243c60e84470dd6)) (q (w 0xf142d4874b0e92 0xaa419b832b0662 0xee45db89688657 0x208c40b832b0ffa) (w 0x20042e982cb058e 0x161c2c889688657 0xcde10a86bc8663 0x24ea465c48b1275))) (q (q (w 0x20045a5c48b0812 0x2da4402881b1926 0x12d2058c0b1194e 0x15146474b698746) (w 0x329e3258ce2976f 0x2d449a4ce381c6 0x170c479893c9a5f 0x34c617283e291e7)) (q (w 0x3372699c3bd07b9 0x251c1604cdd8026 0x33764098cdc928f 0x139469ac1d30a81) (w 0x34e61de8ce09a6f 0x324c40080b11641 0x34ee26284e09643 0xd7c0b382e91a6d)))) (q (q (q (w 0x122c46584b50586 0x10c4087829b021a 0x1d2c09b890f183a 0x324c4008b210b52) (w 0x24cc1e28cb70162 0xf6a1afc2c50592 0x2002465c3b9180e 0xb1c59e88cb15aa)) (q (w 0x27ca465c2c91026 0x33844ce84590b2a 0x1ff417288cb07c6 0xd7e65b881306be) (w 0x207a499c48d0969 0x205c65d874f19a2 0x12144d84b219012 0x208c5a3880c9363))) (q (q (w 0x26c4009848916ee 0x200440f8749135a 0xf546498cd10b4e 0x2cf446582df07b2) (w 0x2c440982c71642 0xd7c404850d196e 0xb244dd43d5902e 0xd7c404850d058a)) (q (w 0x2d41ea87fd102e 0x118c14d810e87ab 0xf54668881f026e 0x205c058835f1012) (w 0xf564c383cc86bf 0x34b2465c2a90575 0x324161498786be 0x122c3a78ca30656)))))) (q (q (q (q (q (w 0xb1c1f688010772 0x22c422e84950592 0x32dc4c385a90e92 0x4340e788aa8657) (w 0x2d41d483e3021e 0xa246548233096a 0x1d54529832b103e 0x85465b80b10b52)) (q (w 0x261c22e835f0fc6 0x121c66e41cf826e 0x9fc67985f08657 0x8542d3877d0e92) (w 0xf6c2c885ea86bf 0x207a4c3c35906ba 0x26c6300882314b6 0x341410a8cd707e1))) (q (q (w 0x12cc23788230552 0x73c40d89b108be 0x207c68488229377 0x26c44dd84610966) (w 0x30724ddc1cf1036 0x12f252dc43108b2 0x1b7c4878a5b026e 0x1616237858507e2)) (q (w 0x24fc3b786e11a0d 0x16143008823103e 0x1d4088458588de 0x28ee1458a3a94b7) (w 0x1184590c1370969 0x206c4dd87e30b0a 0xaa41284585839e 0x1f8c59ec2151377)))) (q (q (q (w 0x301e41187c904b2 0xb242e186bf0d22 0x301a654c2150596 0x167c40085bf1a52) (w 0x301e0e7881b0b6e 0x90c65bc1d10a81 0x16f42c4858d09be 0x1f24404825902c2)) (q (w 0x170c40b8d010a0e 0x16746894cbb903e 0x1f8c1548cbb101a 0x301c30089b11046) (w 0x16160e7881b0b0a 0x10ba603c3bf12d1 0x16dc40d4cd188a2 0x23ac3f14cf3839e))) (q (q (w 0x73c40d8cf31362 0x113c40f4cf38f92 0x1f8c66e8ca9085e 0x2c4481839d0b7e) (w 0x162c2c387c90b0a 0x73c40d8cf31046 0x328465d87e29953 0x208c65486011362)) (q (w 0x206c679859d101a 0xdf419549b1839e 0x16141d185851362 0x73e0e7881b082a) (w 0x1f8c20986230ff9 0x2014163899b0b6e 0x1dcc690432b839e 0x201423b8cb513b6))))) (q (q (q (q (w 0x20344118545039e 0xcae3e4832b0b3a 0x20042c2c59f1a15 0x1ce42b9432b8656) (w 0x73c65888048c47 0x328614482309363 0xcac0e785d30c09 0x2f7e3488bde8657)) (q (w 0x252c12884a10ace 0x1ff45bb846f16b2 0x1f8c12d8215124e 0x73c4028131194a) (w 0x167c63f88230552 0xcac40f89b11002 0x2ff46888500994b 0x1282654c3010b3e))) (q (q (w 0x263c6818b590ada 0x151415483f708de 0xee40e788050262 0x9643f189270ffa) (w 0x1f242cf840d0b7a 0x207c4118ca5101a 0x32c64d888010656 0x11bc40485071a05)) (q (w 0x114c1ed842f05ca 0x32c417d8cdd0b9a 0x249c3fe8cd50772 0x1f242de82590fc6) (w 0x2c42068ca5101a 0x207c4d888010b3e 0x23fc2ff40b18656 0x20360c883228657)))) (q (q (q (w 0x205a47fc4c51951 0x1d404f40b18162 0x26c653c80e0924f 0x128a53cc1710325) (w 0x33724e8c0e513a2 0x119c22a82c31a56 0x33841ed80c9019e 0x200466082e50772)) (q (w 0x24c464985a90ffa 0x2c440d81cf100a 0x329623483da9263 0x32c60e781311009) (w 0x1ff464a879b1045 0x1d5434886a51262 0x16a43a488dd0e96 0x1e6e65880b11036))) (q (q (w 0xf6c05a843113a1 0x330417283b907be 0x19343828cb10f36 0x16a440087550ea6) (w 0x206c0e788051926 0x2cec3f141cf8162 0x2d41e6835f0ffa 0x200466485230592)) (q (w 0x1d2c4878b5b1926 0x205c28682c50b52 0x2c440d81cf1012 0x20041dc8cc286bf) (w 0xd7c058881b1926 0x1f8c14d8a648f37 0xd7c3cd87fd192a 0x5345ad8cc90a46))))))) (q (q (q (q (q (q (w 0x16a43a588a709aa 0x205c28682c50596 0x2c440d81cf1012 0x10c42348c1c86bf) (w 0x2d6c3a5890f06be 0x206c40b81cf0b52 0x5fc0cb40b18162 0xd7e1728c7c839f)) (q (w 0x1e6e1df848f07f5 0x1372498c3bf07f5 0x27462ca84e119ce 0xf6a50dc0b51435) (w 0x10c42f84a6588b6 0x307614d824896b7 0xbba63ec2890579 0x324e18e8bff06c6))) (q (q (w 0x94a64ac0c101bd 0x5c3744cb191a2 0x32d64188013001e 0xfe41fd830d1811) (w 0x1f44a14c098b42 0x7b42af4943861a 0x58410f82429977 0x2b561d78ad49983)) (q (w 0x330e1ab84190675 0x259a5d6c5a11759 0x16da664c2ad055e 0xec0b44cdd8822) (w 0x2e1e2928b8699cf 0x23f2582c39f1609 0x340621d8cf38b86 0x2f2e0d982951795)))) (q (q (q (w 0x2612369c43b0da5 0xe8c0094985814a 0x9042f84d03873a 0x942120c5950b22) (w 0x341645888b311a2 0x2fa643c800f17d1 0x89605482390449 0xf2c12886910db5)) (q (w 0x185c6614239875e 0x176c11985d90046 0x1d1c1194cc38462 0x341e22c892c8e8f) (w 0x33b43364d098b2a 0x8c40df85de99db 0x342e45e8983051a 0x94c688c04507d9))) (q (q (w 0x1d543a486911162 0xaa423b88a29a27 0x34a612c87929a43 0x328609e81411941) (w 0x1e92695cb9d01bd 0x104c1ee4d2d98fe 0x34f617883ee9a6f 0x1eba5e4cbc901bd)) (q (w 0x2b0427b4d3f9586 0x27407f80989583 0x3fe06987fe8133 0x3923ffc40517dd) (w 0x37a5c6c5a9171a 0x103c1ee4bef994e 0x350623783ea994f 0x2752494c92907d5))))) (q (q (q (q (w 0x18043dd87c31932 0x2d5a6a1c141027e 0x34a45864d459932 0x350e6a287bb1a86) (w 0x29d251bca3707d5 0x10146704d4782ca 0x16544ef4d498772 0x35362d487ba9a97)) (q (w 0x250a6a2cd450f75 0x13145cf494380c2 0x353e2cf8c7e973f 0x17fc12c84770f4a) (w 0x350c3d485450f26 0x167463f4d518f6e 0x34843d24c7f84b2 0x276c6a187a918fe))) (q (q (w 0x1dd46a887af0d1e 0x4fc0a089d50d22 0x1d246a687930552 0x50409f89d51166) (w 0x1a4412947938f86 0x2c1e58384f48f5f 0xaa463fc9eb0bf5 0x167c1f28d2c9a87)) (q (w 0x2d45214d2d9a52 0x353620885be9487 0x34fa6a8c6df07d9 0xaa42fd87b70a8a) (w 0x1a443ba87c30b86 0x34a43c987bf16ae 0x170c23b85f88f6f 0x50409f8a169a53)))) (q (q (q (w 0x11dc3c987bf0b86 0x1edc3d48d2d0f4a 0x1a245ab47938f86 0x236e21d88da8f6f) (w 0x351229ac5350bb1 0x32843cb47938f26 0xb941f04a178f26 0x285e4c18a169943)) (q (w 0x34b60bf83050a01 0xc9a3dbca170f6d 0xd7426e4d3f86ba 0x24364868b569aa7) (w 0x1e4c3cb813d14a2 0xda40e9853e9aab 0x356621c8b529aaf 0x2a1e3c98a870f2d))) (q (q (w 0x9fc05a890d046d 0x161c2c585ef07ba 0x1804208845b19ba 0x1e843c98797027a) (w 0x1ede3db87bf1aaa 0x276c3ba8d210f85 0x1ea45ab868f0d22 0x2d455147a98f6e)) (q (w 0x275448986888f6f 0x1e5c09e8141027e 0x24bc118413d8f26 0x2a8e1068ab0925f) (w 0x3512558c37d0979 0x15ec4fe47a98f52 0x4f25abcba106de 0x1efc2348bdd016a)))))) (q (q (q (q (q (w 0x4fc50a8689142e 0x1ea43d287930f2e 0x2a1c3d0413d8f86 0x1d3a09ec90d027a) (w 0x169a201c3b90806 0x290455947938a16 0x4f464c87ba8f2f 0x4f60a0813f04a6)) (q (w 0x34d209fc2cb0285 0xee4663414186d2 0xb2e202835e8287 0x2c0a1afc40f1a11) (w 0x167427c43698a12 0x1e861ad898689f3 0x1d123d2c0d91285 0x141c5a34745881e))) (q (q (w 0x1eee2848b888f53 0x70a3dfc43f1141 0x144c59441c38012 0x22861a68bd08f87) (w 0x235a486c50d170d 0x6dc5d148d78b0e 0x23de10288f69287 0x140a4c3c43f1845)) (q (w 0x70a27fc4ff0b12 0x10fc5c041c380ca 0x1c3e1a6870e8a07 0x2ef250bc34d1705) (w 0xe45fc4a87887e 0x1b43c64b038646 0x19440e4b298fba 0x29455f4b478fba)))) (q (q (q (w 0xd841b28110957f 0x10cc21c833a9703 0x2e5c2c88ce89707 0x11a45c3c5ef0be6) (w 0xf825c4c0d10536 0x17cc2c881cd134a 0x34414d8977172e 0x355c0894ba388d2)) (q (w 0x2f460aa8234977b 0x17ca354c13d0d51 0x22c46584c2386c6 0xea425e4c999166) (w 0x331e1db83ec9963 0x266611a899909a9 0x13d2641cc8301bd 0x7b46094a099412))) (q (q (w 0x2eae4308baa99d3 0x11c4684c3b507d5 0x19ac37984809a6b 0x355629384d09a8b) (w 0xf225f6c0d317d9 0x185c354833b086e 0x8741294d57827a 0x10fc52383c89ab7)) (q (w 0x27c26aec8bd121e 0xf2c1e485db004a 0x27c609e88bd121e 0x322a6afc1e10aad) (w 0x2b426b0c52515fa 0x2ae464549fb93f6 0x358e2a181f89573 0x17c2558cab1096d))))) (q (q (q (q (w 0x7842ba4d6588c6 0x25fc2d44d6783b2 0x35a614585da92ff 0xaea619c12d1865) (w 0xaa410a8beb97d6 0x11c02583f89ad7 0x122c06b8c089adb 0x259a005c0150016)) (q (w 0x135426983530a52 0xc0455e4d6f827a 0x11ec2fc4d718b42 0x326c2fd4d738b92) (w 0x1aee35d82f89aeb 0x4f423d847d12cd 0x1d9c35282ba9aef 0x22b610b88ac9af3))) (q (q (w 0x127a6bdc59507c1 0x2b126bec4a1069a 0x4f43044ac5827a 0x183609e860c8c13) (w 0x185a14cc13d0531 0x4f43074617827a 0x185609e86148c1f 0x19ca338c13d0ce1)) (q (w 0x4f43364673827a 0x18de09e86368cdb 0x68a31cc13d0c71 0x4f44b341a3827a) (w 0x1a5609e869492cf 0x1a5cac13d1729 0x4f46144007827a 0x2c6e09e8b1a9853)))) (q (q (q (w 0x1d1a664c13d1991 0x4f46614747827a 0x4f609e8cec9987 0x21ba676c0c90985) (w 0x5e26bfc54b0a9e 0x1bb26c0c6150cca 0x18543384d838cde 0x361e32b81589b0b)) (q (w 0x2c1a6c4c0c11445 0x2c1e26085450a0e 0x182602f86090c49 0x16ea312c47d0bfd) (w 0x10cc48845bb8816 0x167443a4d8b88e2 0x3c009870a9b1b 0xcea6c7c853002e))) (q (q (w 0x160427a4d918c2e 0x1d2434889ad04a6 0xd846114d938eaa 0x74c0e881129847) (w 0x29360a38a4c83a7 0x365633486eb0885 0x8c411980231149 0x17e41b8856e914b)) (q (w 0x1ce43a488dd0a96 0xc342804d978ea2 0x1b026ccc5a102fe 0x154a6cdc47508e2) (w 0xd7425a4d9d83ba 0x10544294d9f86ce 0x146c29085ec9b43 0x147c28d8cb29b47)))))))) (q (q (q (q (q (q (q (w 0x256e05a895a9b4b 0xbe26d3c2f109fd 0x336a6d4c6c10d6e 0x17ea6d5c51f0a3a) (w 0x170c4624dad958a 0x36c62a289b49b5f 0x170c2a28c7f11b1 0x139416a83d098ff)) (q (w 0x2dd65ba839887a3 0x8ca6d9c52d12cd 0x1143074a2d945a 0x185c35d4db58d82) (w 0x36de44a88808d77 0x1d2434888b11519 0x5c417885a90eaa 0x336c42184fd09f6))) (q (q (w 0x17aa66dc51d0a3e 0x13726dcc51b0a42 0x146c0d484df19ce 0x1440c141a98a3e) (w 0x36ee13f824899cf 0x13e029804f04ed 0x29e01c80a7059d 0x252e23b81311295)) (q (w 0x36f623b8caf07dd 0x13e443e81fb1355 0x4c4442851f0a3a 0x24e426f49ab90a6) (w 0x146c0d881af10c2 0x4c44a44dbf8a3e 0x370e09882be9b83 0x9fc6e2c2130485)))) (q (q (q (w 0x61c44288cb13aa 0x1f640fd81710316 0x61e3aa86910d4a 0x1a44465cb3507d9) (w 0x2cd63a488b10eaa 0xbc444288430552 0x61c27e84ff0b42 0x22020c3c51f0a3a)) (q (w 0xaec13f82891aca 0x1a940fd851b0a42 0x372615488849b8f 0x61c3aa8dc70fe5) (w 0x61e6e489ab0b52 0x167427e818b129d 0x147c28e818710fa 0x259a0c3c9ab0fb2))) (q (q (w 0xd3c0e08c2d049e 0x2ed42be85790b92 0x15144628aff0aea 0x7ec40985110a16) (w 0x26b4459818710da 0x26ae43c82a911ba 0x148413f82891b6d 0x1b41934db78a36)) (q (w 0x372e6e48c9c9b8f 0x134a6e6c02302ad 0x22126e7c1bd0382 0x1d4439c87491356) (w 0x61c43685090b4a 0x1a940fd8dc90576 0x21b428485a50eaa 0x372c3f98dbf030e))))) (q (q (q (q (w 0x26ac20a887c9357 0x252c20688429b97 0x19ca6e8c85303f6 0x37426e9c281050e) (w 0x26ac43e88851b96 0x247e48f82ba9b97 0xfac14181751aed 0x1b8415d82551476)) (q (w 0x35743528691117a 0x170c3ba876d0ede 0x180443c88811b5e 0x210c1d7894b10a6) (w 0x14442df85bd0b3e 0x61c43681fb1026 0xa246dc88809ba3 0x210c11c8d6b0862))) (q (q (w 0x8540fd859f0b62 0x141c6d842398182 0x180443c88811b63 0x22ec0988db990a6) (w 0x1fcc43082390b6e 0x37440c7825909be 0x21b40fd851f0a36 0x36dc6b54239830e)) (q (w 0x36e26dbc1fb0fe6 0x16fc13d88431296 0x20c46db82591b7e 0x21b40fd82a90472) (w 0x21f44428dcb030e 0xbd456341879356 0x61e0c387d88473 0x26ae2e284370bad)))) (q (q (q (w 0x337a563c58d0485 0x122c1fb4cdf80aa 0x36e61d483249b6f 0x251a6e5c54912cd) (w 0x104c4184dd18262 0x147c28d84de9bab 0x11dc2c288429baf 0x13e443685450bfe)) (q (w 0x376628e88790a3e 0x37646edc46310a5 0x9fc15e869b11ba 0x148428d85eb1b46) (w 0x376644088850552 0x17ac6ec81311bb5 0x376628d85211102 0x4c44dfc9bf11b1))) (q (q (w 0x9643f982891b92 0x10446074ddb9bb2 0x20c405a8cdd08ba 0xa2410a88af0466) (w 0x376c42982590fe6 0x22cc46c4c0f9bb2 0x1fcc6078dd98cf6 0x303e3ec8dc904b2)) (q (w 0x37526edc5c30bb1 0x34a43b786e1113a 0x2214421854508ee 0x210a6eac5b90b3e) (w 0x167c50e888508ee 0x17ac2dc827f0862 0x303c28d85211b46 0x22022dccdc90262)))))) (q (q (q (q (q (w 0x13e443685b91baa 0x16fc28e88790a3e 0x303c2df8da1181e 0x303e6a788428b73) (w 0x32bc468875f0bfd 0x15146eac4770552 0x147c28e84f910da 0x1804429888510f2)) (q (w 0x303e6078ddd8b72 0x303c6efc2590fb1 0x6c4112897c9bc3 0x210c1dc859b0b6a) (w 0x16c428f85211bba 0x1fca112c5b9181e 0x22141548de11176 0x214c11288310262))) (q (q (w 0x1814112c5b90c02 0x64a607c5b9092a 0xaa463f4ddd829a 0x13f40b88a1498ff) (w 0x36ba6f0c51f0a3a 0x303c6d04de38552 0x13c44f64c0f8b7a 0x11dc6578dbd11a2)) (q (w 0x134a4f6c2a91baa 0x149428387d91bba 0x1db445381870982 0x375a0c3c5c3118a) (w 0x21843f987d902c2 0x9540b8818718fe 0x21e446287750d22 0x303c2ce886d0552)))) (q (q (q (w 0x89444088850b86 0x21b2607cddf030f 0x1a446f08da198fe 0x1fcc1448ad10ece) (w 0x170c0c385b1181e 0x21e41128881110a 0x13f46d04dbd8b72 0x303c3f981a90312)) (q (w 0x21e46de88611bae 0x22040c385b1110a 0x147c28e85b9044a 0x6a60a68236830f) (w 0x15142e18c4d0bf5 0x147623b849c844b 0x2b442b882b31189 0x1c7c45e87350ee2))) (q (q (w 0x1514292871b135a 0x149c4b345b98b86 0x23443af4c0f8a52 0x3136154893f119a) (w 0x2b424f4c9e91565 0x251415d4d799af2 0x2dc6144da19b5e 0xfba6ebc0bd1b7b)) (q (w 0x153c2fc4ddd88ee 0x19740ab45f988f2 0x377e21b8bc68cbb 0x2a926f0c2a51769) (w 0xa6c6b24aa58812 0x175a290c51b0a42 0x103c6674de5887e 0x148629087f29bcf))))) (q (q (q (q (w 0x37a62e284190bad 0x127c25084351629 0x171c14285d89bd7 0x37be1c689669bdb) (w 0x1d2446e8c9b0bf9 0x37240c3887d0b52 0x6e44b34df1910a 0x37d62e18ab29be7)) (q (w 0x336e43685a119b5 0x37de430893909c5 0x37e614582050575 0x24d26fdc1bb0add) (w 0x3044aa4dfd85aa 0x137c3f98831029a 0x14344308dbf1b4a 0x17c314866c90c3))) (q (q (w 0x31f60988c7c9b4b 0x36fe33786ed088d 0x36fa6ffc40f0969 0x23642904e0186a2) (w 0x1d5434888850552 0x22040c3887d0b5a 0x104546452190a6 0x18a402f48538086)) (q (w 0x181c6d14a8d9b36 0x12546e482bd04fe 0x1d5435281870262 0x22040c3887d0b5a) (w 0x147c28d88610a42 0x1f6443c818710fa 0x22061d484b88a43 0x11ec6ae8db504a9)))) (q (q (q (w 0x204c28885c30552 0x37c41ba83af0a42 0x35126d1c0bf0172 0x37da6dac8130a22) (w 0x37a45e3852505aa 0x146c0d881af0832 0x14846f887d90a3e 0x15f46894df790f2)) (q (w 0x36d43798d5d0c1a 0x14844098da30902 0xdd43aa86910e96 0xebc3a488b107da) (w 0x37dc05f80b91be2 0x16b43a5890f117a 0x3aa6d1c18710fa 0x874309826984d2))) (q (q (w 0x195430b8b2d0c27 0x10fc42980210676 0x368c49a8c5301c2 0x204c28883ed06ea) (w 0x1d5432686911be2 0x37dc1d787491162 0x16b43a5890f117a 0x61c43e88430a42)) (q (w 0x37de0ab84d89b47 0x19826d1cda30fe5 0x5e410d8e038c72 0x954128854d008a) (w 0x28ec59a8daf191e 0x148428885c30552 0x1a440c3887d10f2 0x23743a588bd0eaa))))))) (q (q (q (q (q (q (w 0xadc2ba45118e92 0xdc41ba8379166a 0x15da702c7510e72 0xadc2ef8e07869a) (w 0x1ce43a588bd056a 0x2c92704c52b0ea2 0x149413f82b51272 0x171420c8de90bb6)) (q (w 0x37c43ec81b1035e 0x381a0d7c8790a42 0x326c2ec85d70572 0x6bc6da852b1c12) (w 0x37c42888e0501a2 0x1ce445e87550d22 0x14842d6874b0ea2 0x6be0c3887d10f2))) (q (q (w 0x17a0d8cb2d000d 0x37240d845119866 0x37c071801d10a6 0x1d5432686911026) (w 0x21f42d687491162 0x1fcc41881af030e 0x23620d7c8431b46 0x16b43aa86911b92)) (q (w 0x6be0d7818710fa 0x14ac2eb834d0add 0x1d4439c874b117a 0x21b46d788848363) (w 0x169c3a488dd1b56 0x21f443c85211b92 0x12da0d7c1af030e 0x380c0bc47f38812)))) (q (q (q (w 0x37246d78cda9027 0x23746f884771086 0x14840d785ad0e92 0x22140c3887d10f2) (w 0xaac1528670835f 0x146c43081ae854b 0x21f443c87d90a3e 0x2b344624187830e)) (q (w 0x146e1d78d5c835f 0x8c228fc17104a9 0x15e427a4521836e 0x20c623889668fb3) (w 0x8e2421c43d17c5 0x35644b3423982ee 0x77c0f284f490c3 0x21e60b7819490db))) (q (q (w 0x21f61bc83710ae9 0x18223f2c12d0fc9 0xbd41f648858086 0xa9431249398c2e) (w 0xb5c5cd83c8964b 0x2f8e20e873e9737 0x17a66dc2f515a9 0x17144bf4da3825a)) (q (w 0x1c3c61d4dab886e 0xa6c23180328e1f 0x2dd2019c5a3026e 0x22f429285771bd2) (w 0x2dd63a887390e96 0x182a6dac5330bb1 0xd4416c812d10a6 0xf3406f80e11922))))) (q (q (q (q (w 0xfb41ba80b10796 0x2c6a6e4c89d075e 0x27c46b48df1854e 0x1cfc019821b0fbe) (w 0x366c20c84210fa2 0x24e45cd860f0676 0x229c26484c105ea 0xfb41ba80b1117a)) (q (w 0x2fc05a889d075e 0x22c43eb8dc90172 0x19343a5890f0e92 0x380e2d587550d22) (w 0xdd4702c0b10d75 0x2fc44e83af07da 0x22c43eb8dc90172 0x19343a5890f0e92))) (q (q (w 0x380c2d587550d22 0x1f7c5ba87da9c07 0x4b415b87d10066 0x38c12a8b9b0262) (w 0x344c42980450b02 0x1f5c6e480b51c06 0x2c41f6889d06ea 0x193448788a71162)) (q (w 0x1d543a587490d22 0xce26483af0b56 0xebc1e584991a55 0x2dd62d5874b121e) (w 0x2cb410e82690c69 0x214c19d86550c2e 0x384648835105b2 0xfb41ba83cb079a)))) (q (q (q (w 0x111a134c89d075e 0x171c29a46358dd6 0x10dc33489670e4e 0x1c9e2e385d88a6b) (w 0x14d633485350c69 0x1aa231ac2a90bf5 0x843544dc986a2 0xdd401089f89c07)) (q (w 0x382664883ed01c2 0x1f5c3e4803315b6 0x1d2445887550c9a 0xebc1e583cd06a2) (w 0x382e2d5874b121e 0xf341a88e091139 0x1f82704c3af0796 0x1f5c3e489f908f6))) (q (q (w 0x13c412a4e0d86ea 0x12041548e0f9aea 0xdd430686bb0de6 0x384e15487e09c23) (w 0xcb4708804504aa 0x227446e87c91c1a 0xcc1d788b107da 0x2e405f87550d22)) (q (w 0x38362d587491c16 0x1144dec9bd0901 0x19bc19d86f50c2e 0xfb41ba87d70f92) (w 0xe2270ac4191162 0x150c04280130742 0x1e42b784c30366 0x1f6c07880ed01de)))))) (q (q (q (q (q (w 0x59409b810f0226 0x1f7c14d8b7302ce 0xd2421f834d06ae 0x38341e484311c2a) (w 0x1f4c3ca85a30fa2 0x243c3aa86910066 0x2d43a887390e96 0x11bc70580b9017e)) (q (w 0x22c41f682f1113a 0x61c1d785ab0e92 0xf241a58c3a8067 0x10c30b833b1706) (w 0xcc098847101c6 0x1d5432687d70f92 0x2e405f874b121e 0xebc1f683751c16))) (q (q (w 0x16ac3a488b1113a 0x170c28d833a8067 0x30ea705c47b08fa 0x54411b4e0d8262) (w 0x10c6d14e15850e 0x1a4413487529b47 0x1d2445887550c9a 0x1d2c48787d70f92)) (q (w 0xcc3e380c10b56 0x22c43aa864d1c12 0x3043eb87c90e92 0x16ac3a5890f0f8e) (w 0xa2c6da40338066 0x259c14185349b6b 0xa0c3934535886e 0x146428b873e9c2f)))) (q (q (q (w 0xdbc1bb856e9c33 0x38762a685fe9c37 0xb7270fc07d00ad 0xd4422386ed0d5a) (w 0x10fc21b86c08d5b 0xf2c6e483cc8ddb 0x1ee0f1807a9b93 0x6a20f1c57d0bad)) (q (w 0x17345a641a984fe 0x36fc1ab8e069c43 0x1cfa703c87d0832 0x14ec0b442298452) (w 0x6ce0c381b29c47 0xa5230cc1870c31 0x61c5304295830e 0x27ce0c389f294c3))) (q (q (w 0x3a149c1870525 0x61c4bc400f830e 0x4e0c3801292f3 0x2eea00bc187002d) (w 0x61c6544bbb830e 0x23fe0c388fe9953 0x2f2a681c1871a05 0x61c5264bcb830e)) (q (w 0x293610d873e830f 0x2932712c24d0e7d 0x2c44fc4a4d8b8e 0x1cba714c0251c4f) (w 0xa9c3384e2b801e 0x33266648d449c5b 0x1bba717c1d30a7d 0x340c0078e31802e))))) (q (q (q (q (w 0x2d32719c3a3073a 0x1c1a71ac3a3073a 0x38de00780170026 0x2d8c2ef81bd02ad) (w 0xfb271cc8bd0a4a 0x8bc2ef4e3b85e2 0x1fec06089a89c7b 0x38fe10a8d129353)) (q (w 0x14945b18e3d1c71 0x5846334b63917a 0x5c0098e2a98cf 0x5240a282469c57) (w 0x38f61a989f89c73 0x165c2918c050491 0xf2416a84e109ca 0x3c00b84c2980b))) (q (q (w 0x390e03683229c83 0x2e407188530c1d 0x22c43aa864d0d22 0x2df44a44e458e92) (w 0x2dfc3384e47854e 0x126c7228d9a9c93 0x314c70680250696 0x243c5b883af0792)) (q (w 0x39225b8c5a50e96 0xf2722ce4716d6 0xa242ef4e4780e2 0x177c15a8c9a9c93) (w 0x10c1f64c9b8a36 0xd4c45e8c9a9c97 0x326e1d7890f0792 0x3512726c57d0461)))) (q (q (q (w 0xdd41f64e4f8162 0x1d244588b711c9e 0x1aea727c3af0b4a 0x2dac42989f11be2) (w 0xebc1f688bd1ad2 0x11458d86ba93e3 0x27c407182b504aa 0x176c6b483ed0172)) (q (w 0x1d5432686910162 0x943a488b1117a 0x16943a5890f0792 0x10841998c53075e) (w 0x38cc19049f19c9e 0x1d5432680e300b2 0x22c41f682f105aa 0x19b2728c5a50e92))) (q (q (w 0x1b41904df19be2 0xfb417882d51c66 0x4b43c787491162 0x243c1e488591ca2) (w 0x27c41d785a50e96 0x2dc40198e4f082e 0x326c3638e449c9f 0xcb419488bd0902)) (q (w 0x1a443528b7113e2 0x1b1e2d2874b0eaa 0x131443982f51c21 0xb5c433816109c2) (w 0x2e41f68e4f065a 0xb5401286c70fbe 0x243c45888dd0792 0x1d543a587490d22)))))))))) (q (q (q (q (q (w 0x2dc41d785a518a6 0x4c71849f18162 0xa1c3384c9b801e 0x3043fc4e318502) (w 0x243c1e586c71c8b 0xebc4f885a50e96 0x27c606087ea8d8f 0x15da727ce4d0bb5)) (q (w 0x14a41028c330732 0x183c10d8df11b9e 0x130466d86cf0d7a 0x1a4435283af1272) (w 0x22c43a588a70eaa 0x16ac3a887390e92 0xc8403586f08d9f 0x222c36786bb007e))) (q (q (w 0x38d409b810f01da 0xdd46a284170842 0xfb414d846305e2 0x2c401986c710b6) (w 0x2d461b87491162 0xb5c16a83cb0172 0x16ac3a5890f0792 0x33c2367cb71075e)) (q (w 0xb5443481610536 0x243c1e583c9016a 0xebc36785ab0e96 0x65a019c0330d8e) (w 0x3043fa46c782f6 0x2dc606087ec8d9f 0xce1d780331351 0x1cc4d4c0750a7d)))) (q (q (q (w 0x1bc266dc1130be2 0x214c5ca4cf181da 0x2ba26e7c0bf01c6 0xa0c3da4ae9875e) (w 0x394629284d89be3 0x3512729c1611a75 0x395620c843b087e 0x395e57483750066)) (q (w 0x126421c8dcf16e9 0x1a4457483750832 0x1d2445887550c9a 0x8247034b758b56) (w 0x2dd42d587510e72 0xa5410680949b9f 0x1c40868113022a 0x4560408094821b))) (q (q (w 0x381a134c2691c11 0x22c41344e078572 0x19343a5890f0e92 0x39663a987550d22) (w 0x336a72bc0b11cad 0x914125859302c2 0xfc3064cdb8536 0x120407686f30de2)) (q (w 0x44c08780711046 0x222c6e787910276 0x2e406087fb0536 0x22c413480b5017e) (w 0x1d4c348864d121e 0x16ac3aa874b0e92 0x2dd4574885b06ea 0x208c01984190862))))) (q (q (q (q (w 0xce56d8e571122 0x108a134c35d0641 0x165c26f44238b8a 0x373e16c860e96eb) (w 0x8c21f4c9db07d1 0x282a72bc28702a2 0x155e2ab8d5f054e 0x3642505c0131c81)) (q (w 0x20404b4d5f85b2 0x40c53083a900da 0xa9c0ff89489c83 0x39760ef81789cb7) (w 0x256272fcd5b165a 0x336c0ad80790b26 0x22641258113048a 0xbe24acc13700f3))) (q (q (w 0x5e466dc6650d72 0x95427881e1008a 0x22c41d783ed1aea 0xaa423e874911ba) (w 0xcc2d287550d22 0x2e405f86168067 0x36bc2a885349cc3 0x398e2a685fa8a6b)) (q (w 0x229c48784c11735 0xce0198ada9ccb 0xaea733c1bf0461 0xaea6cec5fb1b3a) (w 0x15342b84e6996de 0x39b670d86ba9cd7 0x16943a488dd0c69 0x39be01985150a32)))) (q (q (q (w 0xe6424086b30d91 0x2c742b78209092e 0xcbc19a851310ee 0xcbe62985150672) (w 0xf1c5d98ccb10bd 0x847084335816a 0xcd41e680e110a6 0x17642eb827f0876)) (q (w 0x2ba440883390a26 0x193434887d70fe2 0x22f4453890f0eaa 0x84c3a488dd1162) (w 0x16ac3a586bd043a 0xcc28b83af0a32 0x5845bd885e866b 0x2d460e4339829a))) (q (w 0x39bc19a887f065e 0x1af410987510e72 0xce428b83af0a32 0x1fc42d5874b114e) (w 0xcbe56d80330fae 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,25389877416323669033009156),(5,1040455223477985427),(7,119860593524869),(9,119860593524871),(11,119860593524883),(12,657604719426961424),(20,7674638256168252850309),(25,544993836008136789),(39,999908530361467015),(52,972890232742617221),(60,626464157735285757266938298516),(61,1216014784571498502),(76,7674638250120938897544),(80,155035032051733),(81,15975249690491451768851),(83,7342691439533838475398),(88,67),(115,1711437685778645084),(121,9224371956933029675155),(127,7859141737249454235781),(134,42041297915283468525867320578510225541),(138,6494042131851214160008),(158,32040223829836485148057604),(159,218259904036963),(160,16913375373),(161,1121518367436087446),(171,1315079681447600132),(172,1315106069726666756),(180,810742502202318980),(181,68010194880076613185478804),(182,1026919682362613892),(183,1026919682631049348),(188,1324114368627269638),(193,95668787273862),(194,126455515504774),(195,1040433780048076967),(209,1806001728584532012),(212,1387212600152334356),(215,7748766872050630666602952947974206),(216,113945870734198511432958029),(217,102266259734690),(225,8523422683936004055175),(231,8523224517304988532871),(233,1067474069577007252),(241,1711436585126035507),(245,4564057206446336809721012212007047),(257,4464580473187327016977),(274,38388006967746293205024828),(276,124826092322162294972129317),(284,13209409045030117236743),(288,626468994951359375908892221589),(295,170431214927919),(299,31435871731117794966093862),(308,1067465824917815432),(309,126035017979635242799349786),(315,999894785526513806),(317,136903627808952),(318,1126004373065261234),(329,1139514621721690274),(330,139100905914530),(332,262468981064678267941168398340),(338,1819524075560099884),(353,80273342496835),(357,125908847091925),(358,887298196832829572),(359,896305396087570564),(360,950348591616016516),(361,124804368744580),(365,1459212463857246212),(366,1459221259950268420),(375,1026937276964839556),(379,1468220762757849094),(380,1468229558850871302),(391,1035945575865442438),(405,38387453493361538668937248),(407,544992735355641908),(408,1130525566757953671),(411,1878068121400131637),(413,15053020595190753755202),(415,923326993851793540),(417,932334193106534532),(418,986377388634980484),(419,119860593524899),(431,124809670992077),(436,13208413748962578186278),(473,414377899525931028),(488,102767402561860751554420756),(490,25692699239116721896177684),(500,1932095923027591238),(504,188022797295683),(508,999917878962077846),(511,123709488226454),(513,1139534415213011092),(529,126035128804232467466305562),(585,1008928926440472731),(595,9335178524913900683425),(609,92368775725188),(611,15436906723),(636,1121527164602957921),(639,130857387475110),(641,15385147564608570695757),(648,96723805720281969877630980),(653,15385147574503235821645),(654,12987079838376689066064),(655,20805115966),(656,11363464594523140005933),(666,19185152391607914250528811554991752555363151794259984109781036),(667,13429788191944442740780),(671,130307430383788),(672,138554371571884),(681,13503521126143398363182),(682,13503584177088541343790),(683,110628150043578852197384245),(685,16040902862),(686,16040902830),(687,16040706222),(706,17181909207),(732,108505778346419773464436837),(733,9335174032859279843512),(750,309521885785468468857410125844),(764,14093884496543895789647),(772,2435051291319650533380),(773,2150158270771006118218735340797956),(774,1769950938648330244),(775,1787965337157812228),(776,69277622050917),(777,124831995244237085143629843),(778,1823994134176776196),(779,1842008532686258180),(780,76171514145718916993065096),(781,15385147558008749203476),(782,68725651447861),(783,176477455401030),(784,11843318661460032880688),(785,15680241429891399680048),(786,14093884489945752133694),(788,3252489),(789,3318025),(790,3350793),(791,3318031),(792,3547409),(793,15384953880132746117139),(794,210015244730478),(795,1751958533056086060),(796,1769972931565568044),(797,3252501),(799,3318037),(800,3350805),(803,3449113),(805,3514649),(806,3547417),(807,3186971),(808,3219739),(809,3318043),(810,3350811),(812,3219749),(813,3252517),(814,1819482839713095684),(815,3350821),(817,3252519),(819,3350823),(820,14352044320389790793794),(821,14499618272979467206722),(822,1783483730447679532),(823,14794766178158820032578),(824,1819512527466643500),(825,1842030525603495980),(828,11252991316006586122306),(830,270245118056071188),(831,810740300292784213),(834,115154169283443240294711316),(835,75264709141078651300274302),(837,3449143),(840,3547447),(841,14942340130748496445506),(842,37480611392548597437677612),(843,3350845),(844,80273342496875),(850,3547457),(851,3187015),(852,30225949706249592599789572),(853,3252549),(854,37480390189264943884836868),(855,3318085),(859,3252551),(860,3318087),(861,30830486412040401280090116),(862,1878068121400131634),(863,1945622115810689074),(864,14610298737421724516418),(865,3318097),(866,3318109),(867,6789190041979644346503),(870,1026900988382969956),(871,98963563388949),(873,15385147560759206117436),(874,69824693051424),(876,20804427814),(878,176473763905544),(880,3449175),(882,9445872500154570481824),(884,954843394345042004),(886,119688268305299409180672066),(887,1134987379439861884),(888,80273342496894),(891,80273342496880),(892,963850593599782998),(898,3514721),(899,1035908187637710950),(901,1008886589873487968),(903,8458064417648051617995524340817952),(904,3449189),(905,3481957),(908,309521886228302928163606331430),(910,3449191),(911,3481959),(915,1711436585125773371),(916,56494461720635688689786308427396980797),(919,810728206269186100),(924,3481969),(925,136904701575352),(927,1860053722890649650),(928,37783101318059662709923844),(929,544992733543399456),(930,9335065928322052685958),(931,51177427936563469212387987540404125700),(934,4686036011203349512284),(935,9335065929974743187604),(939,1117012568181407864),(940,29058646066),(942,3579091736498750930976),(943,25703202866),(948,227057674731558),(949,9445872513899271258316),(955,77380587534781988810170516),(958,544992733543440404),(969,206716307120231),(971,13245334269153927553118),(973,1108005919353659542),(975,8449437547607555735699),(976,9445872495206566863053),(978,1040449722765156487),(980,13208440776058035019846),(983,29058547750),(986,544992733677715488),(987,990910679572062229),(989,544994935452770340),(991,1878069770868924493),(993,307042076661112988414421516332),(997,1035926878865449012),(1004,13208422760010325221414),(1010,544997684298629137),(1017,9445746397716005183648),(1023,118211795656837),(1025,1026919679208005684),(1027,125352782274665),(1029,1135032458745421929),(1030,7969885260333301702821),(1031,1026937271394050132),(1033,32040297616812779986280454),(1034,126451958227045),(1036,572008835561726014),(1038,1116972980930379896),(1040,11400641839687277518884),(1042,2213848007116409045024),(1048,17614238573116594006839822205619388460),(1057,12987070831176427241489),(1065,1540401502701559815),(1072,3925084980185476497832361012339842531199385632),(1078,13208337187768711503919),(1084,564555066070044689668406050948),(1086,13577312602189103489072),(1088,9445746397716004733073),(1090,2619734905938841247748),(1097,12618036870511105556559),(1098,1139548160517644476),(1099,2892057),(1100,846777897163497605),(1101,1720444885033271358),(1102,188022797295701),(1103,779213455983067284),(1104,37783433336941040001228877),(1105,14094852773211955454014),(1106,6247229765882061438279230744051718),(1107,3416421),(1108,279807698323500494243930701892),(1109,108313439240333),(1110,1387155418501308469),(1111,169330495422517),(1112,3383639),(1113,3383607),(1114,34087410860040),(1115,34088216166420),(1116,34088417493012),(1117,46733405364256),(1118,3416445),(1119,37782916796576829731733536),(1120,923334691372802184),(1121,130857387319462),(1122,14093884496544566927422),(1123,23018602504),(1124,20804755518),(1125,1540401502702059582),(1126,188574767759422),(1127,1013432525396541492),(1128,188022797295667),(1129,1445708812874547232),(1130,1130524467246309524),(1131,115461677079162465094197310),(1132,20804255797),(1133,12544348973408069525524),(1134,3383679),(1135,3137917),(1136,6936791021115222950025),(1137,972894631594459269),(1138,972894631594729605),(1139,3121521),(1140,309521886228302930912586989648),(1141,1121531561642467497),(1142,13208364209916567396422),(1143,977380083239649332),(1144,3137913),(1145,69827377963102),(1146,423388948346871828),(1147,563012082002665504),(1148,12950091770787864870978),(1149,117659019255903),(1150,38387896273767753061204000),(1151,1121523316177952936),(1152,3121461),(1153,1153058408301502633),(1154,111225640025578959729721392),(1155,1445708813008764960),(1156,7932847631706153353351),(1157,33249297426094277889024070),(1158,4612231016111485501508),(1159,3416405),(1160,29319919527918515347783700),(1161,1878030185027371028),(1162,3448953),(1163,544988887400448032),(1164,1589840494832894014),(1165,1108012517094514854),(1166,2892097),(1167,169878707732528),(1168,1040450275608510614),(1169,1720444885033402462),(1170,3449173),(1171,7674768869354546274440),(1172,14094852773213029253207),(1173,1004421478052577416),(1174,990910679573217485),(1175,544968543817842724),(1176,9076798003793396162710),(1177,8302025743848535875744),(1178,544983389372448788),(1179,1720444885033402430),(1180,1012738319093439253098075930628),(1181,122060287959175),(1182,210015244730462),(1183,210015244755038),(1184,77380587521269540660617424),(1185,114861087508177387602190381),(1186,3137857),(1187,66524480405536),(1188,66524614623264),(1189,69825498636336),(1190,38388006967746290587664416),(1191,136905708282040),(1192,2629943),(1193,1112492474403037332),(1194,66524010545172),(1195,990910679573176468),(1196,626465670073169912319400288404),(1197,169334790332452),(1198,136905774579798),(1199,14130714927699797540944),(1200,3023207),(1201,571984643688284192),(1202,13171484234767120597040),(1203,262470492037476332793191841836),(1204,9076798002144061571207),(1205,103366442524819),(1206,968383332164452484),(1207,20805214270),(1208,1013430876867567764),(1209,7342632896587577229447),(1210,990912327162527892),(1211,1153060609606779061),(1212,77380587498732848208527522),(1213,14093884491596093440062),(1214,1139529467276443796),(1215,563017031751532604),(1216,118761014739080),(1217,3416373),(1218,999887088206897294),(1219,37782769240641937435402317),(1220,12581165904211053658180),(1221,257522057164249056065618214932),(1222,1108004270019068039),(1223,4685968442362444513312),(1224,169878573416480),(1225,66498779274588898083504276),(1226,69219120699700039325655188),(1227,3514709),(1228,257522057164172478927826354196),(1229,1153058410314768553),(1230,9335065929974743072916),(1231,101166412488840),(1232,3449209),(1233,136903627808903),(1234,130307430326444),(1235,1747442840008957956),(1236,1067478467556286605),(1237,1711436585126027349),(1238,3383655),(1239,4685909893919564873760),(1240,22884286472),(1241,15384967400829514850324),(1242,314474553079809160784839688240),(1243,1040432680804884615),(1244,1126021967399051411),(1245,20804788274),(1246,105792446630003549779116070),(1247,34088887427104),(1248,21542207508),(1249,1391681012522254396),(1250,9076816019291618558130),(1251,125909249663140),(1252,118761551667348),(1253,2287666510258040504352),(1254,1445688469291941908),(1255,963839047049715798),(1256,8449559153044570308740),(1257,3121463),(1258,170432825540646),(1259,571990141380640800),(1260,572025878327296032),(1261,3514711),(1262,67707742001203571661652110),(1263,125909249728676),(1264,1400688211777126460),(1265,13540387581146570522690),(1266,2271904730338006202848682145497134),(1267,972894631594852445),(1268,314473646385412919117069566022),(1269,3137847),(1270,572024229798355031),(1271,37783433305411993916112928),(1272,1008905279020638229),(1273,1135033015347019972),(1274,959382182504931349),(1275,169328817643556),(1276,262473514794756239832709087236),(1277,7708197100478707265419444872511524),(1278,12618144956902162448454),(1279,16980336855),(1280,1139536614974398660),(1281,175930383663136),(1282,1139536614974398628),(1283,9335160511064610136211),(1284,108210298332288151586324518),(1285,119860593524904),(1286,38387896215219308503482400),(1287,170979897262150),(1288,1715922041267961924),(1289,101716705206406),(1290,170432825565222),(1291,114861087508177387602452557),(1292,1711437685778513980),(1293,1387199404939059250),(1294,3579091739246321958944),(1295,12416516149),(1296,14020088513050473963612),(1297,2287666510258040471572),(1298,27716468774),(1299,1544788004811014176),(1300,140754200477909),(1301,136903761199188),(1302,945879281988109298831693619220),(1303,14020088513050473570349),(1304,4612235516959716245536),(1305,4612235516959112167456),(1306,34088081948692),(1307,423386199231971366),(1308,11806425173860825923616),(1309,1711436586065731629),(1310,7748821399743546596138860742688828),(1311,1585329197751713809),(1312,3137895),(1313,567044848352715553701045698645),(1314,940889140318006132845229064284),(1315,14020088513049064480837),(1316,1531305793096949828),(1317,20804182054),(1318,1860055372158091323),(1319,18791604256),(1320,169330495365156),(1321,3547445),(1322,1711498158918287452),(1323,37783433354950489835978772),(1324,114860497212369227316109332),(1325,8117490733720645353617),(1326,106389641590200916993515552),(1327,13134635782615975370820),(1328,103915996954786),(1329,279807093712985204193264795680),(1330,9335065929974743187652),(1331,1126021967399051474),(1332,2810165),(1333,2531609),(1334,102770058244436240212721684),(1335,1387155418031472676),(1336,846776246755033139),(1337,154485544845344),(1338,1139536614974136484),(1339,1720444882952634419),(1340,828759099802157095),(1341,391859901523296276),(1342,1878034033519509524),(1343,136905708183736),(1344,391858252256002086),(1345,22884384788),(1346,414377900465455124),(1347,14021056788617746849869),(1348,68725986992181),(1349,1031448573777313925),(1350,17614238573116593933007782423428120580),(1351,188022327394355),(1352,1261037034869424133),(1353,990895282853150867),(1354,311992929939422362203222278210),(1355,15790975944126590918748),(1356,314474553079800153585719427120),(1357,1400652473018236948),(1358,34088081997856),(1359,140754200477921),(1360,140754200355041),(1361,7674633757517434462344),(1362,1013430876867526816),(1363,32988570320916),(1364,175932665479228),(1365,13134568226422339821604),(1366,16040648878),(1367,15237506058024617959494),(1368,9445746396616225054880),(1369,14093884496544566927454),(1370,9445746394417134698656),(1371,1121523316177813670),(1372,309519165960709828213360525348),(1373,74357239914028594649227462),(1374,9076811514592278274246),(1375,9076770979995400183955),(1376,31435871780660140451610662),(1377,136904701649080),(1378,314470321470415540720478142508),(1379,1112492474403037348),(1380,38388006967746293205008422),(1381,13171484235866900856880),(1382,13208422760010325221446),(1383,9445746396066469306528),(1384,14020088513050473963580),(1385,4686036011203080978492),(1386,66526292648006),(1387,25703686248),(1388,544992735825420370),(1390,1139548161390158012),(1391,972891882009985093),(1392,4686036011203080994878),(1393,1035944471051493460),(1394,1035945576267300947),(1395,1108012517093875847),(1397,1022420481855627428),(1398,1022418282630906004),(1399,8781690634858913120422),(1400,127008761372838),(1401,25569468520),(1402,15348200036564627947600),(1403,9150521906049252991096),(1404,13208364209916567396390),(1405,1040450275138142343),(1406,23958855784),(1407,111225861386506744800010288),(1408,8117414159882596286597),(1409,8412688191692588884104),(1410,1071978770998018193),(1411,38387564200851427920691238),(1412,972891332321771656),(1413,1108016365720871110),(1414,140754200305848),(1415,126035128867289459990429732),(1416,130307430383781),(1417,77380587620352029118365877),(1418,123314603042287727034376258),(1419,7822234720708013883476),(1420,111225344864159682825683021),(1421,767554864691482108957974118404),(1423,968371786755506323),(1424,1013431976714764496),(1425,14429888659),(1426,1000371008844328908165869068332),(1427,9076770979996205965462),(1428,136348636741648),(1429,38388006895683750760792096),(1430,20804255763),(1431,1531305792627163204),(1432,12987079838376621940768),(1433,130307430523052),(1434,207263780880446),(1435,1153060607593251003),(1436,120960709206164),(1437,120960709206197),(1438,20804788277),(1439,990910679573217461),(1440,1139529467276443829),(1441,1139529467276443853),(1442,1117015317564457080),(1443,1116972981131706488),(1444,911158024905821670478988050469),(1445,15101255815),(1446,119860593524862),(1447,936845490254913669),(1448,6494033124651959386247),(1449,12987016787981905797152),(1450,107602810228512541761093668),(1451,7748752081750438496603893685411872),(1452,194072325898302),(1453,1139548160517439581),(1454,12987070831176964505632),(1455,208924121587772),(1456,14020097521898996146236),(1457,567639507381552512827405122272418188140548),(1458,990910679573217301),(1459,208915598762076),(1460,8302034753247350726816),(1461,208915598639163),(1462,1117010915222388856),(1463,1720444884831576111),(1464,1026919677798555669),(1465,9150431836806961201300),(1466,129757741473956),(1467,127008492937429),(1468,1108007568553975958),(1469,1603340298196131876),(1470,20804149295),(1471,14020966716625668907040),(1472,923346238124064922),(1473,123314344747336099095494722),(1474,13208337187768912715823),(1475,633901773121805020831254225044),(1476,1153060608197435573),(1477,886471457437845056170932953120),(1478,66522601127944),(1479,66527433064456),(1480,13134568226422474448964),(1481,13134550210374026240036),(1482,20605184100368234123130393486312914948),(1483,77380587498732848476881044),(1484,210015244607582),(1485,881516070503235683983752314957),(1486,18858582120),(1487,1108016365720871127),(1488,115465402853049207104331808),(1489,1153060608130326709),(1490,1441221708136013856),(1491,940942028867007175288410374204),(1492,108312969494662),(1493,1026940575633997924),(1494,127008023158934),(1495,20736901140),(1496,990909030104334517),(1498,1720444884026376251),(1499,4686036011203685048382),(1500,8412683654554367066212),(1501,8043748802220791185540),(1502,8744783632612264771732),(1503,2271899778577775274351287710793772),(1504,15053047628335000698926),(1505,23689691144),(1506,981902380337037398),(1507,1531274456948449348),(1508,34088887255060),(1509,9335115471767049961634),(1510,29058400264),(1511,309519165813126866775161995317),(1512,11363649242107861958661),(1513,1040450275608494216),(1514,2941239),(1515,122408425186410819356295234),(1516,119688342092277903713206338),(1517,12913288357382778961998),(1518,1121517267924459668),(1519,1400689310483333182),(1520,12987070831177568526368),(1521,15237452008780970213426),(1522,103366442524835),(1523,74357461301979076122427542),(1524,119860593524848),(1525,34088887402544),(1526,7859209291242790887558),(1527,8120434708),(1528,118761014304901),(1529,1711436585126035547),(1530,1108004270019068111),(1531,972891332254245000),(1532,8412688191692588777604),(1533,27717001310),(1534,9076838540037124849798),(1535,118761216065669),(1536,8412688191693260423366),(1537,7969952822025031950483),(1538,63145226386079993468115362949943173202),(1539,9076798003793396162695),(1540,69823657410009289765077124),(1541,29059604542),(1542,118761215557703),(1543,2292182188181463838263381710028846),(1544,9187469459386929709237),(1545,16040730798),(1546,544988887534764064),(1547,941318849084227616),(1548,108210667240147478122979360),(1549,1441220603456888864),(1550,1139510223473770644),(1551,1468220762757849127),(1552,1607835650211070020),(1553,1153060606586691772),(1554,792726454291169289),(1555,170431214927879),(1556,51509735027119074660946957828498800644),(1557,7261909808262209505806627541467175),(1558,13208337187768711651407),(1559,828755249295925287),(1560,828761849185075237),(1561,175925887344657),(1562,8412683654553561759844),(1563,1531279404817883141),(1564,28253823080),(1565,4464580493531446640672),(1566,4464580493531580956704),(1567,9187586565073077551230),(1568,1711436586065690677),(1569,1697910392141512736),(1570,140754200207544),(1571,9445746397715736682656),(1572,1153045214162182304),(1573,1724945734069534770),(1574,69827377741911),(1575,66800826099900788803485832),(1576,1035950524204638342),(1578,1544804499364626494),(1579,227055460081746),(1580,3579091739247999860768),(1581,188024743510103),(1582,125355600846953),(1583,227055460081749),(1584,111225344855152483302244369),(1585,34156139369260889183354897),(1586,118761685311583),(1587,8449491592453157101716),(1588,108864805601361),(1589,92367097765991),(1590,126455112474729),(1591,140754200355000),(1592,9076770979996407218326),(1593,99517077823622),(1594,959366237707739270),(1595,1121527164602982497),(1596,1121523315238371524),(1597,314473646385435442613838397520),(1598,1441220606745362485),(1599,572025879736934453),(1600,1031448024491663570),(1601,423386199433150484),(1602,9445872506202488479932),(1603,1616862093402554430),(1604,267426484283635822124312592404),(1605,13134590746619634556964),(1606,563003285842878496),(1607,572025880273862718),(1608,1531276106215890964),(1609,8744783630414852522182),(1610,153937332576288),(1611,3088695),(1612,227055460081702),(1613,1135026966690889852),(1614,8120680501),(1615,169328817643540),(1616,1031445275242807444),(1617,990910679573217413),(1618,1139529467276443844),(1619,1013430876733325460),(1620,1121523315976626344),(1621,18791276564),(1622,34088887402528),(1623,188574767784023),(1624,9445746396616224669841),(1625,129757741859029),(1626,981901280825409620),(1627,138554371571901),(1628,3375225),(1629,16040706225),(1630,1121531561575358633),(1631,120960776315013),(1632,8449455565305607004329),(1633,34714098371530974360876913147404806476809793323014),(1634,562984041838952480),(1635,188022327394323),(1636,2150173131189928839054456693186604),(1638,8302034753247350751377),(1639,8302034753247350358161),(1640,9224385468831423414426),(1641,8449455563656138137748),(1642,139102651064525),(1643,23018848306),(1644,127008962683044),(1645,1328617970402385926),(1646,1153058410315129045),(1647,9076770979996205637767),(1648,1031443076219551892),(1649,8120434696),(1650,8523368657784919343254),(1651,95668787273879),(1652,16040730801),(1653,1040450275608395912),(1654,959359089606967428),(1655,129757741752484),(1656,85221144821886),(1657,38388006954232195318513696),(1658,36875853429412795251048468),(1659,1544801748974714930),(1660,140754200355032),(1661,9335174021313602404500),(1662,972894631594926228),(1663,193520556802128),(1664,38388006954232195318456352),(1665,123709689569415),(1666,227055460081726),(1667,1013428677710069965),(1668,188022797328471),(1669,15385147558008279416877),(1670,1121518367436087431),(1671,169333179981877),(1672,1540278906819764231),(1673,1697904893777821703),(1674,9076798001593970114695),(1675,1720444885033295959),(1676,1076479071486328968),(1677,1153045214564942040),(1678,1153045214430691423),(1679,972894631460708550),(1680,1720563082667499607),(1681,1387190602873348146),(1682,140754200232147),(1683,1153060607593439420),(1684,14093884498193632993367),(1685,66527433064468),(1686,1108012517094137991),(1687,671102870770851908),(1688,1031445275444158612),(1689,990910679572709523),(1690,188022998655063),(1691,1121517267790217364),(1692,1031443076219043987),(1693,127008962543780),(1694,188029843783767),(1695,1067471872701530248),(1696,188031454339154),(1697,170982581944430),(1698,311992929976338370547801489474),(1699,1139536614974202029),(1700,125908511531156),(1701,125908377297060),(1702,1153058408905744568),(1703,16711868600),(1704,228704257720390),(1705,1031448573509214404),(1706,107598567378292548068548676),(1707,3791296842547965798877896812522907600360095748),(1708,12987016787981436035104),(1709,20804059155),(1710,15385147574503101579341),(1711,17614319690375003757757909580850020358),(1712,37783396483986938831609892),(1713,7010555477762455486575),(1714,1139548160517742780),(1715,13577312602188096593959),(1716,1711436586065559597),(1717,69823015329840),(1718,999917878961578119),(1719,3969686470582679748221268326546125840978395172),(1720,1040455223679320279),(1721,1720444884026613847),(1722,1720444884764966974),(1723,2576128491667288936085707345477676),(1724,37783433377473434231472176),(1725,1022438075987951764),(1726,1585320401457225760),(1727,126452360929359),(1728,30830043577577798159613956),(1729,12876304794493026664514),(1730,262463237744553761983627837444),(1731,1747451633954234372),(1732,3136225748696426758176),(1733,29319808824936074953621524),(1734,136905774579814),(1735,1008926177124515936),(1736,262470492037476332790507159556),(1737,1697917539638370342),(1738,262472305979671137239970709570),(1739,113945944521174806136946767),(1740,1040455773166313607),(1741,119687567288493311217205314),(1742,63478060952964682481458105457817665596),(1743,8744770122914773704864),(1744,38388006967746290587762736),(1745,1188989336503263236),(1746,262460819450183652363227676676),(1747,130857387212871),(1748,262474119257666047147430658054),(1749,563016479982395452),(1750,63473212966837899439544735333379162156),(1751,14093884498193834369086),(1752,38388006967746293205024816),(1753,20771479616327491572077834781940203566),(1754,1711436586065633325),(1755,9076811512942943682758),(1756,1013428676702904456),(1757,815249400095998013),(1758,421967749342159459622588177011004198264836),(1759,307041169819187842248950251586),(1760,66526963548208),(1761,175928370511920),(1762,846777897163456563),(1763,972891881876037777),(1764,6896266878942124250284575321800708),(1765,18777597050402363529304283675741339692),(1766,1315079681447600149),(1767,119989614221898740825997318),(1768,66526963531824),(1769,1842030525804879918),(1770,69826371133527),(1771,51509735027119074660960470826538598421),(1772,20737146933),(1773,1711437685778645052),(1774,1540300898059345990),(1775,1531292598890307652),(1776,210015244632123),(1777,1720444885033427047),(1778,14020088513050138288205),(1779,8302034753247149031569),(1780,1711436585126060123),(1781,8276094665860639745236720700375072),(1782,1711436585125765173),(1783,18777495616067495222851165422361100332),(1784,4612231011161065611296),(1785,2150158270771006118243477641109550),(1786,14093884498193834369118),(1787,7221260808527771840269031099957252),(1788,1441220607819104301),(1789,111225344864159681416142893),(1790,887275652884635668),(1791,8302034753247149424800),(1792,307041169819187842248950194242),(1793,30225949706249592599814150),(1794,3763487110841554223108),(1795,500916249433730844350698202408922259103777),(1796,6937425968304303876752357196316692),(1797,8458775002182810373307018299220034),(1798,544992736026787920),(1799,115463853326546466148769854),(1801,1376319),(1802,1387164214124453908),(1803,208915598770235),(1804,227056332455986),(1805,13577312604388730724423),(1806,14093884491595489198127),(1807,7305658333200229924999),(1808,1139548708260118654),(1809,76473302878739515617616004),(1810,15237560097920202039335),(1811,32040223973969267557703684),(1812,32040223973969267557703701),(1813,981897982156111924),(1814,1819512527802286124),(1815,8744783632613338513556),(1816,1819512527668027438),(1817,1135030815786934396),(1818,123709689569406),(1819,1035947774888738918),(1820,101167217795220),(1821,188029843726418),(1822,269902968788186869195096997892),(1823,1697904893777846279),(1824,557130146101880467024174555281),(1825,972886384317898897),(1826,1135006070466060309),(1827,7231862348606625349765),(1828,1711436585126035509),(1829,1540278906819518471),(1830,1387176309222187044),(1831,114859316620739711664037924),(1832,107599010140684363212816420),(1833,1040457421158785193),(1834,311998672742916423160309596226),(1835,1387164214124494893),(1836,13909322460971963793428),(1837,66528037167136),(1838,1324114369768120326),(1839,1396277519539396614),(1840,1842018981268070406),(1841,14093884496544566591535),(1842,126034354081518715711144013),(1843,11363685274753373192237),(1844,115464222261428487344062511),(1845,111225861386506744799559727),(1846,61146779985817827112740733444427923460)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2714537,get4 s2714537 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2714537 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xebc2d283370e95 0xcbc01985170a32 0xcbe55684fc8067 0x50627281410079) (w 0x2b4219ac15d14e9 0x7bc093433791ce 0x1dcc49f433983e2 0x1ace23b889d13b6)) (q (w 0x7ec1048b290331 0x91405a8a569023 0x21c46bb88c3087e 0xa0c14585430a9a) (w 0x35e44da8db104fe 0xebc44385251022 0x313415485c30162 0xce453048c38066))) (q (q (w 0x88405280ab048a 0x11bc461805101b6 0xf943de8137189a 0xcc35988570066) (w 0x230e22887568673 0x9fc44388111af1 0x7c40f7812891cf 0x239e3de8a6111ce)) (q (w 0x13fc28182f11aa1 0x150c2a6887112ce 0x26d46d882830516 0xebc44388111af2) (w 0x313423e847b0162 0x204601985c30552 0x398410e8dcf0799 0xebc26082f50d7a)))) (q (q (q (w 0x25ac40e49b5921e 0xfb44da887102fe 0x140c70589db0d82 0x5c412a86890d1e) (w 0x11f447388991022 0x4dc626846f08f6 0xaa42e180b1075e 0x1acc42b45038066)) (q (w 0xce619c80330a06 0xfb46f483750901 0x1c3438988b10ec6 0xebc54183cc8a07) (w 0x239e39c86e29023 0x26d61d4820f15ed 0xce60198339111d 0x83404b89a91795))) (q (q (w 0x20744da8af700fa 0x2ca41d48079018e 0xa6c44c812d0f1a 0xcc44684c90f7a) (w 0xcc42b89a98256 0x12343ab4a838862 0x2ba616b8dbe95b7 0x320c408847b08fa)) (q (w 0x4dc4478079016a 0x10c442b888d0536 0x2a0e05880331506 0x26a403c80b51509) (w 0x2a0c231829b026e 0xcc44683af10ae 0x11dc657889c80f3 0x1e4541c88f1353))))) (q (q (q (q (w 0x139203cc3390066 0x12e41d183170a82 0x31342378137096e 0xc5e2e9888f0c06) (w 0xce642b8161052e 0x243c32589db1c11 0x223a58ec6890d1e 0x2c741288bb38552)) (q (w 0x92c12180b50426 0x2c4218833918a7 0xce6019886502c2 0x41c3b38c0b048d) (w 0x223c18b82a91432 0x302e0b0829704fe 0x21f42e2852b1a89 0xadc15a85db0bbe))) (q (q (w 0x94439c87650552 0x2a1458e86d7132e 0x2d410988f50796 0x221c605824b0486) (w 0x58405883af0672 0xce6019885710ca 0x1e419c86b3111d 0x1845a843398066)) (q (w 0x2d4614d8c528d67 0x2d42566c5451599 0x223443281610162 0x14ec0d94b518066) (w 0x314e53a81b29817 0x1e603c833916a1 0x314a19cc3051605 0x79c1498cc115d6)))) (q (q (q (w 0x1b1a581c1970336 0xe416681b3168e 0x90c2708a750442 0x1ef4660824b15d6) (w 0x297c5104b5182c2 0x314e106819894bf 0x224c19d82390c2d 0xdec17783269983)) (q (w 0x1cf2665cbf9067a 0x308426a4d518d4a 0x5844cf8b029843 0x2be41268dae933f) (w 0x2c0e4d688dd0e7e 0x65a6e7cde310c5 0x39aa6f1c05902e2 0x16043ac4e1196de))) (q (q (w 0x11435d47598db6 0x22c412a83ed1cdf 0x39c638b870d0d22 0x2c3c739c68904a1) (w 0x394426983c70b02 0xebc05c80bf1ce2 0x3846d183ec9ceb 0x368e32589db01be)) (q (w 0x1bb4610c2d71841 0x2fc730860f0676 0x3ac0514e778172 0x39e60db85708147) (w 0x29e60fd814d14f1 0x149405a8c311ce9 0x4b41048a349863 0x4dc25a83a90f0e)))))) (q (q (q (q (q (w 0x11f46188a570862 0x14941548c4d08de 0x217443a886f0b86 0x1e1e05883af10e6) (w 0x95e17a817704ad 0x313423e847b1cee 0x13041d788890552 0x86c6258bb49863)) (q (w 0x15f42fd45cb8b96 0x39ee46e8c4b84a2 0x1c5c3868e7d8d22 0x206423e847b1ade) (w 0x39fe1d782a90b96 0x30c42a28a6103ae 0x38e41238245029a 0x12d2618c4c1016a))) (q (q (w 0x41c21786f71a06 0x91c07c80c7019a 0x16342c58587158e 0x2cb40bb860e81f3) (w 0x18a46d1868f04aa 0x262c16b82d90d82 0x11f423d80f9029a 0xaa4626813708de)) (q (w 0x3e626083af1112 0x17740ba82051aed 0xebc2e18ac91b62 0x39043c741078552) (w 0x4ac09681070f82 0x2b1c123827f1792 0xaa42e588190b1a 0x41e1d784c10a8a)))) (q (q (q (w 0x5d412a8bd515f1 0xaa4083814d1cfe 0x30c407c85450982 0x18044a7858d082a) (w 0x1bec28140f9961a 0x1c34458889d1272 0x2fc123814d1916 0x14941d780b50172)) (q (w 0x1bc403286c6820f 0x91c53080c7019a 0x140e3e2858d158e 0x22741e582f31ca9) (w 0x1c54458899707da 0x140c0a68c8b0e1a 0x22444458525020e 0x163424a83af01f2))) (q (q (w 0x3e65868601129e 0x2cb470480bf1271 0x19344878e0b0dc2 0x1db43b78c4d0d22) (w 0x219c6e782a90eea 0x18043c380f910d2 0x2b0c58684150b1a 0x1e405883af129e)) (q (w 0x41e03281ce81f3 0x304c19e82ef0641 0xc1427f81ed1976 0x73e032817f136e) (w 0x92c10f815b0365 0x17765308503848a 0x382c123868912dd 0x95c73b8e61029a))))) (q (q (q (q (w 0x11ec23e83af0982 0x31ba363c0b51032 0x1b1c42786fb8c0a 0x1a3c59646c790b2) (w 0x19c238ac6171b46 0x1a4c2e58b85040a 0x13042dc85451b62 0x31bc52b884f087e)) (q (w 0x1b1c42a86050a4a 0x213423e847b0b86 0xaa44d4881910b2 0x3e403c80b1075e) (w 0x1ace10786b28d8f 0x259c30782a304ad 0x11d429985311b36 0x22c44d68cc08f0f))) (q (q (w 0x177c45f875b130e 0x25be260843b075e 0x92c4b3814d1841 0x25bc13f82830516) (w 0x316423a8c8d0f0e 0x1e1e26083af0876 0x95c30a865d1ced 0x13043c3819d054e)) (q (w 0x323405f80b9016a 0xebc21d8c5908ea 0x18144cd465d8262 0x25be42980e28f0f) (w 0x1a4432688b11cc2 0x22fc3b3875b162a 0x4c4646843b0bbe 0x19746c68786930f)))) (q (q (q (w 0x3e4363885b0162 0x1b7c49c465d80f2 0x1b1c32e88689273 0xe34179875c8cbb) (w 0x1974448475d88ea 0x10ec542465d8d8e 0x19745c2c8911593 0x1b1c42d83af0262)) (q (w 0x399419d465d81f2 0x944730884f0d12 0x11ec109803f039e 0x2064122870b08fa) (w 0xaa414d889912d6 0x2c41d783c5109a 0x1c2a363c9a9016a 0xa6c44c896b039e))) (q (q (w 0xf14618c84f1843 0xb5c1ab8c889b9f 0x373c2608dbf1913 0x373e42685d3075e) (w 0x17ec0e784f1109d 0x22644b5857d0e16 0x95412883ed0536 0x1b4434888b111ba)) (q (w 0x11ec6e783cb0db6 0xf14154881908fa 0x320a6e7c0b1075e 0x373c23b8e418262) (w 0x149c6cd46c78d8e 0x1e445c18c6318b2 0x183c43a820d0eba 0x73c0cc888b1cc2))))))) (q (q (q (q (q (q (w 0x1bc40bd803f00ca 0xa6c44c896b0bba 0xf1405a80b9017e 0x4c43e28869075e) (w 0x183c30987149b9f 0x22644b586f1007e 0x366c32a862d0536 0x190c21c82d91706)) (q (w 0x2a144088d8b08ea 0x4c46e78c831956 0xebc363886910b6 0x3e607c865d0162) (w 0x184e26f82e1196d 0x253c2c48ac709c2 0xc6c30c465582c2 0x16f40b08c6715da))) (q (q (w 0x15240ba84f48cbb 0x1b1e2958db28a93 0x584123858d0cb9 0x94c5308dc48cbb) (w 0x1940cb817102f6 0x2c7406380cd0e16 0x36ce05a80b10f56 0x36cc09889a91709)) (q (w 0x19540b084c9075e 0x3e403c865d016a 0x2c363008b0c8cbb 0x2e1638580c70f3d) (w 0x38e4633879f0599 0x26a406386f09b67 0x2c345c28db31b8b 0x19744cf806500d6)))) (q (q (q (w 0x5a03cc07901f2 0xf2232ec45108c2 0x15e454b49899312 0x14941e48989132e) (w 0x15dc6a882be952f 0x1dec6e7c12d0412 0x2c8273bc38b0752 0xebc54b8b218862)) (q (w 0xfb409688c69cff 0x16403682f10ef6 0x39fc16a8327063a 0x10541d785251cee) (w 0x3822463c0330fee 0x243c70586e11cc2 0x1dd43b6876f0c9a 0x1cec3f782571b5e))) (q (q (w 0xaa4626846f118e 0xebc20a87fb0fea 0x1fe401987f70162 0x2a5c3fa4e0b80f2) (w 0x382c3f587f90876 0x25ba73fc079075e 0x2d8c34486450dbe 0x366c32d860f0fea)) (q (w 0x2e405f8e7f05ae 0xebc0988c591592 0x382c3f5843b0162 0x36a25b1c0790ff2) (w 0xfb46ac88531982 0x22c44d686ff01c6 0x1b4448786910c9a 0x2c6a660c3af0db6))))) (q (q (q (q (w 0xacc34887ef04ae 0x27cc5318709098a 0xd241a58d59130e 0xf2416a89f90e82) (w 0x11d43fa88f71982 0x31643f680b9017e 0x4c45b18ac9191a 0x1fe470587eb0876)) (q (w 0x2c3403c80b1075e 0x1d0601980790fee 0x1fac4c3c9a90ff5 0x26c203cc0790e82) (w 0xb644c583cd003e 0xcec3148e610e2a 0x95c260843f0dda 0x29346d64741875e))) (q (q (w 0x1b44299853111ba 0x170c26083c91312 0x18b473087149313 0x262416b82d90676) (w 0x206423d847d0e82 0x26261d782a904ae 0x175614585d51bed 0x154c34d81731449)) (q (w 0x26c615485fb1b3a 0x1a443708d1104a9 0x17544d887750ede 0x2e405f8e611ce2) (w 0xaa440c847d075e 0x214c17c45d58b86 0x193445880e107da 0xf3436d86d10d22)))) (q (q (q (w 0x206423e83af0baa 0x7842a945d58552 0x1a3c3b982550bf6 0x175416c83c71b46) (w 0x18a432d86b70e62 0x10fc376833b0d26 0x11ec23e83af0b86 0x35da2a9c2a91032)) (q (w 0x2dac6b481e10a62 0x1d9412a85fb0bae 0x1b444cb869111ba 0x17562e182a90db6) (w 0xe2c1d48dcf0f19 0x149430181370972 0x1cc601988870ba6 0x9242c98e2f1ac9))) (q (q (w 0x39c40a68b929363 0x2d405c80bf1362 0x298e1a48431075e 0x298c1e687591911) (w 0x21941d78dbf026e 0x1d66019888d10ae 0x39941ab834d15e9 0x2ba43ac8dbf0a8a)) (q (w 0x10c4398888d0536 0x11f423780b1075e 0x221c154881908f6 0x964019886510ae) (w 0x37e40ab473180f2 0x39d419d86a50cbe 0xf2c61b82d70ece 0x17542928a971442)))))) (q (q (q (q (q (w 0x11f41d785c31312 0x1756154881908f6 0x16040228d551b51 0x1c4c12a825107da) (w 0x1b4436b86911162 0x197e1d783c90db6 0x20740af80771361 0x44c087803f01da)) (q (w 0x118c09b80b51cc2 0x1d6642980e080ef 0x1b44347864d1162 0xf2c6d187150db6) (w 0xb6419d862d00ee 0x1c5643283af05ae 0x1b6c36885451cf9 0xa6c38a83c90cbe))) (q (q (w 0x221c39885d5111a 0xaa440c847d08f6 0x215c43280b1075e 0x1756019807904b2) (w 0x134405f85331635 0x1a4448788a7079a 0xbcc1f686e70dbe 0x10dc1d782570e82)) (q (w 0x10430442578982 0x1a440708255165a 0x320c3738643025a 0x2882299c89d1a0a) (w 0x1b9c3ad86911192 0x223a32fc89d1a0a 0x1e412c80330baa 0xcc03c82591506)))) (q (q (q (w 0x9240e98b748bab 0x74e18b8297026e 0x96442b8161016a 0x17ea38ac4310066) (w 0x10fc23e8da90a6a 0x13fc4384535886e 0x12e40ba804f1826 0x6d409b8673103a)) (q (w 0xcec06380cd034a 0x11f40e98603062e 0x10fc21885d30162 0x223c0b8846f086e) (w 0x2c7412a82510436 0x58426480b10e2a 0x2ecc019825910ae 0x6520dac03304b2))) (q (q (w 0xaec09681fb1652 0x841e641d3857a 0x92405a853301c2 0x5c410981d304fe) (w 0x1a941d7825504a2 0x243c373864d0d22 0x223a25cc89d0dbe 0xcc12c81b5189a)) (q (w 0x14ce53980e2836b 0x1c56109857d1489 0x1cc61e48e3d0bad 0x74a464c6db0ece) (w 0x9440b882131b76 0x2626352869104aa 0x262436d87671809 0x313c18b498982c2))))) (q (q (q (q (w 0x1e341d4807d136a 0x2d1c40e812b025a 0x2d406380cd150a 0x9640b083af1312) (w 0x96442b81b51766 0xcc4c441b58066 0xebc0988ac9016a 0x30a435d43178876)) (q (w 0xfb438a8b7f10a6 0x1934458876501c6 0x1b444cb86a50d22 0x36ec45f47158db6) (w 0x13841a583530b2e 0x1c541e482d513f2 0x11d418b82a3054e 0x316405a80b9017e))) (q (q (w 0x4c421d8c8d1592 0x96405883af036a 0x22aa0dac1610992 0x5ec0ca8113041a) (w 0xba440e8b47026e 0x88453a84e10366 0x118c1248597043e 0x5843de80b50536)) (q (w 0x1ce470381d2862f 0x1b6c36b81710d4a 0x2c741e6881104aa 0x36fc1a88033075e) (w 0x1324443888f08fa 0xc5c20c803302c2 0x74e019888d10ae 0xfb42a18da710e1)))) (q (q (q (w 0x22c446e85fb118a 0x94436881710afa 0xebc58e83cb04aa 0xd4e2648887111e) (w 0x58418b84b903a6 0x2ecc0198857111a 0x17540da8a830066 0xcc03c80b104b2)) (q (w 0x11bc62687fa80f3 0x4b43bd83a9096a 0x231c3fa41b58256 0x74e03c87eb08de) (w 0x9545be80411b01 0x190c34882bf01c6 0x227468286e70d36 0x95c20a81b503a6))) (q (q (w 0x2c405c80bf078e 0x1e43f580330fee 0x7fc2a942578862 0x1d046a28967057e) (w 0xdd4141828b0d46 0x29ec6418bc90c96 0x95c20a81b501be 0x2c4218843f086e)) (q (w 0x1fb43f580330fee 0x197c3fa425780f2 0x1fb412b807903a6 0x347440c41d380f2) (w 0x180423184150ff6 0x74c3fc80330fee 0x1fea0e9c0790fd6 0x1e40e982578552)))))))) (q (q (q (q (q (q (q (w 0x82402d853283a7 0x12d41d487f50ef6 0x11f437681370c1e 0x2fc05c84150862) (w 0x237429a44b988de 0x190c1458045117a 0x29ec5e482550c8a 0x313425c8b1d01be)) (q (w 0x10540da87fb0b86 0xcc3fb84c90fd6 0x12ca0dac2570862 0x11bc3fa85231cee) (w 0x1fec2c388190bd6 0x180421884150b6e 0x2c40e981b50ff2 0xcc03c87f70fd6))) (q (q (w 0x1aea0dac07904ae 0xfb42fd804509e2 0x1cc225cc8b111ba 0x95425c875b0da2) (w 0x2e405f88c90d22 0x206423d847d075e 0x30341f644b98b86 0x1dec45883a900da)) (q (w 0x2a141e5812d0da2 0x346a25cc3af0972 0x14d6300853388c6 0x206423784b90ff2) (w 0x1fac05884150ff6 0x1e43fb81d30992 0x1e412b81b50066 0x230a03cc079130e)))) (q (q (q (w 0x2d1c19341b588c2 0x113c22f8e2a83a7 0x11f40218da888bf 0x1b7c070889d07da) (w 0x39a225cc3af0c8a 0x5543a385538556 0x1b6c52982371c2a 0xf344d9869d0eda)) (q (w 0x2ec0618e6c8bab 0x8cc1f684c1008a 0x22c439f873904a6 0x1d6c3b1869114a6) (w 0x14941d78ad10ece 0x386c66440bb842a 0x94472b83ed113a 0x294c45887370bd7))) (q (q (w 0x1c5c38688a70d22 0xebc5e784d1087e 0x17142bc82150a4a 0x17aa32fc2890176) (w 0x1a4452988b10e72 0xebc3b3875b0ec6 0x386c6a245eb842a 0x22c439c83ed113a)) (q (w 0xf1c119867b0d02 0x197c16b85eb1c92 0xa241d780bb0b8a 0x9722f5c2150a4a) (w 0x7fc735465f844e 0x2ee05880ba8d77 0x22ba38ac0c100f1 0x222c398c2a91bb2))))) (q (q (q (q (w 0xa242e180ba8e83 0x2c43a085eb00f2 0x2ee24a80790512 0xc8c193837b061d) (w 0x1d062a184fe8bd7 0xf344c582290da1 0x11f4179890a8453 0x22bc70383ca9157)) (q (w 0x1a344c1890f0e72 0x236445d88190d12 0x1e41d780c10552 0x2244444881f092a) (w 0x158c62040bb8176 0x1d9c2fd82bb1187 0x260c52988dd0d3a 0x2dc4463c2330cf6))) (q (q (w 0x218c11382150552 0x21a42e180790512 0xaa458e88d89193 0x2ec46488669217) (w 0x58c17484e48177 0x261e1d187569193 0x22c432589971c11 0x22bc4c4c67b0d06)) (q (w 0x16544f9498b8182 0xa24058898a936b 0x262e05d84c900f2 0x207c44880c11215) (w 0x2ec26480791316 0x262e2c484e08177 0x227412983751cdd 0x318a522c3af07da)))) (q (q (q (w 0x321c57c4a638266 0xaa41ba8e5494e7 0x22c446c889d07da 0x1874457867b1166) (w 0xa2405d83af100a 0x29d603c8a8900f2 0xa9c4c18e1512cd 0x19141a883750546)) (q (w 0x29ec64188bb150a 0x219c40f8c951022 0x1e41d780c11b16 0x2ec53a88590262) (w 0x6160f38184952f 0x27e257ac17104a5 0x11d45288439004e 0x20446c58989150a))) (q (q (w 0x207c06081311906 0x2a5c2648a7510b2 0x2ee05d8079075e 0x259a408c54b12cd) (w 0x128a53ac43f086e 0x64a54bc12f072e 0x364258dc145028e 0x25ea5b1c2f505e6)) (q (w 0xbc43a04a419482 0x2dd61cb857496e3 0x8d46e480270799 0xafa5d9c983121e) (w 0x27e2606c1330412 0x193c32b49f98872 0xa040ac843301d6 0xf2c0018633050e)))))) (q (q (q (q (q (w 0x243c5d98233046a 0x3ae1d782151306 0x21c2319c0830139 0xa1c0ac464f8e82) (w 0xf2a3a0c233046a 0x2ba648783cd15d2 0x1ab2631c2d71abd 0x8d41e683cb004e)) (q (w 0x9443448983121e 0x27e2643c215075e 0x243c07583cb0002 0x335c44e40eb875e) (w 0x4cc4838c0c93f3 0x28c3064907872e 0x2f4402f86270ca2 0xf5436d828114a6))) (q (q (w 0xb6430540a3879a 0x38409680a305ae 0x304574864501be 0x15f411485d48147) (w 0x28c10c8c630b02 0x30405d85d3075e 0x392c07040a380f2 0x2ba4114c6450dbe)) (q (w 0x206c2e983af0146 0x11ec23e80790182 0x28e01980bb111e 0x17c0ac86590c4d) (w 0x37c070812d003e 0xf2c00186ac82b3 0x19144878bb3079a 0x8cc537828702b2)))) (q (q (q (w 0x5660608989075e 0xf561e68e010795 0x206c2e9821502b1 0x2ec447847b00f2) (w 0xf52051c0330146 0x11ec0518229121e 0x174c1d7888f08fa 0xcc05d80c11036)) (q (w 0x7fc2bb40a380f2 0x29bc14084cf12ce 0x8540608e150466 0x260c4878739079a) (w 0x19143248439092e 0x206c1d780df150a 0x11c423a80790182 0xcc05188870262))) (q (q (w 0x243c07583cc82b3 0x206c1d780df0c8a 0x11c423a80790182 0x56401980a30262) (w 0x152c3628b248147 0x2d22075ce01088e 0xadc36182370732 0x17242fe82a5056a)) (q (w 0xf3416b80eb0666 0x243c39c87731c2a 0x1b8c4ed812d14a6 0x23d464186e70dbe) (w 0x2ec2e983af113a 0x28b20acc0790182 0x3804075854b050e 0x243c3b983cd06a2))))) (q (q (q (q (w 0x23d44c486df13b6 0x174c06083af113a 0x223c443815900f2 0xcc40d80a30176) (w 0xade2e4893c81d7 0x193448786e11c11 0xadc3ba876d0ede 0x223c443815901d6)) (q (w 0x1e406080331036 0x30472040eb8146 0x28e07580a300f2 0x11ec1548ae91ce5) (w 0x3ae10a83af08fa 0x5660bb82f51501 0x38b215bc20918c1 0xaa464343338546))) (q (q (w 0x1aac16e45d588f6 0x196652988ae8c17 0x22744fc82b50dce 0x1ab610a80c11906) (w 0x260c3398287115d 0x19145c182a3054e 0x1752361c8bb150a 0x1e406080eb81d6)) (q (w 0x180442d88050ba6 0x1e435680a30176 0x4c43618caa8bab 0x11dc23a88230182) (w 0x175403c86c3875e 0x34ea2eac0790d5a 0x2ca371c14d05aa 0x11bc29948f58b1a)))) (q (q (q (w 0x3ac3564989882a 0x2c438a85d300f2 0x11dc35647158176 0x14ca38ac0790e2a) (w 0x20344c549f9882a 0x26264c486ac901b 0x216a361c6c30d59 0x1c544c4c6c31312)) (q (w 0x175405180bb00f2 0x1c5617e85008177 0x13ec0b882f11501 0xe1c13b4a2d89fa) (w 0x227a1c3c559070a 0x150c27c489f81da 0x394c18d899e89f3 0x2c960e4816895d3))) (q (q (w 0x2d2626e8e2309c1 0x3186174816709c1 0x2132631c0510a01 0x34ea643c8550a1a) (w 0x1fc2644c2e902c6 0x2bda660c6bd042a 0x3b403a8757073e 0x3326087811301e2)) (q (w 0x317e2d48c5f0e91 0x330628c85171981 0x335e431850b10b9 0x1b8e49a86e312a9) (w 0xce2500c2e11401 0x251453b433980ca 0x2600481689a23 0x357e2e684570be1))))))) (q (q (q (q (q (q (w 0x13fa5b8c17116e1 0xe7c04b4d6982e2 0x2b2e5658c8a9b47 0x20426d6c4871415) (w 0x173c60548118a9a 0x37264f5897a9817 0x233a6e7c34f0f85 0x312422f84b70dca)) (q (w 0x233e09d809c88bf 0xa542f78c0b0be5 0x31262fb85749817 0x372a6ecc1ff1c61) (w 0x1d41b54dcb8a8e 0x14e4170846b074a 0x34466888a2286d7 0x854154891f0465))) (q (q (w 0x35c62048d70923f 0x2e7a2ddc59f0b75 0xb2414c4b9f8b42 0x2bfe2858afe8533) (w 0x16e2354c2c50d51 0x16845f345b98a0e 0x37de1638e0297cf 0x177232acb0d0ca9)) (q (w 0x2f9428145dd9c72 0x36a61638da88a07 0x303a363c5130d8d 0xb1c5b14c0f8a26) (w 0x372e28a8dca96c7 0x397a6c5c3b51b15 0xab42e54e01800a 0x2b2e2838aca8b97)))) (q (q (q (w 0x432664c1351991 0x2dec6b7410d801a 0xa6614c8d5696f7 0x25aa522c0b11489) (w 0x7344d24d578536 0x17c42cc83e109b6 0x92c23482450b26 0x35324d2c29b01a2)) (q (w 0x2e245d14d4d8c02 0x2e8e0218df69713 0x1aca32ac2590ca9 0x4d408646b3826a) (w 0x2a863008aa0821b 0x39ea6b7c2f10639 0x18044fc4df79166 0x26a440c87d108de))) (q (q (w 0x15d24fcc7e10552 0x38643614dcf9b9e 0x32ac32187fb042a 0x26243fd46c3875e) (w 0x1b0c42d49899106 0x1b0c30089888d87 0x146428b86be8d87 0x1ab446c80eb0d22)) (q (w 0x2c415483af042a 0x13b451240eb9352 0x4ac06f8a7b0c86 0x105403c87ef08be) (w 0x1fac3f886011542 0xaa42e989a901d6 0x1bc2356c9f90d86 0xfc14d8d571132))))) (q (q (q (q (w 0x1afe12c88831b52 0x1940358dc5048d 0x94c4cf81610426 0x1afc28384ed10d2) (w 0x22cc384888b1ab2 0x190c326837508e2 0x4c46558a7b1906 0x216c113888300f2)) (q (w 0x27e43568259161a 0x21342838c308d7f 0x89c4288079078a 0x2e12361c9a910aa) (w 0x1b0c4cf806500d6 0x1afc4d48259161a 0x223a356c9f90d5a 0x1ab43fb85d301d6))) (q (q (w 0x1afe2438ada81d7 0x1f72361c58f0be1 0xaa440c49898d5a 0x221a512c6ad111e) (w 0x7c26b4adb8d5a 0x149c16b85811c0a 0x2cb412880e107da 0x22c438982290972)) (q (w 0x1b5c48786910c9a 0x141c1ea86db0da2 0x174c56d87dd0146 0xaa440d887b075e) (w 0x289423d847d1352 0x37da114c6ad111e 0x37c51a86430aca 0x239c2b944b98552)))) (q (q (q (w 0x13fc17c854307da 0x20740fd818b007e 0x87c12480c715ee 0x351c18986a70366) (w 0x13146448e530e4a 0x5843de88710a1e 0x38220c5c86516a2 0x1cd4326890f1162)) (q (w 0x2bda189c73d0e6e 0x15cc0fd8cc9018e 0xd5c0c585450626 0x2a8c25a8dbf069a) (w 0x2ca423183530752 0x12e4095812d0f1a 0x221c14d89890146 0x11f423d822910ca))) (q (q (w 0x26a442b8a2508de 0x206c43d83af0ba6 0x1ab444782a901d6 0xe8c1ce800e81d7) (w 0x8a65ea84f68317 0x2a02189cd110579 0xc8a1a9cac10b02 0x234c60644b985d2)) (q (w 0x368a287c133072e 0x156461f45658106 0x27ac12a46ad969a 0x234e2a6898e8e4b) (w 0x25ba473c9f90fb9 0x262645988b10c8e 0x38124fcc69b0d3e 0x2fc1f68255008a)))))) (q (q (q (q (q (w 0x1fea512cb2d075e 0x93a551c0eb0182 0x2b6e154855117be 0x3ac4f889a91545) (w 0x105409b845e9547 0x2a8c30080eb0182 0x21a4283887488bf 0x92c3788161039e)) (q (w 0xa6c6ab80791132 0x2d41e288831116 0x117c12c822701d6 0x26a442a41cf91ce) (w 0xa6c6698c209547 0x2d41e289a9109e 0x117c0e7825901d6 0x26a44264af791ce))) (q (q (w 0xba403282cc96a3 0x1e7e633879f133e 0x3e428c89ed10a1 0x2bdc3cf8b510a0e) (w 0x38e411381cf1546 0x117c07580b504b2 0x117c12c8b0d11ce 0x3043fb40f991ce)) (q (w 0x19ca0e7c0f901d6 0x2a0a22fc20503fe 0xa4c281479f81f2 0x3e43cf8856933f) (w 0xbf40c485008f3f 0x161c2c787571362 0xcec6b288710692 0x219403b8bbd0a0e)))) (q (q (q (w 0x11f4051881b062e 0x221c154881908f6 0x118c09b810f01e2 0xa6c447887b016a) (w 0x3ac47381cf0f3e 0x118c4ac407781f2 0x239c07580b50536 0x1de03b81cf0f3e)) (q (w 0x3ae2278487096d 0x2cf207cc39d1265 0xc5e3aa81cf8d22 0x11f4512479f8b52) (w 0x1a4462f8e0911cf 0x1d2c48787550c9a 0xaa42d487491162 0x1f5c26487e10162))) (q (q (w 0x24ce0198c5d18d6 0x142443a495980ee 0x214c70249b190d2 0x317c1f680e308ea) (w 0xebc05c80bf0262 0x22c43aa864d0d22 0x1aa2541c5a90e92 0x10c541834b0a12)) (q (w 0x4c41f680e30946 0x1d5432680330172 0x1d4c38287491162 0x243c1e583c9004a) (w 0x1aa61d785a90e96 0x1d5434888e718bd 0x239e2d487491162 0x2a0e1498b370365))))) (q (q (q (q (w 0x396446e85151ae9 0x2a8e15485a90e92 0x335a57bc64d1955 0x2a8c4034815902a) (w 0x2a8e03b80330162 0xdd451282a9100d 0x1a444588c5f07da 0x2a8c2d487550e92)) (q (w 0xcc40a84e7075e 0x14343d64a2580ee 0x142c3f74aa38f72 0x142c42a4b378fea) (w 0x1da5c2c84f16a3 0x2292371ca250dc6 0x1b8a452c19f0502 0x39642d446e38182))) (q (q (w 0xaa44734bbd8fe2 0x139c3718bbd0ff6 0xcca371c0770162 0xd4459682dd0d5e) (w 0xf2c5d98027050e 0x1a4449a8955193e 0x1d2c487875514a6 0x1d2410a8e191c7e)) (q (w 0x2cdc06083af0b52 0x289426480330dc6 0x394a357c0770162 0x289435780771bfa) (w 0x21dc72c46e392b2 0x29141098c1c91cf 0x139c5d9c0b9017e 0x1a443a488b102c2)))) (q (q (q (w 0x1abc05a85a90eaa 0x1dc3718959144a 0x142c4358e588dc7 0x1b8c05885a911ce) (w 0x94a473c0770066 0xfb4276829b14e2 0x1a440b083af10de 0x16a43a488b10eaa)) (q (w 0x289435788e7016a 0x1dc371803312b2 0x1b8c2858bb28dc7 0x22c43aa869102c2) (w 0x239c05a85a90e92 0xcc4ac8a250d5e 0x2ebc11a407780ee 0x19c2371c2190d5f))) (q (q (w 0x1d1a469c2a511a6 0x1d1e70a823702aa 0x20a2473c2a50579 0x180466e49599542) (w 0x29c62e6876a944b 0x25f25d7c3a10969 0x37a5d9c0c9077a 0xdc5804897912e)) (q (w 0x11a417289df1692 0xdc1f14b01898a 0x2e765ce80e49693 0x379a5dec1e50c6d) (w 0x376415f4bd5826e 0x32c25efc2a5057a 0x33c0894c21881e 0xdf404e4c3180e2))))))))) (q (q (q (q (q (q (q (q (w 0x15da61fc0830252 0x381262fc1bf036e 0x7340b74c678086 0x436036810c9963) (w 0x1d5e22984650ead 0x21e2664c1e90365 0x167451241a5834a 0x334e2188c1490f3)) (q (w 0xb0407281fb1849 0x335e10282a4984b 0x344626281631515 0x235e2c7832f11ad) (w 0xb023a3ce310e8d 0x135266bc2bd19ae 0x6747184d478042 0x2cd25efcbdf19ae))) (q (q (w 0x35d42d485431b4e 0x147e459851f11ba 0xb946b2c3a9064d 0x369e28f8cb89b47) (w 0x378c0704dbf8552 0x1d54348864d04a6 0x8544aa814d0b52 0x168c12e8dbf0ff6)) (q (w 0xedc70c86389b8b 0x98c0bc8d810cc2 0x77c00f8853037a 0x236412980e1193e) (w 0x1a443268a531162 0x25542d487550e92 0x24a24aac0b1042a 0x37666ee8c9916e2)))) (q (q (q (w 0x1f1a6f1c0c90e5d 0x37162738dc512aa 0x2f2c0778a5b0a7d 0x296e107820d0366) (w 0x2ada549c0c91525 0x83452d84c5065e 0x1c2c0bf859d032a 0x9fc0a68c311526)) (q (w 0x11a43d58233046a 0x1a2442b87831306 0x16410a8b3d1956 0xcbe06f812b01c2) (w 0x1dc44788791071 0x30c6655885a94b7 0xa1c11b81b70581 0xc9c16f86be9bcf))) (q (q (w 0x1e3420783a9096a 0x1afe5508463106a 0x1dc35f832f1051 0x38402c8cab1b8a) (w 0xcbe06f812d0256 0x37141978a5b1861 0xacc6078572865f 0x8cc3a08b150aae)) (q (w 0xfb41f783b508ea 0x198c0bc8001008a 0x19b444587330cb6 0x94c05888830ce6) (w 0xa9c1518b3d042a 0x216c0988de711b2 0x1ce43518b3d14b6 0x192c4c188b31162))))) (q (q (q (q (w 0xcbc32286430c92 0x3762197cdc509ce 0x155e23b88b111ba 0x15ce34887750bf9) (w 0x32ac32185570ff5 0x1f9c2ce8a250fd6 0x1dc6e2832f0fee 0x19266a687cc865f)) (q (w 0x190c4598b3d0fc1 0x1f7432487d11956 0x1dc6e2832f04b6 0x196e2ce8a288c93) (w 0xcbe19786490f8d 0x19b430a86631c01 0x1afe2078d308c93 0xd1c00980170599))) (q (q (w 0x1ed2175c2ed05d6 0x70c3a247338262 0xeec53341c38d7e 0x215a3a0c4690b9a) (w 0x20d423487bd0386 0x276c3ba8d2100ee 0x1e7c59e868f0d22 0x1ef43cf87dc8f7b)) (q (w 0x36fc3fb47bd816a 0x1ef6197825d0f7a 0x27f2512c5570e91 0xb3a164c2c70592) (w 0xb7c1de83bb068e 0xf7417e830505ce 0x27f62098325064e 0x1404573814705a1)))) (q (q (q (w 0xbc18a8595077a 0x104c4fe83dd07c6 0xdfc6c749fd8b3a 0xeb42ca82df145a) (w 0x104c4fe897d07c6 0x1dd4451846f0e82 0x2cf4347869113b6 0x8542ce80b50552)) (q (w 0x21e419787bd08d2 0x4c452e4a5b8f7a 0x30c623b8dd51296 0x32bc451c9eb1145) (w 0x34c623b82a9167a 0x25643de4a5b94b6 0x296e6988a5b00ee 0x1fac2ab86fd1861))) (q (q (w 0x1fd403b87e710f2 0x1f822abca5b0f7a 0x70e23487c50386 0x38c3dec8531b01) (w 0x9740e1885a90f3 0x20e419780b50aae 0x1ef20e1c55700ee 0x23640718253054e)) (q (w 0x2f42738131042a 0x208c0e1832f016e 0x22c43aa864d0d22 0x155c44785a90e92) (w 0xfb423a8c668387 0x1ab4609425d87d6 0x16541dd82df145a 0x27f44be83e3075a)))))) (q (q (q (q (q (w 0x854234859d0826 0x155c19780b50386 0x70e2ab80771072 0x1fea356c4651c55) (w 0x1ab22abc1c30aae 0xbc04b46ad88a6 0x11ec684402f806a 0x1ef61db83ea806b)) (q (w 0x25a516c2090ef1 0xdfc0094a5b80fa 0x19cc5e0435986b2 0x30c61dd83da9783) (w 0x29ac64f4c6788a6 0x1b40cc4a6b81be 0x48c24981289b8b 0x16aa249c081187e))) (q (q (w 0xeec2cd4c3f9b26 0x364e0a4814b068e 0x2a04129857f0451 0x2bd657a85008453) (w 0x8a61a985830451 0x18521a9c59107b5 0x19c405b80bd10a6 0x34ac07182a70546)) (q (w 0x1a4410a88d91cae 0x22c43aa8a530c9a 0x1daa6ecc5ab0e92 0xc2c2824df79c42) (w 0xb6a0c0c5590302 0xe74259430b8d62 0xe8c25946b1881e 0x2a6c46c4dfd881e)))) (q (q (q (w 0x10446928cfa9537 0x34961a382d099f7 0x335c2b38d730d25 0x35f45ab87db0582) (w 0x1c143aa86a50942 0x2e6445882c90ea6 0x16b43a488dd08ee 0x9fc3f0813118ba)) (q (w 0x17bc2e0893c8593 0x1d4c382849f0862 0x24f62d6874911ba 0xf943f088fb0262) (w 0x1f52164c2c918ba 0x328455980b5065e 0x10c42f785910b82 0x1d4c46e8705093e))) (q (q (w 0x11dc11385a90e92 0xd4e1a985ee865f 0x1e625abc1810025 0x1a446144b9997ca) (w 0x2dc15382a3040a 0x1f544a38755017a 0x16a45358215137e 0x1f5c3e487c70aae)) (q (w 0x4c43ed827f1712 0x2c065c48b0097cb 0x24f609884771279 0x173463a81811415) (w 0x17bc5c38a830b0e 0x1f1c66984c50f2a 0x7345008477065e 0xb9426284dd19b2))))) (q (q (q (q (w 0xcbc0958b00865f 0x1f8449e8c6b0faa 0xb261648be50fb6 0x1f42197c2ff0645) (w 0x81419942c98592 0x181a49ec2c1057a 0x1254164c2c90b46 0x11266c184489507)) (q (w 0x2c062a382f311d9 0x2e1e1d2839f1415 0x2f961d2839f1699 0x2bd2669c0410c1d) (w 0x38c449e4e0385e2 0x2dc30b4e078d26 0xe7c3194e09817a 0x34414d89948c67))) (q (q (w 0x2f44aa499588d2 0x1141bb84f11c0a 0x388635c86649c17 0x30a471885210e85) (w 0x229415386151b02 0x376446c80b704a6 0x148609880b1042a 0x14843fd86071711)) (q (w 0x38c4418853003a 0x23740988cab1a42 0x1a443268a531162 0x168c2d687550e92) (w 0xf9c2794521892a 0x1ac37b43e78afe 0xedc00348a580ca 0xfac1f7801d0086)))) (q (q (q (w 0xfc61f880e301be 0x2a4654881551a8d 0x13440a682d51325 0x13042f885230f76) (w 0x7c01084d89327 0x22c443c82529a8f 0x1d2415386910c9a 0x327405e80b70eaa)) (q (w 0x1fbc10a89550b52 0xeb41f648798162 0x11a427680b51942 0x193445882531956) (w 0x8543aa87490d22 0x14243fa88630b52 0x14842ab88790a16 0x380466d83ec90f3))) (q (q (w 0x214c23a8007076e 0x22c407183f1003a 0x1d543a486910c9a 0x20542738bef0b52) (w 0x16a458a8c4287e3 0x1140bc83b50cce 0x32641f783eb054e 0xfc2333c8b11a0a)) (q (w 0xfc6113852100ee 0x22c464c84ed07dd 0x32ac4fa849e97df 0x2fbc4fac6430dfa) (w 0x2fbc23b888a97df 0x277c2ca82e50a16 0x14862908a8302c2 0x21d2333c66713e9))))))) (q (q (q (q (q (q (w 0x21ac437866708ee 0xb944ef85950a42 0x336454183f102c2 0x21e454183f102c2) (w 0xb421f8c1310162 0x52c4ef4521801e 0x5842ab4667828a 0xaa43da487999b2)) (q (w 0x1f4c3d487e093eb 0x1f941cc4a838fb6 0x1a4c33582a50d96 0x15c42ba85290a4e) (w 0x3e416f8dac97df 0xea409c831d096a 0xbc46b98bef145a 0x2c043f08a830a8a))) (q (q (w 0x1f6c3eb87c90fa6 0xfc43e8840f08b6 0x1ce43a488dd135a 0x2a0e63585ad0ea2) (w 0x138c2f881a90f8d 0x2d42ca85910482 0x28b409c80f88353 0x148c29c8aff1416)) (q (w 0x1afc63387e10352 0x1ce454182e51902 0x16b43aa875114a6 0x1f443ed845b081e) (w 0xc720d4cc6b07e2 0x1f52120c3270096 0x17d471241a98352 0x1852271c8dd1aea)))) (q (q (q (w 0x2bfa541c333184e 0x383c59a4bef840a 0x1d5434882a9184f 0x1852621c74911ba) (w 0x8cc19980b7017a 0x376410a82b51cae 0xbd41f742398472 0xa6c068899298d7)) (q (w 0xfc442d499388d2 0x294c4418238993b 0x1d244d688b10eaa 0x8e605888150b5a) (w 0x1d2c45389930ff5 0x103c5a049938b5a 0x8e44c985910ff6 0x333a11cc815193a))) (q (q (w 0x103c3c889938276 0x3414237888b0fca 0x8e42d6845b0e92 0x8e64348815193a) (w 0x8e266dc2f5155d 0x8e640a85ad1886 0x32026d6c0b50d7d 0xad406f4dd99a96)) (q (w 0x1a4446c864d0efa 0xfb23bec5ad0eaa 0x81429185711c16 0x35ec54183ad09ba) (w 0x2d405b80bd07c2 0x94c42a82e50efa 0x2144402821511b2 0x1d2445887550d22))))) (q (q (q (q (w 0x11a42d687510e72 0x26543f54e0b87e2 0xfc45a883f11c16 0x2abc2fb83ee932b) (w 0x16b43a48b351162 0x116c6d6877c955f 0x1df60d48239132a 0x6740ff8dcf0d75)) (q (w 0x37640b087fa833b 0x1df4621899508b6 0x1df60d482390b5a 0x1bdc5a8cd03064d) (w 0x319c1de8163114a 0x103c1728c811bb2 0x265422d877d0a16 0x21d411cc1a90472))) (q (q (w 0xeec16f80128efb 0x103c3a2897d133a 0xc5e18b85a4914b 0x3e4452477d8efa) (w 0x1fbc20780d1026e 0x213c22d87b10efa 0x38da3bec3f10472 0x20543be48a5890e)) (q (w 0x1c1c0328b508efb 0x376463383bd02c6 0x1df420782e51902 0x6a411c884f08b6) (w 0x8e62ab81a987e2 0x327428fc2a90a3d 0x321c0d485a70e92 0x162c69643f187e2)))) (q (q (q (w 0x2c44124477d8b2a 0x2d5c14949958be2 0x2ac46fb4b118e8a 0x2c444ca4b518dca) (w 0x16642ca83bb05be 0x1d3c4ce858b0b22 0x3443ca840f08b6 0x2c461f882390352)) (q (w 0x1d140a387151b25 0x16442ca877d05be 0x103c3a7899d0b16 0x6a411c8b1101a2) (w 0x21e416443f187e2 0xc72164c3f10352 0x32c1688d03060a 0x103c0b58c8118ce))) (q (q (w 0x8e40b382c908b6 0x51426e88790a76 0xfc42628cd905ca 0x32bc62d416b8352) (w 0x26520d4c47713da 0x16442cc889506c6 0xa6c2da8b4107c6 0x8e623480d1134a)) (q (w 0x1d82164cc230a7d 0x31043f843f1922a 0x1d162918c408e2b 0x1d3e2e18215118d) (w 0x21e6243844d0969 0x29ca463c48d175d 0x346a48ac2af02ea 0x142c419444f889e)))))) (q (q (q (q (q (w 0x267609c8880932b 0x166a4d2c1f50561 0x1fa24f6c1490296 0x1f32539c7e700ee) (w 0x1dc3744b1182d6 0xbec1fb4b4182d6 0x2ebe03b87ce96af 0x2d5e244840916ad)) (q (w 0x311a611cbff05a1 0x1f32621c4090912 0x1dc3d14baf975e 0x1dc65a4c478f4e) (w 0x16541fb4c5b978a 0x113a64ec4e11316 0x122c2994cb5890a 0x11e42a585fe8a67))) (q (q (w 0x38c00e80de9a37 0x5dc17a8228803b 0x54e0a984d29a5b 0x36b614582831aed) (w 0x191c596801d0c2d 0x373e34d869f1166 0x1bf407180890941 0x38a6fbcd050c86)) (q (w 0x2cb412a801d19a6 0x210c38486910c9a 0x19cc6fb84750676 0xa2c14181fd0cda) (w 0x7f664682bd057e 0x38c42180411b21 0x2cb412a8475003a 0x22cc68286470e0a)))) (q (q (q (w 0x7f434d869f0d46 0x2dac33641fd991a 0xccc5f54cd396fe 0x37de30385f297d7) (w 0xf6a585c59d1615 0xcea705c2eb08b2 0x10c27b4e0f886a 0x25c2711c0e30082)) (q (w 0x325c5be497181a2 0x361264bc9490b52 0x38c10d8d858082 0x325c1288255003a) (w 0x1d543488b2d0c9a 0xb441fb4e258b52 0xaa43784e2d859e 0xaa42e18d789c5f))) (q (q (w 0x1d8457e8ba69af3 0x1cac29b4afd9872 0xe4458c45378ce6 0x171c2e286c68e57) (w 0x15f43a284e49633 0xa2411b8233029a 0x2a6e10a8a9a8e8b 0x30e603b816b1051)) (q (w 0x1402497c289125d 0xc0471cc1470296 0x29ca71ec7a70b42 0x311a720c7e902d6) (w 0x2bba2ddcd4d0b76 0xaea577c14b028e 0x542614c478512 0x17ea725c011001a))))) (q (q (q (q (w 0x11fa56bc5c315ae 0xaa46ba447f91f2 0x2bbe1808aee91f3 0x133c1f184310bbd) (w 0x12441a344cf85aa 0x52c0a28a049cab 0x2da62308b68940b 0x2e6272ac48f1ca9)) (q (w 0x271a72bc27f0512 0x137c2a0814b028a 0x397e12c84c2938f 0x3996008800d002a) (w 0x52c0a281a7138d 0x2bbc1c28b76938f 0x11cc2938b9495df 0x1284251856f0d9a))) (q (q (w 0x1ce433380df003a 0xe5c097864d0e0a 0x1d543a9875102ee 0x2c142d68c3f0032) (w 0x157428585451caa 0xdb417d8aef0e0e 0x174c3d9879d0356 0x2d0437c87c519aa)) (q (w 0x2bbe0088015001a 0x173416586070ed5 0x3354577834708a6 0x20745a086f9092a) (w 0x2bbe0088015001a 0x2d40608c1d0f31 0x13d25cac1450292 0x193406f4c1d9856)))) (q (q (q (w 0x16940988b950eaa 0x38f43d84c2b8a16 0x2d0457787a31856 0x4400a800d103a) (w 0x10f4339830a95df 0x177c393843b0617 0x8143a58025117a 0x1d0c2d68afd03b6)) (q (w 0x14343d981310e66 0x4400a800d103a 0x36ec57787c10a4a 0x2d40a281490f32) (w 0x1e9c6cd8ad88e4f 0x1cce16d84050d56 0x10f416a857f07c6 0x2c3c26c84d30862))) (q (q (w 0x3437487b30f3a 0x13664538011002a 0x133c2bd843d0e65 0x8bc57e8ad10bbe) (w 0x16b43a588bd09b2 0x1c9c06080bd0dd2 0x1ecc3ce850d0a4a 0x3440e8aef0f82)) (q (w 0x8be05a8011002a 0x1eb226cc43517e5 0x2bbc1178727938e 0x243c45e8a58845f) (w 0xf42399c5a90e96 0x148c0a2874b121e 0x199c3d1843b0e66 0x3440e822f0f5a)))))))) (q (q (q (q (q (q (w 0x2bbc3e08011002a 0x54006881d0b52 0x4c469543d18022 0x207411783d10a1a) (w 0x8be0088015001a 0x8421e8c21517a1 0x8460cb8b1b00da 0x5140d3879504b2)) (q (w 0x296611781ab028e 0x1a1411b88210bb1 0x1cbc05e828902aa 0x174c4e386cd14b2) (w 0x1a16008800d002a 0x1c4c3258d4701c9 0x55411b86810d06 0x30943ca4821817a))) (q (q (w 0xb544d9869d0c8a 0x1eb44ef84e10f46 0x52c0a381451042 0x6744304821817a) (w 0x243c1b687390dfe 0xefc1e683470dae 0x15144f689af075a 0x16dc3e285e10552)) (q (w 0x38f4206859f0e0e 0x1e8c16a80770df2 0x28144ef84df09c2 0x4400680150f5a) (w 0x1ecc3ce814b028a 0xf420cec22f0f82 0x2f46a3871714a6 0x229c5558bd0868f)))) (q (q (q (w 0x3921e8c1551306 0x6741e88645068e 0x4c44108281050e 0x1be2072c0bd0d0a) (w 0x277c3d180770b0a 0x167c4758794833b 0x3400a86f9081a 0x397c2de43478022)) (q (w 0x3403b86e90826 0xf461178011002a 0x1f142ce81a90e0d 0x3943cc834707a2) (w 0x5400686850f82 0x137a072c22f0022 0x1b321e8c14b028a 0x543e089c70a4a))) (q (q (w 0x8422f0c011001a 0x6ac0a38145034e 0x1a163258caa8423 0x2f410a8bd10d06) (w 0x296439783d10d9a 0x3400a80e50a46 0x155c71e40e58022 0x3400a819c87a3)) (q (w 0x6760a581450022 0x7ec3268a4f0329 0x5142ec8a330ece 0x1b400c46d7828e) (w 0x540fd8209032a 0x51c0a28011001a 0x1b5c2e187c49043 0x1e5410882590e5e))))) (q (q (q (q (w 0x4c411785e10f82 0x178600a8011001a 0x3443d183af1591 0x1e641248347016a) (w 0x1f042f0827f0512 0x4c411781450292 0x9444a88dc2868f 0x1b5e15487c48bc3)) (q (w 0x1a430c8210f29 0x2e542f08b2d042a 0x95465580e30082 0x1a6c34f88b30c8e) (w 0x2184098879d1b86 0x3961a380e50dae 0x33e21a3c5911b25 0x141c3d883d10c0a))) (q (q (w 0x125420986670d9a 0x8bc072821104b2 0x39600a800d0022 0x3943d186d71175) (w 0x5410882590e5e 0x8bc0988011001a 0x4400680150986 0x84653483ec81cb)) (q (w 0x16740d58aad1c71 0x52c0a3859d09fa 0x170c19b8570845f 0xcde29285070a8a) (w 0xcdc0fd81930f29 0x5147328e570f8a 0x541178707028e 0xcde3e08011001a)))) (q (q (q (w 0x541178c7f0e0d 0x1cbc3e28011001a 0x3400a87c1066e 0xd4a117c7270022) (w 0xb2622d8c850592 0x4045a88821123d 0x9fc11e872f1c96 0x6743bb80b50592)) (q (w 0x540d3841108b6 0x18042dd8011001a 0x67607287ab045e 0x1dc37c840b0a65) (w 0x1eac300819d0f46 0x34008822f01ca 0x271c551419d802a 0x8be1e385de834f))) (q (q (w 0x10c424581370fe5 0x174c3e286031432 0x82409682c08593 0x1d2c45e82c8866f) (w 0x207407287ab0b5a 0x4400a800d033a 0xd4e2e989c68593 0x340ce8d2b1039)) (q (w 0x2a921e8c011002a 0x4ac15c85770716 0x1ce407287ab07a2 0x1ccc21885ad0ea2) (w 0x340ce881d0a4a 0x9221e8c011002a 0x5140a483d1016a 0x3400a86cd04fe)))))) (q (q (q (w 0x1e8c16483530022 0x231446b87b08593 0x1f140d581470b82 0x12d41fa8ade8357) (w 0x10241d4806d079a 0x1e8c0d589ed075a 0x1eac09d87c108c6 0xdc41ea41ab81ca)) (q (w 0x25ec2b7857b0842 0x1c1c2918545118a 0x6ac2c385a10be2 0x97c71787e50032) (w 0x2e5423187b30f3a 0x1d2446e874b121e 0x1f142d487510e72 0x1e8c07287ab0f82))) (q (q (w 0x3400a819d103a 0x1f0414d8b990022 0x1ec20d5c2270592 0x52c0a3850b15e2) (w 0x54006819d103a 0x11744b841478022 0x3943d581470356 0x3e416f8346828f)) (q (w 0x117420783e307ba 0x1a9419b80190276 0x92413f85a50eaa 0x69c01986e901a2) (w 0x1e9c5a081450292 0x540ce881d028e 0x3943d58011001a 0x28b)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,25389877416323669033009156),(4,810742502202318983),(5,1040455223477985427),(7,119860593524869),(9,119860593524871),(11,119860593524883),(12,657604719426961424),(14,18790744069),(20,7674638256168252850309),(23,7674732831760427630725),(25,66527433515093),(26,188025011920983),(39,999908530361467015),(52,972890232742617221),(59,16979255381),(60,6235476935654773530676),(61,1216014784571498502),(76,7674638250120938897544),(80,155035032051733),(81,9150346227178059522133),(83,7342691439533838475398),(88,67),(93,761166618121920597),(114,10939670625),(115,1711437685778645084),(117,9445872500154771898528),(121,9224371956933029675155),(124,1013430876934627488),(127,7859141737249454235781),(131,1040432680335081607),(134,76472675419209087589687429),(138,6494042131851214160008),(158,32040223829836485148057604),(159,218259904036963),(160,76170776127303093832450181),(161,1121518367436087446),(162,135252078256241),(163,118209648025713),(169,107598382910851810972770309),(171,1315079681447600132),(172,463918595878305799),(180,810742502202318980),(181,139102516093015),(182,1026919682362613892),(183,1026919682631049348),(188,1324114368627269638),(192,9076838540037728886919),(193,95668787273862),(194,126455716831366),(195,1040433780048076967),(197,123709689569413),(206,16711442545),(209,1806001728584532012),(210,564555066070058200467288162436),(211,138549404835945),(212,69825901371479),(215,7748766872050630666602952947974206),(216,113945870734198511432958029),(217,102266259734690),(218,1117016417478754424),(225,1139537711398051893),(231,29059178549),(233,74961370746403335789641848),(241,1711436585126035507),(245,4564057206446336809721012212007047),(254,309517049934625056153189744657),(257,4464580473187327016977),(264,169880385634374),(274,38388006967746293205024828),(276,468430991934406694),(279,114852565035843692616187925),(284,9482766001496934490293),(288,118761216049287),(295,170431214927919),(299,12080111668),(302,846781818058660489623374995460),(308,1067465824917815432),(309,126035017979635242799349786),(315,999894785526513806),(317,136903627808952),(318,1126004373065261234),(329,1139514621721690274),(330,139100905914530),(332,462804790350093481308189430282135533568004),(338,1819524075560099884),(347,13577312604388730871825),(353,80273342496835),(357,125908847091925),(358,887298196832829572),(359,896305396087570564),(360,950348591616016516),(361,124804368744580),(365,1459212463857246212),(366,1459221259950268420),(373,1031444175731146949),(375,1026937276964839556),(379,1468220762757849094),(380,1468229558850871302),(389,20771337609745775837220521830676529156),(391,1035945575865442438),(393,38386863039906499495460884),(395,69827109388341),(405,38387453493361538668937248),(407,972891332119953543),(408,1130525566757953671),(409,222108462866476),(410,1139536614974136489),(411,175929444237329),(412,69823878770936525482008711),(413,15053020595190753755202),(415,923326993851793540),(417,932334193106534532),(418,986377388634980484),(428,1076480171736342663),(431,124809670992077),(436,13208413748962578186278),(437,139103590523025),(451,1076487318427402390),(473,414377899525931028),(499,108202919607636519708975187),(500,1932095923027591238),(504,3121273),(508,999917878962077846),(511,123709488226454),(513,1139534415213011092),(529,126035128804232467466305562),(548,307041169708493863709275947074),(551,9445872500154973249752),(559,1842034377115516977),(575,262472306053458114634320543810),(585,4543789646985258791548578461524104),(595,9335178524913900683425),(604,1031443075212312709),(609,92368775725188),(611,15436906723),(615,7707850503865366739109016880250917),(620,1711436585126076507),(625,1022576860309104387222141550631),(636,1121523315975774305),(639,130857387475110),(641,6936804533563708219540),(647,508960090381336593),(648,96723805720281969877630980),(653,15385147574503235821645),(654,12987079838376689066064),(655,1860113648220840023),(656,65894242622850079749456006),(665,1153060607929024727),(666,1139547610023706840),(667,307042076882518952194490089516),(671,130307430383788),(672,138554371571884),(676,13208377720715449483311),(681,14094753694022032130095),(682,13503584177088541343790),(683,139103724535895),(685,16040902862),(686,16040902830),(687,16040706222),(690,932333093527847048),(697,1400689311288639550),(706,17181909207),(732,13245334270803194994789),(741,572017632392921147),(746,9482387620504831451221),(750,828761848916811924),(757,8486475169086804394118),(764,14093884496543895789647),(772,2435051291319650533380),(773,1787984032748314628),(774,1769950938648330244),(775,1787965337157812228),(776,69277622050917),(777,9298190461722317791396),(778,1823994134176776196),(779,1842008532686258180),(780,76171514145718916993065096),(781,15385147558008749203476),(782,68725651447861),(783,176477455401030),(784,11843318661460032880688),(785,15680241429891399680048),(786,14093884489945752133694),(788,3252489),(789,3318025),(790,3350793),(791,3318031),(792,3547409),(793,932341890627543176),(794,210015244730478),(795,1751958533056086060),(796,1769972931565568044),(797,3252501),(799,3318037),(800,3350805),(803,3449113),(804,67298455096062616455718899196929032196),(805,3514649),(806,3547417),(807,9150476864553676038246),(808,3219739),(809,3318043),(810,1121522216397611177),(812,238049972158517),(813,140754200355029),(814,123709890871443),(815,16644513845),(817,3252519),(819,15369674915),(820,14352044320389790793794),(821,14499618272979467206722),(822,1783483730447679532),(823,14794766178158820032578),(824,1819512527466643500),(825,1842030525603495980),(828,11252991316006586122306),(830,270245118056071188),(831,810740300292784213),(834,28790497300),(835,75264709141078651300274302),(837,3449143),(840,3547447),(841,14942340130748496445506),(842,37480611392548597437677612),(843,3350845),(844,80273342496875),(850,3547457),(851,3187015),(852,544988887400505429),(853,3252549),(854,9335047913926496256052),(855,238718270457511956),(856,9445746397716005167311),(857,95119098388615),(859,3252551),(860,3318087),(861,13577375657532561621039),(862,1878068121400131634),(863,1031448024491663508),(864,14610298737421724516418),(865,1139540463332327612),(866,3318109),(867,309519165997544756919495245870),(870,1026900988382969956),(871,98963563388949),(873,15385147560759206117436),(874,69824693051424),(876,20804427814),(878,176473763905544),(880,3449175),(881,238710573607583763),(882,9445872500154570481824),(884,954843394345042004),(886,119688268305299409180672066),(887,1134987379439861884),(888,80273342496894),(891,80273342496880),(893,1135044010799005880),(898,3514721),(899,1035908187637710950),(901,1008886589873487968),(903,8458064417648051617995524340817952),(904,3449189),(905,3481957),(906,14020336212679850819691),(908,309521886228302928163606331430),(910,3449191),(911,3481959),(914,25703202854),(916,56494461720635688689786308427396980797),(917,111225344864159682825822285),(919,810728206269186100),(920,69824693108789),(924,3481969),(925,136904701575352),(927,1860053722890649650),(928,139103120875733),(929,544992733543399456),(930,114859317089171251877290004),(931,8194856082979735404881305390972934),(934,4686036011203349512284),(935,38388006967723750465118228),(939,9335169515514951745656),(940,12618969216239284682759),(942,4169428084752130891808),(943,25703202866),(948,227057674731558),(949,9445872513899271258316),(958,127007754363015),(963,9298280544711793352873),(969,206716307120231),(971,13245334269153927553118),(973,1108005919353659542),(975,8523817013),(976,9445872495206566863053),(978,1040449722765156487),(980,13208440776058035019846),(983,29058547750),(986,544992733677715488),(987,990910679572062229),(989,544994935452770340),(990,188022797295635),(991,1878069770868924493),(993,307042076661112988414421516332),(997,1035926878865449012),(1004,13208422760010325221414),(1010,544997684298629137),(1023,118211795656837),(1025,1026919679208005684),(1027,125352782274665),(1029,1135032458745421929),(1030,74659618942875494830776489),(1031,1026937271394050132),(1032,2576145827664243249198766473297964),(1033,32040297616812779986280454),(1034,126459139006569),(1036,572008835561726014),(1038,1116972980930379896),(1042,2213848007116409045024),(1048,17614238573116594006839822205619388460),(1057,12987070831176427241489),(1065,1540401502701559815),(1078,13208337187768711503919),(1084,8302021240249244057760),(1086,13577312602189103489072),(1088,9445746397716004733073),(1090,2619734905938841247748),(1097,12618036870511105556559),(1098,1139548160517644476),(1099,23689691156),(1100,846777897163497605),(1101,1720444885033271358),(1102,188022797295701),(1103,779213455983018131),(1104,37783433336941040001228877),(1105,12618973635726742839358),(1106,8486515706431924699238),(1107,3416421),(1108,279807698323500494243930701892),(1109,38387453524891685071020111),(1110,1387155418501308469),(1111,169330495422517),(1112,3383639),(1113,3383607),(1114,34087410860040),(1115,34088216166420),(1116,34088417493012),(1117,46733405364256),(1118,3416445),(1119,37782916796576829731733536),(1120,923334691372802184),(1121,114852565098909483380678705),(1122,14093884496544566927422),(1123,8302025743848468381841),(1124,129757741392005),(1125,1540401502702059582),(1126,188574767759422),(1127,8301971678658546483336),(1128,188022797295667),(1129,8194407950801318875091668539113504),(1130,1130524467246309524),(1132,20804255797),(1133,12544348973408069525524),(1134,3383679),(1135,3137917),(1136,6936791021115222950025),(1137,972894631594459269),(1138,972894631594729605),(1139,122113314269300151577575456),(1140,309521886228302930912586989648),(1141,1121531561642467497),(1142,13208364209916567396422),(1143,977380083239649332),(1144,3137913),(1145,69827377963102),(1146,9113637413006729183379),(1147,563012082002665504),(1148,210015244722286),(1149,117659019255903),(1150,38387896273767753061204000),(1151,1121523316177952936),(1152,3121461),(1153,1153058408301502633),(1154,111225640025578959729721392),(1155,508960090515554321),(1156,7932847631706153353351),(1157,314468810202447052140672622612),(1158,4612231016111485501508),(1159,3416405),(1160,29319919527918515347783700),(1161,1878030185027371028),(1162,38387896273771601955954735),(1163,544988887400448032),(1164,1589840494832894014),(1165,1108012517094514854),(1166,2892097),(1168,1040450275608510614),(1169,1720444885033402462),(1170,3449173),(1171,7674768869354546274440),(1172,14094852773213029253207),(1173,1004421478052577416),(1174,990910679573217485),(1175,563016477431971876),(1176,9076798003793396162710),(1177,92367097618517),(1178,544983389372448788),(1179,1720444885033402430),(1180,1030089729150913121985339998212),(1181,122060287959175),(1182,14906410425567597264928),(1183,210015244755038),(1184,77380587521269540660617424),(1185,114861087508177387602190381),(1186,3137857),(1187,66524480405536),(1188,66524614623264),(1189,69825498636336),(1190,38388006967746290587664416),(1191,136905708282040),(1193,1112492474403037332),(1194,544991635843751956),(1195,990910679573176468),(1196,9335174024612069245012),(1197,169334790332452),(1198,136905774579798),(1199,14130714927699797540944),(1200,3023207),(1201,571984643688284192),(1202,13171484234767120597040),(1203,262470492037476332793191841836),(1204,9076798002144061571207),(1205,103366442524819),(1206,968383332164452484),(1207,12618969216239284781063),(1209,7342632896587577229447),(1210,990912327162527892),(1211,1153060609606779061),(1212,77380587498732848208527522),(1213,14093884491596093440062),(1214,1139529467276443796),(1215,563017031751532604),(1216,118761014739080),(1217,3416373),(1218,999887088206897294),(1219,9150598490336890830968),(1220,1896242498112847879),(1221,135805055565988),(1222,1108004270019068039),(1223,4685968442362444513312),(1224,169878573416480),(1225,1013431976714764433),(1226,954829648503300180),(1227,3514709),(1228,257522057164172478927826354196),(1229,1153058410314768553),(1230,1153045214564941969),(1231,76471347307691621823561876),(1232,3449209),(1233,136903627808903),(1234,16040583354),(1235,1747442840008957956),(1236,69825498636373),(1237,1711436585126027349),(1238,3383655),(1239,4685909893919564873760),(1240,1035953267077488745),(1241,15384967400829514850324),(1242,1135033014340387012),(1243,1040432680804884615),(1244,1126021967399051411),(1245,20804788274),(1246,105792446630003549779116070),(1247,34088887427104),(1248,21542207508),(1249,1391681012522254396),(1250,9076816019291618558130),(1252,118761551667348),(1253,2287666510258040504352),(1254,1445688469291941908),(1255,963839047049715798),(1256,8449559153044570308740),(1257,3121463),(1258,170432825540646),(1259,571990141380640800),(1260,572025878327296032),(1261,3514711),(1262,67707742001203571661652110),(1263,125909249728676),(1264,1400688211777126460),(1265,13540387581146570522690),(1266,2271904730338006202848682145497134),(1267,972894631594852445),(1268,314473646385412919117069566022),(1269,3137847),(1271,37783433305411993916112928),(1272,1008905279020638229),(1273,1135033015347019972),(1274,572023680109346848),(1275,169328817643556),(1276,176477454991367),(1277,7708197100478707265419444872511524),(1278,9187519001181854236820),(1279,16980336855),(1280,139103590695117),(1281,175930383663136),(1283,9335160511064610136211),(1284,108210298332288151586324518),(1285,119860593524904),(1286,38387896215219308503482400),(1287,170979897262150),(1288,1715922041267961924),(1289,101716705206406),(1290,170432825565222),(1291,114861087508177387602452557),(1292,1711437685778513980),(1293,1387199404939059250),(1294,3579091739246321958944),(1295,12416516149),(1296,14020088513050473963612),(1297,2287666510258040471572),(1298,1697984061635305559),(1299,1544788004811014176),(1300,140754200477909),(1301,136903761199188),(1302,92368641335345),(1303,14020088513050473570349),(1304,4612235516959716245536),(1305,4612235516959112167456),(1306,34088081948692),(1307,423386199231971366),(1308,11806425173860825923616),(1309,1711436586065731629),(1310,7748821399743546596138860742688828),(1311,1585329197751713809),(1312,13245334264205454065726),(1313,567044848352715553701045698645),(1314,846844682385747892728970231812),(1315,14020088513049064480837),(1316,1531305793096949828),(1317,20804182054),(1318,1860055372158091323),(1319,18791604256),(1320,169330495365156),(1321,3547445),(1322,1711498158918287452),(1323,37783433354950489835978772),(1325,7674566190327542120583),(1326,106389641590200916993515552),(1327,7708197100478707265419444872773700),(1328,103915996954786),(1329,4169450606599229636625),(1330,9335065929974743187652),(1331,1126021967399051474),(1333,32988905865236),(1334,102770058244436240212721684),(1335,1387155418031472676),(1336,9445872501804106473676),(1337,1139528367697461300),(1338,2535563671855448907461402672087084),(1339,1720444882952634419),(1340,828755243457372197),(1341,391859901523296276),(1342,1878034033519509524),(1343,136905708183736),(1344,391858252256002086),(1345,6287809451552621441090624690470916),(1346,414377900465455124),(1347,14021056788617746849869),(1348,68725986992181),(1349,1031448573777313925),(1350,17614238573116593933007782423428120580),(1351,188022327394355),(1352,881497936615941464543983828997),(1353,990909028627644563),(1354,311992929939422362203222278210),(1355,1585329197751697425),(1356,314474553079800153585719427120),(1357,34088887427092),(1358,34088081997856),(1359,140754200477921),(1360,139104932913377),(1362,1013430876867526816),(1363,32988570320916),(1364,175932665479228),(1367,4686017987458655510598),(1368,9445746396616225054880),(1369,14093884496544566927454),(1370,9445746394417134698656),(1371,1121523316177813670),(1372,309519165960709828213360525348),(1373,74357239914028594649227462),(1374,9076811514592278274246),(1375,9076770979995400183955),(1376,31435871780660140451610662),(1377,136904701649080),(1378,314470321470415540720478142508),(1379,1112492474403037348),(1380,4612122914325990211604),(1381,34156213174254881670037540),(1382,108203546882508916916019270),(1383,9445746396066469306528),(1384,14020088513050473963580),(1385,4686036011203080978492),(1386,66526292648006),(1387,4686036011203483729982),(1389,572013783833526319),(1390,1139548161390158012),(1392,4686036011203080994878),(1393,1035944471051493460),(1394,1035945576267300947),(1395,1108012517093875847),(1396,76473081517830973141983401),(1397,1022420481855627428),(1398,1022418282630906004),(1401,25569468520),(1402,11438089338217016377394),(1403,29058932756),(1404,13208364209916567396390),(1405,1040450275138142343),(1406,37783396461468940560269372),(1407,111225861422538290866479152),(1408,108203030288100962368938063),(1409,562167574183426719163234791435327993823314),(1410,1071978770998018193),(1411,38387564200851427920691238),(1412,972891332321771656),(1413,1121527164602982598),(1414,139104932864184),(1415,126035128867289459990429732),(1416,1139503072822354004),(1417,77380587620352029118365877),(1418,123314603042287727034376258),(1419,7822234720708013883476),(1420,37783470270965980770877486),(1422,93997893635188841955999764),(1423,968371786755506323),(1424,1013431976446263389),(1425,14429888659),(1426,851279296895164548),(1427,9076770979996205965462),(1428,136348636741648),(1429,38388006895683750760792096),(1430,20804255763),(1431,1531305792627163204),(1432,12987079838376621940768),(1433,130307430523052),(1434,207263780880446),(1435,1035926878462746676),(1436,120960709206164),(1437,120960709206197),(1438,20804788277),(1439,990910679573217461),(1440,9334710100518767632471),(1441,1139529467276443853),(1442,1117015317564457080),(1443,1116972981131706488),(1444,8117540287062857785477),(1445,15101255815),(1446,119860593524862),(1447,936845490254913669),(1449,12987016787981905797152),(1450,107602810228512541761093668),(1451,1108009217821393103),(1452,194072325898302),(1453,1139548160517439581),(1454,12987070831176964505632),(1455,208924121587772),(1456,14020097521898996146236),(1457,262474421489161483201370275844),(1458,990910679573217301),(1459,208915598762076),(1460,1013431976446238880),(1461,208915598639163),(1462,1117010915222388856),(1463,1720444884831576111),(1464,127001042673703),(1465,9150431836806961201300),(1466,111225344864159682556985361),(1467,127008492937429),(1468,1108007568553975958),(1469,484580867950477526198262923972349360717860),(1470,20804149295),(1471,14020966716625668907040),(1472,923346238124064922),(1473,123314344747336099095494722),(1474,1035951067718557792),(1475,119860794556561),(1476,140754468642997),(1477,886471457437845056170932953120),(1478,66522601127944),(1479,66527433064456),(1480,13134568226422474448964),(1481,13134550210374026240036),(1483,77380587498732848476881044),(1485,881516070503235683983752314957),(1486,544992731664121864),(1487,130857387729111),(1488,115465402853049207104331808),(1489,3689691127350883926025),(1490,1441221708136013856),(1491,940942028867007175288410374204),(1492,108312969494662),(1493,1026940575633997924),(1494,127008023158934),(1495,139102583947432),(1496,990909030104334517),(1497,139102718173331),(1498,1720444884026376251),(1499,4686036011203685048382),(1500,8412683654554367066212),(1501,8043748802220791185540),(1502,14352066847183013888044),(1503,2271899778577775274351287710793772),(1504,277332120402588641210264829996),(1505,23689691144),(1506,981902380337037398),(1507,1531274456948449348),(1508,34088887255060),(1509,9335115471767049961634),(1510,29058400264),(1511,309519165813126866775161995317),(1513,1040450275608494216),(1514,1013431976714739857),(1515,122408425186410819356295234),(1516,119688342092277903713206338),(1517,12913288357382778961998),(1518,1121517267924459668),(1519,122113314269304002955354144),(1520,12987070831177568526368),(1521,15237452008780970213426),(1522,119860794368126),(1523,8523395679381877997718),(1524,119860593524848),(1525,14905446626106523648044),(1526,7859209291242790887558),(1527,111225861422538290866479149),(1528,118761014304901),(1530,1108004270019068111),(1531,972891332254245000),(1532,8412688191692588777604),(1533,27717001310),(1534,9076838540037124849798),(1535,118761216065669),(1536,8412688191693260423366),(1537,7969952822025031950483),(1538,63145226386079993468115362949943173202),(1539,9076798003793396162695),(1540,69823657410009289765077124),(1541,9445872502353861918882),(1542,1441214009675595793),(1543,279807395833728110513388732462),(1544,9187469459386929709237),(1545,16040730798),(1546,544988887534764064),(1547,941318849084227616),(1548,108210667240147478122979360),(1549,1441220603456888864),(1550,886463599641382996314285588558),(1551,1468220762757849127),(1552,9445746396616023343249),(1553,65289779722046665881960582),(1555,945900142710082558202611425342),(1556,51509735027119074660946957828498800644),(1558,13208337187768711651407),(1559,828755249295925287),(1560,990912329042010308),(1561,175925887344657),(1562,8412683654553561759844),(1563,1531279404817883141),(1564,1139533859148005463),(1565,4464580493531446640672),(1566,4464580493531580956704),(1567,544996035031523366),(1568,1711436586065690677),(1569,1153045214095073440),(1570,140754200207544),(1571,1441220604396478512),(1572,911162256478245234053829091376),(1573,1720545490481561662),(1574,69827377741911),(1575,66800826099900788803485832),(1576,1035950524204638342),(1577,6789190041979778637960),(1578,1544804499364626494),(1579,227055460081746),(1580,3579091739247999860768),(1581,9335034403677772824780),(1582,125355600846953),(1583,13577312602188096577573),(1584,125909249466501),(1585,9076838540037124710535),(1586,118761685311583),(1587,1139531116745236676),(1588,108864805601361),(1589,1540287703718486023),(1590,126455112474729),(1591,140754200355000),(1592,9076770979996407218326),(1593,99517077823622),(1594,959366237707739270),(1595,1121527164602982497),(1596,1121523315238371524),(1597,314473646385435442613838397520),(1598,1441220606745362485),(1599,572025879736934453),(1600,1031448024491663570),(1601,423386199433150484),(1603,1026943868463816800),(1604,127008962322565),(1605,13134590746619634556964),(1606,563003285842878496),(1607,572025880273862718),(1608,1531276106215890964),(1609,8744783630414852522182),(1610,153937332576288),(1611,66524614615072),(1612,227055460081702),(1613,1135026966690889852),(1614,69219194500201977594020004),(1615,169328817643540),(1616,1031445275242807444),(1617,990910679573217413),(1618,1139529467276443844),(1619,1013430876733325460),(1620,1121523315976626344),(1621,18791276564),(1622,34088887402528),(1623,188574767784023),(1624,1067478468093321348),(1625,129757741859029),(1626,9445872500154771898583),(1627,138554371571901),(1628,3375225),(1629,16040706225),(1630,1121531561575358633),(1631,120960776315013),(1632,229260254863442),(1633,34714098371530974360876913147404806476809793323014),(1634,562984041838952480),(1635,188022327394323),(1636,860289795288826018),(1637,8412688191693192757380),(1638,8302034753247350751377),(1639,8302034753247350358161),(1640,9224385468831423414426),(1641,980563370873363782899528482848),(1642,139102651064525),(1643,122113314269304002955411488),(1644,127008962683044),(1645,15237506058024617959431),(1646,1153058410315129045),(1647,9076770979996205637767),(1648,1031443076219551892),(1649,8120434696),(1650,8523368657784919343254),(1651,95668787273879),(1652,16040730801),(1653,1040450275608395912),(1654,959359089606967428),(1655,129757741752484),(1656,85221144821886),(1657,38388006954232195318513696),(1658,36875853429412795251048468),(1659,1544801748974714930),(1660,140754200355032),(1661,9445872513349314060436),(1662,972894631594926228),(1663,193520556802128),(1664,38388006954232195318456352),(1665,123709689569415),(1666,227055460081726),(1667,1013428677710069965),(1668,188022797328471),(1669,15385147558008279416877),(1670,1121518367436087431),(1671,169333179981877),(1672,1040457422299537541),(1673,1697904893777821703),(1674,9076798001593970114695),(1675,1720444885033295959),(1676,1076479071486328968),(1677,14093884491595690663998),(1678,1153045214430691423),(1679,972894631460708550),(1680,1720563082667499607),(1681,1387190602873348146),(1682,65894242622850078675615876),(1683,1153060607593439420),(1684,14093884498193632993367),(1686,57181517570055),(1687,671102870770851908),(1688,69825498636341),(1689,990910679572709523),(1690,188022998655063),(1691,1121517267790217364),(1692,1031443076219043987),(1693,127008962543780),(1694,188029843783767),(1695,1067471872701530248),(1696,188031454339154),(1697,170982581944430),(1698,311992929976338370547801489474),(1700,125908511531156),(1701,125908377297060),(1702,1139547610023633080),(1703,16711868600),(1704,3023169),(1705,1031448573509214404),(1706,107598567378292548068548676),(1707,139100570427539),(1708,12987016787981436035104),(1709,20804059155),(1710,15385147574503101579341),(1711,139104060399804),(1712,37783396483986938831609892),(1713,7010555477762455486575),(1714,1013428676568686728),(1715,13577312602188096593959),(1716,130857387474983),(1717,69823015329840),(1718,999917878961578119),(1719,118761216049223),(1720,127008694296791),(1721,1720444884026613847),(1722,1720444884764966974),(1723,2576128491667288936085707345477676),(1724,4686036006804832878640),(1725,1022438075987951764),(1726,1585320401457225760),(1727,126452360929359),(1728,30830043577577798159613956),(1729,12876304794493026664514),(1730,2150098843603384418181424921780228),(1731,1747451633954234372),(1732,3136225748696426758176),(1733,3579078225700204052500),(1734,136905774579814),(1735,1008926177124515936),(1736,262470492037476332790507159556),(1738,262472305979671137239970709570),(1739,113945944521174806136946767),(1740,1040455773166313607),(1741,119687567288493311217205314),(1742,63478060952964682481458105457817665596),(1743,8744770122914773704864),(1744,38388006967746290587762736),(1745,8449622214436684177544),(1746,262460819450183652363227676676),(1747,1040401341031833662),(1748,32040297760945562395926534),(1749,563016479982395452),(1750,2576175536713622981926657091674158),(1751,14093884498193834369086),(1752,38388006967746293205024816),(1753,69217792390001096586739844),(1754,1711436586065633325),(1755,9076811512942943682758),(1756,1013428676702904456),(1758,421967749342159459622588177011004198264836),(1759,127002116825175),(1760,66526963548208),(1761,175928370511920),(1762,828759099802173585),(1763,972891881876037777),(1764,11474446833129337110590),(1765,279808000370424893023302664236),(1766,1315079681447600149),(1767,15090882344062843879430),(1768,66526963531824),(1769,1842030525804879918),(1770,69826371133527),(1771,51509735027119074660960470826538598421),(1772,1031448024491663524),(1773,1711437685778645052),(1774,1540300898059345990),(1775,1531292598890307652),(1776,210015244632123),(1777,7859123705255805616180),(1778,14020088513050138288205),(1779,11807303344999421444116),(1780,1711436585126060123),(1781,8276094665860639745236720700375072),(1782,1711436585125765173),(1783,18777495616067495222851165422361100332),(1784,4612231011161065611296),(1785,2150158270771006118243477641109550),(1786,14093884498193834369118),(1787,9335169523762027266236),(1788,1441220607819104301),(1789,111225344864159681416142893),(1790,9445746397716005167309),(1791,8302034753247149424800),(1792,170444033146899),(1793,11438089338217015337010),(1794,3763487110841554223108),(1795,53171412006152339592386521243465400352),(1796,1842008535035191302),(1797,567044548113810799563835556045),(1798,544992736026787920),(1799,1010196854899879905402200621122),(1800,945897415875457571913424764975),(1801,1376319),(1802,1387164214124453908),(1803,208915598770235),(1804,227056332455986),(1805,13577312604388730724423),(1806,14093884491595489198127),(1807,7305658333200229924999),(1808,2679079),(1809,108209191500621581157400583),(1810,4464589483686257590304),(1811,32040223973969267557703684),(1812,32040223973969267557703701),(1813,981897982156111924),(1814,609133602681357510002217107588),(1815,80273342496831),(1816,1819512527668027438),(1817,1135030815786934396),(1818,123709689569406),(1819,1035947774888738918),(1821,188029843726418),(1823,1697904893777846279),(1824,1139528365549494324),(1825,972886384317898897),(1826,1135006070466060309),(1827,7231862348606625349765),(1828,1711436585126035509),(1830,1387176309222187044),(1831,114859316620739711664037924),(1832,107599010140684363212816420),(1833,1040457421158785193),(1836,13909322460971963793428),(1837,66528037167136),(1838,1324114369768120326),(1840,1842018981268070406),(1841,14093884496544566591535),(1843,11363685274753373192237),(1852,111225344864161882049978405)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2714537 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5262e182a91479 0x11740a2858b194d 0x69c01986e901a2 0x1eac0a387a71682) (w 0x340ce881d01ca 0x1f12072c011002a 0x16a43aa8691167a 0x67440e80e50e5e)) (q (w 0x360088015001a 0x2a92008c04101c1 0xea409c801588c6 0x561d4801481cb) (w 0xfda0a2c3a91549 0x1c1a0a3c59f0816 0x620a5c1710a0a 0x56095812d002a))) (q (q (w 0x16843838bb70de1 0x51c40e840907ee 0x1bbc00682d1059e 0x363a00ac48b002a) (w 0xd0c1a280150262 0x56717800d067e 0x33120a3c5a91039 0x1034716419d842a)) (q (w 0x6ae29585d6834f 0x1da44bd85430295 0x3416782d3131e 0xaa415f869b11ba) (w 0x3423781a68297 0x103472141a78b3e 0x69c0a582090032 0xb3c166859f0986)))) (q (q (q (w 0x52e3788015001a 0x8147124147828e 0x51c3aa86a5057e 0x5416186990552) (w 0x560a5881d0de2 0x51e05c80bf0c29 0x52e16782cd0645 0x140427d81f30abd)) (q (w 0xb2620383de834f 0x1b041a3c6b71839 0x14344f98baa86a7 0x1d543488c4a87a3) (w 0x16b41eac74911ba 0x2d0440e43f58a8a 0xb4c1ed89f30826 0x141623a896689fb))) (q (q (w 0x128421a8201040e 0xe5c54b88430aee 0x10d4282412f825e 0x30ec25081dd087a) (w 0x31a2100c56f0aee 0x6403682cf059a 0x1d2c45e8ded025e 0x1d4c38287510e72)) (q (w 0x2d0437785250b56 0xb0c00a8bc50a1a 0xcfc1a183450d32 0x802097c4c3001a) (w 0x1a6409785771286 0x1d4c38288a70586 0x22f46f687510e72 0x149428685ab0e96))))) (q (q (q (q (w 0x545e28b410dde 0x341a2833f0686 0xa340a88e4c825f 0x4c40974201945e) (w 0x104c207881d1b1e 0x3419f8343068a 0x13f436683db025f 0x545e282d1059a)) (q (w 0x3419f8343068a 0xc8c03683aa840f 0xb3c16682c3863a 0x130c006833f0686) (w 0x27ca103c20708ba 0x4bc40e8bab1682 0xb3416982070826 0xd0c1a28015178a))) (q (q (w 0x28a097c00d067e 0x1a64169881d07a2 0x316c3748bc5059a 0xd0c19f8345002a) (w 0x2a246c740a3801a 0x1ba426180a3082a 0x540978c5b0dde 0x341a1833f068a)) (q (w 0xcdc09686dc8147 0x1b400c80c10512 0x1bbc051832300b2 0x130c09786e918b6) (w 0xd1400a82cf059a 0x28e006833f0686 0x1b3437485070175 0x12bc383865507b6)))) (q (q (q (w 0x240c39d831d0586 0xb4416782cd0d32 0xd1412c8015178a 0x1cbc006833f0686) (w 0x2d42ee412f8146 0x14040be8131150a 0x1b3428387070b3a 0x1e437789f30876)) (q (w 0x1ba462d8d8f075e 0x9640978413082a 0xb3c166869905a6 0xd0c1a28015178a) (w 0x28c397800d067e 0x81e2188bb0825f 0x9442b78bbd0cad 0xc84013838b02ae))) (q (q (w 0x99c0de8579121a 0x2c3c2ef8a2103c6 0xb3c4f986cd0a4a 0x1d2c45e87550d22) (w 0x6403687510e72 0x363c1688207152e 0x1a6403c86e9081e 0xf442d287530e0a)) (q (w 0xb4c16680a30e5e 0x545e28b410dde 0xd0c1a2812f103a 0xf7a00cc00d067e) (w 0x1e4374801901a2 0x4bc40e8b4107a2 0xb44166869905a6 0xd0c1a28015178a)))))) (q (q (q (q (q (w 0x28c397800d067e 0x28e2ce8bfc8033 0x130a097c41307b5 0x15ec1f640198032) (w 0x81e6a989f2837b 0x99e43e854b1245 0x1a161c0b70c19 0xe5e0588b2d11b2)) (q (w 0xf465f4800f0031 0x13f61d18d03002e 0x22ba282c06314b5 0x3002108c3af0422) (w 0x22f472745bb85fa 0xe9c5a645dd9306 0x10ec44845e18742 0x104c06088388d33))) (q (q (w 0x18442ef46d78ff6 0x130426a87130ec6 0x1b74283888a8dbb 0x10c42f382d51122) (w 0x254c1ee83df04fe 0x21d42de85bf0b16 0x34443482590e76 0x20e42098161029a)) (q (w 0x29fa2f3c88f0ff6 0x10f425146dd8b3a 0x179e2f387e08ddf 0xf6c65182e502d9) (w 0x1c1e01d8b488df3 0x5b437c82e513a1 0xa244e5416d8e0e 0x1abe05a86ae8df3)))) (q (q (q (w 0x37c00e80b71505 0x1a24322876716fe 0x27dc2ee8a530d3a 0x25f444882890df2) (w 0x8540a688231106 0x1abc2c583dd0862 0x363410a8c450b66 0x1e422d9ca29029a)) (q (w 0x12f424385e1025a 0x216c208812b096e 0x4c442d845d0262 0x32444f45b38b66) (w 0x32022eec6b30de2 0x216c20885bd0b16 0x216c2088da28d67 0x17740b786b30322))) (q (q (w 0x1e44208845d0e0e 0x4ac098812d10b6 0x368c0b745dd844e 0x3ca359c85b0822) (w 0x17842e086f10776 0x2b4403e84af0952 0x72c4348095013e 0x1e4409c86b302ba)) (q (w 0x294c34e8767066e 0x6440c789f71306 0xa244458227029a 0x16cc42d86011122) (w 0x8c42be8ad0812b 0x1c5c3898a530ec6 0x1e42079c5251916 0xcdc0b881fb1b8a))))) (q (q (q (q (w 0x22cc34e82530582 0x8544fb867b1306 0x1d9c724418f8512 0x21a42188a530a4a) (w 0x2540b1870713ee 0x222c4488289031e 0x53442d84110c02 0x21d204ac5b30bba)) (q (w 0x89c2ab80df1b7a 0x1a0c325867b1166 0x63e4118883042a 0xb6a0e5c3b90591) (w 0x15ac2508d9b0d56 0x322c164c4d50a4e 0x155c43a84c10a0e 0xec01b81cb1096))) (q (q (w 0x53441188830036 0x1a0438985dd044e 0x125430286830e0a 0x179c3f085b3012a) (w 0xb2216dc839111e 0x13042838c8b1522 0x208c441855710ea 0x192c3408713044e)) (q (w 0x128a164c6830e0a 0x13542b582d513ce 0x1c4c26085071916 0x15ae34187050d02) (w 0x21d43d28bb30de1 0x212c1dc84070ad6 0xcdc3c882db0592 0x1a742ee814d0582)))) (q (q (q (w 0x25424a86051306 0x223c2f387e10b66 0x263437842db9072 0xee42cf87071766) (w 0x63a2b5c469080e 0x1304283886d1522 0x155c16488751b86 0xa04143856b1096)) (q (w 0x89c0a6860505b6 0x25424a85b30bba 0x21a441c888f0fc2 0x1c4c33d89ad0bce) (w 0x1a74341864b0d02 0x36437840959306 0x254445418f81ae 0x224436b897c812b))) (q (q (w 0x27dc11a8289016a 0xb260a68227042a 0x27dc14488951121 0x7340e482c90b22) (w 0x5be113814d02de 0x224436b846907c5 0x8544fb82350512 0x5bc01d8037044e)) (q (w 0x223c2f3814d012a 0x189c28840959072 0x214c6c0860d1506 0x37c071801d016e) (w 0x192c34e816f84a6 0x1a0c4c188b31162 0x26fc15389f70cf6 0x208c441818f1096))))))) (q (q (q (q (q (q (w 0x8540b742c9842a 0x192c33d88b11166 0xaf416081db0d06 0x220c4fb89830d3a) (w 0xd6c193416f9046 0x123c5a682eb07b6 0x9ec0a181910922 0x5bc42584070772)) (q (w 0x58c2ee814d0592 0x20e42f387e1012a 0x1abc1ee416f911e 0x136c35783e284f7) (w 0x53413d8591112a 0x22442098469042a 0x2540b7827f0512 0x179c3f0888f0bba))) (q (q (w 0x5be2d480959072 0x294c4ad80d10ff5 0x35240a6816f0eaa 0xe04175416f9072) (w 0xee460483fd084a 0xe141fb427b8b42 0xfe2164c5a109f6 0x2ff216dc383070a)) (q (w 0xc1c55d438198c6 0x26c42d545118b42 0x1354453874b1242 0x248443a89b10982) (w 0xb5443483b9029a 0x5bc202803b031e 0xf7a01dc0951072 0xf7a01bc3b9006e)))) (q (q (q (w 0xc8c03286f1157e 0x13561dc85a10602 0x32944458d611121 0x53401b84d510ea) (w 0xec40388690772 0x20e404a816f0fc2 0x300a01bc839080a 0x18c190403b877a)) (q (w 0xdd46d4416f860a 0x15e40b08b5489ab 0x5344fb85d90ff6 0x16ae10a892e8ad7) (w 0x214c0708e010189 0x18fc3308e5d0002 0xa8c12983330c72 0x325a2d9c251054e))) (q (q (w 0x36544b383330262 0x37a41a8828b0d26 0x220c0f185d909ae 0x1d2c45e88a71046) (w 0x16ac3fd816110d2 0x16042be87e1029a 0x160c1f683750436 0x16a43a488b111a2)) (q (w 0x212c41c816b1122 0x201a2eec095006e 0x22442d587fb02c2 0xdc425883902d6) (w 0x17863f0814d012a 0x1fec0b0861110d1 0x212c0b588910b56 0x1f840a68095006e))))) (q (q (q (q (w 0xa2c2d945e79072 0x220c2f3856b0f76 0x1d54529864d0d22 0x22c43a588bd114e) (w 0x58443485a90e92 0x5ac44885ab0ff6 0x25401b884b1072 0x15ae2f087e1029a)) (q (w 0x21a42b586110bb9 0x1f842d587fb02c2 0x20e40b58891029a 0xde04a80371096) (w 0x24c204ac45d0d7d 0x22f43a2456b890a 0x177624782ea8b67 0x13822f0c45507b9))) (q (q (w 0x104c1728ce10b2a 0x124c0f38e1e8bcf 0x37fa249c07d13ba 0x32c1ee461188ba) (w 0x1a1c5854627877a 0x245a31fc4c51b1a 0x19c2340c43b150e 0x1b43bd468797ae)) (q (w 0x2eec17d800e8d5f 0x1abe35783268d67 0x246c3978a07030d 0x32246cc85a1066a) (w 0x200c3e38b37098a 0x1440578c22830f 0x69c16d82c906fe 0x167c63b84c5156e)))) (q (q (q (w 0x16ea057c301081a 0x13ec0d3833d06fe 0x12842b68dc285b7 0x11bc5fd8b590d36) (w 0xaa416d859507ee 0x1e6418080af0262 0x1fec3fb840d0b3e 0xcac2b6898e8daf)) (q (w 0x14e44ff86b28df3 0x25a406b80151192 0x29cc3cc83f707f6 0x58c3598c9c8e0f) (w 0xf041688a0105d2 0x1c1c49d8595077e 0x4c415486f908de 0x1f2c28387c70fda))) (q (q (w 0x1fec3f586d70fde 0x167c20685b70c02 0x1e6453981870fee 0xdf41ad8e2a8daf) (w 0xb944f94707884a 0x1c9e2c585891a0e 0x29d2399c28b14e9 0x16e43d447458a96)) (q (w 0x1dde1548b068ed3 0x19ac5ec85c91565 0x1a522e4c6b50d6e 0xaf45da820503fe) (w 0x1c7c3528771057e 0x1e7615487f10e46 0x15e43afc75f0bf5 0x1fec15484f30b02)))))) (q (q (q (q (q (w 0x17ec4f589d48f47 0xaa42c0857909de 0x35645c583528f57 0xd1e1a3866c86a7) (w 0xafc5da8d1b040a 0x1c2437e86a511ba 0xaa44d7854906a6 0x1ec43d587a28f63)) (q (w 0x1f8c3f787cb0f3a 0x1fd436b80770fe2 0x1b5e3fc83c50ff6 0x38ac00a80690ef5) (w 0x11bc24780d7120e 0xfdc1fe898d17ea 0xc0405782db0b2a 0x1fec3cc82a90dae))) (q (q (w 0x29cc3fa840d0b3e 0x1a609887f9078a 0x1fac057c6010b6d 0x29cc2cf840d00d2) (w 0xff2034c7f9078a 0x33545bc848f0d66 0x328c39743fd8772 0x26345fa80d70d5a)) (q (w 0xee42cf879907fa 0x1a447787e70ff2 0x32043b543fd8b46 0x161c2c586ad9686) (w 0x1b5e300845b19ba 0x1a447787e70ff2 0x1f2c6ea40698b46 0x1fa42ab80690fd6)))) (q (q (q (w 0x1a63fd87f907fa 0x38b21fec33d0a7d 0x14fe60480d901ae 0x1e76348871d1411) (w 0xee46838b571c55 0x36da3d1c59f082a 0x105426482db0b2a 0x35c43d183010b3e)) (q (w 0x5f40c68d188f47 0x353c3d5cab7173e 0xc0420a87a30fda 0x1e8c12d8ac28f47) (w 0x138e27784e28f47 0x14943d8c5071721 0xc043d487ee8f67 0x288414c47bb85e2))) (q (q (w 0x1dd43ce876e8fe7 0x172460e479d8bf6 0x201e4d688dd0b93 0x166a410ce0b1c55) (w 0x29405483fb0856 0x9ec056859a8153 0x2a41ee83df084e 0x2a626285a10772)) (q (w 0x2ddc18087070639 0x109e44b84a284f7 0xb94165827b166d 0xf8a13dc4051006) (w 0x10c460b43198632 0x10ae3f581310fd6 0xd6c1ce84511c55 0x35c4715442b8856))))) (q (q (q (q (w 0xe74715459b873a 0xb9426289f290c3 0x11443f5486d9006 0x21863f5835b10c2) (w 0x1fda0fec13103f9 0x361244ac42b081a 0x95407185fb03ba 0x193446e82bf165a)) (q (w 0x1c2437e86a50d22 0xa0c22a87e716ba 0xaa44ec801b0516 0x301c49880d7068a) (w 0x1fc43f1859f112a 0x1c1c218838b0f32 0x1fdc03487fb0b86 0x6e21588610262))) (q (q (w 0x1fa41a2c4771899 0x1a43fd88610036 0xfda00dc42b0fee 0x22562cf84070772) (w 0x23740348d170ff5 0x22543f484a30dfa 0x38ac236837b0262 0x1c1c218838b0036)) (q (w 0x218424a85d306b6 0x6e21587f700d2 0xcda215c89312cd 0x26d2236ca97123a) (w 0x1c1e2098ce105ca 0x6ba430c4950c09 0x6be2a289ad11ba 0x224e24784911c55)))) (q (q (q (w 0x390244fc0d70e5d 0x174c03487f7030e 0x150c5cf87ca830f 0xb94359831c9193) (w 0x6246bc40519aa 0x38a41e5491781ae 0x7cc280491d8792 0x157c2d08301098a)) (q (w 0x237447c455b8ab6 0x61c48fc5a50e92 0x24c62e980690fee 0x1d543488d6904a9) (w 0x150c0c382a90b4e 0x390449887cb0602 0x1fec2e980690fee 0xd4e5988352830f))) (q (q (w 0x227a498c0831c55 0x36624a1c3f91276 0x6c25b4951898a 0x37844b344bb8976) (w 0x25c61868ce492b7 0x24724bec13113e9 0xf8248ec3af08e2 0xf8617283bd0192)) (q (w 0x224c16f846707b5 0xee4202830307f2 0x25842b749b181b2 0x26d60c387f892c3) (w 0x271e2dc850711d9 0xc9a4e5c0cf1bc5 0x26c44e5401b8036 0xb3a4eecd4913a3)))))))) (q (q (q (q (q (q (q (w 0x22546868143014a 0x25c606c897093cf 0x227a4f6c4671125 0x3d458f489f81b2) (w 0x27b44ab889281eb 0xfec21488f49127 0x1cbc4a1889f0d66 0xee43cc89b105ce)) (q (w 0xf7c1dc83dd1126 0x10a61dc8cfd0772 0x10ba3ccc45514cd 0x38aa053c3db014e) (w 0x10a2449c4850912 0x6e415f442993a2 0xaa4712897d11eb 0x16b43aa86a50262))) (q (q (w 0x25f603e809a9287 0xf72214c4050851 0xee420289b11396 0x6e471249b18862) (w 0x328c4f38bdc93a3 0x2e9a4f3c3b9080e 0xcd24f6c8a7117a 0x1a9c3644335898a)) (q (w 0xdbc104839905ee 0x271c63d8a99008a 0x151428385b909ea 0x1a9e29285c30982) (w 0x64428083151a75 0xc562ce84c5031a 0x11f415283570d25 0x248c2fd85d90bb6)))) (q (q (q (w 0x294c46e87671ae6 0xb0a364c5c30cf6 0x71466442c3817a 0xe9428249c784da) (w 0x4ec22e8c208a0b 0x112c196844493eb 0x207c0b587fc888b 0x27161e189c48897)) (q (w 0x59426f81d10491 0x138454582cc83a3 0x1bde00c86f6940b 0x1ee2502ca0502ce) (w 0x33401e400d801a 0x31c06686f6807b 0x1f3c01987cc8f73 0x1fdc01987e8940f))) (q (q (w 0x1dc4234a098fce 0x11541ed4a3d906a 0x398c6d64a598776 0x1a9428d87730576) (w 0x170c37386df13b6 0xec421b842294b7 0xde420c89e48847 0x17f42fd81dd0ac6)) (q (w 0x23743aa86a50576 0xd5c2e98b5f0e92 0xa2450c85c31882 0x282a2fec74b117a) (w 0x214a533c44d08b2 0x1d2445887550d22 0xbe47108e5c94d3 0x36741ab89e294e7))))) (q (q (q (q (w 0x10642e18ad30bb2 0x1d5435285c30bb6 0x1d2446e874b117a 0x2b5c57083790b4e) (w 0x74022839693c7 0x1a4459a80df04aa 0x952541c7550c9a 0x18ec30780c50022)) (q (w 0x94472e82528023 0x2a1e1e0872e8c77 0xa2c15d81bb0bb1 0x226c0f289229517) (w 0xebc507825483cb 0x2a460778126941f 0x272a31fc4e70c7d 0x88c07a49cb81a2))) (q (q (w 0x2a8e113807881eb 0x341a555c4591bf9 0x4e40a24aad881e 0x2aee3008cfa828b) (w 0x14da3ccc3bb0f31 0x104c0b645378a26 0xb2618382c882db 0x166a29fc5a10a7d)) (q (w 0x114539459b8746 0x2b4e28a8bc094e7 0x16ea2a7c54f1155 0x104c39345bb867a) (w 0x1b8e05b86e28e4f 0x334a455c2a7192d 0x167416d4ad996ce 0x2b7e2848e2285b7)))) (q (q (q (w 0x2b52577c50b10e5 0x1d5432680e11746 0x1d2c48783cb06a2 0x2bc649a83af0b52) (w 0x389a583c0b11cb1 0x2bc444e800306ea 0x16a43a488b115aa 0x2bbe57788888007)) (q (w 0x2e40e882131489 0x2c1c2a080b5017e 0x58472984df05c2 0x1d2445887550d22) (w 0x1314444850b10fe 0xcc03b880b15de 0x202c7228b069017 0x1dc2d4887f1017))) (q (q (w 0xd44266800295df 0x36ac5af8237126a 0xcc14480c10c3a 0x1d2c45e875514a6) (w 0x24cc57780770b52 0x36a41d4878895e3 0x164021812d0642 0xd4421b80e101be)) (q (w 0xebc49a83cb05aa 0x1d2c48787550c9a 0xbc440a84e715de 0x1d24458889d06ea) (w 0xcc4998ad50b52 0x10c43018880960f 0xea419082d50792 0x14343c58b0f80da)))))) (q (q (q (q (q (w 0x2c6e237890f0b46 0x4b458d8b0f0f09 0x381402180e30256 0xdd458380bf0172) (w 0x2b5444e82f108de 0xebc019881509ce 0x1d2c48787550c9a 0x1dc2d487491162)) (q (w 0x1202583c9330b46 0x10dc33786f50a3e 0xebc24a83c9087e 0xdd4163874b121e) (w 0x16a43a488b1113a 0xad44bf448195aa 0x10c2be825501c6 0xf1c7028a45008a))) (q (q (w 0x120472c80bf0172 0xb1c3aa864d0d22 0x1d24458889d06ea 0x2bbc56a84e70b52) (w 0x1bd44de42b59266 0x10dc14c866f008a 0x30141ba82c7087e 0xebc05a80bf0172)) (q (w 0x22f448787550d22 0x227456a84c90e96 0x5842d487491162 0x32441a88002858f) (w 0x2cdc16389350796 0xcc24a889d056a 0x22c43a5890f075e 0x24cc57785a90e92)))) (q (q (q (w 0xe58384c915e2 0x34ec12482d51a5d 0x58413f821310d6 0x1fc45af8e190a16) (w 0x2bc4583800310ee 0x1d2c3a488bd1266 0xebc03b80330b52 0xf2c5b38e288007)) (q (w 0x144c38a42b58792 0x26ac3948bc6858f 0xebc19684371b56 0x16a43a588bd121e) (w 0x12061458c32878f 0xf60b380710079 0x26ac1e384cb178d 0x22f44878033086e))) (q (q (w 0xf421e3c5a90e96 0x39a337c0f101da 0x19a437586c70886 0x1b1e6ca80e68887) (w 0x176a375c59f1979 0x20aa2edc5c50832 0x4c462c46f580ee 0x10ec1d78c588e2b)) (q (w 0x24ce2e18a208e53 0x94249ac2e909c1 0x246a132c26504c6 0x141248dc5a1098a) (w 0x180c558450580ea 0x2bbe0648d32937b 0x13561f684d507d5 0x29ca522c4ed1489))))) (q (q (q (q (w 0x2bc61f683eb08ea 0xfb2583c2590e75 0x2c3e27684eb18aa 0x2c6e03b816b1059) (w 0x12da5a0cc9108fd 0x10442318ab1114a 0x20b458d88710c02 0x38da452c83f00ee)) (q (w 0x12ac2278ab1873a 0x104430087a1114a 0x1dc4168b1b10e2 0x161c51444ab907e) (w 0x12ac25e810115ba 0x21c420884630c02 0x20fc03b882d1636 0x2c6c41688711576))) (q (q (w 0x14ca080c83f00ee 0x402255c40b0c02 0x2ac425a45338916 0x404231813713fe) (w 0x12242428e368f43 0x2da23d0c1010f42 0x14ce3d08533026e 0x40629984090201)) (q (w 0x58c1768d7b09c1 0x14ce144894685db 0x3b408589c7024d 0x2c443ef47a1930a) (w 0x26160c68324914b 0x1a3c4ed846f1145 0x228e3fc8b3d0552 0x43c08880310029)))) (q (q (q (w 0x326c3cd845101ae 0x4dc49d8b690cde 0x102c2cf848b1112 0x2254600403184fe) (w 0x102c19e82fb073a 0x32b4096878e8223 0x326c19ec451028a 0x444018813716d2)) (q (w 0x122c154840b042a 0x4b46c488368223 0x1b4270878f06be 0xd7e17083270322) (w 0xc941e080650685 0x326c3598b5717fe 0x1f0419e8e3306be 0xcf6113825b042a))) (q (q (w 0x2ffc1e0893b0685 0xc417d8b57073a 0x1f042de8111067a 0x122c154840b0b3e) (w 0x141c44440319122 0xc8c18080da8223 0xce406a80390056 0x39144854039814a)) (q (w 0x141c43386550ff2 0x21cc44888890baa 0x21fc20a8ac30b7e 0x212441b87df103e) (w 0x1a443b88c4a814b 0x35615487230e3e 0x15c40a681fb0325 0x229c39c80db96f6))))))) (q (q (q (q (q (q (w 0x15f412886890d1a 0xaa46f08635181e 0x1a422e8b3e8327 0xce62088691167a) (w 0xce43ba8d730325 0x35427a854902e2 0x219c26081110a9e 0x15144a7858b0e4e)) (q (w 0x1cec44488731122 0x1f7c40f80a50822 0x303c06d40a59092 0x2942cf894e81b7) (w 0x96401887f8814b 0x280a018c7df014a 0x37a088c12d0412 0xe8464d83bb16ca))) (q (q (w 0x4ec20884b5074e 0x1fe464a883708ba 0x64e3ef80a504b2 0xce6208845d199d) (w 0x4443c781930256 0x1a3c32588b30d36 0x96445187f9167a 0x1f7c05280311092)) (q (w 0x2ec2668b1c8327 0xebc7228a51079a 0x260c4878193106e 0x207c43f8b3d0d12) (w 0xc442482590ff2 0x222444887df014a 0x29622e8cbe8063 0x33420c9cb690d65)))) (q (q (q (w 0x1134640433d81e2 0xa8c712435f8776 0x22320cfc1a1033e 0x16a20d0c0310006) (w 0x223443f87df1016 0x2b542768a72879b 0x13360198d5b165a 0x381a27ac2f51581)) (q (w 0x11d415384390d46 0x320c45d8a850c96 0x4c46c583af01be 0x207c43f88890182) (w 0x1bea2a7c1a110b2 0x153c3ef806904b2 0x2baa0d0c1a1079a 0x79c3e0861914c2))) (q (q (w 0x58412c819b032e 0x684439850710ce 0x1e41e680691112 0x175643f87df0a9e) (w 0x1ac03287b91b65 0x21cc28388670baa 0x21fc03c88890342 0x1f7c2a7806904b2)) (q (w 0x166447241a1879a 0x9a426e40ff81fe 0x4ac3a1426985c2 0x153e0588942879b) (w 0x2ae22eac2ff0649 0x914123827f029a 0x2c5437746198a4a 0x37ac23a84710676))))) (q (q (q (q (w 0x79623b81e48ddf 0x269a37dcb370b49 0x4c45ae46698cd2 0x149426c8b148e87) (w 0x22d44428a0e8f83 0x1934458896e9017 0x1bbc38486fd0d22 0x23dc1998673028e)) (q (w 0x2a1415182a70fea 0x1a409883af0876 0x2f0a442c7e30fe2 0x19cc30786ef0082) (w 0x86c65648a38cda 0x381430f48b58506 0x7fc0ba81731b86 0x2e405f880b1146))) (q (q (w 0x1ca454288f708ea 0x22d40fe843b075e 0x373c377461f8262 0x1a8c0b987298e0a) (w 0x4c40ff8dc3153a 0x1ca639486a282e7 0x2cb400e861f0021 0x1bbc38486910c9a)) (q (w 0x22d46fc866d0ce6 0x1f8c03481730262 0x262439440118fe2 0x4c4008869b0d3e) (w 0x4603487e30fe2 0x1040218a0f0189 0x400280e301be 0x9440228a8e8c3f)))) (q (q (q (w 0x190c45988b104aa 0x7fc0d1863d0c3e 0x22d44fc8df9057e 0x5e446287fa8347) (w 0x15f40ff866d0cc6 0x9541288df9057e 0x192c45988dd0d46 0x1a445a87f10c86)) (q (w 0x8240ff8da482f3 0x146c37687f28c3f 0xe5c1ba860f0afa 0x243c45e8b2d04a2) (w 0x1a6c34e88b31a0a 0x22d43f1861f057e 0x5e400e80df01c6 0x1a414587f10346))) (q (q (w 0x22cc45888ca872f 0x1a6c30f82be8c7b 0x38c45a83970c7a 0x1fc40d18179003a) (w 0xcea0bcc0690516 0x22f429583750bb6 0x373c5188d050c7a 0xaf42be869b0d3a)) (q (w 0x1fc40d18179195a 0x36e20bcc0690fc6 0x296c1f682f1082a 0x11bc19c87e7075e) (w 0x1f8c3f88061189a 0x443f580690f8e 0x5e4096877b0256 0x313452d83ec8347)))))) (q (q (q (q (q (w 0x27f46284339875e 0x1f9c22e89cb0c22 0xea419282f10672 0x1f8c3f8841500da) (w 0x1fac03487c707ca 0x4b43bd812b0022 0x2720d1c1a302f2 0x12d40fd84511262)) (q (w 0x1b41d481a316d2 0x443f587c7082a 0x5e4096877b0256 0x1fec0348c4d08de) (w 0x152c53a81aa82f3 0x17ec44d82831b5a 0x1dbc6fc82bb1cc6 0x68e2e1869f0ec2))) (q (q (w 0x12ea0bcc25702f1 0x5e43fa41ab826e 0x13a43ba863482f3 0x2c3c12a8a0f0d22) (w 0x19c212bc2a9075e 0x227c1fd4397828e 0xb8400a88930782 0x1eec18187ed05d2)) (q (w 0xea40368325064e 0x1a9438e81110ef6 0x1f1c31a87750ede 0x1fec2e187a30f96) (w 0x1fa42cf840b0fea 0xc9a00ac06902f2 0x1aba0bcc2e900d6 0x18142db44bb8716)))) (q (q (q (w 0x5403485d30bb7 0x284488461f8b3e 0x2b1432983b10846 0x1bfc141828b054a) (w 0x127c4f78a0d1a02 0x5b46a540a18b86 0x6c1f1416d825e 0x32ac07180b500b2)) (q (w 0x6e00a87eb0262 0x108e33982051835 0x193435187090dde 0xa8c153801b0c96) (w 0x1f8c3f887f50022 0x4c430f87e900d2 0x194e16a80150fd6 0xb543a18a970975))) (q (q (w 0x194c3f3843b0f8e 0x12ee00a87eb00d2 0x543f58131149d 0xb5471d83228cc7) (w 0x1fa432987e7075e 0x193433188b10c3e 0x1fd425d87090dfa 0x360436c825c8977)) (q (w 0x356a12ec68b0dc2 0x1ec412e83b715e2 0x6c17287ed0a4a 0x38c00e87e710a6) (w 0x1f8c0088885054e 0x543f5813100d2 0x1fd425d861f0fd2 0x1c4434586470dc2))))) (q (q (q (q (w 0xa8c15384228037 0x1a7c38086ef0022 0x1f8c3f887f50036 0x4c430f87e900d2) (w 0x247200dc0150fd6 0x22c448786fd1ab2 0x42034c4750dbe 0x23bc00a87eb110a)) (q (w 0x6c20687e90b46 0x10ec4da40118fea 0x23c437d4015893e 0x1f2c00887f71a52) (w 0x12741a785d68037 0xa9c31b425d887a 0xb7601282dc8847 0x6a24ec47711e5))) (q (q (w 0x1fac0c387f9144a 0x1fdc2d484290fd2 0x15a43fa401b8022 0x1d6c37e80e70a3a) (w 0x6c3f380330876 0x1fdc3f581870ff2 0xebc23b8c570022 0x12ee3f5801b0fce)) (q (w 0x1fe449988c90fd9 0x22f43fa851d830e 0x16a4154874b191e 0x1f9c21d84bb0fd2) (w 0x1fdc0c387f90036 0x1fda00dc7eb0022 0x128225dc0111972 0x1d4c1b787050262)))) (q (q (q (w 0x12ec45885a907de 0x1fac00887f708ea 0x185c098801c8977 0x15ec1da825d0676) (w 0x1ef41f783eb008a 0x12ec3f187f11932 0x1d2c45e87550c9a 0x1d4c38287491162)) (q (w 0x39043fc87eb0b52 0x187e00887f707ca 0x77c2b78b190d79 0x331c28584f109de) (w 0xedc7008d5b043a 0x743328a69000e 0x1a4c5418ce301be 0x10ec21e8499092e))) (q (q (w 0x1d2c25d87e30fe2 0x22c43aa864d0d22 0x16a43a887390e92 0x1fdc1f28e410ff2) (w 0x1fac30f84710022 0x1d4c3828cfe8933 0x1fac00887f70b52 0x29a402f44bb8932)) (q (w 0x2c54671801d0c5a 0x126454b84bb0936 0x1f8c3f8861f08e2 0x1d4c38287550c9a) (w 0x443fb87eb0b52 0x1c1400a44998fea 0x443fb85a90ea6 0x26c461e40158262))))))))) (q (q (q (q (q (q (q (q (w 0x4c400a87e704f6 0x1fa400887f70fd6 0x19cc3e040158932 0x1fd44ee8e5b0fda) (w 0x61c3fc8b6b16fe 0x1d543a586a5117a 0x9ec4d885ad1c1a 0x1fa43f187f10fce)) (q (w 0x4c400887f70932 0x182c56c41878fd6 0x1a940988e5b0a4a 0x16a43a588bd0eaa) (w 0x2fc4d58bc70fea 0x1d0c1b880df152a 0x1f8c3f8843b0d02 0x4c400a84990036))) (q (q (w 0x22f448787550c9a 0x16a43a987050e96 0x443fb87eb030e 0x2c8428e4015936a) (w 0x1d2c45e84090b36 0x1fdc3fa80150b4e 0x200a00dc7fb0022 0x1fec00887f71192)) (q (w 0x61c245801a830f 0x103c68f401b802a 0x174c43680150746 0x9ee00887f7136a) (w 0x69c0bc8a8716ad 0x16846cc84090b36 0x9ec3f380030fd2 0x1fdc3e38803098a)))) (q (q (q (w 0x1b1a0d3c0150022 0x35dc6b9847d0a5a 0x1fc43f384290fd2 0x9ee00a84950fc6) (w 0x1fdc3e58b3715ad 0x1fec15489b50022 0x282420781aa8853 0x2b5c570801b08de)) (q (w 0xaa43018429034e 0x1fec00a89b50ba6 0x1fea00dc0110fee 0x1fa400887f71b4e) (w 0x1fa20d3c01b0602 0x6c178830107de 0x1fdc2d387491162 0x1fec0d385f70022))) (q (q (w 0x20841de872e834f 0x1f9c2078d1106be 0xbf418287e90006 0x1f1c40181870357) (w 0x5400887f7034e 0xc040d541878036 0x443fb87c71006 0x248a00ac01b002a)) (q (w 0x69e3fd87f504f6 0x69c1e283011411 0xab415788bd11ba 0x2b5c0d8874b0e92) (w 0x1fec2e181870b4e 0x6c3fa80110fee 0x18d200ac9b5002a 0x23744d684f30af2))))) (q (q (q (q (w 0x1fbc3e5801b05e2 0x5459b85ad0e92 0x463fd80110fee 0xd7400ac37b1789) (w 0x1b940758bc48037 0x61e1a88a4681d7 0x1bd202ac0550645 0x9bc05941a782d6)) (q (w 0x2eac0d986cd0776 0x48c041808100fa 0x9cc0d941238f5a 0x4840408bab0f32) (w 0x1d403987ad0106 0x6ae6578d208243 0xeb469b85a910c9 0x9be4d086e107d6))) (q (q (w 0x424137876f0355 0x484093886908de 0x1cc03881030246 0x6ae03a80fb026a) (w 0x9be243848d1755 0x20f4139c0d91869 0x9bc42681ab04f7 0x4d40918121024e)) (q (w 0x40c038807500e6 0x123c5d5412181f6 0x127443341238922 0x6a442e41ab834e) (w 0xef41688bab0302 0x34dc2c585950776 0x48c41e81ab10ca 0x6063d6826f109a)))) (q (q (q (w 0x32bc23b88d11959 0xea430841ab8262 0x9ec13f81ab109a 0x21a40408181024a) (w 0x484150826d0562 0x4d408180fb0212 0xe2207dc07100ea 0x7d402b80918122)) (q (w 0x4c094830903de 0x43c36680f101b2 0x3ec03881351526 0x40e03a81230102) (w 0x40c07e82730249 0x1c403a81350246 0xd1443440fd8102 0x11a422e8867109a))) (q (q (w 0x37540fd8d628207 0xe840f541219296 0x213409088688303 0x45c02380510302) (w 0x40c54986cd0026 0x1c407d81350102 0x24208bc0f100ea 0xdec04e40918096)) (q (w 0x7d40f4809100ae 0x4c08b812903de 0x2a4c08786cd01e2 0x1c403a81350206) (w 0x3f441e808101f6 0x45e22a89748207 0x124c047804903f1 0x23e040811d0232)))))) (q (q (q (q (q (w 0x466234834510cd 0x3f441e808f021e 0xe14137884d10d2 0x4d407d81171756) (w 0x2a4a047c10300ea 0x213404786cd0232 0x20f4081826f10d2 0x1c403a813501fa)) (q (w 0x3d45dc408f81f6 0x3bc0928345107a 0x48c1a2883c81eb 0x219c426886901ea) (w 0x3bc087846908ba 0x1cc3d6808f0366 0x45c5d5808300e2 0x23e03a813501f6))) (q (q (w 0x3be4268d311079 0x49c137812310d2 0x4407b8075026a 0x324366807d01a2) (w 0x20f207ac071011e 0x9bc091884d1296 0x23e4208886481f7 0x150c3ba884d096a)) (q (w 0x20f41c486911296 0x1e6406c8bab11b2 0x9e407d8125009e 0x7ec04981e90366) (w 0x3dc0828075026a 0x1b3403e80d10022 0xa84038808f0192 0x1cc3d680f510d2)))) (q (q (q (w 0x34841d4884c8127 0x1a3c34889db0eea 0x11c46c883d0132 0x3dc09a812501b2) (w 0x1b3403e80d10022 0xa84038808f0192 0x24e04980f510d2 0x24c137812301dd)) (q (w 0x23c068801110d2 0xebc38a408f80ea 0x11bc03b88670876 0x9bc4268123107a) (w 0x24e047882b00ea 0x26e4111810904f9 0x2eac0d986cd0ba2 0x1eb4041808100fa))) (q (q (w 0x24c038807500e6 0x21344d488688133 0x364023883d0302 0x3b40d98bab0d9a) (w 0x49c548812901e2 0x1cc09a87ad0132 0x23c415807100ea 0x26a441e40998126)) (q (w 0xe8402b884d01b2 0x7a4048809d06f6 0x21a40d989a503de 0x5d417c40918f5a) (w 0x1b041f68d770d6e 0x35743708a8b04aa 0x1dbc3528691117a 0x150c2fd87750eda))))) (q (q (q (q (w 0x31341d0847b0712 0x26a4433884d0b86 0x36441e8077075e 0x6b4130804f04ee) (w 0x202442f836d0122 0x13e01f88690542 0x219422884150969 0x21a44d4884d0006)) (q (w 0x213404981350752 0x21a4047882b1352 0x36441e80751756 0x13c5d580f1024a) (w 0x23c4158075026a 0x13e03980990126 0xea420a8dc70fa5 0x26a4426800310ca))) (q (q (w 0x3b409280d7107a 0x20ac09a804f0d9a 0x1c403a808f05de 0x10ba027c8690126) (w 0x9e413a80b3020a 0x2eac0d986cd0786 0x20c040807d0236 0x24c04c804f023e)) (q (w 0x1eb4039807500e2 0x259c7318bbe809f 0x1f644d85fb06f2 0x20641e8c4d10d1) (w 0xe8404b80610fa5 0x11442308bab0106 0x19c3e9408f826e 0x9bc04d87a10d9a)))) (q (q (q (w 0x4dc1d080970f5a 0x11442308bab0106 0x13e027808f009e 0x20da047cacd1565) (w 0x3772048c8490342 0x10ec1e5409389e2 0x33c06486f6812f 0x2ce06788e28133)) (q (w 0x11dc62c857b1419 0x3c65a586f681df 0x2c7a07ac4870679 0x3240768b790b1a) (w 0x2cc37b40f781ae 0x10141dc893b01ee 0x5ac03b883281ef 0x3f622c895681f7))) (q (q (w 0x40e37b845d0c4d 0x2cfa082c0d707fd 0x3ec4444109889a 0x4665798dda822f) (w 0x3f208dc0030f99 0xac1a140fd881e 0x476060882c8057 0x20f208fcb1b107d)) (q (w 0x24ac1fb4121834e 0xc54180855b0782 0x366439d859d0032 0xa044564125898a) (w 0x22245448832824f 0x6062068cea8253 0x69e300840b1969 0x28cc34e857d14f9))))))) (q (q (q (q (q (q (w 0x7a62be8c40835b 0x7ae2ab86011075 0x20ea0f7c03110b1 0x27046e141f580ee) (w 0x88e51383ee83f3 0x62130cbd717bd 0xe02136ccbf15de 0x122428883f90b2a)) (q (w 0xa2c339426f860e 0x7a60f4823284e7 0x1bba13aca610489 0x1bba13bc6170e0a) (w 0x11a45ee42798c2e 0x103418082da84f7 0x9d605a827484fb 0x149445388bd13f5))) (q (q (w 0xab62ca89208543 0x1812158c0cd162d 0xcf6637841500ee 0xd0e03b8a890341) (w 0xd0c00882590679 0xcf6425841510b6 0x22c4325875909a9 0x1a0c21f84371166)) (q (w 0x304457861d0cf6 0x1dc0d08289075e 0x4444184e70687 0x167419e88eb1096) (w 0x7cc0248d18867b 0xd762628ab70146 0xdee03b88db0341 0x33e219ec33d0fc1)))) (q (q (q (w 0x324c2f843898c02 0x9fc1e1c4310716 0x1c24457849f0942 0x3254322864d1306) (w 0x18141fb813108de 0x167413e858f0b2a 0x4424a8301078a 0x33e419e840d160e)) (q (w 0x1bc21ffc33d081a 0x2ffc19280650016 0xffc42d8d711c6a 0x1f8419e8301081a) (w 0xc540be8d1887ff 0x18fc2de88ff1236 0xcf4206830107fe 0xb9c0c7433d8b3a))) (q (q (w 0xcf441c8bad0302 0x33f42128b4c87ff 0x13fc55f838507ba 0x194035818d0de2) (w 0x2ddc1dc830107fe 0x20e4209859d14fe 0x11743024385867a 0x1ac03286f115de)) (q (w 0x2c1c1c2884b0aae 0xcf441c865b0826 0x2ab42268b4c87ff 0x155c32d82fd0c0a) (w 0x104c58383851096 0x10a619e8839077a 0xc94249c4af0c09 0x155c32d84290933))))) (q (q (q (q (w 0x104c58383851096 0x10a61ff833d1072 0x52c1738493064d 0x1f142148499060a) (w 0xe1442585570cb6 0xcf441c8413160e 0x38d4302442987fe 0x52c1738c31064e)) (q (w 0x155c32d87c5060a 0x104c58383851096 0x10a41ff833d1072 0x65467484fe870b) (w 0xc8c173814b02fe 0xdc3e28385064a 0xffc19e88390826 0x20e4209842915de))) (q (q (w 0x32c124414b867a 0x34c12d433d8442 0x52c3f0438587c6 0x229c45e8a5e8297) (w 0x101c1ed43ff8a4a 0x10c26a44298772 0x78e29581e28927 0x5ca24cc289193d)) (q (w 0x2c43778673054e 0xa8c45a41738262 0x7f459686088937 0x38c429801d0162) (w 0x22c438486910c9a 0x4c424d81730dfa 0xa9c3248332893b 0x38c00e8853093a)))) (q (q (q (w 0x1bf4348864d1162 0x126c05881730e12 0xd6419241738262 0x12ee19184ff093b) (w 0x9b4182806502fe 0x2ecc067801889ab 0xee44b884f384f6 0x147610a87ae8a23)) (q (w 0x1d3a2abcd3d156d 0x30bc50a459b8552 0x1c243528691057e 0x20422e8c2a90946) (w 0x27ac59e45f7850e 0xaa41fb846f0bfe 0x103427f85430c17 0x20a230fc59d0602))) (q (q (w 0x28b415d41f583ea 0x12fe25f84f88c7f 0xa8227cc3bb0bc1 0x22f429289ed099e) (w 0x133e5738afa8543 0xab620682ad1951 0x2d6424f83c30941 0xa6c3e88e130262)) (q (w 0x23fc0a58cf90c02 0x16541fb846f0b1e 0x16741808b071952 0x17865ac8a5c8787) (w 0xf0e58383c3175d 0x19265f88505067d 0x1f3a1aec35d1615 0x62c5ff4653960e)))))) (q (q (q (q (q (w 0xbf41ae85ba8317 0x2cb470245bb873a 0x191c345801d13f2 0x68c19c8111025a) (w 0x12d41d48a2d0ef2 0x2da42dd8a0b08a2 0x2064237847d026e 0x1f5c3ed87cd1c26)) (q (w 0x2c1c05884e70c0a 0x194c1e1809119f2 0x30020d1c14b0022 0x2fec0a5433986ba) (w 0x1f340988be10dfa 0xfdc23783c30fbe 0xc045838ca90b2a 0x7dc04d435d8b3a))) (q (q (w 0x26a0fbccbb0abe 0x13fc6738a1303e2 0xd94023806f03ee 0x62c63c83250672) (w 0x35c413784a9095a 0x16541fb835d0fa2 0x68c6548301055a 0x16742de8cf9160e)) (q (w 0x424009406f8022 0x26e008806f155a 0x1bdc313844d002d 0x1bc4728aad0136) (w 0x12c41c3409b8022 0x11c02484ff167e 0xe7417e83250206 0x1bc67c88e50136)))) (q (q (q (w 0x34c16840498022 0x16542ce84cf13fa 0x340c290409b877a 0x3a081c3a3073a) (w 0xb44051845905fa 0xef408184cf0136 0x3402485950776 0x1bc0088b070b3a)) (q (w 0xc1457383228093 0x3e0078d248137 0x26c05182fd08ce 0x16541dd83bd07a6) (w 0x2fb204dc59d160e 0xb3a084c3df001a 0x115400b41a3801a 0xc1408482df0346))) (q (q (w 0x42604d88e505fa 0xab20f8cb070fa1 0x7de58387cf01ae 0x4c40a582a901dd) (w 0x7dc137c43101df 0x12740c041f183e2 0x337c023842509fe 0x1f3c26182ad16ee)) (q (w 0x9bc2ce88e5160e 0x1240f881090136 0x2c1c3e8801100de 0x12ea024c0490022) (w 0xe12023c04700a2 0xd6427d405185ce 0xf741f185950776 0x27f204dc59d01a2))))) (q (q (q (q (w 0x28a04dc09b01a2 0x144313809b05a6 0x26e583859d0b7a 0x14404d83050345) (w 0x16f403780490c4e 0x1260088b070b3a 0x1f3c3ed81730fbd 0x18fc3ed40518fae)) (q (w 0x18d415487750d4a 0x26e00983d080df 0x28e230865d08a2 0x333204dc0170135) (w 0x152c1954109874e 0x160c2bd875e82e7 0x103402441a38552 0xdd4153873283e3))) (q (q (w 0x126c51a8aa7150a 0xebc0588c8314f6 0xb5c5088a2083ef 0x2fc648426f887e) (w 0x9540228da91c0a 0x1a4431e8925165a 0xab63b3875b0ec2 0x16740fa87870fa1)) (q (w 0x122167c1f10022 0x266a167c2cf082a 0x104c16742fd8b3a 0x4c00742cf8092) (w 0x4e5158048801f 0x12419cc40d0f9d 0xd76206884486b3 0x1221b2c40d0121)))) (q (q (q (w 0x26a40a5435d86ba 0x4e1ae82cf0026 0x10ec09888f700a1 0xb3c00985d309ce) (w 0x12420987cd07ca 0x1254008859d0f0e 0xb3a028c2cf0ba6 0x1674008899b10c2)) (q (w 0x14602883590ba6 0xa621aec40d1081 0x209a14cc0b9017e 0x256a1c2c413081a) (w 0x346c10281ff0ace 0x2cc46ac84a31406 0x1a7405881310552 0xd621c3c76d0dfe))) (q (q (w 0x1441e2836500ee 0x246424f43a78092 0xf460be8c528787 0x2d41e58583116d) (w 0x1b41e882930a06 0x243c2878781074e 0x16d40a583870552 0x4c4009835d001a)) (q (w 0xf141b280770022 0xb3c0f8804900a2 0x7c417e835883e3 0x441e2836500ee) (w 0xe120f8c0510092 0xb3c02481f101de 0x252c37e8a5c81df 0x11dc6ea8bfb0262)))))))) (q (q (q (q (q (w 0x4e167801306b2 0x163c65d83fd0be1 0xc140ad850109fe 0x1bdc0bf8107136e) (w 0x167414d8d571132 0x96457480ef0862 0x4e00980110092 0x52a077c41306c9)) (q (w 0x12402880ef0026 0x70c20a883a8027 0x2752024c013044e 0x1a1434740519026) (w 0x4a083c0130182 0x10340248107167a 0x89c0e183850296 0x240c140498026))) (q (q (w 0xe0c2ac8ab70312 0x26a004c013044e 0x258a083c45708d6 0xfdc0b8846f0bc2) (w 0x4c430f82a90c16 0xc0416d814b0b2a 0x209c26482150b3a 0x20cc00982270386)) (q (w 0x25c416641838092 0x341dc84291946 0x32c46af41898092 0x1b426a817f032a) (w 0x1e042348cbf04da 0x62442282090f9e 0x275c4b1827f03f6 0x89c0e182150296)))) (q (q (q (w 0x1245d984c90026 0x12467c418988d2 0xa4e1408a2283e3 0x13fc60981ed0349) (w 0x1bdc0328305064a 0x5c436e8cbf04b6 0x2ecc00982270312 0x4c426484690092)) (q (w 0x119404d41838306 0x60c4ac418988a6 0x7ac2888854834b 0x60c0d281f10c02) (w 0x60e0248013044e 0x10a438580a905d5 0x96c0c489511a22 0xee4262873b0592))) (q (q (w 0x7c430081eb109a 0x1240068013044e 0x9ec05a88b88153 0x4c11381c3107a) (w 0x52c15480a90262 0x319c0c08bc4834b 0xb9450083150012 0x4c11381c319b2)) (q (w 0xcd4024873b098a 0x69439d8c7704b6 0x12400982270152 0x70c2ad88268013) (w 0x20a463b8013044e 0x2441580490712 0x261455b40a98306 0x31dc054830706fe))))) (q (q (q (q (w 0x1cec1c4882904b6 0x60c00488271056 0x12400982270386 0x2a609886d48013) (w 0x4c09886d50295 0x41c08641818012 0x2fe4192837d0756 0xfdc01c818d1302)) (q (w 0x9f42ca89210c3e 0x16742de825b078a 0x89c0f5885b0602 0x4c0248cf90012) (w 0x2e7a004caa10302 0x96c0048c89024a 0x2a842de81eb10aa 0x1674024818119f2))) (q (q (w 0x23fa004c013044e 0xe639d83010f56 0x12667c80090c09 0x2ff2086ca89104d) (w 0x1044094125899e 0x193446c80e103be 0xa3414286e70d22 0xebc10883ed1502)) (q (w 0x20ec42888290182 0x43441d4041842a 0x6061a2814a821b 0x2fd20c1c48f1b1d) (w 0xd6c63c418d8b3a 0xb4a0d2c2df0852 0x350c59e41eb81ae 0xaa40a541f18b86)))) (q (q (q (w 0x20cc1a1884484fb 0xb2600984e710ee 0xebc28c851719e9 0xb3610a80c10686) (w 0x52c2e188c303e1 0x22cc45e869b188e 0x4c13e88d90d12 0xb2400480490062)) (q (w 0x19ec4598e0284fb 0xb2610a8211115e 0x2d41ee877d0ded 0x2a6c22e80a515de) (w 0x96c0a582890552 0xc4113827d0dba 0x9f600980090092 0x6941dc818d0135))) (q (q (w 0xb4a0c6c0491ae2 0x96c16d80650016 0x4c113859d0b7a 0x62c01c818d17f2) (w 0x9f418080491ae2 0xb0c1448a9a8073 0xdd453982f90d6a 0x2c427383ed07d6)) (q (w 0x4c004803901de 0x54414288128093 0x19841618235193e 0x294c46c863b03be) (w 0x139c02486e70d22 0xe407782150162 0xc6c0130012 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,123703179010133),(3,25389877416323669033009156),(4,16980582631),(5,1040455223477985427),(6,163),(7,981900731069595794),(8,1474612),(9,16711999540),(10,8043744301370278731862),(11,119860593524883),(12,80273342496881),(13,8744738593318865789014),(14,18790744069),(20,7674638256168252850309),(21,7637681711578803675270),(23,7674732831760427630725),(24,138555177050236),(25,66527433515093),(26,188025011920983),(27,11073994836),(28,16711999704),(29,972894630655205523),(30,8449491590801473470597),(32,554661822953182239103461670965),(35,8523377665533124206727),(36,103372345095978849975721990),(39,1026944424930844772),(40,6287861445942293934828451420012550),(42,972885282859843719),(52,56992942494036995742595860604524339232),(55,6198754596939927240764),(59,16979255381),(60,6235476935654773530676),(61,1216014784571498502),(62,34894767858756870265132534910787480476180216758316),(64,1026938371174072414),(71,945894393560867997995703713862),(72,138552828133500),(73,103367843550001706660716583),(74,125909182619796),(75,12544348973407935283220),(76,14295408774),(77,14631420108),(80,172884213733461341704997803754207933120544),(81,15101305038),(82,123709555384453),(83,340319257460493890709275695937201821098118),(84,69825498619957),(87,1139547611433017560),(88,67),(89,118761551708293),(93,761166618121920597),(106,24093122670),(109,2256099843790181446081122255271099460290160042064006823982),(114,139103322169489),(115,1711437685778645084),(117,633901772974213054394031931478),(119,138555176984700),(120,123709487726724),(121,37783101291044111051563044),(122,137454054760658),(123,14899929301),(124,1013430876934627488),(125,139096342003799),(126,123709353992340),(127,7969952807730374058117),(128,139103657795686),(129,8302016733900568805522),(130,123709488226451),(131,16980353230),(132,8302034753247350726801),(134,8265105231898758266933),(136,175930384195601),(138,6494042131851214160008),(139,68177842012247),(140,4686036011203349512252),(141,1013426475666186327),(142,1035944469373296661),(143,1139537163924217958),(144,1139536064412590180),(145,1026943325017047140),(146,74357461319994025059074216),(147,169330495414325),(148,1135023661846896693),(151,1121517267790217412),(158,32040223829836485148057604),(159,218259904036963),(160,76170776127303093832450181),(161,1121518367436087446),(162,123709823836305),(163,1824004582758588422),(164,115466436739914813580124220),(165,16711999614),(169,107598382910851810972770309),(171,1315079681447600132),(172,463918595878305799),(180,810742502202318980),(181,139102516093015),(182,75264081870705454264778920),(183,1040445876286398599),(185,314470925711982435748956061728),(188,1031443075883671685),(192,1121523309197664343),(193,8265145765950108827744),(194,126455716831366),(195,1711436586065436741),(196,139103053717710),(197,1013429777422925957),(198,616563958941366776757651562502),(199,118207634505854),(201,557140121105163047491534602400),(206,68723637919776),(207,66524883148832),(208,138546787311701),(209,8523726931),(211,1139547610023682263),(212,69825901371479),(213,572010484828979260),(214,794795288137844058686132322324),(215,124826276857169123924820030),(216,113945870734198511432958029),(217,102266259734690),(218,1117016417478754424),(222,188024743452742),(225,1139537711398051893),(229,1121514519011033236),(231,29059178549),(232,8449626698792509481108),(233,74961370746403335789641848),(241,14020088508101262155827),(242,14093884498192760496175),(244,114859316620748507757060116),(245,1022435323047624836),(247,138555176222816),(248,69827377872949),(250,1139533865390080096),(251,37782842964560688181411860),(252,436883251936886804),(254,37782843009597785174949905),(256,114859316620751259287593005),(257,4464580473187327016977),(259,1135033015347060932),(264,391859901523525685),(273,3579091739247999762464),(274,38388006967746293205024828),(276,468430991934406694),(279,114852565035843692616187925),(284,9482766001496934490293),(288,118761216049287),(295,170431214927919),(299,4686022491608038694997),(302,114860939934234693262360653),(304,53171695977222787670108087562583580704),(306,20804247611),(307,945897415875471082712038236208),(308,1031448573240721544),(309,126035017979635242799349786),(310,990910679572594801),(311,37783433377473435775156301),(313,15089999660526044921902),(314,6789217068525882195989),(315,583945313115939300434293363241300890009604),(316,479138344104290253687573984152316280881156),(317,1139547609352544404),(329,2287662006658413101076),(330,139100905914530),(332,56494725384532895667503592563737272326),(336,8458299659200478544801664596746300),(338,1819524075560099884),(342,7727860533110728605549132184649790),(344,954862636805177428),(346,63145226128563981892316692146670911564),(347,13577312604388730871825),(355,1711466822836895851),(356,74357461319923098303561781),(357,125908847091925),(358,459414996452343861),(360,950348591616016516),(361,124804368744580),(366,1459221259950268437),(374,8449599694786327117957),(375,1026937276964839556),(379,1468220762757849094),(389,20771337609745775837220521830676529156),(391,1035945575865442438),(393,38386863039906499495460884),(395,69827109388341),(396,8117540287063730061449),(405,38387453493361538668937248),(407,972891332119953543),(408,1130525566757953671),(409,222108462866476),(411,175929444237329),(412,136903761657942),(413,15053020595190753755202),(414,959370086870974611),(415,923326993851793540),(417,477437641433456693),(419,487302628465918862921509093492559708536876),(425,267919558568477607174841064820129082938210620164030496),(431,125909182669013),(436,13208413748962578186278),(437,139103590523025),(445,1531277205459083284),(448,9076838540037124849815),(450,136903760986196),(459,262468980437398880948345544710),(473,414377899525931028),(481,38387453493361539474243616),(483,4612231015561058508885),(486,725146067439943728),(490,207266465562686),(496,125908847075475),(499,108202919607636519708975187),(500,1932095923027591238),(504,3121273),(506,4686017992406525075518),(508,999917878962077846),(511,126035128889807458127282244),(513,1139534415213011092),(529,1751958533391728684),(531,436899746758787092),(532,1121517267924459716),(533,3813571725788089097428966604677465285943738412),(545,34712080154089011957989825642064308485680303390766),(546,1567320846489067604),(548,307041169708493863709275947074),(549,558512880086581315),(551,9445872500154973249752),(559,1842034377115516977),(566,508960090381320209),(575,262472306053458114634320543810),(576,175930249420817),(585,6936846558568128991572802887278601),(588,169333179719700),(589,8389091360),(595,9335178524913900683425),(597,139104932864215),(604,1031443075212312709),(607,1121523308258156641),(609,92368775725188),(611,15436906723),(614,11437526309089294532627),(615,9076838540038333137031),(620,1711436585126076507),(625,8376949639652183162641781719883815),(633,76473745542069733964169329),(634,31435871780660140451348487),(636,120411020501140),(638,123709689569486),(639,130857387475110),(642,112710680453255),(647,508960090381336593),(653,15385147574503235821645),(654,29058572326),(655,1860113648220840023),(665,563016477431955488),(666,1139547610023706840),(667,37480722248663321169739820),(671,8523395679932774629508),(672,138554371571884),(676,13208377720715449483311),(679,572023680243925089),(681,14094753694022032130095),(682,13503584177088541343790),(683,103372345096056920938889303),(685,131407009210574),(686,16040902830),(687,16040706222),(690,932333093527847048),(693,9076811514592278274198),(697,1400689311288639550),(706,17181909207),(717,4686036006802081357844),(725,68727597342756),(729,126041880920606571743322132),(732,13245334270803194994789),(740,285879038751113741322322270426359037289875089757143106),(741,572017632392921147),(744,3732381831913349593331071065694240),(746,972891882613964935),(749,1135044011805638872),(750,8449613206687674122437),(752,314470926228504788307146055712),(755,1121522215592165524),(757,8486475169086804394118),(763,21103786620225480697436294949458362421),(764,14093884496543895789647),(766,113945944534679554886189109),(772,2435051291319650533380),(773,609131789255712101702833127477),(774,1769950938648330244),(775,1787965337157812228),(776,1013431976244936864),(777,9298190461722317791396),(778,1823994134176776196),(779,1842008532686258180),(780,3732411555168788437774706762621020),(781,15385147558008749203476),(782,68725651447861),(784,11843318661460032880688),(785,15680241429891399680048),(786,14093884489945752133694),(787,990910679572979859),(788,3252489),(789,3318025),(790,3350793),(791,3318031),(792,3547409),(793,932341890627543176),(794,210015244730478),(795,1751958533056086060),(796,1769972931565568044),(798,227054990180414),(800,3350805),(803,3449113),(804,7969916766837317714065),(805,3514649),(806,3547417),(807,9150476864553676038246),(808,3219739),(810,1121522216397611177),(812,238049972158517),(815,16644513845),(819,15369674915),(820,262470492258846274375257702404),(821,14499618272979467206722),(823,113263389139078),(824,1819512527466643500),(825,1842030525603495980),(828,11252991316006586122306),(830,270245118056071188),(831,810740300292784213),(835,2576128492272046993798201285656620),(840,3547447),(841,14942340130748496445506),(842,37480611392548597437677612),(843,3350845),(844,1134976381840236629),(850,3547457),(851,2576175538829538377218829278953548),(852,544988887400505429),(853,3252549),(854,633901773896590793775362253010),(856,9445746397716005167311),(857,981902929958592674),(859,3252551),(860,3318087),(861,13577375657532561621039),(862,1878068121400131634),(863,1031448024491663508),(865,1139540463332327612),(866,3318109),(868,6267579042081335271672296522612780),(871,98963563388949),(873,15385147560759206117436),(874,69824693051424),(875,1139547610023657685),(880,3449175),(881,29139474317331),(884,954843394345042004),(885,136903627546793),(886,119688268305299409180672066),(887,8276094665860639745236720230613024),(888,80273342496894),(891,9798992004),(892,314470926191647330608160948256),(898,3514721),(899,9298280535365206507668),(903,8458064417648051617995524340817952),(904,3449189),(905,3481957),(906,436900847076171858),(908,309521886228302928163606331430),(911,3481959),(914,25703202854),(915,9298280545261885071573),(917,111225344864159682825822285),(920,69824693108789),(924,3481969),(927,1860053722890649650),(928,139103120875733),(929,1585335794821406800),(930,172884213875458018691234231915361341915180),(931,8194856082979735404881305390972934),(934,4686036011203349512284),(935,38388006967723750465118228),(939,9335169515514951745656),(942,4169428084752130891808),(948,4686036006804967432262),(949,9445872513899271258316),(955,4685981958111746572326),(969,206716307120231),(971,13245334269153927553118),(973,1108005919353659542),(974,38387896273771601955635238),(975,8523817013),(978,1040449722765156487),(980,13208440776058035019846),(984,13134590746619634556996),(985,13134644792563942072388),(986,544992733677715488),(987,990910679572062229),(988,12147925126),(990,188022797295635),(991,1878069770868924493),(993,307042076661112988414421516332),(1004,13208422760010325221414),(1010,544997684298629137),(1023,118211795656837),(1027,37726427264749947154101270990001396369246539841602),(1030,74659618942875494830776489),(1031,1026937271394050132),(1033,32040297616812779986280454),(1034,126459139006569),(1038,1116972980930379896),(1042,2213848007116409045024),(1048,17614238573116594006839822205619388460),(1057,12987070831176427241489),(1065,1540401502701559815),(1084,8302021240249244057760),(1086,13577312602189103489072),(1088,9445746397716004733073),(1098,1121518367436087494),(1099,23689691156),(1101,1720444885033271358),(1102,188022797295701),(1104,37783433336941040001228877),(1106,756672915240050772),(1107,3416421),(1108,279807698323500494243930701892),(1109,8120557600),(1111,169330495422517),(1112,3383639),(1113,3383607),(1116,34088417493012),(1117,46733405364256),(1118,3416445),(1119,37782916796576829731733536),(1120,923334691372802184),(1122,14093884496544566927422),(1123,8302025743848468381841),(1126,188574767759422),(1127,8301971678658546483336),(1129,8194407950801318875091668539113504),(1130,1130524467246309524),(1131,76473007681313984837451938),(1132,20804255797),(1134,3383679),(1135,3137917),(1136,6936791021115222950025),(1139,122113314269300151577575456),(1140,309521886228302930912586989648),(1142,13208364209916567396422),(1146,1441185969713029152),(1147,563012082002665504),(1149,117659019255903),(1150,38387896273767753061204000),(1152,3121461),(1153,1153058408301502633),(1154,111225640025578959729721392),(1155,508960090515554321),(1156,7932847631706153353351),(1158,4612231016111485501508),(1159,3416405),(1160,29319919527918515347783700),(1161,1878030185027371028),(1162,38387896273771601955954735),(1163,968356942006222961),(1165,127008962699430),(1167,69827109437544),(1169,1720444885033402462),(1171,7674768869354546274440),(1172,14094852773213029253207),(1174,990910679573217485),(1175,563016477431971876),(1177,14020097521898996146268),(1178,125909249327237),(1179,1720444885033402430),(1180,1030089729150913121985339998212),(1181,122060287959175),(1182,14906410425567597264928),(1183,210015244755038),(1184,77380587521269540660617424),(1186,3137857),(1187,66524480405536),(1188,66524614623264),(1189,69825498636336),(1190,38388006967746290587664416),(1191,136905708282040),(1193,1112492474403037332),(1194,544991635843751956),(1198,136905774579798),(1199,14130714927699797540944),(1200,13245271212161739063376),(1201,571984643688284192),(1202,13171484234767120597040),(1203,262470492037476332793191841836),(1204,9076798002144061571207),(1205,103366442524819),(1206,968383332164452484),(1209,7342632896587577229447),(1211,1153060609606779061),(1212,77380587498732848208527522),(1213,14093884491596093440062),(1214,7674638256168252833927),(1215,563017031751532604),(1216,118761014739080),(1217,3416373),(1219,9150598490336890830968),(1221,135805055565988),(1222,1108004270019068039),(1223,4685968442362444513312),(1224,169878573416480),(1225,1013431976714764433),(1226,954829648503300180),(1227,3514709),(1228,257522057164172478927826354196),(1229,1153058410314768553),(1230,1153045214564941969),(1231,76471347307691621823561876),(1232,3449209),(1233,136903627808903),(1236,69825498636373),(1237,1711436585126027349),(1238,3383655),(1239,4685909893919564873760),(1241,15384967400829514850324),(1245,20804788274),(1246,76171477234213074878718112),(1247,34088887427104),(1248,21542207508),(1249,1391681012522254396),(1250,9076816019291618295955),(1252,118761551667348),(1254,1445688469291941908),(1255,963839047049715798),(1256,36573917050357823320760352),(1257,3121463),(1258,170432825540646),(1260,572025878327296032),(1261,3514711),(1263,125909249728676),(1264,1400688211777126460),(1265,21104030033901339282340340698035241020),(1266,2271904730338006202848682145497134),(1267,9187478468785342161058),(1268,314473646385412919117069566022),(1270,126035128867289459990233148),(1272,1008905279020638229),(1273,1135033015347019972),(1274,140752589594769),(1275,169328817643556),(1276,176477454991367),(1279,16980336855),(1280,139103590695117),(1281,175930383663136),(1282,69219342060625074274320518),(1283,963886879765110888),(1285,119860593524904),(1287,391859901523542054),(1290,170432825565222),(1291,114861087508177387602452557),(1292,1711437685778513980),(1293,1387199404939059250),(1294,3579091739246321958944),(1295,12416516149),(1296,14020088513050473963612),(1297,2287666510258040471572),(1300,140754200477909),(1302,92368641335345),(1303,14020088513050473570349),(1305,4612235516959112167456),(1306,34088081948692),(1307,423386199231971366),(1308,11806425173860825923616),(1309,1711436586065731629),(1310,1139547059529613432),(1311,1585329197751713809),(1312,13245334264205454065726),(1313,567044848352715553701045698645),(1314,56830784626775991107241926982824509444),(1316,1531305793096949828),(1317,20804182054),(1318,1860055372158091323),(1319,18791604256),(1321,3547445),(1322,1711498158918287452),(1323,37783433354950489835978772),(1324,120411020501188),(1328,103915996954786),(1329,4169450606599229636625),(1330,9335065929974743187652),(1331,1013431426489106600),(1332,207263780380679),(1333,32988905865236),(1334,102770058244436240212721684),(1335,1387155418031472676),(1336,9445872501804106473676),(1338,2535563671855448907461402672087084),(1339,1720444882952634419),(1340,828755243457372197),(1341,391859901523296276),(1343,136905708183736),(1345,1697904893912137760),(1346,414377900465455124),(1348,68725986992181),(1349,14020966716627682312237),(1350,17614238573116593933007782423428120580),(1354,311992929939422362203222278210),(1355,1585329197751697425),(1356,314474553079800153585719427120),(1357,34088887427092),(1358,34088081997856),(1359,140754200477921),(1361,6678482521300979605589),(1362,1013430876867526816),(1363,32988570320916),(1364,175932665479228),(1365,1153045214564884685),(1366,123709354033357),(1367,4686017987458655510598),(1369,14093884496544566927454),(1370,9445746394417134698656),(1373,1139547610023633044),(1374,9076811514592278274246),(1378,314470321470415540720478142508),(1379,1112492474403037348),(1380,4612122914325990211604),(1381,34156213174254881670037540),(1383,9445746396066469306528),(1384,14020088513050473963580),(1385,33854018585804027250196524),(1386,66526292648006),(1387,4686036011203483729982),(1388,119697677108564913964826656),(1389,572013783833526319),(1391,886449697400281293001247162375),(1392,4686036011203080994878),(1393,1035944471051493460),(1394,1035945576267300947),(1397,1022420481855627428),(1398,1022418282630906004),(1399,120960776315027),(1402,11438089338217016377394),(1403,29058932756),(1404,13208364209916567396390),(1406,37783396461468940560269372),(1407,111225861422538290866479152),(1408,108203030288100962368938063),(1409,562167574183426719163234791435327993823314),(1410,1071978770998018193),(1412,972891332321771656),(1414,139104932864184),(1417,77380587620352029118365877),(1418,123314603042287727034376258),(1422,93997893635188841955999764),(1425,14429888659),(1426,851279296895164548),(1427,9076770979996205965462),(1428,136348636741648),(1429,38388006895683750760792096),(1430,20804255763),(1431,1531305792627163204),(1432,12987079838376621940768),(1433,130307430523052),(1434,207263780880446),(1436,120960709206164),(1437,120960709206197),(1438,20804788277),(1439,990910679573217461),(1440,56494339993990114379708428226505752596),(1441,1139529467276443853),(1442,1117015317564457080),(1443,1116972981131706488),(1446,119860593524862),(1447,936845490254913669),(1449,12987016787981905797152),(1451,1108009217821393103),(1452,194072325898302),(1453,1139548160517439581),(1454,12987070831176964505632),(1456,14020097521898996146236),(1457,262474421489161483201370275844),(1460,1013431976446238880),(1461,208915598639163),(1462,1117010915222388856),(1463,1720444884831576111),(1464,127001042673703),(1465,9150431836806961201300),(1466,111225344864159682556985361),(1467,127008492937429),(1470,20804149295),(1471,14020966716625668907040),(1472,923346238124064922),(1473,123314344747336099095494722),(1474,1035951067718557792),(1475,119860794556561),(1476,140754468642997),(1477,886471457437845056170932953120),(1478,66522601127944),(1479,66527433064456),(1480,13134568226422474448964),(1481,13134550210374026240036),(1483,77380587498732848476881044),(1485,881516070503235683983752314957),(1486,544992731664121864),(1487,130857387729111),(1488,115465402853049207104331808),(1490,1441221708136013856),(1492,108312969494662),(1494,127008023158934),(1495,139102583947432),(1497,139102718173331),(1498,1720444884026376251),(1499,4686036011203685048382),(1508,34088887255060),(1509,9335115471767049961634),(1510,29058400264),(1511,309519165813126866775161995317),(1513,1040450275608494216),(1514,1013431976714739857),(1515,122408425186410819356295234),(1516,119688342092277903713206338),(1517,12913288357382778961998),(1518,1121517267924459668),(1520,12987070831177568526368),(1521,15237452008780970213426),(1522,119860794368126),(1523,8523395679381877997718),(1524,119860593524848),(1525,14905446626106523648044),(1526,7859209291242790887558),(1527,111225861422538290866479149),(1528,118761014304901),(1530,1108004270019068111),(1531,972891332254245000),(1533,27717001310),(1535,118761216065669),(1541,9445872502353861918882),(1542,1441214009675595793),(1543,279807395833728110513388732462),(1544,9187469459386929709237),(1546,544988887534764064),(1548,108210667240147478122979360),(1550,886463599641382996314285588558),(1551,1468220762757849127),(1555,945900142710082558202611425342),(1556,51509735027119074660946957828498800644),(1558,13208337187768711651407),(1560,990912329042010308),(1563,1531279404817883141),(1564,1139533859148005463),(1565,4464580493531446640672),(1567,544996035031523366),(1568,1711436586065690677),(1569,1153045214095073440),(1571,1441220604396478512),(1572,911162256478245234053829091376),(1574,69827377741911),(1575,66800826099900788803485832),(1580,3579091739247999860768),(1582,125355600846953),(1583,13577312602188096577573),(1584,125909249466501),(1586,118761685311583),(1587,1139531116745236676),(1589,1540287703718486023),(1590,126455112474729),(1592,9076770979996407218326),(1593,99517077823622),(1594,959366237707739270),(1595,1121527164602982497),(1598,1441220606745362485),(1599,572025879736934453),(1603,1026943868463816800),(1605,13134590746619634556964),(1606,563003285842878496),(1607,572025880273862718),(1608,1531276106215890964),(1610,153937332576288),(1612,227055460081702),(1614,69219194500201977594020004),(1615,169328817643540),(1616,1031445275242807444),(1617,990910679573217413),(1621,18791276564),(1622,34088887402528),(1625,129757741859029),(1627,138554371571901),(1631,120960776315013),(1632,229260254863442),(1633,34714098371530974360876913147404806476809793323014),(1637,8412688191693192757380),(1642,139102651064525),(1643,122113314269304002955411488),(1644,127008962683044),(1645,15237506058024617959431),(1648,1031443076219551892),(1649,8120434696),(1654,959359089606967428),(1655,129757741752484),(1656,85221144821886),(1657,38388006954232195318513696),(1658,36875853429412795251048468),(1659,1544801748974714930),(1665,123709689569415),(1668,188022797328471),(1669,15385147558008279416877),(1670,1121518367436087431),(1671,169333179981877),(1673,1697904893777821703),(1674,9076798001593970114695),(1677,14093884491595690663998),(1678,1153045214430691423),(1681,1387190602873348146),(1683,1153060607593439420),(1684,14093884498193632993367),(1686,57181517570055),(1688,69825498636341),(1690,188022998655063),(1692,1031443076219043987),(1695,1067471872701530248),(1696,188031454339154),(1698,311992929976338370547801489474),(1700,125908511531156),(1702,1139547610023633080),(1703,16711868600),(1704,3023169),(1706,107598567378292548068548676),(1708,12987016787981436035104),(1714,1013428676568686728),(1715,13577312602188096593959),(1717,69823015329840),(1718,999917878961578119),(1719,118761216049223),(1720,127008694296791),(1722,1720444884764966974),(1723,2576128491667288936085707345477676),(1724,4686036006804832878640),(1725,1022438075987951764),(1726,1585320401457225760),(1727,126452360929359),(1728,30830043577577798159613956),(1729,12876304794493026664514),(1731,1747451633954234372),(1732,3136225748696426758176),(1734,136905774579814),(1736,262470492037476332790507159556),(1738,262472305979671137239970709570),(1739,113945944521174806136946767),(1741,119687567288493311217205314),(1743,8744770122914773704864),(1744,38388006967746290587762736),(1747,1040401341031833662),(1748,32040297760945562395926534),(1750,2576175536713622981926657091674158),(1751,14093884498193834369086),(1752,38388006967746293205024816),(1754,1711436586065633325),(1758,421967749342159459622588177011004198264836),(1759,127002116825175),(1760,66526963548208),(1761,175928370511920),(1762,828759099802173585),(1764,11474446833129337110590),(1765,279808000370424893023302664236),(1766,1315079681447600149),(1768,66526963531824),(1769,1842030525804879918),(1770,69826371133527),(1771,51509735027119074660960470826538598421),(1772,1031448024491663524),(1774,1540300898059345990),(1775,1531292598890307652),(1776,210015244632123),(1778,14020088513050138288205),(1779,11807303344999421444116),(1780,1711436585126060123),(1782,1711436585125765173),(1783,18777495616067495222851165422361100332),(1784,4612231011161065611296),(1785,2150158270771006118243477641109550),(1786,14093884498193834369118),(1787,9335169523762027266236),(1789,111225344864159681416142893),(1796,1842008535035191302),(1799,1010196854899879905402200621122),(1800,945897415875457571913424764975),(1801,1376319),(1802,1387164214124453908),(1803,208915598770235),(1804,227056332455986),(1805,13577312604388730724423),(1806,14093884491595489198127),(1807,7305658333200229924999),(1811,32040223973969267557703684),(1816,1819512527668027438),(1818,123709689569406),(1819,1035947774888738918),(1823,1697904893777846279),(1827,7231862348606625349765),(1828,1711436585126035509),(1832,107599010140684363212816420),(1837,66528037167136),(1840,1842018981268070406),(1841,14093884496544566591535),(1843,11363685274753373192237),(1852,111225344864161882049978405)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2714537 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x170c69484bf0d79 0x1b7c4ed87730296 0x854273804107da 0x3bc2068413082a) (w 0x10600980090072 0x1240c68cc10dbd 0x4c1138041008a 0x104c20a810c8093)) (q (w 0x2401c80ef081a 0x10fc249418d8026 0xf2c6488cc101c2 0x69648782270182) (w 0x69441484770295 0x1a24347864b13b6 0x1040248253146e 0x4c10a84e7031a))) (q (q (w 0xe40778413082a 0x60441440418012 0x1054020818d075e 0x2401c80ef0826) (w 0x94c0b885568083 0x1dd43b786910dc2 0x52c2a184771a52 0x854414882b18ee)) (q (w 0x3bc20984150026 0x12602080090072 0x213426282890591 0x10542ce80491512) (w 0x4c004803901de 0x2d72004c18d0082 0xaa46564013912e 0xe610a81310512)))) (q (q (q (w 0x1764020c901193d 0x7c42b189e08093 0x170c1448d6b167a 0x10c43ad893281df) (w 0xa3473385d88297 0x94c27680ba8303 0x19ec4598e19059a 0x85414488af0422)) (q (w 0x2ee1d780770342 0x2d820c6c2590021 0x9f66fa81a591be 0x6403289730649) (w 0x20e401b80ff0c4e 0x12a4252884b1546 0x105412c89030dd6 0x1b449340199106))) (q (q (w 0x121c3c58be90752 0x7ec095812d091a 0x20ca07fc2bb057a 0x21144a980d1113a) (w 0x4412c86eb129e 0x1b8407f827f0512 0x24fc3ba876f0d4a 0xc4445846f0552)) (q (w 0x322c53c8db081ff 0x229c15485250eee 0x64161cdf50eda 0x6612c846f0a0e) (w 0x6443a8c4d107d 0x4432a86eb0102 0x24fa00cc46f0012 0x8bc1194081834a))))) (q (q (q (q (w 0x6964c188bd13da 0x29d46e58e1b11d9 0x177c70b89ab087e 0x1d9a117c5070a4a) (w 0x1cdc127822f0cb2 0x2c40d286890e36 0x141c4418525042a 0x2443a80f302a2)) (q (w 0x1edc3d841a58512 0x1d8452987110466 0xea4467422f8ece 0x8240ca8791009a) (w 0x372a026c06503f6 0xb262b88577069a 0x1cdc5298d230541 0x171402682c90e7a))) (q (q (w 0x8bc62085df1c2e 0x69441c845d04da 0x141c079814d02a2 0x24292808110ea) (w 0xa2410a84150162 0x2ec245884a809b 0x257405d88388103 0xdc6ec422f8e4e)) (q (w 0x2a7c25280811072 0x640268869045e 0x206237803101fe 0x2d406080951059) (w 0x31fc154874f10ba 0x64144804d0102 0x3fc018846f0012 0x4e424680ea8033)))) (q (q (q (w 0x1dd435281110f02 0x20fc15485450bfe 0x13623788451096 0x1ab2040cb430ed5) (w 0x372459e409588b6 0x20b441c80eb8552 0x13403b80951066 0x442c3858b0b3e)) (q (w 0x180420a89030b6e 0x6623780090032 0x15c435c81b70549 0x1ce460e8daf1916) (w 0x1d8c61688dd0e22 0x24cc474875b0ec2 0x14942a285b90982 0x1bb2026c5c30a0e))) (q (q (w 0x2561ba8c1d0d6e 0xf9c23d85cb01b5 0x2be40b884c10586 0x16e42838b01122a) (w 0x1dc439c876d114e 0x36e2e185450c6a 0x3fe2608507179d 0x21a2117c44d1861)) (q (w 0x4403c86550a0e 0x220c00488750176 0xa244c888ae8177 0x1bac0d380110062) (w 0x8bc41c80bb1096 0x38d43c8812d0412 0x1054193888b0752 0x38d41888abc845f)))))) (q (q (q (q (q (w 0x21a40bc818e8543 0x69c2b58031034a 0x1bac008859f082a 0x69401841799116) (w 0xd8443484b30c02 0x222c0bc8b4d05c2 0x167c15086eb0022 0xa8419282fb082a)) (q (w 0x5e641c84150b3e 0x2ee42580bb1115 0x8bc00c883902f2 0xd342e28d9482f3) (w 0x442bb8bcf1882 0x65c0ca825903f6 0x1d8c27b8b0102e2 0x229c38989ad0e6e))) (q (q (w 0x130429287b10e1a 0x18044a041a58a0e 0xc9417881a503de 0x2443a8415092a) (w 0xf1401b88831046 0x180422741a59116 0x14944b287b0834f 0x1e4410481a70062)) (q (w 0x10541c583a91c6a 0x2443a888b0a0e 0x279c22686b28543 0xc940d2884b059b) (w 0xb7c17288690542 0x6411782d502f2 0xfea0bcc7c5082a 0x2ec2cf83c1031e)))) (q (q (q (w 0x19437884150032 0x2bba05dc17900d6 0x2ec41c81a588ba 0x5e403580650de2) (w 0x3e404d40bb882a 0x35c1fd417996d2 0x3042cd422f8782 0x22cc59e42a18512)) (q (w 0x2ec1448730859f 0x105400c85350062 0xbae5ff86f685b7 0x1e217cc0b101b5) (w 0x95e42f807984ae 0x95c17c887700f1 0x10c407c40798b86 0xab45b48e371266))) (q (q (w 0x313423e813701ea 0x21bc42e826f0552 0x170c1d7807910d6 0x141c2dc809480f3) (w 0x130402685450ed2 0x210441f88450586 0x161c2c58079107a 0x2c344a780b10062)) (q (w 0x4412c86550dd6 0x105400c800905b6 0x36c01840798176 0x1954586882b1066) (w 0x2441687fd04b2 0x3bc29a81ee812b 0x4420a84951066 0xaa40ce4095812a))))) (q (q (q (q (w 0x20b463f883281b7 0x105405780310012 0x209c2cf86eb0022 0x2ec00c8079012a) (w 0x2ab400682cc80f3 0x1e204ac3b9112a 0xaa4511419d88ba 0x9646084257842a)) (q (w 0x22f46618c4c84b3 0x1a2405b8d7f1306 0x211459e8a9b03e2 0xaa414485c310ee) (w 0x96400880ef042a 0x29457786f7007e 0x2c405d8009033a 0x6403c8095082a))) (q (q (w 0x2aac358809a812b 0x2ee300845b034e 0x125403c809503de 0x175200cc4150032) (w 0x201a03cc09b1a06 0x2884474875b0722 0x13042a285250a0e 0x25842e440958b86)) (q (w 0x17e404a843d092e 0x170c28384c11bea 0x209a04ac5450a4a 0x375409880ef9176) (w 0x6762db859f0552 0x81429481511595 0x1dd468d8c1c834f 0xf2212cc5450e46)))) (q (q (q (w 0x108a156c3af0876 0x121450542c38546 0x102425e84b70746 0x29c1ee42cd9886) (w 0x1a52053c5cd08a6 0x2cf40ff820504ca 0x1a9434882bf057a 0x16401e877885b7)) (q (w 0xba4071811104b6 0x22cc325869b0b7a 0x18d42be82510d1e 0x1ea43e982db0eea) (w 0x35c70984c301aa 0x167c17887d70262 0x18043e8805307e6 0x243ea87db0a8a))) (q (q (w 0x29c201ec7df0fc2 0x237c499425b8682 0x1c241a94095812a 0x1514321864d135a) (w 0xb640aa899885f3 0x15740f6802885b3 0x2c1404183c105a2 0x282c359849117ea)) (q (w 0x96a014cb870f2a 0x15ec47e425b88a6 0xc1e2d487dc85fb 0x146c2eb84cb0569) (w 0xc461d788bd121e 0xc442be8a4504a5 0xdec2668ad5004a 0x1a4421d8033055a))))))) (q (q (q (q (q (q (w 0x22c43a5890f0eaa 0x952012c5a90e92 0xd7c50542ad82ea 0x1f7462e83a3073a) (w 0x5d40bb83968623 0xfe406b84c2862b 0xcd620287ff1276 0x2abc1f384e3187d)) (q (w 0x23744d685451566 0x130c31381688683 0x27cc016853d08b2 0x3364262832709ba) (w 0x3174636831105ca 0x134a0b4c40f0fba 0x1f521a2c5291cf2 0x242b4856119b6))) (q (q (w 0x16a424b87dd0bae 0x22c43a981bd07de 0x1914321864b117a 0x125c144897e86b3) (w 0x22c40de83ef018a 0x1f742d480330e92 0x190469687d50012 0x10c1ac80df000a)) (q (w 0x4c43e487d7162a 0xd8653485a886bb 0x1c521b2c0090fba 0xebc21d83ed00d2) (w 0x1409887d7018a 0x22f40de85d8800b 0xb0434d869d1162 0x1a4144800480d3)))) (q (q (q (w 0x2c54320835901be 0x1f5c3e48131191a 0x15b41b287d50a0e 0x1602187db0ad2) (w 0x32341ac835d01c5 0x1a6000813105ea 0x1f745c78c8d06b9 0x4c403487d50012)) (q (w 0x243ee40698002 0xbd42d480c58faa 0x38c32583590ea6 0x4c40008069000a) (w 0x27a41708d6e800b 0x1f8424385c31416 0x1f72034c4b501f2 0x46e20a840f0236))) (q (q (w 0x14943e984c51965 0xaa41ea41bd8a46 0x346068801086b3 0x243ea435d8512) (w 0x1f843ed86030a8a 0x167c24a85da86cb 0x18640084383881a 0xe2620989c8870f)) (q (w 0x76c215439781a2 0x31f41608583042e 0x1a8c1198de7086a 0x192c4c1861b1162) (w 0x4c414486450c86 0xe2405a80df03b7 0x1f543eb87c90262 0xe5c3e783490012))))) (q (q (q (q (w 0xe6a1c4c3830fbe 0x38c3a1805b000a 0x22c4365864d0dfa 0x183c1f6866b0dce) (w 0x2e45b184751b36 0x2a146468c59017e 0xd243eb87c90262 0x10ec1d780090faa)) (q (w 0x1f3c1c487cd0fbe 0x2bdc36d40058706 0x282a1a4c7cf06f6 0x31ca1bdcb27091e) (w 0xc24639438381b2 0x1e6c505849107f2 0x1f7c54480110706 0x50a184c59f000a))) (q (q (w 0xdee1dc859f06f6 0x36463a80db0021 0x143f0813106f6 0xc263ef83090f9a) (w 0x19140ed843d0c35 0x1f543eb87c901a2 0x1f341ae87cf0012 0x2d406f80b50692)) (q (w 0xce418441db8262 0x76e3ef81db07ca 0xc543ed81e304a5 0x1a4445e8b7f16d6) (w 0x1f2438486ff0d4a 0x10ec00487d50fae 0x78c6ac87da83c7 0xecc1a5801283c7)))) (q (q (q (w 0x22fa009c43b03c6 0x1f7a0f1c3910a56 0x1c9431a40138026 0xa2c3398ac502ea) (w 0x28423c89d90676 0x1f8470985c3135e 0x1f543eb87c90936 0x4c21d81310012)) (q (w 0x4e09887df0f9a 0x1094050c4911415 0x1acc05689c48613 0x50c68688950986) (w 0x131c184859f0f2a 0x72c5ee8d4905ce 0x76c00280090026 0x4e62687e0800b))) (q (q (w 0x16f2056c2210021 0x22fa0e5c3dd0b16 0x1f820edc5310726 0x1f3c00487d50352) (w 0x12345054221800a 0x15345b785748613 0x1a9462482be8693 0xdee3a887390eaa)) (q (w 0xe2643f816b105d 0x35d449485f50681 0x2374458883315c6 0x1dc41685ad0e92) (w 0x36fc03b882d132a 0x8fc0cc439182d6 0xa5c008423f832a 0x56e0ad8010852f)))))) (q (q (q (q (q (w 0x42121c2430021 0x9140084247848e 0x9261248010848b 0x42125c24b0021) (w 0x31c00840cd819a 0x32e0658010818f 0x4211ec23d0021 0x57c00840d381a6)) (q (w 0xe5e470801082bf 0x4210fc21f0021 0x58400842918522 0x5960b2801082c3) (w 0xa7a0b3c1670021 0x8ec008429f844e 0xa6e14d80108477 0x421cdc9770021))) (q (q (w 0x89c33f43a79336 0xece53080108757 0x421e8caeb0021 0x2c8c00843d395da) (w 0xf9e589801087ab 0x421f9cb730021 0x2cec00843f9972e 0x108e5c4801087fb)) (q (w 0x42212cbed0021 0x89c4f8442b958e 0x114e11386ce889f 0x42232c9530021) (w 0x3184008448592d6 0x70e11381c2891b 0x42249c99f0021 0x89c59242398472)))) (q (q (q (w 0xee01d8010893b 0x42163c227058d 0x74400844a9940a 0x12b63dc801083a3) (w 0x420b6c22702d9 0xac40084227867a 0x9d613a80108563 0x4219ecb3f0021)) (q (w 0xe0c0084335866a 0x4611f80108707 0x8fe41a80091059 0x11fa25dc4c51269) (w 0x170c2fd889b06f2 0x1d2446e8266897f 0x26a133c7510e72 0x30a2261c45508ce))) (q (q (w 0x286c67044c7817a 0x22ec1c244cd93be 0x2d0c234876a89ab 0x16dc0ce85870b16) (w 0x6441d813109aa 0xaa42a284c90f9e 0x6445848188833b 0xb944ef812f101a)) (q (w 0x258a271c58b0b12 0x3ba276c17503fe 0xaa42db85bf09c6 0x4c426a8131107a) (w 0x212415480191076 0x21240ce87cf18fe 0x2dbc6f940ef98fe 0x365c2b88de904c6))))) (q (q (q (q (w 0x1ce43a588bd0232 0x23744918ad70ea2 0x170c2d381b10e92 0x8fc03b883e833b) (w 0x98e1ce84fc8363 0x29d44b382d707fd 0xe7629288bd1356 0xcda1ffc40917a5)) (q (w 0xa240968209035a 0x87c1488248835b 0x13de1ea80f089c7 0x6d456789870979) (w 0x33820dacc430812 0x12c21284a90b2a 0xee01d831d064e 0x9ca025c3d309c1))) (q (q (w 0x54407942738506 0x10f40f14151851a 0xee420280b283c7 0x260c45e81e887a7) (w 0x32fc064833e83d3 0x10962a2891e867f 0x3242048cbf01e1 0x12a620483b907ba)) (q (w 0x1d32055c0ab085d 0x21744378525102a 0x13ee439887110ea 0x11642268105002d) (w 0x35b401540178952 0x3c2015c3d9063e 0x122401583df05ce 0x3404d82630d66)))) (q (q (q (w 0x116422683b90812 0xd0200bc0170952 0x147c416402b8a16 0x1d242e188270056) (w 0x2762015c8330b52 0x391a078c27f0862 0xe840af8067005e 0x28c37482b10106)) (q (w 0x1f943bf81450f4a 0x20a409b83d51066 0x20bc2d3854f0bfa 0x20b4154802b0ffa) (w 0x2e7c2a18c8e805f 0xac154802f101e 0x2b5a017c7cd105a 0x139c4198ae30a16))) (q (q (w 0x682017c2a9005e 0x1634123406780ee 0x160c04b8694820b 0x22cc1288b7d04ca) (w 0x6e43228643121e 0x209c5e48cab146a 0x4c442080b501a2 0x91e15489be8343)) (q (w 0x6441d884b0262 0xa2423488488563 0xb9c0208e4885cf 0xf6c21885e31092) (w 0x13942ca85b70a46 0xb941c289df1316 0xd6c00a4041904e 0x644193832314b2)))))))) (q (q (q (q (q (q (q (w 0xb9400ac7cf0b7a 0xb9e05a8041104e 0xc9c191801b09b9 0x30c409781910b2a) (w 0x2d402082e702da 0x6e41382e50b7a 0x6c2f3801507c5 0x1f3a00ac82705ca)) (q (w 0x562de8015031a 0x139200dcba112cd 0x1c7c3ec404182c2 0x28542a2868d0f3a) (w 0xb0c6c3416d8552 0xb9e05a81048323 0x4f204ac43b0129 0x342c2ef85c70a4a))) (q (q (w 0x3a09ec8bd12fe 0x223a007c3bd0776 0xdac301431f8352 0x11744fa88c70136) (w 0x215c3c6840f06be 0xd060958131025a 0xb9405281a503a5 0x215c1af8263081e)) (q (w 0x3260648d38814b 0x2ca20d2c0cf168d 0x11a4446828908da 0x6946bd41d38862) (w 0x103c42b81d307c2 0x2d1a0d2c88705ca 0x16540d280c90166 0x119c23489f28167)))) (q (q (q (w 0x277c0168b4707c2 0xe5a059c2e50166 0x1f741728041196e 0x2b42338469034b) (w 0x74e05980d107c2 0x11a44f985970349 0x2cc06882e508ce 0x35ec2468b46834b)) (q (w 0x34417281d3034a 0x98c01d40b38166 0xf5c02a881c8077 0x924113801101a6) (w 0xd9c2a08cb7038e 0xf5c197881c8023 0x1d5c124822701a6 0x277c2cb80110bd2))) (q (q (w 0x2cc17281610082 0x11dc2a28cf28023 0x4600887dc8083 0x35ec3ee816113bd) (w 0x4600882e501a2 0x101402ac2fb0645 0x13144388041108e 0xd0444382e513e6)) (q (w 0x10c444680a50166 0x10623384c3111e 0x1bdc06782ed0fb9 0x27cc134830507c2) (w 0x10405982e5098a 0x22344c185b281a7 0xb946bd80b50022 0x191406f41a58082))))) (q (q (q (q (w 0x35ec05a8341034a 0x104172814d13be 0x1a0c05e8276834b 0x74e37189f714d6) (w 0x192c382801d04f1 0x8d40ef84c6844f 0x1a3c34188d904a6 0x74c142828d044e)) (q (w 0x244a0e9c2150dc6 0x94c6508689016a 0x74c0ac8177075a 0x206c44381a5042a) (w 0x44446834110f6 0x211c0698871014a 0x1d5a020c0410596 0xb94165840500aa))) (q (q (w 0x24a202ac0410166 0x2ce46e88b108ee 0x292069c39f0135 0x211c0e18871063e) (w 0x156020801100aa 0x26f2052c0671149 0xb943e94159826e 0xf8c0a682d51ca2)) (q (w 0x14cc13f835d07e6 0x1a942d1812d066e 0x169c3a588a70eaa 0x5620d2ca2d014a) (w 0x5c3e7816b0b46 0xb94120415988ba 0x168c0b48c5d0622 0x5a600b87cf02d6)))) (q (q (q (w 0x299c07e800f07b9 0x11bc6fa87d483a7 0x180c08c84b3037a 0x299c0b585a30fc2) (w 0x74c1ae874911ba 0x5643ed81690b4e 0x6f600b87cf014a 0x6f41d481a50ef1)) (q (w 0x5a43ed815914ce 0x27920acc0170f9e 0x103c0ac41699a12 0x12841b783ee82b3) (w 0x1c143a488b108ea 0x1f4409885a90ea6 0x10c30b41a582b2 0xcec1f7801d01c6))) (q (q (w 0x1ef424f8d7d086a 0x193405287c90fae 0x1c143a488b10eaa 0x1f4409885a90ea6) (w 0x922021c1a502b2 0x210c02f416582ca 0x4c419989670c56 0x2dfc21e8a8c837b)) (q (w 0x22ac54181bd0902 0x740718361033e 0x2941e287c90fae 0x22f43aa864d0d4a) (w 0x16a43a987050e96 0x10c23881a50262 0x6a021c1590fa2 0x10f421a81bb174a)))))) (q (q (q (q (q (w 0x31040988553128e 0x1a942e182891432 0x1c143a488dd0eaa 0x1f443f085a90ea6) (w 0x6e3eb87c902b2 0xff2050c48f0141 0x29602187cf08ce 0x29405086b30669)) (q (w 0x6c02187cf0f2a 0x29422a83fc814b 0xfc400d80430f9e 0x6c23487de8037) (w 0x28449d8cec814b 0x2d0c0528b391946 0xee400d87df080a 0xfda00dc0430f9e))) (q (q (w 0x2634050809b014e 0xee43ca8b4317ea 0x6c3ee859f080e 0x1400b87d08087) (w 0x1600d87dd0086 0x28ba021c48b0fa1 0x170c52986c90ece 0x424463800e8143)) (q (w 0x4dc50f806f067a 0x170c20885bd08ba 0x1f7400487d50a8a 0x11740e5406f8036) (w 0x1bc2d88c7f01a2 0x1f7400487d50822 0x117419e40a58036 0x2942c585bf143e)))) (q (q (q (w 0x6c3ee841100de 0x40c25a406f8fb6 0x11745778137067a 0x1bc1ae828909f2) (w 0x6c3ee84110f2a 0x2ec018406f8fc2 0x6c3ee841100de 0x240d487d480df)) (q (w 0x1f84052c0050f9e 0x6c3ee806f0fa2 0x3ac01d87d080df 0xb9463387e10352) (w 0x1f3c00487d50f2a 0x104c037846f000a 0x2ba01dc01b0fba 0x287c11e84a70b0e))) (q (q (w 0x2aec12d8263097a 0x1bc6a6860108b6 0xec00d87dd0826 0x6c05287dc8077) (w 0x1f6c3f0803b0fa2 0x1bc23780128037 0x6c3ef80050f9e 0x1f3c1d78068800b)) (q (w 0x1de409c81450752 0x10543ba86a5066e 0x22f450c843b0fa2 0x143e68df50eda) (w 0x264c24380788027 0x4443bc864900c6 0x174c11087d10f2a 0xc2200dc0c7095a))))) (q (q (q (q (w 0x1de44c98075085a 0x6c089810f0222 0x9fc1448137082a 0x1f7411080130fa2) (w 0x1dd435285d30f26 0x4e6fa876f1342 0x237400dce130bfd 0xee2a287930e92)) (q (w 0x15c200dc5450035 0xa1c1028231037e 0x15c40e082ba80d3 0x4c416d406f840a) (w 0x12ac3ee40798fae 0x19c3ef87cf0076 0xee00980050f9a 0x384c01d80790fa1))) (q (q (w 0x1f6c009801b0eea 0xaac70e40138fc2 0x1c406681128077 0x1f740988c1480f3) (w 0x143e6843b0012 0x19c00187d1014b 0x1f3400487dd0f9e 0x2430340bb800a)) (q (w 0x2e7c0f987951816 0x1f5405d81039236 0x98c09241098026 0x16842628d710812) (w 0x4243ef41138602 0x2ec08987d1014a 0x40a009c0130faa 0x9d404b40a58226)))) (q (q (q (w 0x1d2c2cc83ad121e 0xe0412f85a90802 0x2943ef843b0756 0xc0408981f30fa2) (w 0x11bc3ca8b9f1236 0x1f742d084c50026 0x25e00287cd0012 0x137c16a814d14d9)) (q (w 0x6ba052c0c109ba 0x9fc55440bb9c26 0x170430085ef096e 0x15146d785fb0fbe) (w 0x1cd446e873d0d4a 0x1f62081c40b1c26 0x26b42a283491ace 0x1d4439c874911ba))) (q (q (w 0x4960ff85748213 0x36ba0a2c8f50f69 0x169c3a488dd1c26 0x56604b87d50fb6) (w 0x10241fb82f10175 0x17c46fb85870b22 0x307c3ec40bb8fb6 0x18e42fd81af0d6a)) (q (w 0x1aec5f782b306e2 0x2ec2918aff0ade 0xf9423787d71bc2 0x1d2446e89ad0b46) (w 0x9fc2d387510e72 0x307205dc7db0a8a 0x17ec31c85790d6a 0x7643ec419f976a))))))) (q (q (q (q (q (q (w 0x2ec00941a596de 0x5643ef80970faa 0x1d2446e8de08177 0x1f5c709819e835f) (w 0x1d2446e89ad07ca 0x14da0dec5450b4e 0xca41b8856f035e 0x169c3a88739037a)) (q (w 0x37ec43e41af8a8a 0xb741e541bd86e2 0x1724355857f0792 0x6fe2a2849717b2) (w 0x6fc3e883cd1549 0x14bc0dd89050716 0x243c1f287c90fae 0x1d2446e89ad0e96))) (q (q (w 0x1d4439c8545037a 0x2fbc00287cd0b4e 0x6ee2d387510e72 0x1f0c21082af0bf5) (w 0x6941b88aff069e 0x15140dd81af0212 0x1d2446e89ad0f92 0x1f6c2d387510e72)) (q (w 0x1f5400984c90176 0x25c6368159012e 0xfec01e83f6812f 0x2ea426f403d8b3e) (w 0xf42ca83c109ba 0x11bc2e985e51276 0x8ea01ec59f0b6e 0x137426f82e9093a)))) (q (q (q (w 0x8ec016849c8177 0xb8427083a3064e 0x367a05dc0bb196e 0x98a084ccb7026e) (w 0xb41388327085e 0x8ec24e81c9053e 0x2ac169415989ca 0x56417082e91416)) (q (w 0x2d5c1fd89690212 0x181405d858f0b2a 0x353c009846f007a 0x167c1f283390b6e) (w 0xfea01ec0970fba 0x167c2ca896903d6 0x2ee50f8d4e8157 0x2ec0b383830491))) (q (q (w 0x165c2ca83fb0156 0xf9419c801308de 0xf404b87dd0b3e 0x2ec2468916807b) (w 0x4c23783fb12d2 0x167c1f283390fb6 0x2ae01e80970fba 0xba425c802d1939)) (q (w 0x1acc0168d3e8177 0xba426e80bb09c2 0xf041df8c6505a2 0x1f7419c803d0156) (w 0x4c2378795012e 0x1f42016c7e107ca 0x1f3c009800311f6 0xf600287cd005a))))) (q (q (q (q (w 0x1de4516812d1299 0x11bc20a89930fb6 0x1f5400287cd00ce 0x8843e882a90012) (w 0x145d7803d0fba 0x4c01687cf0fc2 0xb604380568027 0xf2c1a580bf1c4d)) (q (w 0x384c128403d8792 0x127c23c803d0b06 0x243c38284a31662 0x1d543a587530d22) (w 0x10c426487d70b52 0x143e681310026 0x319409a8028807b 0x10c428783c30ef2))) (q (q (w 0x4c23584570262 0x167c3e680770672 0x145d787db0a8a 0x1f7400487d50442) (w 0x922014ce13007a 0xa43f0403d9492 0x1dbc370889c8053 0x170c00487d51566)) (q (w 0x1f4400187dd0fc2 0x143e680670052 0x22f428d82b480af 0x21e03383af121e) (w 0x21c3b68e131189 0x170c00984310992 0x11ec00487d500ce 0x1f743f0805708fa)))) (q (q (q (w 0x1f4400287cd0006 0x2b5a02bc7db0052 0x1f6c2a28c6d0552 0x15c3e781130faa) (w 0xb42043c0290fa2 0x62c19283c100c6 0x1144051819316ae 0x1dd435281110ef2)) (q (w 0x129425784b10c6a 0x21c3ee859f0b6e 0x1e542e187db0a8a 0x44c3ea84090026) (w 0xa43e880570f9e 0x15c23187de80af 0x1f8401487d10026 0x1cb42aa8c1c8027))) (q (q (w 0x193464a40298d6a 0x4c62e854e80af 0xa3a043c7d70fc2 0x1a5c66b83451bc2) (w 0x2f5c35287350ee2 0x26b438f80c1162a 0x37c251849f0e46 0x15145988d5906a6)) (q (w 0x229c28384c105f2 0x1cac1a28966812f 0x30646f0847308f2 0x26b446e801b0e72) (w 0x1c2437e87030d4a 0x141c26087c90fae 0x28e2a280130fa6 0x11e424b812512cd)))))) (q (q (q (q (q (w 0xec6f784a08157 0x1dc41a28de10156 0x25c4d6871f0e6a 0x28c5988d5906a6) (w 0x1f343e487d7114e 0x1f4c28384c1000a 0xd4a01dc5450026 0x151401d86ff0e36)) (q (w 0x1f542e984c10a0e 0x21c3ee80090442 0x4c3e987c90fae 0x1f343f087db07ca) (w 0x1f7a01dc131000a 0x1f4c21884631266 0x31740ce40878026 0x1a4c004854b0fba))) (q (q (w 0x1f5c35388d30faa 0x4c3e985250f92 0x141c06240978fb6 0x1f6c00987d318ba) (w 0x1f5408182c88147 0x11fa055c7c90012 0x2ac3ee85a904ce 0x1de4516812d012e)) (q (w 0x385c21f80431326 0x1f5c4998a3b1356 0xf9400287cd0f92 0x28c01d87d10812) (w 0x1f6c00987d30a4a 0x18d2021c7e10b86 0x237409b82cd06ca 0xec3e880430eb6)))) (q (q (q (w 0x10e3f087df0b86 0x1f544d08009060d 0x10c4043804d0ec2 0x1f4c3eb87df0086) (w 0x1f843ed83e50026 0xb32021c03b0fa2 0x10c2318601026e 0xdea026c03b0fa2)) (q (w 0x1de4516838b025a 0x4dc2378993096a 0x25e1318aa4810f 0x21c00d87d51ae2) (w 0x16a43a488dd026e 0x10c231804d0fba 0xec3e884090146 0x7da00dc7db0fc2))) (q (q (w 0x264c3bc8a2d025a 0xcec7308a570862 0x11ec23e826f05ea 0x11bc3f085c30ed2) (w 0x1f541d787c90fae 0x46c00187dd0012 0x4c3e987db0a4a 0x1f3400d87cf00ce)) (q (w 0xa0c1ce403b800a 0x2c043b681ff040a 0x15144918a9904fa 0x1f8403385250b72) (w 0x1f4c3e487d70076 0x1f7400487d50026 0x1f3c00287cd0006 0xee05187db0036))))) (q (q (q (q (w 0x22c444e84750049 0x9603385a90e92 0x8843ee8c5d140d 0x6c5d7803b0fa2) (w 0x1ea2002c0050026 0x2ccc2f740138f2e 0x574002401b8bda 0x20e403b884a8077)) (q (w 0x1dfc03b87808087 0x21e17e8910809b 0x30404389c104c1 0xe9c00240878262) (w 0xf9c0b0842a8147 0x140c680a30536 0x2ee4af85fa8157 0x1bc2ff8bb50d0d))) (q (q (w 0x1ce434d87750e56 0x141c34688b30d22 0x584109883d04a2 0x124c125824503ae) (w 0x1e9c40088410342 0x2441f88450a8a 0x20ec42582a9031a 0xa6c05580050c02)) (q (w 0x1bc158800480df 0x316060867c8157 0x20fa081c27f0155 0x1e02077c00901de) (w 0x280c60681fb1b8a 0x67a084c2a90262 0x346c4d6873d00d2 0x1a7435288dd1306)))) (q (q (q (w 0x5b40b881090d36 0x13b415485451082 0x21a084c131042a 0x209c6e98d591706) (w 0x260c38284cd0156 0x2004420869d0d46 0x4c410a84ed0a8a 0x2441f80191076)) (q (w 0x3bc2d7858b0b12 0x2114002884b00de 0x209c26d812e810f 0x174421884390be2) (w 0x15b43c0806d0336 0x280c606826103f6 0x210437c8479010e 0x4c408185451002))) (q (q (w 0x424283883d0552 0x212c03780191076 0x2114004883f000a 0x16f2043c58b0b0e) (w 0x1bc154808709aa 0x1400c883b0262 0xb6c12c40879096 0x38c426085070d72)) (q (w 0x2a400a8247107a 0x85427682a91082 0x20fc00c883b0262 0x21c2da85b10012) (w 0x212c03780ef0ba6 0x2c5200ac845000a 0x57c00240199ba6 0x21e0cd800480df))))))))) (q (q (q (q (q (q (q (q (w 0x12055c15b0009 0x58400240ef82fe 0x4260be80048207 0xca089c05510c9) (w 0xbcc53a411b8a16 0x5660cb8004824b 0x60a0adc5c50d25 0x29c359415d8922)) (q (w 0x29e18183b919aa 0x18d40afc37915a5 0x23620b0c57d14ee 0x2441f41678ae6) (w 0x5fe46e84be82fb 0x1e043c680030efd 0x64e09887828307 0x3b607680c7021d))) (q (q (w 0x12087c34d1b29 0x6340024195832a 0x65e033844a831b 0x6c20cdc0670711) (w 0x122c0ae419d823e 0x64e096819282bb 0xb1a0cfc5071601 0x4d428241a18a32)) (q (w 0x6be22e8bd4834b 0x108a0d8c51b00cd 0x101c27941bb8472 0x6fe2a88914837b) (w 0x235a0e0c3c700cd 0x5dc27a41c98cce 0x74e16286688397 0xb620d5c2a90355)))) (q (q (q (w 0xa240f440c38186 0x766144874e83af 0x2faa0efc13103f1 0x130456f41e9842a) (w 0x7ce107800483d7 0x120fbc20d0009 0x184002406d80da 0x196032800480c3)) (q (w 0x120bdc17b0009 0x1ac002416382c6 0x160cc800480d7 0xaf203ec51300f9) (w 0x13820ccc94913a2 0xa244ec41f98206 0x4b424088e6841b 0x86c0f08160841f))) (q (q (w 0x2b620b0c25104aa 0xddc0b442218c1e 0x7946948ddd04ba 0x5820b4c5c308ee) (w 0x170c15486351b6a 0xae015883682c3 0x2f4070801f0469 0x21ec004886a81c3)) (q (w 0x1dcc390808e83cb 0x89e4e6893c811f 0x5060b182e90281 0x292a118c48b104d) (w 0x8d62bf83ed09de 0xf940e1816b0339 0xdfc26782ea8473 0x16845cf84c50ab6))))) (q (q (q (q (w 0x3bc27f423b8602 0x6342de423d860a 0x22f446e8160848b 0x1d543a587490d22) (w 0x11bc52087a882c3 0x167c638814305e2 0x5c40a681948287 0x280c50a8a6f03f6)) (q (w 0x854352869114a6 0x2ecc06786f6848f 0x14c30540cf84f6 0x21c0c2815880a7) (w 0x2862a280a0830b 0x94e1f6837507d5 0x75212cc4cb0bbd 0xee01d807303e6))) (q (q (w 0x71e0e381cd010d 0x2f8a0e6c45f0675 0x1fc04d41d58836 0x1fe4be809d00ea) (w 0x9aa04ec31504a9 0x18e407485c70436 0x3a610586750ca2 0xea12dc20916e9)) (q (w 0x2e4110403b8a76 0x88660c81eb186e 0x976032806b0ded 0x50212fc2d71aa9) (w 0x165c01e414180d6 0xf627284df05aa 0x70401242618a46 0x7061d280d2804b)))) (q (q (q (w 0x46e427811b1075 0x12ea130c27f04c1 0x87c121426782c6 0x1cc0f9809e8487) (w 0x3bc37b4073826a 0x18406c8e1e84d3 0x204a030c30d01de 0x14746f6857b1c7e)) (q (w 0x294c292820115a2 0x16a43a588bd0eaa 0x85449781910512 0x1bdc4b68d1481b3) (w 0xa5c0b24191801a 0x80621e8b5282cb 0x11c1ad833f0631 0xc045d68323063a))) (q (q (w 0x11e00682df080a 0x9ae28c85150c69 0x5ca138c2170525 0x354412d417388f2) (w 0xe340e6425b981a 0xc4c2fb832b131e 0x33c45c0427584e2 0xc9418186b317e2)) (q (w 0x1b409a8be5064e 0x96c3c84277801a 0x10346e589ff04ee 0x362413f828710ea) (w 0x4c4060821504e2 0x2bdc39e42778012 0x374c6e58b150aea 0xa8c15382870566)))))) (q (q (q (q (q (w 0x854062800910ea 0x9dc44181310182 0x10cc0e681de818b 0x4c406082710872) (w 0x1a4c6e9822683bf 0x10cc062888e844f 0x389a062c0b10872 0x11e413a4271804e)) (q (w 0x30421c843303be 0x91a13ac2a90262 0x96c3ba878900da 0xaa413a851504d6) (w 0x31606281310162 0x31606280a91115 0x26cc11b8e1504e1 0x30412b42479306))) (q (q (w 0x10cc1138b8284af 0x2092113c2150872 0x5ca138c27f029a 0x10cc6e98967162a) (w 0xa0414382a90872 0x1a8424b862282e7 0x7fc2a682bf131e 0x9fc2f9852302e6)) (q (w 0x21ec21882a904ae 0x125444786071036 0x222a0b9c131110e 0x1b0c50041ff8daa) (w 0xdb413f809b0a72 0x85421881df1446 0x9c42f841df8182 0x1e442c784e50412)))) (q (q (q (w 0xdac29c8a0105c2 0xa9c113836d0136 0x141c43489ff03be 0x21d444182150182) (w 0x7fc05480b10862 0x4c406281730012 0xaa42378166818b 0x9b404085c10662)) (q (w 0x221c1dc8055080a 0x20d4040c88f0c0e 0x59e06284950862 0x343598bf70135) (w 0x7dc1b18bca82e7 0xe94039809f064e 0x27fc09a817300ea 0xaa412d877f00da))) (q (q (w 0x20cc41c8ae3081a 0x10c406281670012 0x268c0674075801a 0x59c03a809f880e) (w 0x8241b5877e80eb 0x11bc248898f0136 0x1bda067c9ff1066 0x16540b183fb01ae)) (q (w 0xb8429c8a0109ca 0x12e206bc93b0b3e 0xfdc1e086f700d6 0x58e49d80d70d66) (w 0xaa457189ff019e 0x141c1c2882b1072 0xf9411f88330262 0x77e006859f0012))))) (q (q (q (q (w 0x3140b38075013e 0x21c4283811280eb 0x223c13e8870818b 0x3dc5b6846f175a) (w 0x1042028cbf10ca 0x10ec1448835110e 0x44e03a8431111a 0x59e2cf86051451)) (q (w 0x8c6de41ff892a 0x27dc24c82a3040a 0x294c63e82c1049e 0x85414486a50d22) (w 0x7fc21d88388047 0x10ec11f883318fe 0x89e03a811303fe 0x89c41b80a91121))) (q (q (w 0x1d6089807503fe 0x1772089c48f0135 0x40442741ff8922 0x89e00b884c8203) (w 0x69c15280530285 0x216c42888550a8a 0x2640ff8017044e 0x279c214840717ba)) (q (w 0x24080859f0772 0x102c0574053801a 0x1b142cf80531052 0x1d421885d3088a) (w 0x279c245816680a7 0x31fc41c4143801a 0x7bc0a1823f1066 0x14e03a843100a6)))) (q (q (q (w 0x22bc052827f0d85 0x1dd43b68a53121e 0x11bc0ae897b0a72 0x167c15489ff02c6) (w 0x24080843110aa 0xea052c00d109a 0x1034052403b853a 0x1a445968614814b)) (q (w 0x5dc33d87750e8e 0xb3c0618adb12f6 0x130410a82a902da 0x113c40288510a0e) (w 0x97c36284468187 0x5d433d870d0e8e 0x13040b682cf02ee 0x174c06184190a0e))) (q (q (w 0x294227880510a2 0x216c42a80090202 0x296255807500a6 0x7ba0a1c17f0cf5) (w 0x216c004884f18fe 0x1d4052885502c7 0xaa40a188ae82db 0x31fc058828910ee)) (q (w 0xa84437414387ca 0x1e420a1c0090286 0x260c34e83370752 0x4dc44584b5115e) (w 0x50c20582890916 0x7bc21b843f02da 0x1d42188053014a 0x4dc4ff817880a7))))))) (q (q (q (q (q (q (w 0x1d442b80a58916 0x215c20480530862 0x6d20a1c05300ea 0x180c03a8857026e) (w 0x452029c0530286 0x151405d407583ee 0x45634c88388177 0x1d1202bc0570e11)) (q (w 0x15241a341438a9a 0x5e64e18c9e82db 0x223a040c4690101 0x204446828913b2) (w 0x20642b813100a6 0xe3454a83b11509 0x4c46ac849f0946 0x15e09880570182))) (q (q (w 0x21ec443881b07ca 0x20441a80a900a6 0x340d9408190ae 0x69e006829482ff) (w 0x25e20d9c00d0765 0x3435941ff801a 0x95e006853e847f 0x26a006c00d014d)) (q (w 0x118c05240a781ea 0x97e04080a58812 0x6d207fc2d501fd 0xcdc3c6813b0c06) (w 0x2234144861b0d3a 0x304029888704be 0x2060408017106a 0x182c17880d50f51)))) (q (q (q (w 0x3562a283b90b3e 0x72411f837d1129 0xb941658c670312 0x62620683b91686) (w 0xaa404f88bb1059 0x20400488750262 0x182c091800c8393 0xee406a8b430312)) (q (w 0x362a2840d0b3e 0x35c3bf806d02e5 0x27fc0ef80cf04b6 0xaa42a2840d0262) (w 0x5ca067c081001a 0x33a06bc06d06d6 0x7ec46040cf8152 0x370c0368173026a))) (q (q (w 0x96c34d877f13fe 0x15144158507059e 0x3406780a90552 0x6f2006c081081a) (w 0xee4206859f131a 0x15c41c40cf8102 0x7240068883019e 0x36058805307ca)) (q (w 0x103406a8189044d 0xaa40c988ba80af 0x1bdc237822e819f 0x21345f881a50186) (w 0x33c03680d702e6 0x216c02b882913fe 0x167c004800d109e 0x21ca006c081081a))))) (q (q (q (q (w 0x20da01cc8750072 0x20e202bcc7f0152 0xe402b88911512 0x340b381630012) (w 0x4740ec400d8102 0x359202bc2a918fe 0xf3c3c882d500da 0x265c34e857b066e)) (q (w 0x304341898302f2 0xa2402b8839115e 0x125400b80af03de 0x167c0048053001a) (w 0x202006c081081a 0x4c41068889013e 0x22ec419409f80a6 0x4c444582a9013e))) (q (q (w 0x5e204fc00d10aa 0x20cc14485c308a6 0x125400b80af03de 0x14c006888b013e) (w 0x36040840d0b3e 0x21ca029cacf04c5 0x22a2040c82d1512 0x4a04fc351069a)) (q (w 0x2a62e182f308fa 0x27a057cd830881 0x11dc057409f86ae 0x27c07580670832) (w 0xfa204fc5450982 0x11f4009808f0af6 0x154432809f05e6 0x70c51e8871018a)))) (q (q (q (w 0x211c43d881b111a 0x1d9a009c88f001a 0x21945b08055839e 0x223c14485d30082) (w 0x91c0a78938811f 0x73410c8da1054a 0x2840938233046e 0x1a4c1d780c10512)) (q (w 0x35044ce409f8676 0x6b40eb878d0dbe 0x3442383af0182 0x28641a8a8910ae) (w 0x73403e8945188d 0x4fc1528cf5042e 0x27c05085250a5a 0x10fc21b86ed0d26))) (q (q (w 0x23c41a80c1075e 0x170c218887b1036 0x223c14485d30c06 0x221c009800d108e) (w 0x10444e883480fb 0x22f43708ad110ca 0x11f4491876d0ede 0xa242e1807d0a96)) (q (w 0x223c44380130ba6 0x98a009c00d108e 0x215c09b86110e82 0x28f4075846f08ee) (w 0x211c0e18871111e 0x106443888d001a 0x10414480551431 0x1822009c88f0026)))))) (q (q (q (q (q (w 0x38407182b7016e 0x193452987371956 0xd445c88717114e 0x10610a813106ae) (w 0x107420d8cf71a69 0x19c10a80410892 0x62020c4c11a5a 0x22e433e8427054e)) (q (w 0x2f3200cc2150262 0x298c38480558c12 0xcec58a85270946 0x6405e80b71c12) (w 0x28e464540198262 0x37c116822b0942 0x193445386bd0dfa 0x1b9c36f88b10d4a))) (q (q (w 0x112420e841b1a6a 0x1f6098875d0982 0x2d8c3268a5301c1 0x160c1da83b70e12) (w 0x1f41118c59093e 0x1884160407d8262 0x22c46a2889c811f 0x343c108867b05e6)) (q (w 0x3a204fc0670512 0x260c45e80b70302 0x7c43448a9b03ba 0x85459e82a91ad6) (w 0xb2050c5c30512 0x274c4dd402d85fe 0x31fc43440af96c2 0x31600a88488187)))) (q (q (q (w 0x213c0048d3110e9 0x69c0ff40cf8012 0x165409740d583ee 0x1f206bc2e509c2) (w 0x6403ec471065a 0x21a4020c5070082 0x220c01b875d01ae 0x6a409880b100ce)) (q (w 0x104c234826d007e 0xc944c080d281af 0xfb408882f10f06 0x22cc3a089db0d36) (w 0x2cf423781a30d1e 0x35c42d854501d6 0x314234826d00ca 0x34e0098413001a))) (q (q (w 0xc9c0978595040d 0x219a06bc41305ca 0xfc03280d70082 0x2c4209806704da) (w 0x7bc098875d10fe 0x141c69680188083 0x90200cc1310eba 0x2d404c84270716)) (q (w 0x26620982e50e0e 0x264433807d0031 0x4c4020843108ce 0x2c4069887f03de) (w 0x3406280cf00ce 0x6a402140198026 0x19c41b8009033a 0x20a40068013018a))))) (q (q (q (q (w 0x4c06280670032 0x6a44454019801a 0x2154004886f0083 0x4c00c800d018a) (w 0x1f668e80ea8033 0x4c01884110dad 0x1f402140998032 0x12540808463082a)) (q (w 0x6401886010012 0x31403380991066 0x130a00cc00d0026 0x35c19185eb05fe) (w 0x2417280c904ba 0xe7c2ea40318826 0x382203ec1a50136 0xa24535893d13f2))) (q (q (w 0x2dc63582788133 0x29ac3738709017a 0x32609882890046 0x5543d985490615) (w 0x1c8c3b38e171c92 0x149407981510e2e 0x20f401184c10a0e 0x240068841107e)) (q (w 0x2c409882890026 0x1a4c04c833a8047 0xe62e980388133 0x4c40f180b10131) (w 0x26623a84710512 0x82405e80b700a9 0x28cc024876702ee 0x14540d0885f0e32)))) (q (q (q (w 0x2c414485130a32 0x15604c80c88093 0x2c401180390092 0x2400681310062) (w 0x641e285d30026 0x213c63f885a8047 0x4c00c80090046 0x211402088548047)) (q (w 0x24006802310de 0x10c407f40238026 0x1b403e826d0bd6 0x104c00c8009001a) (w 0x2bc43a40398026 0xe3c0ad404190ba 0x23c51981e9072a 0x126144812d0412))) (q (q (w 0x1e441d488790071 0x14940a881370092 0x31fc06188830a0e 0x2c400482150082) (w 0x174c01884110512 0x640098023001a 0x11ec09680a08047 0x222c018cc4d01b6)) (q (w 0x34011884510ee 0x20442740238032 0x35dc17989e88073 0x170c1d7843f14ea) (w 0x20bc3fe80548083 0x43400485d30072 0x645448023001a 0x15c04f40498026)))))))) (q (q (q (q (q (q (w 0x20a430e8437087e 0xe4024880510a2 0x4c004800d021a 0xe600c80230ba6) (w 0x642e9812910a9 0x212a01cc0390046 0x3441f8c7f001a 0x12600c80130012)) (q (w 0x20e40048c7f1059 0x15e004805680ab 0x27a040c00910e9 0x343c058867b1c32) (w 0x10dc21f83af042a 0x125404080998c3a 0x4c024805500ae 0x4e00c80390046))) (q (q (w 0x3442288770061 0x4c44580130032 0x2cc0498c98801b 0xd0a009c4771162) (w 0x343c33d8e190132 0x19c54483af042a 0x8e3cf800c8033 0x20e2018c11f10e5)) (q (w 0xe605a80c10806 0x12628a8d2910a1 0x216202ac2151bad 0x40443940579872) (w 0x24e2348b388103 0x97204cc84b1072 0x122c1fb83250782 0x16842048d7104c6)))) (q (q (q (w 0xc5c006409f8602 0x2d406080988143 0x2ce00b88328133 0x124424780470135) (w 0x325441c404796ee 0x16a43aa80470c9a 0x8c098800d10ea 0x1e440968b8c808f)) (q (w 0x98c1ff805900da 0x11c42d80391ae2 0x3401188751122 0xe4011884a8073) (w 0x1e3c0d780568073 0xfbc096813108de 0x3604429804519c6 0x2f405b8a4b054e))) (q (q (w 0x1d54348895511b2 0x65c2d487491162 0x8e400683e50122 0x1e2a01cc00d0072) (w 0x32aa023c85501ca 0x19343488b3d0132 0x341f285a90eaa 0xa1c140805480b3)) (q (w 0x26610a824f0162 0x27dc0db82a300a9 0x32ac04c8947057a 0x4c4529864d0d4a) (w 0x1a4410a824f0162 0x26600685a90eaa 0x3404c819b1081 0x2e1202cc03900b2))))) (q (q (q (q (w 0x142c02c84e70166 0x26601c800d0142 0x193464a812d008d 0x16404c85a90eaa) (w 0xe400680a10a16 0x11c07d8844808f 0xe400680a10a16 0x11e4ff80968073)) (q (w 0x25e42d80171071 0x25c021816b1095 0x4ac0234099801a 0x10c42d8c9508c6) (w 0x16a43aa864d078a 0x16401c8099001a 0xe401188908073 0x1bdc031807e8073))) (q (q (w 0x12440894047969e 0x21c3268a4e80b3 0x37440a6875503f6 0x168c2d585a90cbe) (w 0x4c401c8289001a 0x1fe21e8e0e80c7 0x8ea04cc18b04ad 0x8c404c400b8016)) (q (w 0x5c6b883010812 0x235400780a68133 0x117420780fd01f2 0x264413800f826e) (w 0x28bc2bd8d128133 0x22f40d080d91b02 0x3405882150e96 0x151c08740a1854e)))) (q (q (q (w 0x1540348c5f03aa 0x2dc050850b046a 0xa9c52580e1027a 0x236400c84990546) (w 0x8542d58b3d0162 0x294c32686910512 0x1ce43a488b10eaa 0x1d2c45e81a10ea2)) (q (w 0x3a00cc00d0b52 0x8c4454055816a 0x6601c80630032 0x20b2011c0b50131) (w 0x6405a8023001e 0x15401740238182 0x15601c80c1001a 0xb5428489cf15f9))) (q (q (w 0x103c35f83e310d2 0x15404b883908ba 0xa24031800d0046 0x30405a80190072) (w 0x643cf885a8033 0x126200cc063001a 0x342d4875514a6 0x11a006c0190072)) (q (w 0x24b404d40198382 0x3dc248848f0986 0x2a011c4050772 0x13c431a400b8812) (w 0x10fc21b84be8073 0x1560688d48808f 0x6aa031c00d1092 0x4c44a582a913a2)))))) (q (q (q (w 0x18c43f881f00d3 0x336401840639122 0x216400b88488063 0x142c212406380c6) (w 0xf944448031012f 0x2244006810300c6 0x15600680548063 0x168c24a86070845)) (q (w 0x103c5324063801a 0x264031883a8133 0x40c17289df0b2a 0x34018816b00aa) (w 0x15600682448063 0x4600680310021 0x40c172898b14fd 0x46008800d031a))) (q (q (w 0x5fa018c00d0145 0xf4426f406389c6 0x2c400981688133 0x2374458874b117a) (w 0x16a43a987050e92 0x1a4c139893c8027 0xedc70c82530dde 0x744298007043a)) (q (w 0x32ac72d820119c6 0x1a4435280b10262 0x1d4c38287550c9a 0x16a43a488b11a6a) (w 0xa1801a 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,123703179010133),(2,101166882275464),(3,25389877416323669033009156),(4,2040039),(5,127008962781399),(6,53),(7,15101239444),(8,15369674876),(9,38388007003780038362144855),(10,139104932773974),(11,15101255893),(12,981881486528626833),(13,9445872513899270996140),(14,18790744069),(17,1761493),(18,544997134073258069),(20,65139433208093728730550049936216014894),(21,9298122900026627661908),(22,932336392398241927),(23,954832948380508244),(24,17181909238),(25,66527433515093),(26,188025011920983),(27,11073994836),(28,14093884496543895576615),(29,139103590260881),(30,841870561786871402707760619572),(32,1416267480067650669642932407658787813928058924),(33,139102583947390),(35,63473212974266446591059229029494702142),(36,14094321348458006274135),(37,8449491592452016078900),(38,1139528367697166352),(39,1026944424930844772),(40,6287861445942293934828451420012550),(41,9445746394417134706848),(42,16712122584),(43,1008874494372872279),(44,14967038156),(48,127008022601863),(49,783720904169521204),(50,1122439),(51,8322211925),(52,4686017988557764485186),(53,1122437),(54,1187977),(55,11074052148),(57,114360820310152),(58,788217905451991176),(59,16979255381),(60,8117414157132810461236),(61,1216014784571498502),(62,981903475754467463),(63,123315045764145496264917058),(64,126452159529056),(67,101166882259080),(71,34156139369251541187166240),(72,138552828133500),(73,139102651064468),(74,21104030014092485154350856367311069250),(75,69827109462119),(76,8707894630472018591796),(77,14631420108),(78,6287809451553322430882822545047573),(79,15503990999),(80,4612231016111216975956),(82,16980386007),(84,38388006967746293205229647),(85,11611185204),(86,12013690932),(87,4686036006804832878642),(88,67),(93,314473646385435442613838282814),(98,136903559970902),(99,10000425012),(101,117107988783156),(102,10000310324),(104,14295408692),(106,1153060607593160849),(115,1711437685778645084),(118,990895282853142580),(119,15503515783),(120,995399430021554208),(122,137454054760658),(129,15369281588),(130,1112490274037334068),(131,16980353230),(132,15503581351),(135,262472305979671137240172052546),(136,175930384195601),(138,1135023662786420829),(139,68177842012247),(140,4686036011203349512252),(141,69521499733023047719583829),(144,1139536064412590180),(146,170158797820731854187705256459707433205804),(160,138553834242181),(161,21104030014093996422269803700605632556),(162,11806461199907790626848),(163,1824004582758588422),(164,115466436739914813580124220),(165,15201112482081697308773),(169,107598382910851810972770309),(171,1315079681447600132),(172,101166211170440),(174,122609976574048),(175,33854018585813373099032620),(176,13909417057456671735909),(178,1031422182813761588),(181,139102516093015),(182,487303127007551872742141232029085221732396),(183,1040445876286398599),(189,11745419399),(190,136903559790678),(191,12483674284),(193,9150598488138068394000),(194,1035929080371937414),(195,1711436586065436741),(198,16711622708),(199,118207634505854),(200,9076798001593969688708),(202,96768164659336),(203,68177841807427),(204,11806461201007570829344),(205,68177841971287),(207,13208377720165559361615),(210,13758505095),(211,16980091054),(212,69825901371479),(213,69825498636348),(216,1878068120661958733),(217,12685000756),(218,9445849982156366151800),(221,1139547610224959540),(223,4686022491058282995759),(224,14631444625),(227,130304477339784),(229,3837386691975114801159),(230,279806488733480985624857493553),(232,8449626697142906290228),(233,32039855012066195602448388),(237,309515538777373061912037949457),(242,8053940326),(245,108209191577182775024025607),(247,138555176222816),(249,11879686289),(250,1139533865390080096),(251,11879702673),(252,125909249589300),(254,37782843009597785174949905),(256,12987070839973862809632),(257,4464580473187327016977),(263,122113314269310600025178129),(271,12550823988),(272,2329661140580745563536457048728819026141166686243666526229),(274,38388006967746293205024828),(276,468430991934406694),(286,15973802119),(287,119861197504711),(289,846779546632224820),(292,846774597487591476),(293,846777896022474804),(300,114852565022341691370676284),(302,1196169),(304,841868443768254523571012345908),(306,20804247611),(307,15504023685),(308,127004801384580),(309,25636626539),(311,37783433377473435775156301),(313,1842040974185308206),(328,12685107252),(332,56494725384532895667503592563737272326),(333,16980090932),(342,170431215026223),(353,213862125658156),(371,1112490274036547605),(375,1026937276964839556),(379,1468220762757849094),(391,1035945575865442438),(394,262474421304599456974683562005),(409,222108462866476),(413,15053020595190753755202),(414,990910679573217332),(418,911231467481445198121057140781),(428,25301082222),(436,13208413748962578186278),(437,139103590523025),(451,3732404118460760474107254697328692),(456,139096744730711),(461,1153060609606778932),(488,1022420481855488052),(489,14430150789),(490,14429610036),(506,4686017992406525075518),(508,77380587498732847335899188),(531,436899746758787092),(533,1112492474402897972),(545,34712080154089011957989825642064308485680303390766),(562,1112492474402766900),(578,103366442246196),(589,8389091360),(598,10000318516),(620,1711436585126076507),(625,102815344263220),(635,123709487611956),(637,9298276032316340748380),(647,508960090381336593),(672,138554371571884),(676,13208377720715449483311),(687,16040706222),(690,932333093527847048),(706,17181909207),(732,13245334270803194994789),(741,572017632392921147),(752,314470926228504788307146055712),(774,1769950938648330244),(777,9298190461722317791396),(778,1823994134176776196),(786,14093884489945752133694),(788,3252489),(790,3350793),(791,3318031),(792,3547409),(793,932341890627543176),(794,210015244730478),(795,1751958533056086060),(798,227054990180414),(803,3449113),(806,3547417),(807,9150476864553676038246),(821,14499618272979467206722),(823,113263389139078),(824,1819512527466643500),(828,11252991316006586122306),(840,3547447),(841,14942340130748496445506),(850,3547457),(852,544988887400505429),(873,15385147560759206117436),(880,3449175),(891,9798992004),(898,3514721),(903,8458064417648051617995524340817952),(906,436900847076171858),(924,3481969),(927,1860053722890649650),(934,4686036011203349512284),(948,4686036006804967432262),(985,13134644792563942072388),(991,1878069770868924493),(1010,544997684298629137),(1033,32040297616812779986280454),(1034,126459139006569),(1048,17614238573116594006839822205619388460),(1057,12987070831176427241489),(1088,9445746397716004733073),(1104,37783433336941040001228877),(1107,3416421),(1112,3383639),(1113,3383607),(1118,3416445),(1122,14093884496544566927422),(1126,188574767759422),(1134,3383679),(1147,563012082002665504),(1155,508960090515554321),(1156,7932847631706153353351),(1158,4612231016111485501508),(1159,3416405),(1167,69827109437544),(1177,14020097521898996146268),(1179,1720444885033402430),(1181,122060287959175),(1189,69825498636336),(1203,262470492037476332793191841836),(1221,135805055565988),(1225,1013431976714764433),(1230,1153045214564941969),(1236,69825498636373),(1238,3383655),(1239,4685909893919564873760),(1245,20804788274),(1258,170432825540646),(1260,572025878327296032),(1263,125909249728676),(1265,21104030033901339282340340698035241020),(1279,16980336855),(1281,175930383663136),(1287,391859901523542054),(1291,114861087508177387602452557),(1292,1711437685778513980),(1294,3579091739246321958944),(1309,1711436586065731629),(1310,1139547059529613432),(1311,1585329197751713809),(1313,567044848352715553701045698645),(1318,1860055372158091323),(1322,1711498158918287452),(1338,2535563671855448907461402672087084),(1341,391859901523296276),(1343,136905708183736),(1346,414377900465455124),(1349,14020966716627682312237),(1354,311992929939422362203222278210),(1355,1585329197751697425),(1358,34088081997856),(1363,32988570320916),(1370,9445746394417134698656),(1380,4612122914325990211604),(1387,4686036011203483729982),(1388,119697677108564913964826656),(1392,4686036011203080994878),(1394,1035945576267300947),(1402,11438089338217016377394),(1407,111225861422538290866479152),(1409,562167574183426719163234791435327993823314),(1410,1071978770998018193),(1414,139104932864184),(1422,93997893635188841955999764),(1428,136348636741648),(1429,38388006895683750760792096),(1430,20804255763),(1431,1531305792627163204),(1434,207263780880446),(1440,56494339993990114379708428226505752596),(1442,1117015317564457080),(1452,194072325898302),(1453,1139548160517439581),(1454,12987070831176964505632),(1456,14020097521898996146236),(1460,1013431976446238880),(1464,127001042673703),(1471,14020966716625668907040),(1477,886471457437845056170932953120),(1479,66527433064456),(1481,13134550210374026240036),(1485,881516070503235683983752314957),(1486,544992731664121864),(1494,127008023158934),(1499,4686036011203685048382),(1517,12913288357382778961998),(1520,12987070831177568526368),(1523,8523395679381877997718),(1533,27717001310),(1543,279807395833728110513388732462),(1546,544988887534764064),(1548,108210667240147478122979360),(1550,886463599641382996314285588558),(1555,945900142710082558202611425342),(1563,1531279404817883141),(1565,4464580493531446640672),(1574,69827377741911),(1575,66800826099900788803485832),(1583,13577312602188096577573),(1603,1026943868463816800),(1605,13134590746619634556964),(1606,563003285842878496),(1607,572025880273862718),(1621,18791276564),(1627,138554371571901),(1637,8412688191693192757380),(1642,139102651064525),(1655,129757741752484),(1683,1153060607593439420),(1686,57181517570055),(1703,16711868600),(1708,12987016787981436035104),(1723,2576128491667288936085707345477676),(1724,4686036006804832878640),(1725,1022438075987951764),(1726,1585320401457225760),(1728,30830043577577798159613956),(1734,136905774579814),(1736,262470492037476332790507159556),(1738,262472305979671137239970709570),(1739,113945944521174806136946767),(1747,1040401341031833662),(1748,32040297760945562395926534),(1750,2576175536713622981926657091674158),(1751,14093884498193834369086),(1752,38388006967746293205024816),(1754,1711436586065633325),(1759,127002116825175),(1760,66526963548208),(1766,1315079681447600149),(1770,69826371133527),(1775,1531292598890307652),(1778,14020088513050138288205),(1784,4612231011161065611296),(1787,9335169523762027266236),(1800,945897415875457571913424764975),(1803,208915598770235),(1804,227056332455986),(1827,7231862348606625349765),(1840,1842018981268070406),(1841,14093884496544566591535)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2714537 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x5946bd84670a81 0x165c00885d301a2 0xb9467789df001a 0x2154068800e8023) (w 0x12400940a3801a 0x16a43a488dd092a 0x3408180108027 0x12665b84de8023)) (q (w 0x29e0068b5b0079 0x3450c826101cd 0x2de13382688167 0x21c0e281c70131) (w 0x1a204cc00d0206 0x45205ec839105e 0x2f403b86a91352 0x12440c840bd8162))) (q (q (w 0x161c29c80cd0136 0xe6c6fb8d2707f2 0x341ea89ff0536 0x20dc24a86070137) (w 0x40c0088839005e 0x7b403140c1801a 0x2c140418633189e 0xec09a823f0382)) (q (w 0x40c4ff810708d6 0x11bc01dc00d00da 0x10c42878c150efe 0xaa441981310182) (w 0x4441c802f106e 0x662031c011104e 0x1a9409882a904d6 0x16a43a488dd0eaa)))) (q (q (q (w 0x10c404d81148107 0x30624a86070022 0x138c0bf81f70031 0x9740398135082e) (w 0x37c3c88a95016a 0x128c54b838b071a 0x35641ea80c1093e 0x20c42588831116)) (q (w 0x1d5432681310206 0x18c2d487530e0a 0x4405880bd001a 0x22f452a803c80c7) (w 0x290a039c00d121e 0x2f6006824b07a2 0x2232060c063110d 0x181c218843b0136))) (q (q (w 0x20d44d48847092a 0x2d1401d40c38022 0x34081809b06d6 0x33e6ac81cc8193) (w 0x1cc34e86ff1406 0x2cac13f828308f2 0x32444685c313b2 0x21ec061850f0f1a)) (q (w 0x211c24a86070206 0x20d415489af1352 0x223c00681310022 0x18e03180b10182) (w 0x90a039c18d1a9d 0x2f2060c00d0522 0x2f62e189d904fe 0x12a039c00d00e5))))) (q (q (q (q (w 0x40c032831b095a 0xb546ef404b801a 0x209c0d4883880cb 0x30e03180730022) (w 0x26a4062843b0179 0xb9c56440bd8262 0x24430283af0062 0x125400880431096)) (q (w 0x340c681030262 0x5640f3817e8063 0x30402580870132 0x16f4025c00d0206) (w 0x30c05e80308133 0x18c0398103031a 0x19c0624031801a 0x340c68098817b))) (q (q (w 0x20b441f89a91b1a 0x2400880730062 0x34124403180c6 0x266006824a80c7) (w 0x32a060c00d01a1 0x3405640c3801a 0x3260068156815b 0xa6a065c00d043d)) (q (w 0x341cd40d1801a 0x35e00681b281a7 0x1a06cc00d07a9 0x342154007801a) (w 0x386006846481b7 0x6ea072c00d0909 0x340e840e7801a 0x3ae006838681d3)))) (q (q (q (w 0x31a079c00d0679 0x3425640c7801a 0x33600680cc81ef 0x138a03cc00d00f1) (w 0x3427b40f9801a 0x3f6006810481f7 0x63207fc00d03f1 0x340814101801a)) (q (w 0x1be006806e8207 0x2aa076c00d01d9 0x346e640ab801a 0x36006803c820b) (w 0x162406d86131315 0x41e0188854807b 0x2b5c141828b02bd 0x215a086c9e315c2))) (q (q (w 0x11c059411380e6 0x243c45e88dd0a2a 0x16a43a58749191e 0xc40588011005e) (w 0x6c414c40478552 0xbd43448b1d121e 0x3e2059ca0f04aa 0x42405b817f018e)) (q (w 0x29d454240c78206 0x222207cc175062a 0xf940818047014a 0x1cc4434115820e) (w 0x15208ac115023b 0x222a08fc59f0816 0x12406d4115822a 0x1540808b690b12)))))) (q (q (q (q (q (w 0x11bc09b84150206 0xc4438077189a 0x222c008883300ce 0x1260838115108a) (w 0x26c1b5815d0075 0x4443c181030062 0x16a430387550d4a 0x44c01880490b46)) (q (w 0xee01888590062 0x40c01d83e5008d 0x46a01dc0310226 0xec41d88291b7e) (w 0x1de01880490022 0x404302804b0b7d 0xc40fa807710ae 0x2eda01dc0110076))) (q (q (w 0x25c040404b8552 0x11c018804900ef 0x2232040c10307ca 0x4443c64097814a) (w 0x1dd40da86a50276 0x174c15488c50c06 0x20443880970b86 0x20601d811f0092)) (q (w 0x25e4b3821b1375 0x2e01d800b0101 0xaa040c1ef1119 0xae00888270722) (w 0x20fc11e854306b1 0x29c07b852315fe 0x69c06585cf00c6 0x7ec0fb81f302fe)))) (q (q (q (w 0x1d2c4878103032a 0x13403687510e72 0x16a43aa86a50222 0x18a026c0110006) (w 0x3fc0d382d5165e 0x231441f84c50212 0x2754109857d0b06 0x243c46e804d02e2)) (q (w 0x1d2c3a480910d22 0xaa42d480470eaa 0x124008802b0006 0xae081800b0076) (w 0x262c06d86010c25 0x40402a85bf0b12 0x40c0088835082a 0x40401e8054808f))) (q (q (w 0x2f451e403d8206 0x36bc327404d8122 0xbc42e182a90c6a 0x26e15488dd0c7a) (w 0x118406b85410019 0x26740fb81f30862 0x4445948183032a 0x40c04d869b0da2)) (q (w 0x313423785d30c06 0x364238011009a 0x31c05a80ad01d1 0x21c458e84c5016e) (w 0x340b880b304aa 0x21ec1548c4d08fa 0x170c05884c9108e 0x11c008800b009a))))) (q (q (q (q (w 0x36024803b0056 0x3401ec4150079 0xac023804d0ba6 0x2e005803b0022) (w 0x2242006c17d108d 0x3340a0402b814a 0x2c01585d301f6 0x185402e80dc8077)) (q (w 0x15f451d8671062a 0x22f43238251165a 0x1a7c0ba81771166 0xafc54e869b0d3a) (w 0x11e096849b0412 0x2c018803b10b5 0x216a01dc00b1096 0xbcc53d40038006))) (q (q (w 0xebc033831501f2 0x39841c7833a8093 0x2a9c047843f086e 0x4b4145852d11ee) (w 0x494542404d8412 0xccc02481470452 0xebc0338d2d009a 0x12609682a3054e)) (q (w 0xc401d8003111d 0xee008800b1072 0x216a026c0d70215 0xf2018c00b0062) (w 0xec018811f0086 0x18a005c00b0022 0x10c0484011819a 0x101449d86f68063)))) (q (q (q (w 0x3354061805907a6 0x1a940cc403b8126 0xf615485a90eaa 0x2c4011882f106a) (w 0x210401e40438262 0x2c40988043108e 0x20ec0118828807b 0x173c0bf4023807a)) (q (w 0x2c0f981f70036 0x4d406c80190037 0x1c3a01ec9ff01a2 0x16c03d40438872) (w 0x20a02cc08d0116 0x17642a805b8162 0x1d4171866f0099 0x1bc0388e470aca))) (q (q (w 0x62026c6f701ee 0x6606c813513fe 0x24cc6478df10285 0x5140fd801910b2) (w 0x21343a588bd1406 0x4443c182a9190e 0x2c2d487550d4a 0x4ac06c804c80e3)) (q (w 0x1e0c030806d00e2 0x16a43aa86a50222 0xaa41fa80b1109e 0x9ac02e805b190e) (w 0x8c2d4874911ba 0x224071404d8016 0x1a6c32184a1057e 0x4c41548bfb16b2))))))) (q (q (q (q (q (q (w 0x6e00d801880b7 0x34415489070f1a 0x644037801080bb 0x164c02e846f01b2) (w 0x34469380d30b0e 0x46218843b111a 0x2cac13f801b1119 0x33c15f401b943a)) (q (w 0x1d9414186a50e0a 0xaa449989d90ece 0x17401e888c80bb 0x143c3c6801b08f2) (w 0x2c444386070022 0x4c44d7886510f6 0x13400582a910ae 0x200404140118046))) (q (q (w 0x4600888471076 0x3dc37b806f0131 0x38407880f28037 0x104c06085bd0b16) (w 0x209c06281310202 0x20042d1800d012a 0x2c41e8841018a 0x443028585108a)) (q (w 0x44039883a801b 0x1cc00a400d801a 0x1a2006c011001a 0x19e2008c0b10336) (w 0x82c6be803506e6 0x7745ac88cd0942 0x4c40d5805b0372 0x21ec4a58dd50552)))) (q (q (q (w 0x4200ac0b108ee 0x4600680150026 0x2400681a910dd 0x45c44340118022) (w 0x252c2f08dd48027 0x4400684770262 0x48443340118552 0x1200ac00b10ca)) (q (w 0x4442a400583ee 0x215c07388588047 0x2c008800d00ae 0x18f401c8254807b) (w 0xaa400688b311ba 0x24342c089ba8073 0xd41328443030e 0x365c4288805078a))) (q (q (w 0x2d8445887550d22 0x2374708874b117a 0x1d4439c85250e92 0x8c286800d0b4a) (w 0xf42e18011109a 0x43c499404d8016 0xaa43ad847b0176 0x21444028039189a)) (q (w 0x340548525078a 0x213c42685070b86 0x4402688570012 0xe6005803d0046) (w 0x2c0a01ec50d0065 0x130403385c3075e 0x2442785070a8a 0xe4414803d10ae))))) (q (q (q (q (w 0x8c008884d001a 0xd14020404d8016 0x1d6c38687351266 0x20142e581bf009a) (w 0x19c2e183af10a2 0x213c28385450982 0x20a401e88570012 0x44426800d0072)) (q (w 0x952006c00b0046 0xaa43aa869103c2 0x16a43a488dd0c6a 0x30400740118b86) (w 0xe600588628047 0xec42608a4d0139 0x1efc04b810d1682 0xde400684950022))) (q (q (w 0x14543a4890f15c2 0x1a9454580b115ae 0x1a442e1874b117a 0xaa401c85a70eaa) (w 0x4400b802e8023 0x2944224011801a 0x21140088889001a 0x4404f88148023)) (q (w 0x460058845001a 0x472020c5311bc9 0x582008c8450022 0x1d5434882a9184e) (w 0x442d4874911ba 0x8c006404d8072 0x9545b8893680af 0x16e45988dd0c7a)))) (q (q (q (w 0x18f412a84f1126d 0x82a02ec8b311ba 0x1a4c15d8677041e 0x1c346da8b9b1b5a) (w 0x17434d875b0da2 0xaa401c84c1037e 0x11ec23e83af0b86 0x283a030c011189a)) (q (w 0xab2034c4eb09d2 0x172c3ba8d770d22 0x36d402080690c6a 0xaa4260805d0eb6) (w 0x31341d780390b86 0x4a01cc0610022 0x4e0088887009a 0x21bc43b88170071))) (q (q (w 0x20cc03380130012 0x1da008c01100ae 0x340088495013e 0x125405280808027) (w 0x13ea009c013001a 0x5241418a75013e 0x1a9445e88dd1516 0x1d2428a854d0a96)) (q (w 0x16a464787550e96 0x2c40068017005e 0x12c15485c30ba6 0xbe009800b0022) (w 0x180c006813b0369 0x44088878d0ba6 0x24cc70b81428073 0x237445e89371476)))))) (q (q (q (q (q (w 0x14942e1869b0d3a 0x20d401c80418022 0x219443d82a9002e 0x340588013005e) (w 0x5ba009c0730016 0x1e437b81a505de 0x20fc068846301da 0xea409c802307ea)) (q (w 0x211c28687e50f02 0x4400680c51092 0x2c1548013107a 0x41415c8b9c802f) (w 0x195c2bb80c9003e 0x1ce431b8a171726 0xa2c4b388a7117a 0x152c3a587510506))) (q (q (w 0x169c08c84190a9a 0x14345708ad70e9a 0xaa44208801108e 0x20f400880170a4a) (w 0x5b200fc00b0026 0x2ec102828306de 0x1da42dc8db1044a 0x20fc2a285070982)) (q (w 0x170c292801f0012 0x210441e8011002e 0x4e00582a90026 0x5e31b86570191) (w 0x442a2850d123d 0x168c00983e5002a 0x442a58624803f 0x303c0a9402f8026)))) (q (q (q (w 0x160410d88131b02 0x26ec12a80450a9a 0x65c59a803506b2 0x1d2c453801f0336) (w 0x1d543488b2d1162 0x169c3a488dd005e 0xf9400a80110a1a 0x5615485a30026)) (q (w 0x5c2c0800100a1 0x22f40c38b9309a2 0x15346bb8691114e 0xa2c3aa874b0a2a) (w 0x169c56b8ae10506 0x1494286874d0232 0x4402585c30026 0x2172000c2a9002a))) (q (q (w 0x12c00980011b4e 0x2c15480150022 0x9c30640018162 0x2cb43d984d30d96) (w 0x228434888a70732 0x2ec3ba876d0412 0x125415486351b62 0x2a429285c3001a)) (q (w 0x1da417a84c10a8a 0x4428380130022 0x16c0a58880802b 0x44409b846f0306) (w 0x540208871189a 0x180c41a80810552 0x125451e887b10ca 0x400983e5001a))))) (q (q (q (q (w 0x2c02b80110162 0x12545868080803f 0xbe0808001001a 0x11bc02784151325) (w 0x21740238c4d0f0a 0x44006885f1056 0x2c00982a90012 0x1b846d483ec801b)) (q (w 0x6c731803f0ede 0x4413f8dad01ca 0x540f282a90b86 0x313423d847d0002) (w 0x86c0e6401b8026 0x11ec00d8d79015e 0x2b94626826f08fa 0x3400a81e5105a))) (q (q (w 0x44000801307ca 0x2c42e181010012 0x602b801f005e 0x36000800b10d1) (w 0x4448803b1095 0x40b588908023 0x401440118022 0x30dc05c860c8027)) (q (w 0x56335843301be 0x1e4421880d50031 0x660008a3f093e 0x30ec12685671b81) (w 0x108420f8bdb0e7e 0xda430380190906 0x1bcc0098c1d05ee 0x7ac5c580150d6a)))) (q (q (q (w 0x216c09880431832 0x193435284c10162 0x26b43a5890f0eaa 0x169c3a987050e92) (w 0x4441800d0a12 0x20e403380310056 0x223c00080111122 0xa8c6f840118002)) (q (w 0x56000888a8027 0x1364071802103a5 0x54292890d0402 0x1d2c45e8883078a) (w 0x4c45c587550c9a 0x1c142608749135a 0x428485a70ea6 0x10ec11080de8033))) (q (q (w 0x243c3aa864d0d4a 0x1d244d6874b117a 0x6e09885090b4e 0x2c400d80191071) (w 0x66000800d0022 0x4dc30180531569 0x442e9884b0812 0x223c000801910b6)) (q (w 0x9cc10140198002 0x6e21a807f12ce 0x6c24f8b7f1061 0x4c60c8b8b1086) (w 0x22f43aa86a50982 0x1c143a489ad0e96 0x4cc28485a70ea6 0x18a403f8ad88027)))))))) (q (q (q (q (q (w 0x3864009805f0c5a 0x74003821d076e 0x2e2c6558c19171e 0x1a9401984c10262) (w 0x1d2c45e87550c9a 0x1d4c3828749135a 0x1e2848d2d0b4e 0x3652009c0b10146)) (q (w 0x317c2ef85c5142e 0x385c00b828b1476 0x3c42840178a4a 0x67c2a48027002e) (w 0x4c292890d1916 0x1d2c45e88a70982 0x1d4439c8749135a 0x142401985a70182))) (q (q (w 0xcc41c80b1000e 0x6400680110a12 0x96436940078002 0x72c1f686df117a) (w 0x10ec1d784c105ea 0x1641aa84d6801f 0x109c31888a7020a 0x210c1c987090dfe)) (q (w 0x1fc31786570a62 0x9cc19982c312ce 0xa9c098828b0566 0x4003888e8023) (w 0x3c0ed8d90800f 0x323426081fd0022 0x2b2405c80bf0936 0x10ec38a84750262)))) (q (q (q (w 0x124023400f875e 0xb4042855e8023 0x9740778909047a 0x212c0c780d90dee) (w 0x400388750002 0x84c2cb8af48027 0xc0406880cd00c6 0x21d4009806f0b42)) (q (w 0x1d54348884b000e 0x63c5d640138b52 0x212c003887507a6 0x9a45f340178002) (w 0x4c45f0846f01b2 0x404f830110b6 0x212c0038875031e 0x5c41c87530e0a))) (q (q (w 0x19454a40198002 0x2d741c583710642 0xc0442d813117c2 0x21d4441806b013e) (w 0x64000884b000e 0x5c41c40078f7e 0x400940178002 0x4c00388908027)) (q (w 0x1d4c382874b121e 0x400b88690b52 0x92003c0b10016 0x44348003007a) (w 0x28444540038016 0x2244001802310b6 0xc41c800102d6 0x44478001000e))))) (q (q (q (w 0x1e03980bc8007 0x5fc37b817b0009 0x32c05680ab00de 0x5ec0e2817e800b) (w 0x2640c28159010e 0x2407580cb000a 0x30407e40058202 0xdc001810114fe)) (q (w 0x1c009c0011072 0x1444540078006 0x2a143c880b500da 0x1cc42583af001e) (w 0x4c21d81310162 0x21d44348883000e 0x400580030012 0xc3c0378cca800b))) (q (q (w 0x3d403e8325030a 0x161c2c5806d0752 0x105400880550f22 0x21d442d884b0a0e) (w 0xf1405880091106 0x1cc00380150026 0xc0808005001a 0x10016)) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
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
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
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
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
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
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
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
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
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
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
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
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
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
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h11 h12 h20 h27 h28 h32 h44 h58 h59 h64 h78 h79 h91 h96 h100 h116 h120 h122 h127
  have u11 := negOk (f:=f) (i:=11) (fun eq => h11 ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u14 := (R u78 Z671 78)
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2714537 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4083,(R u1 Z3 1),(R u1 Z3 1)⟩,Z1192,Z2222,Z3302⟩,⟨⟨(R u79 Z334 79),Z4159,(R u79 Z334 79),(R u79 Z334 79)⟩,(R u32 Z1501 32),(R Z2406 u15 15),Z3568⟩,⟨(R u78 Z709 78),(R u100 Z1799 100),(R Z2644 u116 116),Z3760⟩,⟨Z981,(R u101 Z1995 101),(R u57 Z2927 57),Z3908⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4100,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u121 Z1271 121),(R u37 Z2290 37),Z3339⟩,⟨(R u1 Z411 1),Z1553,(R (R Z2460 u44 44) u64 64),Z3617⟩,⟨(R u79 Z768 79),(R (R u100 Z1867 100) u116 116),(R u101 (R u85 Z2746 85) 101),Z3791⟩,⟨(R u21 Z1057 21),Z2046,(R u121 Z3039 121),Z3995⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4127,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1331,Z2350,Z3420⟩,⟨(R u12 Z475 12),(R (R u32 (R Z1632 u28 28) 32) u64 64),(R u57 Z2490 57),Z3665⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 Z1891 101),(R Z2803 u120 120),Z3835⟩,⟨(R u21 Z1085 21),(R u121 Z2106 121),Z3105,Z4014⟩⟩,⟨⟨⟨Z173,Z4143,Z173,Z173⟩,Z1447,(R u78 Z2370 78),Z3500⟩,⟨(R (R (R u12 (R Z589 u11 11) 12) u28 28) u44 44),(R u100 Z1750 100),(R (R Z2591 u116 116) u122 122),Z3719⟩,⟨Z924,(R u101 Z1936 101),Z2862,Z3876⟩,⟨(R u21 Z1142 21),(R Z2168 u122 122),Z3186,(R (R Z4033 u20 20) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4087,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u32 Z1202 32),(R u100 Z2254 100),Z3317⟩,⟨⟨Z372,(R Z4163 u120 120),Z372,Z372⟩,(R u32 Z1513 32),Z2413,Z3574⟩,⟨(R u78 Z717 78),Z1809,Z2649,Z3764⟩,⟨Z1017,Z2009,(R u121 Z2936 121),Z3912⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4115,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1293,(R u101 Z2311 101),Z3353⟩,⟨(R u65 Z440 65),(R u32 (R u27 Z1560 27) 32),Z2469,Z3632⟩,⟨(R u79 Z775 79),(R u37 Z1873 37),Z2766,Z3816⟩,⟨(R u85 Z1064 85),(R u100 Z2055 100),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),Z3999⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4131,(R u65 Z117 65),(R u65 Z117 65)⟩,(R Z1339 u122 122),(R Z2354 u14 14),Z3436⟩,⟨(R u78 Z492 78),(R u37 (R u1 Z1677 1) 37),Z2541,Z3689⟩,⟨(R u85 (R u65 Z873 65) 85),Z1905,Z2813,Z3858⟩,⟨(R u85 Z1107 85),(R (R Z2138 u44 44) u58 58),(R u57 Z3117 57),(R Z4020 u20 20)⟩⟩,⟨⟨⟨(R u100 Z180 100),(R Z4147 u127 127),(R u100 Z180 100),(R u100 Z180 100)⟩,(R u21 Z1461 21),(R u78 Z2374 78),Z3517⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),(R u100 Z1754 100),Z2600,Z3735⟩,⟨Z930,(R u101 Z1941 101),Z2871,Z3880⟩,⟨(R u85 Z1157 85),(R (R Z2191 u44 44) u59 59),Z3204,Z4040⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4091,(R u65 Z26 65),(R u65 Z26 65)⟩,(R (R Z1232 u96 96) u120 120),Z2261,Z3322⟩,⟨⟨Z392,(R Z4167 u127 127),Z392,Z392⟩,(R u78 Z1532 78),(R u79 Z2426 79),Z3579⟩,⟨(R u78 Z721 78),(R u100 Z1845 100),Z2700,Z3778⟩,⟨Z1029,Z2025,(R u121 Z2940 121),(R Z3917 u127 127)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4119,(R u65 Z66 65),(R u65 Z66 65)⟩,(R (R Z1310 u28 28) u58 58),Z2329,Z3399⟩,⟨(R u65 Z449 65),(R (R (R Z1601 u91 91) u96 96) u127 127),Z2477,Z3641⟩,⟨(R u32 (R u12 Z796 12) 32),(R u37 Z1878 37),Z2770,Z3824⟩,⟨(R u85 Z1073 85),(R u57 Z2070 57),Z3085,Z4004⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4135,(R u65 Z128 65),(R u65 Z128 65)⟩,(R (R (R u27 (R Z1364 u11 11) 27) u28 28) u59 59),(R u78 Z2359 78),Z3443⟩,⟨(R u78 Z504 78),(R u101 (R u65 Z1703 65) 101),(R Z2562 u58 58),Z3707⟩,⟨Z901,(R u37 Z1910 37),Z2824,Z3862⟩,⟨(R u85 Z1111 85),(R (R Z2143 u44 44) u58 58),(R u121 Z3150 121),(R Z4025 u20 20)⟩⟩,⟨⟨⟨(R u78 Z284 78),Z4151,(R u78 Z284 78),(R u78 Z284 78)⟩,(R u85 Z1481 85),Z2383,Z3524⟩,⟨(R u79 (R u78 Z648 78) 79),Z1765,Z2613,Z3750⟩,⟨Z936,(R u37 Z1960 37),(R Z2881 u64 64),Z3884⟩,⟨(R u85 Z1167 85),(R (R Z2196 u11 11) u59 59),(R Z3209 u122 122),Z4044⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4096 u120 120),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u57 Z1245 57),(R u37 Z2278 37),Z3328⟩,⟨Z402,Z1544,Z2439,Z3613⟩,⟨(R u79 Z763 79),(R u100 Z1857 100),(R u37 (R u21 Z2720 21) 37),Z3784⟩,⟨(R Z1040 u116 116),(R Z2033 u36 36),(R u121 Z2944 121),Z3984⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4123 u127 127),(R u65 Z70 65),(R u65 Z70 65)⟩,Z1317,Z2340,Z3410⟩,⟨(R u12 Z463 12),(R u32 Z1620 32),Z2485,Z3649⟩,⟨(R u79 Z812 79),(R u37 Z1885 37),Z2796,Z3829⟩,⟨(R u21 Z1078 21),(R u121 Z2093 121),(R (R Z3100 u116 116) u122 122),(R Z4010 u120 120)⟩⟩,⟨⟨⟨Z141,Z4139,Z141,Z141⟩,Z1435,Z2366,Z3489⟩,⟨(R u79 Z556 79),Z1732,(R Z2567 u58 58),Z3713⟩,⟨(R Z906 u20 20),(R u101 Z1932 101),Z2851,Z3868⟩,⟨(R u21 Z1130 21),Z2161,(R (R Z3180 u58 58) u64 64),(R Z4029 u20 20)⟩⟩,⟨⟨⟨(R Z296 u69 69),(R Z4155 u120 120),(R Z296 u69 69),(R Z296 u69 69)⟩,(R u85 Z1488 85),Z2390,Z3551⟩,⟨(R u78 Z703 78),(R Z1788 u36 36),Z2636,Z3756⟩,⟨(R Z959 u20 20),(R u37 Z1972 37),(R u57 Z2923 57),(R Z3900 u20 20)⟩,⟨Z1180,Z2218,(R (R Z3232 u59 59) u64 64),Z4048⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4084,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u32 Z1196 32),Z2250,(R (R (R Z3312 u96 96) u120 120) u127 127)⟩,⟨⟨(R u79 Z335 79),(R Z4160 u127 127),(R u79 Z335 79),(R u79 Z335 79)⟩,(R u32 Z1504 32),(R Z2408 u15 15),Z3569⟩,⟨(R u78 Z714 78),(R u100 Z1800 100),(R Z2645 u116 116),Z3761⟩,⟨(R Z983 u91 91),(R u101 Z1996 101),(R u57 Z2928 57),Z3909⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4101 u127 127),(R u1 Z43 1),(R u1 Z43 1)⟩,(R u121 Z1280 121),Z2299,Z3341⟩,⟨(R Z429 u11 11),(R u32 (R u27 Z1554 27) 32),(R (R Z2461 u44 44) u64 64),Z3618⟩,⟨(R u79 Z771 79),(R (R u100 Z1868 100) u116 116),Z2753,Z3792⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u100 Z2048 100),Z3052,Z3996⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4128,(R u1 Z92 1),(R u1 Z92 1)⟩,(R Z1336 u122 122),(R Z2351 u14 14),Z3432⟩,⟨Z479,Z1659,Z2511,Z3666⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 Z1894 101),Z2806,Z3840⟩,⟨(R u85 Z1103 85),(R u121 Z2109 121),(R u57 Z3106 57),(R Z4015 u127 127)⟩⟩,⟨⟨⟨(R u100 Z174 100),(R Z4144 u120 120),(R u100 Z174 100),(R u100 Z174 100)⟩,(R u21 Z1449 21),(R u78 Z2371 78),Z3501⟩,⟨(R (R (R u12 (R Z590 u11 11) 12) u28 28) u44 44),(R u100 Z1751 100),(R Z2592 u122 122),Z3721⟩,⟨Z925,(R u101 Z1937 101),Z2863,Z3877⟩,⟨(R u21 Z1143 21),(R Z2169 u122 122),Z3198,Z4036⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4088,(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z1205 u20 20),Z2255,Z3318⟩,⟨⟨Z377,(R (R Z4164 u120 120) u127 127),Z377,Z377⟩,(R u32 Z1515 32),(R u79 Z2415 79),Z3575⟩,⟨(R u78 Z718 78),Z1810,Z2652,Z3769⟩,⟨Z1020,Z2011,(R u121 Z2937 121),(R Z3914 u120 120)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4116,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1294,(R u101 Z2316 101),Z3357⟩,⟨(R u65 Z443 65),(R u32 Z1562 32),Z2470,Z3635⟩,⟨Z777,(R u37 Z1874 37),Z2767,Z3817⟩,⟨(R u85 Z1065 85),(R Z2061 u120 120),(R (R (R (R Z3076 u28 28) u44 44) u58 58) u59 59),Z4000⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4132 u127 127),(R u65 Z118 65),(R u65 Z118 65)⟩,(R Z1340 u122 122),(R Z2355 u14 14),Z3437⟩,⟨Z495,(R u37 (R u1 Z1678 1) 37),Z2553,Z3690⟩,⟨(R u85 (R u65 Z875 65) 85),(R u37 Z1906 37),Z2814,Z3859⟩,⟨(R u85 Z1108 85),(R (R Z2140 u44 44) u58 58),(R u57 Z3118 57),(R Z4021 u20 20)⟩⟩,⟨⟨⟨(R u100 Z183 100),Z4148,(R u100 Z183 100),(R u100 Z183 100)⟩,Z1470,(R u78 Z2375 78),Z3519⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),Z1755,Z2601,Z3742⟩,⟨Z932,Z1957,Z2875,Z3881⟩,⟨(R u85 Z1158 85),(R (R (R Z2193 u11 11) u44 44) u59 59),(R Z3205 u122 122),Z4041⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4092,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1235,(R u100 Z2263 100),Z3323⟩,⟨Z395,Z1533,(R Z2429 u127 127),Z3591⟩,⟨(R u78 Z723 78),(R u100 Z1846 100),(R u37 (R u21 Z2710 21) 37),Z3780⟩,⟨(R Z1037 u116 116),Z2026,(R u121 Z2941 121),(R Z3981 u20 20)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4120 u120 120),(R u65 Z67 65),(R u65 Z67 65)⟩,(R (R Z1311 u28 28) u58 58),Z2330,Z3401⟩,⟨Z455,(R u32 Z1608 32),Z2482,Z3642⟩,⟨(R u32 Z797 32),(R u37 Z1879 37),Z2771,Z3825⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u57 Z2074 57),Z3088,Z4007⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4136,(R u65 Z129 65),(R u65 Z129 65)⟩,(R (R (R u27 (R Z1365 u11 11) 27) u28 28) u59 59),Z2361,Z3447⟩,⟨Z505,(R u101 (R u65 Z1704 65) 101),(R Z2563 u58 58),Z3708⟩,⟨Z902,(R u37 Z1911 37),Z2829,Z3863⟩,⟨(R u85 Z1112 85),Z2148,Z3158,(R Z4026 u20 20)⟩⟩,⟨⟨⟨(R u78 Z287 78),Z4152,(R u78 Z287 78),(R u78 Z287 78)⟩,(R u85 Z1482 85),Z2385,Z3525⟩,⟨(R u78 Z651 78),Z1782,(R Z2615 u59 59),Z3752⟩,⟨(R u27 Z953 27),(R u37 Z1961 37),(R Z2883 u64 64),Z3885⟩,⟨(R u85 Z1168 85),Z2205,(R Z3210 u122 122),Z4045⟩⟩⟩,⟨⟨⟨⟨Z35,Z4097,Z35,Z35⟩,(R u57 (R u27 Z1248 27) 57),(R u37 Z2281 37),Z3331⟩,⟨Z403,(R u78 Z1545 78),Z2444,Z3614⟩,⟨(R u79 Z764 79),(R u100 Z1859 100),(R u101 (R u85 Z2736 85) 101),Z3786⟩,⟨(R Z1041 u116 116),(R Z2034 u36 36),(R (R u121 Z2945 121) u122 122),Z3989⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4124,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1325,Z2341,Z3415⟩,⟨Z469,(R (R u32 (R Z1628 u28 28) 32) u64 64),Z2486,Z3651⟩,⟨(R u78 Z818 78),(R u37 (R Z1888 u5 5) 37),Z2797,Z3830⟩,⟨(R u21 Z1080 21),(R u121 Z2096 121),(R Z3101 u122 122),Z4011⟩⟩,⟨⟨⟨(R u12 Z146 12),(R Z4140 u127 127),(R u12 Z146 12),(R u12 Z146 12)⟩,(R (R (R Z1441 u76 76) u91 91) u96 96),Z2367,Z3491⟩,⟨(R (R Z562 u76 76) u91 91),(R Z1734 u36 36),Z2586,Z3715⟩,⟨Z920,(R u101 Z1933 101),(R (R Z2853 u120 120) u127 127),Z3873⟩,⟨(R u21 Z1131 21),(R Z2164 u122 122),(R (R Z3181 u58 58) u64 64),(R (R Z4030 u20 20) u120 120)⟩⟩,⟨⟨⟨(R (R Z326 u5 5) u15 15),Z4156,(R (R Z326 u5 5) u15 15),(R (R Z326 u5 5) u15 15)⟩,(R u85 Z1490 85),Z2394,Z3563⟩,⟨(R u78 Z705 78),(R u100 Z1796 100),(R Z2641 u116 116),Z3757⟩,⟨Z968,(R u101 Z1985 101),(R u57 Z2924 57),Z3901⟩,⟨Z1182,Z2219,(R (R Z3233 u59 59) u64 64),(R Z4049 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4085,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u32 Z1197 32),(R u100 Z2251 100),(R (R (R Z3314 u96 96) u120 120) u127 127)⟩,⟨⟨(R u79 Z343 79),(R Z4161 u127 127),(R u79 Z343 79),(R u79 Z343 79)⟩,Z1507,Z2409,Z3570⟩,⟨(R u78 Z715 78),(R u100 Z1801 100),Z2646,Z3762⟩,⟨(R Z988 u91 91),(R u101 Z1998 101),(R (R (R u57 Z2929 57) u58 58) u59 59),Z3910⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4102 u127 127),(R u1 Z44 1),(R u1 Z44 1)⟩,(R Z1282 u91 91),(R u101 Z2304 101),Z3351⟩,⟨(R u65 Z434 65),(R u32 Z1557 32),Z2464,Z3619⟩,⟨(R u79 Z772 79),(R (R u100 Z1869 100) u116 116),Z2764,Z3793⟩,⟨(R u85 Z1060 85),(R u100 Z2050 100),(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64),Z3997⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4129 u120 120),(R u1 Z104 1),(R u1 Z104 1)⟩,(R Z1337 u122 122),(R Z2352 u14 14),Z3433⟩,⟨(R Z484 u14 14),(R u37 (R u1 Z1666 1) 37),(R u121 Z2516 121),Z3668⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 Z1898 101),Z2811,Z3841⟩,⟨(R u85 Z1104 85),Z2117,(R u57 Z3111 57),(R Z4016 u127 127)⟩⟩,⟨⟨⟨(R u100 Z177 100),Z4145,(R u100 Z177 100),(R u100 Z177 100)⟩,(R u21 Z1452 21),Z2372,Z3505⟩,⟨(R (R (R u12 Z591 12) u28 28) u44 44),(R u100 Z1752 100),(R (R Z2593 u116 116) u122 122),Z3722⟩,⟨Z927,(R u101 Z1938 101),Z2866,Z3878⟩,⟨(R u21 Z1144 21),Z2170,Z3199,Z4037⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4089,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1214,(R u100 Z2257 100),Z3319⟩,⟨⟨Z379,Z4165,Z379,Z379⟩,Z1518,(R u79 Z2417 79),Z3577⟩,⟨(R u78 Z719 78),Z1811,Z2658,Z3775⟩,⟨Z1023,Z2019,(R u121 Z2938 121),Z3915⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4117,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1296,(R u101 Z2317 101),Z3359⟩,⟨(R u65 Z446 65),(R u27 Z1566 27),Z2471,Z3637⟩,⟨(R u32 (R u12 Z794 12) 32),(R u37 Z1875 37),Z2768,Z3820⟩,⟨(R u85 Z1066 85),Z2064,(R (R (R (R Z3078 u28 28) u44 44) u58 58) u64 64),Z4002⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4133,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u27 Z1352 27),Z2356,Z3439⟩,⟨(R u78 Z502 78),(R u101 (R u65 Z1692 65) 101),Z2557,Z3694⟩,⟨Z883,(R u37 Z1907 37),Z2815,Z3860⟩,⟨(R u85 Z1109 85),(R (R Z2141 u44 44) u58 58),(R u121 Z3137 121),(R Z4023 u20 20)⟩⟩,⟨⟨⟨(R u100 Z186 100),Z4149,(R u100 Z186 100),(R u100 Z186 100)⟩,(R u85 Z1475 85),Z2376,Z3521⟩,⟨(R u79 (R u78 Z645 78) 79),Z1758,Z2604,Z3746⟩,⟨Z933,Z1958,Z2878,Z3882⟩,⟨(R u85 Z1159 85),(R (R (R Z2194 u11 11) u44 44) u59 59),(R Z3206 u122 122),Z4042⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4093,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u57 (R u27 Z1239 27) 57),(R u100 Z2266 100),Z3325⟩,⟨Z400,(R u78 Z1536 78),Z2435,Z3602⟩,⟨(R u79 Z761 79),(R u100 Z1848 100),(R u37 (R u21 Z2716 21) 37),Z3782⟩,⟨(R Z1038 u116 116),Z2027,(R u121 Z2942 121),(R Z3982 u20 20)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4121,(R u65 Z68 65),(R u65 Z68 65)⟩,(R (R Z1312 u28 28) u58 58),Z2332,Z3403⟩,⟨Z459,(R u32 Z1609 32),Z2483,Z3644⟩,⟨(R u79 (R u78 Z805 78) 79),(R u37 Z1880 37),Z2776,Z3826⟩,⟨Z1076,(R u57 Z2076 57),Z3097,Z4008⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4137 u120 120),(R u65 Z130 65),(R u65 Z130 65)⟩,(R (R (R u27 (R Z1366 u11 11) 27) u28 28) u59 59),(R u78 Z2362 78),Z3449⟩,⟨(R Z509 u76 76),Z1712,(R Z2565 u58 58),Z3710⟩,⟨Z903,(R u37 Z1912 37),Z2830,Z3864⟩,⟨Z1128,Z2152,Z3178,(R Z4027 u20 20)⟩⟩,⟨⟨⟨(R u78 Z288 78),(R Z4153 u127 127),(R u78 Z288 78),(R u78 Z288 78)⟩,(R u85 Z1484 85),Z2387,Z3546⟩,⟨(R u79 Z656 79),Z1785,(R Z2616 u59 59),Z3754⟩,⟨(R u27 Z954 27),(R u37 Z1969 37),(R Z2884 u64 64),Z3886⟩,⟨(R u85 Z1170 85),Z2207,Z3227,(R Z4046 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4098,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u57 (R u27 Z1251 27) 57),(R u37 Z2284 37),Z3333⟩,⟨Z404,(R u78 Z1546 78),(R (R Z2456 u44 44) u64 64),Z3615⟩,⟨(R u79 Z766 79),(R (R u100 Z1865 100) u116 116),(R u101 (R u85 Z2742 85) 101),Z3787⟩,⟨(R u21 Z1044 21),(R u100 Z2042 100),(R u121 Z3027 121),Z3991⟩⟩,⟨⟨⟨Z87,Z4125,Z87,Z87⟩,Z1326,Z2343,Z3417⟩,⟨(R u12 Z473 12),(R (R u32 (R Z1629 u28 28) 32) u64 64),Z2487,Z3661⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 Z1889 101),Z2798,Z3832⟩,⟨(R u21 Z1081 21),(R u121 Z2100 121),(R (R Z3102 u116 116) u122 122),Z4012⟩⟩,⟨⟨⟨(R u12 Z152 12),Z4141,(R u12 Z152 12),(R u12 Z152 12)⟩,(R (R (R Z1443 u76 76) u91 91) u96 96),(R u78 Z2368 78),Z3495⟩,⟨(R (R u12 (R Z586 u11 11) 12) u28 28),(R Z1735 u36 36),(R (R Z2588 u116 116) u122 122),Z3716⟩,⟨Z922,(R u101 Z1934 101),(R (R Z2854 u120 120) u127 127),Z3874⟩,⟨(R u21 Z1133 21),(R Z2166 u122 122),(R Z3183 u58 58),(R Z4031 u20 20)⟩⟩,⟨⟨⟨(R u79 Z331 79),Z4157,(R u79 Z331 79),(R u79 Z331 79)⟩,Z1496,Z2399,Z3564⟩,⟨(R u78 Z706 78),(R u100 Z1797 100),(R Z2642 u116 116),Z3758⟩,⟨Z969,(R u101 Z1986 101),(R u57 Z2925 57),Z3905⟩,⟨(R u32 Z1190 32),Z2220,(R (R Z3234 u59 59) u64 64),Z4081⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4086,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1198,Z2252,(R (R (R Z3315 u96 96) u120 120) u127 127)⟩,⟨⟨(R u79 Z344 79),(R Z4162 u120 120),(R u79 Z344 79),(R u79 Z344 79)⟩,(R u32 Z1511 32),(R u79 Z2412 79),Z3572⟩,⟨(R u78 Z716 78),Z1808,Z2648,Z3763⟩,⟨Z1016,(R u101 Z2000 101),(R u121 Z2935 121),Z3911⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4114,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1288,(R u101 Z2310 101),Z3352⟩,⟨(R u65 Z437 65),(R u32 (R u27 Z1558 27) 32),Z2465,Z3620⟩,⟨(R u79 Z774 79),(R (R u100 Z1870 100) u116 116),Z2765,Z3810⟩,⟨(R u85 Z1061 85),Z2052,(R (R (R (R Z3074 u28 28) u58 58) u59 59) u64 64),Z3998⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4130,(R u65 Z116 65),(R u65 Z116 65)⟩,(R Z1338 u122 122),(R Z2353 u14 14),Z3434⟩,⟨(R u78 Z491 78),(R u37 (R u1 Z1672 1) 37),Z2537,Z3670⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 (R Z1904 u69 69) 101),Z2812,Z3854⟩,⟨(R u85 Z1106 85),Z2135,(R u57 Z3112 57),(R Z4017 u20 20)⟩⟩,⟨⟨⟨Z179,Z4146,Z179,Z179⟩,(R u21 Z1456 21),(R u78 Z2373 78),Z3506⟩,⟨(R (R (R Z639 u5 5) u14 14) u15 15),(R u100 Z1753 100),Z2594,Z3724⟩,⟨Z929,(R u101 Z1939 101),Z2869,Z3879⟩,⟨(R u85 Z1156 85),Z2181,Z3200,Z4039⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4090,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1220,(R u100 Z2260 100),Z3321⟩,⟨⟨Z391,(R Z4166 u127 127),Z391,Z391⟩,(R Z1525 u14 14),(R u79 Z2421 79),Z3578⟩,⟨(R u78 Z720 78),Z1817,(R (R Z2671 u20 20) u36 36),Z3776⟩,⟨Z1026,Z2021,(R u121 Z2939 121),Z3916⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4118,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1305,Z2325,Z3388⟩,⟨(R u65 Z447 65),(R u27 Z1571 27),Z2475,Z3639⟩,⟨(R u12 Z795 12),(R u37 Z1876 37),Z2769,Z3823⟩,⟨(R u85 Z1068 85),(R u57 Z2067 57),Z3084,Z4003⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4134,(R u65 Z127 65),(R u65 Z127 65)⟩,(R (R (R u27 Z1363 27) u28 28) u59 59),Z2358,Z3441⟩,⟨(R u78 Z503 78),(R u101 (R u65 Z1698 65) 101),Z2560,Z3696⟩,⟨Z900,(R u37 Z1908 37),Z2823,Z3861⟩,⟨(R u85 Z1110 85),(R Z2142 u58 58),(R u121 Z3138 121),(R Z4024 u20 20)⟩⟩,⟨⟨⟨(R Z188 u76 76),(R Z4150 u120 120),(R Z188 u76 76),(R Z188 u76 76)⟩,(R u85 Z1478 85),Z2382,Z3522⟩,⟨(R u79 (R u78 Z647 78) 79),Z1763,Z2610,Z3747⟩,⟨Z934,(R u37 Z1959 37),(R Z2880 u64 64),Z3883⟩,⟨(R u85 Z1166 85),(R (R (R Z2195 u11 11) u44 44) u59 59),(R Z3207 u122 122),Z4043⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4095 u120 120),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u57 Z1242 57),Z2276,Z3327⟩,⟨Z401,(R u78 Z1543 78),Z2437,Z3604⟩,⟨(R u79 Z762 79),(R u100 Z1855 100),(R u37 (R u21 Z2719 21) 37),Z3783⟩,⟨(R Z1039 u116 116),Z2031,(R u121 Z2943 121),Z3983⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4122,(R u65 Z69 65),(R u65 Z69 65)⟩,(R (R Z1314 u28 28) u58 58),Z2335,Z3408⟩,⟨(R u12 Z462 12),(R u32 Z1614 32),Z2484,Z3645⟩,⟨(R u79 (R u78 Z807 78) 79),(R u37 Z1882 37),Z2778,Z3827⟩,⟨(R u21 Z1077 21),(R u57 Z2080 57),(R (R Z3099 u116 116) u122 122),(R Z4009 u120 120)⟩⟩,⟨⟨⟨Z139,Z4138,Z139,Z139⟩,(R (R u27 (R Z1367 u11 11) 27) u59 59),(R u78 Z2365 78),Z3488⟩,⟨(R u79 Z551 79),Z1729,(R Z2566 u58 58),Z3712⟩,⟨(R Z904 u20 20),(R u37 Z1913 37),Z2832,Z3866⟩,⟨Z1129,Z2156,(R (R Z3179 u58 58) u64 64),(R Z4028 u20 20)⟩⟩,⟨⟨⟨(R u78 Z291 78),(R Z4154 u120 120),(R u78 Z291 78),(R u78 Z291 78)⟩,(R u85 Z1487 85),Z2388,Z3550⟩,⟨(R u78 Z702 78),(R Z1787 u36 36),(R Z2618 u59 59),Z3755⟩,⟨(R u27 Z956 27),(R u37 Z1970 37),(R Z2885 u64 64),Z3899⟩,⟨(R u85 Z1171 85),Z2217,Z3231,Z4047⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4099,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u121 Z1268 121),(R u37 Z2287 37),Z3337⟩,⟨Z405,(R Z1548 u96 96),(R (R Z2458 u44 44) u64 64),Z3616⟩,⟨(R u79 Z767 79),(R u100 Z1866 100),(R u101 (R u85 Z2745 85) 101),Z3789⟩,⟨(R u21 Z1046 21),(R u100 Z2044 100),(R u121 Z3028 121),Z3992⟩⟩,⟨⟨⟨Z88,Z4126,Z88,Z88⟩,Z1328,Z2346,Z3418⟩,⟨(R u12 Z474 12),(R (R u32 (R Z1631 u28 28) 32) u64 64),Z2488,Z3663⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 Z1890 101),(R Z2802 u120 120),Z3833⟩,⟨(R u21 Z1083 21),(R u121 Z2102 121),(R (R Z3104 u116 116) u122 122),Z4013⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z4142,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,(R (R (R Z1445 u76 76) u91 91) u96 96),Z2369,Z3496⟩,⟨(R (R (R u12 (R Z588 u11 11) 12) u28 28) u44 44),(R u100 Z1749 100),(R (R Z2589 u116 116) u122 122),Z3718⟩,⟨Z923,(R u101 Z1935 101),(R (R Z2856 u120 120) u127 127),Z3875⟩,⟨(R u21 Z1140 21),(R Z2167 u122 122),(R (R Z3184 u58 58) u64 64),(R Z4032 u20 20)⟩⟩,⟨⟨⟨Z333,Z4158,Z333,Z333⟩,Z1500,(R Z2404 u15 15),Z3566⟩,⟨(R u78 Z708 78),(R u100 Z1798 100),(R Z2643 u116 116),Z3759⟩,⟨Z972,(R u101 Z1987 101),(R u57 Z2926 57),Z3907⟩,⟨(R u32 Z1191 32),Z2221,(R (R Z3236 u59 59) u64 64),Z4082⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
