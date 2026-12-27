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
private def s2714592 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 12080513076) (lf 57349) (lf 57349)) (lf 8707709976289488437388) (lf 990910679573217428) (lf 141304224653533)) (node (node (lf 11610988677) (lf 16643981424) (lf 11610988677) (lf 11610988677)) (lf 12416614568) (lf 139103322218701) (lf 3326235)) (node (lf 155037179789339) (lf 15369543813) (lf 1062975421309026468) (lf 3359063)) (node (lf 125906229469349) (lf 15906480325) (lf 62129856946225) (lf 3441021))) (node (node (node (lf 2483101701) (lf 1925315) (lf 2483101701) (lf 2483101701)) (lf 16040452239) (lf 8191327264458147414166) (lf 1153056760510791870)) (node (lf 82209907429036952849072136) (lf 8389107771) (lf 123710025162959) (lf 3178801)) (node (lf 14832607381) (lf 118211393151111) (lf 1071983720075411622) (lf 3375457)) (node (lf 127005338427527) (lf 16040714439) (lf 1666398938913718322) (lf 15771762704))) (node (node (node (lf 2617319431) (lf 123159664394326) (lf 2617319431) (lf 2617319431)) (lf 434227) (lf 1794139) (lf 3416479)) (node (lf 10403094675) (lf 516155) (lf 53332689952801) (lf 3375425)) (node (lf 14966841487) (lf 118761216065672) (lf 1925347) (lf 3506535)) (node (lf 385069) (lf 14027448465) (lf 2023639) (lf 15033720928))) (node (node (node (lf 1140924423) (lf 15301697636) (lf 1140924423) (lf 1140924423)) (lf 1387141674136010772) (lf 53332555767885) (lf 3457297)) (node (lf 10182981059645083369476) (lf 680003) (lf 15504023779) (lf 3162443)) (node (lf 303139) (lf 1794243) (lf 130307497500845) (lf 3391859)) (node (lf 3288703013) (lf 14698602707) (lf 8389615707) (lf 15302197348)))) (node (node (node (node (lf 9518817198302440767492) (lf 14228676692) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 7449485359) (lf 1761367) (lf 1153060609606910140)) (node (lf 43431850270727) (lf 4094124083) (lf 14832804045) (lf 3326245)) (node (lf 14698111123) (lf 1630279) (lf 57731273252903) (lf 3490135)) (node (lf 125906229436549) (lf 8707854109071898083468) (lf 62129454063665) (lf 3383707))) (node (node (node (lf 4630814725) (lf 16644595832) (lf 4630814725) (lf 4630814725)) (lf 7583703087) (lf 9076798001593970114710) (lf 17249018081)) (node (lf 114910844559501) (lf 8389107757) (lf 15101321423) (lf 3424565)) (node (lf 990895282853200020) (lf 14027382981) (lf 62129454243941) (lf 3490145)) (node (lf 101716168335525) (lf 8781650092566125265038) (lf 2023603) (lf 1376291))) (node (node (node (lf 4765048839) (lf 15772336214) (lf 4765048839) (lf 4765048839)) (lf 417811) (lf 6376087635) (lf 3547567)) (node (lf 12013723795) (lf 4228358193) (lf 1585320401323032608) (lf 3506497)) (node (lf 999903581619568782) (lf 876621) (lf 62129722662989) (lf 3309933)) (node (lf 876603) (lf 123709085556881) (lf 25233924200) (lf 1925283))) (node (node (node (lf 9731907719) (lf 138553766936676) (lf 9731907719) (lf 9731907719)) (lf 101716973625493) (lf 12839366271999406669900) (lf 3490067)) (node (lf 12147925125) (lf 1728707) (lf 59930430971941) (lf 3293515)) (node (lf 1351843) (lf 6241787981) (lf 1957999) (lf 3424633)) (node (lf 3020201997) (lf 1744981) (lf 16980599003) (lf 1376368)))) (node (node (node (node (lf 1597573) (lf 15033983072) (lf 1597573) (lf 1597573)) (lf 7449600047) (lf 188022327492678) (lf 17249034479)) (node (lf 11745239183) (lf 12819341499) (lf 1826911) (lf 3309863)) (node (lf 10805797005) (lf 12027736546106338197510) (lf 13208364209916567371814) (lf 3277149)) (node (lf 1368103) (lf 7449747535) (lf 13577312605488242360368) (lf 9664225296))) (node (node (node (lf 13221568645) (lf 123159530176596) (lf 13221568645) (lf 13221568645)) (lf 62125695672337) (lf 15101272279) (lf 3187075)) (node (lf 7674638256168252850316) (lf 139100906021045) (lf 1827035) (lf 3359031)) (node (lf 12819112091) (lf 14564253833) (lf 1621361844068098150) (lf 3391845)) (node (lf 101716168319113) (lf 62127843434513) (lf 1859795) (lf 548899))) (node (node (node (lf 11208302727) (lf 125359358771296) (lf 11208302727) (lf 11208302727)) (lf 837768498751226002) (lf 16846135515) (lf 3211529)) (node (lf 1220629) (lf 175926021685296) (lf 9445746397716005191888) (lf 3227973)) (node (lf 270353) (lf 745539) (lf 62129722466349) (lf 3285391)) (node (lf 1925293) (lf 5839167571) (lf 141303956299961) (lf 16912449571))) (node (node (node (lf 11342520453) (lf 136354877866086) (lf 11342520453) (lf 11342520453)) (lf 846776247694688404) (lf 139103322218715) (lf 3375385)) (node (lf 14429642899) (lf 55531042021381) (lf 13134568226422340206628) (lf 3293521)) (node (lf 1351717) (lf 5167947789) (lf 13503521126143666798638) (lf 3539321)) (node (lf 12685025453) (lf 1531274456545771540) (lf 16846119099) (lf 13087703092)))) (node (node (node (node (lf 1597587) (lf 15436636262) (lf 1597587) (lf 1597587)) (lf 16040468655) (lf 122610110881991) (lf 1153058960071049438)) (node (lf 1187857) (lf 12550824091) (lf 1576312102422495310) (lf 3244331)) (node (lf 12684845197) (lf 15503909063) (lf 131407143297191) (lf 3277151)) (node (lf 10847144907794593103878) (lf 14027448519) (lf 1007667) (lf 123154966773776))) (node (node (node (lf 13221666949) (lf 15772319828) (lf 13221666949) (lf 13221666949)) (lf 97318390276241) (lf 136904298930389) (lf 3260675)) (node (lf 3422724115) (lf 16980091061) (lf 1827023) (lf 3506487)) (node (lf 12819062927) (lf 118761216065732) (lf 876643) (lf 3539301)) (node (lf 792726454291169416) (lf 62128917192721) (lf 2040055) (lf 14228414548))) (node (node (node (lf 13355901063) (lf 15033303136) (lf 13355901063) (lf 13355901063)) (lf 33538661720085) (lf 1810525) (lf 3326217)) (node (lf 3556941829) (lf 175925887369248) (lf 9445746397715736690848) (lf 3227975)) (node (lf 1319057) (lf 1679555) (lf 110016824881924623630434348) (lf 3457393)) (node (lf 1532067) (lf 5839151123) (lf 1153058410315055288) (lf 1597608))) (node (node (node (lf 9731940485) (lf 16643981419) (lf 9731940485) (lf 9731940485)) (lf 20804157478) (lf 16980353243) (lf 3490073)) (node (lf 18790744084) (lf 15369609413) (lf 130307497435301) (lf 3424597)) (node (lf 10773348923200854310916) (lf 14832771277) (lf 131407143362735) (lf 3309947)) (node (lf 15906218149) (lf 117112149942421) (lf 1711436586065690716) (lf 125356405981236))))) (node (node (node (node (node (lf 155653) (lf 136351522422836) (lf 155653) (lf 155653)) (lf 1433647) (lf 972894631594852500) (lf 141304224653501)) (node (node (lf 13758472325) (lf 16912449648) (lf 13758472325) (lf 13758472325)) (lf 16644513972) (lf 15101305037) (lf 3178789)) (node (lf 1269907) (lf 125907840311429) (lf 129757741613220) (lf 3408215)) (node (lf 125905424130181) (lf 13758931085) (lf 62129856716849) (lf 3473789))) (node (node (node (lf 4630585349) (lf 917571) (lf 4630585349) (lf 4630585349)) (lf 8781505959783715618958) (lf 9076798002144061571222) (lf 1126035162746568894)) (node (lf 82209907429036952849055752) (lf 68723570860085) (lf 15101321431) (lf 3211569)) (node (lf 14832607373) (lf 127007486173319) (lf 1108012517094375590) (lf 3408225)) (node (lf 783718705347707014) (lf 13893165199) (lf 2056439) (lf 9664593936))) (node (node (node (lf 4764803079) (lf 125358687682646) (lf 4764803079) (lf 4764803079)) (lf 3959857203) (lf 6376104027) (lf 3449251)) (node (lf 12013707411) (lf 516143) (lf 1585320401457348688) (lf 3408193)) (node (lf 855771900466610318) (lf 118761216049288) (lf 2056427) (lf 3539303)) (node (lf 483373) (lf 123709085573265) (lf 16577781975) (lf 15302156388))) (node (node (node (lf 1140924421) (lf 15772450916) (lf 1140924421) (lf 1140924421)) (lf 101716973740181) (lf 68725987057749) (lf 3522833)) (node (lf 12147925139) (lf 811075) (lf 8634112179769926238370) (lf 3195211)) (node (lf 319523) (lf 1053962173398220994) (lf 139104127393965) (lf 3252619)) (node (lf 4094042157) (lf 14430134419) (lf 8389615675) (lf 15436415078)))) (node (node (node (node (lf 1106053) (lf 14362001475) (lf 1106053) (lf 1106053)) (lf 4228243495) (lf 52232641470535) (lf 1153060609606779068)) (node (lf 1216014783430647814) (lf 8254890043) (lf 16980353237) (lf 3162407)) (node (lf 14698373275) (lf 56630687948871) (lf 56631493189671) (lf 3539287)) (node (lf 6641602578041397330052) (lf 1695823) (lf 13577312605488510992464) (lf 10939924496))) (node (node (node (lf 9463472261) (lf 16912449603) (lf 9463472261) (lf 9463472261)) (lf 62125695688721) (lf 123709622509781) (lf 141304224751841)) (node (lf 6493974569610265067656) (lf 68723570810925) (lf 1843423) (lf 3473717)) (node (lf 990895282853200012) (lf 14564253893) (lf 66527500755045) (lf 3514795)) (node (lf 101716705222823) (lf 1712209) (lf 2056419) (lf 1376419))) (node (node (node (lf 9666409167489381498887) (lf 14362214486) (lf 9666409167489381498887) (lf 9666409167489381498887)) (lf 12550840499) (lf 8255168603) (lf 3383707)) (node (lf 12013756563) (lf 4228358177) (lf 123710025212121) (lf 3522881)) (node (lf 999903581619536014) (lf 647235) (lf 62129722662957) (lf 3342701)) (node (lf 10994736881380318609442) (lf 15101206673) (lf 3080313) (lf 1335408))) (node (node (node (lf 11342520455) (lf 15435915366) (lf 11342520455) (lf 11342520455)) (lf 846777897163571364) (lf 12839492374438441861196) (lf 3227925)) (node (lf 14295408773) (lf 1859779) (lf 57731139018789) (lf 3342667)) (node (lf 1368227) (lf 7315529805) (lf 62129856897103) (lf 3449251)) (node (lf 7315234853) (lf 46734814781461) (lf 16980598971) (lf 16644374648)))) (node (node (node (node (lf 1335431) (lf 15301640259) (lf 1335431) (lf 1335431)) (lf 11879702695) (lf 188022797295686) (lf 17249001711)) (node (lf 13892722831) (lf 12685107379) (lf 53332690034775) (lf 3326247)) (node (lf 10403094669) (lf 14430101703) (lf 13208337187768711561254) (lf 3342685)) (node (lf 3154436103) (lf 6375989319) (lf 13577312604388730732592) (lf 13087408144))) (node (node (node (lf 11074117765) (lf 125358553464916) (lf 11074117765) (lf 11074117765)) (lf 7583703057) (lf 136904298930391) (lf 3195139)) (node (lf 7674638256168252850312) (lf 16980091067) (lf 14967038159) (lf 3408183)) (node (lf 14966595739) (lf 14027366537) (lf 1925227) (lf 3424613)) (node (lf 101716705222793) (lf 62128917192781) (lf 1859763) (lf 1335363))) (node (node (node (lf 13355786375) (lf 126458870415456) (lf 13355786375) (lf 13355786375)) (lf 1482805) (lf 14832853147) (lf 3227913)) (node (lf 3556941843) (lf 175926021685280) (lf 8302034753247350751392) (lf 3293509)) (node (lf 6509830161) (lf 876635) (lf 68726792429645) (lf 3342703)) (node (lf 1433763) (lf 6107603027) (lf 141303956054201) (lf 16912769148))) (node (node (node (lf 11342585993) (lf 138553901154406) (lf 11342585993) (lf 11342585993)) (lf 846777897163456660) (lf 15101305051) (lf 3408153)) (node (lf 14429642887) (lf 11953868503918561476612) (lf 13134550210374361710628) (lf 3342673)) (node (lf 55528894341157) (lf 7315628109) (lf 13503516619794991923246) (lf 3187075)) (node (lf 15906250925) (lf 1531270608053633044) (lf 2072701) (lf 116560312827956)))) (node (node (node (node (lf 873787397950718084) (lf 876611) (lf 873787397950718084) (lf 873787397950718084)) (lf 12819226791) (lf 122609976631447) (lf 1153058960071049406)) (node (lf 44533509398537) (lf 9224227824150620029082) (lf 123710025195735) (lf 3260715)) (node (lf 14832328845) (lf 14430036103) (lf 135805189808295) (lf 3293535)) (node (lf 96218610196615) (lf 14966989007) (lf 811091) (lf 125353990062096))) (node (node (node (lf 13221798021) (lf 14227996756) (lf 13221798021) (lf 13221798021)) (lf 97318457409704) (lf 16711885013) (lf 3293443)) (node (lf 5570207763) (lf 16980091053) (lf 1843297) (lf 3522871)) (node (lf 12819030159) (lf 972891882010476680) (lf 1007723) (lf 3359079)) (node (lf 828755251310133384) (lf 12396644407632502292496) (lf 16712130791) (lf 14362001443))) (node (node (node (lf 13356032135) (lf 136354475212896) (lf 13356032135) (lf 13356032135)) (lf 1387141674136125476) (lf 53332555817045) (lf 3293453)) (node (lf 5704425477) (lf 1597507) (lf 9445746396616225063072) (lf 3260743)) (node (lf 1843361) (lf 1794253) (lf 110016824868412175078228012) (lf 3482023)) (node (lf 1925307) (lf 14430150867) (lf 136905708208312) (lf 14228455508))) (node (node (node (lf 95117487743109) (lf 16644923512) (lf 95117487743109) (lf 95117487743109)) (lf 20804255782) (lf 123709890928845) (lf 3522841)) (node (lf 18790645768) (lf 13758931077) (lf 129757741859012) (lf 3473749)) (node (lf 99517413531813) (lf 15906513101) (lf 16040714415) (lf 3375485)) (node (lf 12684992653) (lf 121510599237781) (lf 1711436586065690684) (lf 126455917625396))))) (node (node (node (node (node (lf 155655) (lf 138550545711156) (lf 155655) (lf 155655)) (lf 3288719399) (lf 990909030104334484) (lf 139104127525053)) (node (node (lf 13758734477) (lf 138555109113976) (lf 13758734477) (lf 13758734477)) (lf 16644513960) (lf 16980386013) (lf 3227941)) (node (lf 1532059) (lf 125908377182341) (lf 1892455) (lf 3424599)) (node (lf 99517413499013) (lf 15906611405) (lf 62129722695761) (lf 3506557))) (node (node (node (lf 2483200005) (lf 1597552) (lf 2483200005) (lf 2483200005)) (lf 1450033) (lf 9076770979996205891734) (lf 17249050873)) (node (lf 114908697059469) (lf 4094074925) (lf 15101321431) (lf 3375413)) (node (lf 846764701211852940) (lf 127008023044231) (lf 1108016365720617126) (lf 3440993)) (node (lf 1035923583015338118) (lf 16040845519) (lf 2023651) (lf 136349106503696))) (node (node (node (lf 2617368583) (lf 126458199326806) (lf 2617368583) (lf 2617368583)) (lf 3557187603) (lf 6241869907) (lf 3482023)) (node (lf 14161191059) (lf 1564859) (lf 1585320401457348640) (lf 3440961)) (node (lf 999887088542466190) (lf 647245) (lf 1941613) (lf 3211625)) (node (lf 876589) (lf 15101206733) (lf 2039929) (lf 15436374118))) (node (node (node (lf 1188959098322862084) (lf 15301738596) (lf 1188959098322862084) (lf 1188959098322862084)) (lf 99517816152213) (lf 68725987057741) (lf 3358995)) (node (lf 14295408787) (lf 1614019) (lf 1876069) (lf 3244363)) (node (lf 417827) (lf 1679437) (lf 1067481769849749676) (lf 3375481)) (node (lf 7315267629) (lf 14698569875) (lf 13946297033705294348346) (lf 1376363)))) (node (node (node (node (lf 1204357) (lf 14362894422) (lf 1204357) (lf 1204357)) (lf 7449468967) (lf 1540282755446358086) (lf 1139548160517701820)) (node (lf 9731956871) (lf 4228341787) (lf 16980353229) (lf 3211559)) (node (lf 14698111123) (lf 56630687883271) (lf 61029808136231) (lf 3178845)) (node (lf 8412490009117514285188) (lf 5436465223) (lf 13577312605488510992432) (lf 11275468816))) (node (node (node (lf 10000343173) (lf 16913031292) (lf 10000343173) (lf 10000343173)) (lf 3288702993) (lf 14564384981) (lf 141304157634784)) (node (lf 7674566190327676371080) (lf 11658900734477227950124) (lf 14967070935) (lf 3506485)) (node (lf 990895282450497676) (lf 13356277897) (lf 66528037642343) (lf 3539297)) (node (lf 101716168335497) (lf 62128917192783) (lf 2056403) (lf 12080021539))) (node (node (node (lf 9597689991) (lf 136353804124246) (lf 9597689991) (lf 9597689991)) (lf 12148170899) (lf 14967087323) (lf 3457287)) (node (lf 14161240211) (lf 4228259873) (lf 141302345474265) (lf 3547567)) (node (lf 999903581216882830) (lf 745551) (lf 68727060930637) (lf 3211631)) (node (lf 1433773) (lf 1008921229322190992) (lf 25233924200) (lf 16643981347))) (node (node (node (lf 92918464454789) (lf 15772467302) (lf 92918464454789) (lf 92918464454789)) (lf 846777897163571348) (lf 12839492372788973043788) (lf 3277077)) (node (lf 14295670933) (lf 1613893) (lf 59930162274341) (lf 3178833)) (node (lf 1466531) (lf 6241755205) (lf 62129856897071) (lf 3473785)) (node (lf 7315365933) (lf 51132995510293) (lf 2056411) (lf 16912810108)))) (node (node (node (node (lf 1597575) (lf 15302418532) (lf 1597575) (lf 1597575)) (lf 12819243183) (lf 1540282755446358086) (lf 17248936159)) (node (lf 11745222791) (lf 12685107355) (lf 53332690001999) (lf 3162411)) (node (lf 12684845205) (lf 15503843527) (lf 13208364209366475784230) (lf 3162463)) (node (lf 6912598055) (lf 7449731143) (lf 1007715) (lf 116557896908816))) (node (node (node (lf 13221601413) (lf 126458065109076) (lf 13221601413) (lf 13221601413)) (lf 11216124826914795126800) (lf 16711885015) (lf 3227907)) (node (lf 7674638256168252833928) (lf 12685058221) (lf 14967038159) (lf 3424567)) (node (lf 12819112087) (lf 14564237449) (lf 893035) (lf 3457381)) (node (lf 6789194545579406164104) (lf 53331750395921) (lf 1728691) (lf 1597603))) (node (node (node (lf 10134610055) (lf 15033262176) (lf 10134610055) (lf 10134610055)) (lf 33538661834773) (lf 16846151899) (lf 3260681)) (node (lf 5704425491) (lf 1441185969645944864) (lf 9445746397716005191840) (lf 3342661)) (node (lf 794657) (lf 12175328519692063703106) (lf 68726792429613) (lf 3375473)) (node (lf 1532079) (lf 5704933395) (lf 140754200477912) (lf 12080971828))) (node (node (node (lf 756683911430455428) (lf 917611) (lf 756683911430455428) (lf 756683911430455428)) (lf 170428463464486) (lf 139103053766869) (lf 3424537)) (node (lf 117657878806662) (lf 11953940561512599404548) (lf 13134568224772871192612) (lf 3375445)) (node (lf 55528894275589) (lf 6241755149) (lf 16040911055) (lf 3219847)) (node (lf 12684992677) (lf 1531274456545656852) (lf 68727732019261) (lf 117659824472116)))) (node (node (node (node (lf 1089541) (lf 1925187) (lf 1089541) (lf 1089541)) (lf 16040452263) (lf 118211661586583) (lf 1153058960070918334)) (node (lf 82208726765350394861289480) (lf 1548349) (lf 15101321435) (lf 3309867)) (node (lf 12684894357) (lf 15503777927) (lf 1108016365720846534) (lf 3318163)) (node (lf 127005338443943) (lf 16040730831) (lf 811059) (lf 126453501706256))) (node (node (node (lf 7231862348606289805445) (lf 136353669906516) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 97318457409680) (lf 16711950553) (lf 3326211)) (node (lf 10109185075051814354963) (lf 1135011022429913260) (lf 53332690051153) (lf 3277117)) (node (lf 14966513807) (lf 114362498449544) (lf 1941739) (lf 3408231)) (node (lf 828759099802173576) (lf 12396716465226540220432) (lf 16712130775) (lf 14362632278))) (node (node (node (lf 7305658333200028598407) (lf 138553498501216) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1387141674136125460) (lf 68725987057755) (lf 3293455)) (node (lf 5704687637) (lf 565315) (lf 1859683) (lf 3293511)) (node (lf 15100813457) (lf 1695939) (lf 139104127590605) (lf 3539313)) (node (lf 1053944579064430754) (lf 14698586323) (lf 140754200232120) (lf 14362673238))) (node (node (node (lf 11611021453) (lf 16912449643) (lf 11611021453) (lf 11611021453)) (lf 170428463464486) (lf 139103322218709) (lf 3162395)) (node (lf 18790744072) (lf 15369674949) (lf 129757741858980) (lf 3490133)) (node (lf 125905692598437) (lf 14027432077) (lf 1076488969238724782) (lf 3391869)) (node (lf 15906349229) (lf 121510330671253) (lf 1711436586065559612) (lf 12080472116))))) (node (node (node (node (node (lf 548883) (lf 14227767363) (lf 548883) (lf 548883)) (lf 4228259887) (lf 990910679573102740) (lf 1153060609606910172)) (node (lf 918828891648401540) (lf 4228358203) (lf 139103053717709) (lf 3309861)) (node (lf 1794203) (lf 8412670172895966150788) (lf 61029942616103) (lf 3473751)) (node (lf 125906229502117) (lf 15906480269) (lf 62129722499121) (lf 3539325))) (node (node (node (lf 4630683653) (lf 16643981379) (lf 4630683653) (lf 4630683653)) (lf 3288719377) (lf 9076798002144061472918) (lf 17249050849)) (node (lf 114908697043081) (lf 8389107765) (lf 15101321423) (lf 3391797)) (node (lf 990879889287708812) (lf 8486466157489704943750) (lf 9076870067985174806694) (lf 3473761)) (node (lf 97318121824421) (lf 16040714383) (lf 2023635) (lf 138548129792016))) (node (node (node (lf 4764852231) (lf 14362173526) (lf 4764852231) (lf 4764852231)) (lf 483379) (lf 8255152219) (lf 3514795)) (node (lf 10403111059) (lf 1564847) (lf 1585320401457250336) (lf 3473729)) (node (lf 999903581619568790) (lf 745549) (lf 68727060930661) (lf 3178861)) (node (lf 876591) (lf 14027432081) (lf 25233924200) (lf 1335403))) (node (node (node (lf 92918464454791) (lf 136354743648356) (lf 92918464454791) (lf 92918464454791)) (lf 103916265447573) (lf 68725718556749) (lf 3391763)) (node (lf 117110136283283) (lf 1630403) (lf 59930430971973) (lf 3260747)) (node (lf 811043) (lf 5436448837) (lf 1135037413930401964) (lf 3408249)) (node (lf 4094009381) (lf 8043744303020015894674) (lf 2072827) (lf 1925288)))) (node (node (node (node (lf 1335429) (lf 15033172035) (lf 1335429) (lf 1335429)) (lf 4228243471) (lf 188022797295698) (lf 1153060608667254972)) (node (lf 113809185431687) (lf 8254906427) (lf 9298167940976811344076) (lf 3227943)) (node (lf 10805797013) (lf 12027664488512300269574) (lf 13208364209916567371846) (lf 3244381)) (node (lf 8412526040113556504708) (lf 6376005711) (lf 13577312605488510795824) (lf 98965710602256))) (node (node (node (lf 11074084997) (lf 117661971955796) (lf 11074084997) (lf 11074084997)) (lf 7583703085) (lf 136903762043093) (lf 3162371)) (node (lf 7674638247921714299016) (lf 12685107381) (lf 14967070935) (lf 3522869)) (node (lf 990895282853150860) (lf 14564335815) (lf 66528037642341) (lf 3375461)) (node (lf 101716705222821) (lf 53331750412305) (lf 2056371) (lf 12080930868))) (node (node (node (lf 10134560903) (lf 138552827412566) (lf 10134560903) (lf 10134560903)) (lf 12550824083) (lf 14832853203) (lf 3178761)) (node (lf 7748434236364146507923) (lf 4094042145) (lf 141302345474257) (lf 3178821)) (node (lf 1318945) (lf 876623) (lf 68727060930605) (lf 3260783)) (node (lf 1417379) (lf 1728595) (lf 25233924200) (lf 16644333688))) (node (node (node (lf 9731907717) (lf 15435956326) (lf 9731907717) (lf 9731907717)) (lf 828761849185206420) (lf 123709890978005) (lf 3326229)) (node (lf 117110136283269) (lf 55531042086981) (lf 13134568226422340206660) (lf 3211601)) (node (lf 1859747) (lf 7315497029) (lf 62129856700463) (lf 3506553)) (node (lf 11879686309) (lf 1531274456545771588) (lf 2056379) (lf 12080144436)))) (node (node (node (node (lf 1335443) (lf 15435874371) (lf 1335443) (lf 1335443)) (lf 11879702671) (lf 119311441748119) (lf 17248936127)) (node (lf 13892968591) (lf 16845873339) (lf 1576312652513886286) (lf 3195179)) (node (lf 14832328853) (lf 13893165191) (lf 127008828350631) (lf 3211615)) (node (lf 6912532487) (lf 7449862223) (lf 1007699) (lf 117657408552976))) (node (node (node (lf 11074183301) (lf 14227955796) (lf 11074183301) (lf 11074183301)) (lf 97318524493969) (lf 15101272277) (lf 3252619)) (node (lf 1204243) (lf 139100905971885) (lf 1827031) (lf 3473719)) (node (lf 12819062935) (lf 14564335753) (lf 909419) (lf 3506533)) (node (lf 828759099802173604) (lf 62127843418129) (lf 1126035161941164210) (lf 14227767331))) (node (node (node (lf 11208417415) (lf 15772418144) (lf 11208417415) (lf 11208417415)) (lf 29140480991253) (lf 9224371956933029675162) (lf 3293449)) (node (lf 46732801122323) (lf 175926021586976) (lf 9445746397716005126304) (lf 3211591)) (node (lf 6509830161) (lf 1695949) (lf 110016382146554406048989228) (lf 3408241)) (node (lf 1925295) (lf 6107619411) (lf 140754200477880) (lf 1376323))) (node (node (node (lf 1207006484530044932) (lf 1925232) (lf 1207006484530044932) (lf 1207006484530044932)) (lf 20804255794) (lf 14832853205) (lf 3473689)) (node (lf 153933775536136) (lf 14295867589) (lf 13134568226422339960868) (lf 3391829)) (node (lf 10773132750418740527108) (lf 14027432133) (lf 16040911023) (lf 3277179)) (node (lf 11611185293) (lf 121510330785989) (lf 68726792364093) (lf 123157382692916)))) (node (node (node (node (lf 1409359877) (lf 1597547) (lf 1409359877) (lf 1409359877)) (lf 16040583343) (lf 9076798002144061571270) (lf 1153058959534047422)) (node (lf 82209907429036952849072140) (lf 4094124085) (lf 15101321435) (lf 3326251)) (node (lf 12684796045) (lf 127008023109831) (lf 1108016365720846502) (lf 3342687)) (node (lf 127004935774343) (lf 14966972615) (lf 679987) (lf 9664552976))) (node (node (node (lf 1105927) (lf 138552693194836) (lf 1105927) (lf 1105927)) (lf 1466419) (lf 1117015867454570708) (lf 3350935)) (node (lf 10134659219) (lf 1564735) (lf 53332690051105) (lf 3350935)) (node (lf 14966841495) (lf 118760544960648) (lf 1958123) (lf 3457383)) (node (lf 828759099802157192) (lf 15101206735) (lf 2023655) (lf 15033172003))) (node (node (node (lf 1122313) (lf 126459138850916) (lf 1122313) (lf 1122313)) (lf 1387137825643986964) (lf 68725718605909) (lf 3326223)) (node (lf 46732801122309) (lf 581699) (lf 6913040483) (lf 3342663)) (node (lf 15100813457) (lf 1794255) (lf 139104127590573) (lf 3359091)) (node (lf 1417261) (lf 14295916691) (lf 2056315) (lf 15033761888))) (node (node (node (lf 13758505101) (lf 16913358972) (lf 13758505101) (lf 13758505101)) (lf 136901614280873) (lf 15101305045) (lf 3293467)) (node (lf 153933775536136) (lf 14295801989) (lf 125909249589412) (lf 3539285)) (node (lf 99517145063557) (lf 14832738501) (lf 62129856946257) (lf 3416479)) (node (lf 15906218125) (lf 990910679573217476) (lf 1711436585126035516) (lf 15772057652))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x10322f2c53b0bc9 0x1832443c30b092a 0x222e14e88898916 0x223633a876b0e49) (w 0x3a40c282b504e5 0x3a40bf8272911f 0x224e1e8840e9123 0x7d60fa81f70249)) (q (w 0x22562fc859707dd 0x1d5c44bc77f0e61 0x192c38084129133 0x227607e889b8ce2) (w 0x9721c1c383010d 0x107a44fc24101ba 0x228e2e088a18966 0x1ac2452c7890e01))) (q (q (w 0x22a633888a78f12 0x22ae12080f904ee 0x1dfc3be48ad81ba 0x17e4458c723115f) (w 0x16cc28f48b3898a 0x16b430c48b58b52 0x229433848b78b4e 0x22ee2cc82769173)) (q (w 0x22f6254849f06c5 0x6a45fc59f081d 0xffc200803901ca 0x230e2d684009183) (w 0x90413b48c58c0e 0x23262f38606918f 0x108a465c3d107e1 0x6c413648cd8b82)))) (q (q (q (w 0x38c09248cf84e2 0x169c21348d18206 0x128418984218842 0x235617f840291a7) (w 0x22bc3ab48d781de 0x236e31288c891b3 0x143a46ec27f0bb5 0x10ec3f948df89be)) (q (w 0x1e2437a48e19006 0x1d7c2d048e38e02 0x1dfc361475f8c96 0x239e3ba86e291cb) (w 0x1c82474c5e70c15 0x238c1f948eb8f12 0x23be31285dc91db 0x16ec478c6250ba9))) (q (q (w 0x23ce429885d10b6 0x177247ac76b0d51 0x14b42c848f784fe 0x191c39484c691f3) (w 0x1d6c38348fb8d92 0x229c35248fd8e7e 0x24063bf86f691ff 0x1a9c12f49038e46)) (q (w 0x1da42e549058c82 0x242639289078c86 0x1322485c8eb0e01 0x243637b86410e46) (w 0x1ca2487c3190a45 0x244636487298e56 0x1092489c8e50d4d 0x1dac37c49158632))))) (q (q (q (q (w 0x246617b83fe922f 0x190448dc7670b95 0xfcc48fc6f7123b 0x1822491c3d11243) (w 0x23ec16c49258bce 0x12dc18d8426924f 0x218c0ee44278b82 0x24a60b4817b0302)) (q (w 0x1b02495c31b0841 0x189c474492d8f12 0x24c648386c4925f 0x1e243bd493385ae) (w 0x24de45386c0926b 0x1a9a49cc2d704ea 0x90412f891d923a 0x24f617b84069277))) (q (q (w 0x97a49fc3870c19 0x1c7437449418482 0x250e0e583550d3a 0x6a4a2c24d04d9) (w 0x18fc34f49478636 0x1dfc3b3469f8396 0xf6c20049498d4e 0x253615c860a9297)) (q (w 0xd8a4a7c48b0801 0xd024a8c4770912 0x1a9a4a9c33f06ee 0x20a400d49558efe) (w 0x1cac35648298f9e 0x1bea4acc6fd12af 0x101a4adc7350eb6 0x257617b848901ca)))) (q (q (q (w 0x10124afc91305b1 0xbf44b0c2710b6a 0x1cac37e49638302 0x25664ac83f292cb) (w 0x259e2dc86250bad 0x251a4b4c27f0bad 0x5ac0dd494785ce 0x1dac3b4496b82d2)) (q (w 0x17244b7c6c512db 0x1d9a4b9c2d712e3 0x1e2439d49759202 0x25e62f4845692ef) (w 0xfca4bdc47906c5 0x1a740e5497d8b3e 0x25fe2dc85d88d3b 0x1db24c0c19f0379))) (q (q (w 0x19163ac85c90c8a 0x115a4c1c4851299 0x171a084c3e50212 0xb4a4c2c3f312ea) (w 0x1ac413c4987926e 0x97435289898c96 0x23d647a87809317 0x2544460498d84ba)) (q (w 0x263e3b5878092a3 0x16da4c8c5470bfd 0x3ac203499388a2 0xd8c00d848905ee) (w 0x26564a883dd07be 0xd8c4cbc4891279 0x244c12e499987ba 0x26762a3884a9337)))))) (q (q (q (q (q (w 0x267e1d5805f0685 0x1df24d0c4fd1065 0x17fc16988e591ca 0x26961c085669347) (w 0x16da4d3c2fd09fd 0x3b44cc49a98be2 0x254621d816b12a2 0xc544ccc43b1329)) (q (w 0x26ae02d816b05ce 0x108c01c80bf0035 0x114422a83ff0802 0x1dac382445187b6) (w 0x1c162f3861888ab 0x18d235ac76b0d69 0x2434c89ad8ec6 0x13fc0fc8566935f))) (q (q (w 0xadc0ee49b189f6 0x26ce22c8404856f 0x1b92158c2b1056d 0xade1aa8009135a) (w 0x1ac24d6c8b10bf9 0x90412d48eb91d6 0x26de3b186e4936b 0x115a4dcc59509e1)) (q (w 0x13ea4ddc10708f2 0x157427e49bd8aba 0x93c2f585b6937f 0x270e12082749383) (w 0xace15982bb03b9 0x18f215dc48d12f5 0x7cc4d2463d8c7e 0x60427e81bf09fe)))) (q (q (q (w 0x166c277463f84fe 0x190437b873107de 0x25ee39587088e63 0x38c4a249a58d72) (w 0x2716448801b128b 0x17ac1b1856303b9 0xacc307860b0bd2 0x22c426442bb8576)) (q (w 0x131448882d29163 0x27261298280938f 0xb4a4e5c3d10819 0x273612e89139226) (w 0x13124d6c9ad0989 0x106430c49cf9216 0x188420c85d493a3 0x275621785d493a7))) (q (q (w 0x20ea4ebc43b0ba9 0x17bc0ee49d98876 0x277621d882e93b7 0xb644efc8e50bf5) (w 0x6743ee49e1854e 0x27964d2827893c7 0x1f6a4f3c2410826 0x153c2fd49e98876)) (q (w 0x16ec4f485d493d7 0x19ee324867a93db 0x13224f7c3b9098d 0x245c3c049f18756) (w 0x17f42cb83f093e7 0x190c32387810dfa 0x227c354c6a90d5a 0x9e24fac2a70dfb))))) (q (q (q (q (w 0x18d400449f78b3e 0xa7444f46358c6e 0x190c37c83f08c6f 0x17f412e87810b3e) (w 0x13ec42146438d52 0x17f237cc5450a8e 0x1be442549f9853a 0x37415386428df3)) (q (w 0x27ee1b785f88c87 0xfd24fec22505ad 0x192435d49ff81a2 0x2244126801a8d77) (w 0x6740ee4a0184da 0x281615a82af1407 0x1aba4a0c0dd1281 0x26bc0e54a078c92))) (q (q (w 0x28262a285f8935f 0x3742cc86a904b9 0x1f54321c643054e 0x1a6634c81ca8d53) (w 0x27ce2fc89f307e1 0x282e1f885970bf1 0x27ca506c6f50ef6 0x13ba507c5990b3e)) (q (w 0x1b941aa4a118b2a 0xad415781dc8dcb 0x280613f8a011427 0x268a472c8e50bfd) (w 0x188c43b82bf0a8e 0x165c2fe49a390c6 0x190437b877d07de 0x1d663ad8758942b)))) (q (q (q (w 0x13242c98a178e4e 0xafc24886229433 0x287631288829437 0x27462f389d10ba9) (w 0x115a50fc5af04e1 0x17b42588a21820e 0x1fb2512c3e11447 0x28143f64a2784fe)) (q (w 0x7742b084fc940b 0x17b42f781a906c6 0x106410d86190346 0xb9c2ea85d713a6) (w 0x270220cc05b02d6 0x1dfc33949d387c6 0x56405a4a298d4e 0x164c324875c9457))) (q (q (w 0x37412f46498d96 0x32e0658250945b 0x9c2517c07d0401 0x41414d4a31847e) (w 0x28d62af84fc9467 0x2251bc9010ce5 0x2712317c6310c5e 0x1bdc1f849c584fe)) (q (w 0x281413646f78c82 0x5ac0aa80f901a2 0x9e411f8a2710fe 0x192c32386710d72) (w 0xc2420887010e12 0xc6442783d10322 0x289e45286a4940b 0xf4407c88b90821))))))) (q (q (q (q (q (q (w 0xc2451cc1551173 0x213c502880501ba 0x27942084a058632 0x250a51ec2411477) (w 0x17e42fe853503da 0x5942cc82470586 0xb7424a849306ce 0x1314264827904f6)) (q (w 0x1c843bd86b907de 0x1c2432586470dea 0xf4423184110e02 0x150c4ed4a3f82aa) (w 0x6441848a3e93b7 0x290651b80f8947f 0x12c43114a4387e2 0x291e2318642948b))) (q (q (w 0x1be44c4c9891419 0x1be45074a4988c6 0x9fc2ed832b1492 0x118c28b81910b76) (w 0x281451f8a470fea 0x281451f87dd0632 0x28040d146f98632 0x1be406889e302d6)) (q (w 0x28fc4248a470fea 0x281418c805b05ce 0x192c38084108df3 0x18c4327806493c7) (w 0x280606e8a388c63 0x1b1433ac76b0ce9 0x1b8251cc0f9140b 0x1be2318c3550c62)))) (q (q (q (w 0x179c30d4a3f8c4a 0x186c10d82ba9493 0xafc13d42bb8bce 0x5ac42482ba9497) (w 0x9ec15f8a488577 0x104438486470d72 0xc5417382bb07a2 0x1be42dd8a3f0a32)) (q (w 0xaee18481910632 0x24b4380464793da 0x124438246f985b2 0x191c13f88e113ce) (w 0x14640c883090b8a 0x16ec2eb85d50576 0x191c18c89dc8c8f 0x191e2dd82bb0baa))) (q (q (w 0x20ba496c24104f1 0x189432349ed8632 0x28fe02f80fc8c8f 0x2542526c3ab0685) (w 0x254602d82e7062a 0x2542527c43b0bb5 0x9fc52749518fce 0x1042529c5bb14a3)) (q (w 0x294c4a84a5593ee 0x295e18284fe92a3 0x1ac6358870114a9 0x1c0616c8a0501f9) (w 0x5ac0ce8a131389 0x16c17387db138b 0x254615d89511072 0x15142a381711341))))) (q (q (q (q (w 0x1dec41d85fb04b6 0x1ac432582a70d4a 0x192e1208a3d0b2e 0x192a4d0c0d901fd) (w 0x1fcc28b81910612 0x191c15d883f12a2 0x2652325c2bb13da 0x16c0b582e713ba)) (q (w 0x40c09449959092 0x5ac173899893bb 0x16642fe499980b6 0x1904353877d04ba) (w 0x1a9e26487230c83 0x268a33ec7730cf9 0x124427e88c108b2 0x28f44f381a9079e))) (q (q (w 0xc6421d89950bb6 0x75c29e85430346 0x16ec18482e71332 0x146402d819102d6) (w 0xaec18a82a70a2e 0x97215dc1550c96 0x1df607c867912ae 0x191c15d887f1355)) (q (w 0x242c26342bb8c96 0xb1431146478826 0xaec3ff89989183 0xaee325831512a2) (w 0x512325c1070251 0x244c12d49518182 0x255e2a385f89227 0x26562a782ab0bf5)))) (q (q (q (w 0x1c5a4d1c58705b1 0x239e24c835511ce 0x230214ac2950579 0x269420845ef8bde) (w 0x255a13ec27d1183 0x10f43ef49a58f0a 0x13f442849ab8baa 0x1dec2fd85450a8e)) (q (w 0x1fdc15386b10f12 0x1754184843d1082 0x28f41e8883a8d63 0x2164400884b0872) (w 0x28f41e8883e93db 0x2174402884f0872 0x179c2ea89ed0d62 0x1ac618481910bbe))) (q (q (w 0x9ea4f6c8ff04b9 0x186252cc2d7126e 0x6a43588a5b8956 0x145c15d89ab12d2) (w 0x1fda52ec5190b76 0x124452e884113ce 0xc240c886b10c32 0xaec4d581a912d2)) (q (w 0x1ac62dd85170a32 0x374153898d0bf5 0x217442885470482 0x10cc42c87f71062) (w 0x150c2ef84190baa 0x27444ea84b70c32 0x26ac4b486b1063e 0xaec28c85170b76)))))) (q (q (q (q (q (w 0x175220cc5bb0bae 0x14662dd8517887a 0x13f2358c4a509a5 0x20c24c6c4ff0702) (w 0xaec42b80dd1332 0x26ae51c82d89333 0xa9c12089991315 0xaec312885d0322)) (q (w 0x1fda4c5c4190c52 0x16c173898b138a 0x18a415d87df10ae 0x108a20cc3150832) (w 0x1674278498b896e 0x1abc399825f1333 0x1e1c3c086cd0ed6 0x271621785da8d5f))) (q (q (w 0x10444e8c59b0a1d 0x25e04b814893ab 0x4ba52ec0910165 0x15dc0ee4a5f80fa) (w 0x298e4c7873294c3 0x29961f0849b083d 0x238e44988e307e1 0x1872533c0d104d9)) (q (w 0x24d439d4a698956 0x137c2a385110bf6 0x24d621e85da8e77 0x144a535c8fd0821) (w 0x22642c64a6d8b36 0x144a537c4f11133 0x1c242ce872b0e82 0x136a13ec41104fa)))) (q (q (q (w 0x1cca384c481078a 0x256c27747338ed6 0x1fc43ff88bc8ed7 0x1cfe3ad873e917b) (w 0x1cd24adc5470bf5 0x16ec2ed47358eb6 0x644184852294e3 0x1da64c7876894e7)) (q (w 0x29b4208498f8bfa 0x29d6452876494db 0xf4453bc5c7081e 0xb4017827294f3) (w 0x171c4ba83f094f7 0x20d41e8884492eb 0x29fe029852294fb 0x164a540ca750b8d))) (q (q (w 0x9aa46cc5f911b2 0x16fc2914a838b66 0x2a1e2d9826e950b 0x108231ec63d0011) (w 0x170c2914a898946 0x2a363ab858a9517 0x9ba547c08d0165 0x137c2884a918312)) (q (w 0x2a5618e83409527 0x171a54bc4a31199 0x15a43114a998ece 0x1b2e36686ca9537) (w 0xea254ec4df0a25 0x11f42004a9f8126 0x238e1e888e29543 0xb52551c1f309f9))))) (q (q (q (q (w 0x1772552c54711ca 0xafc30e45dd887a 0x2a9e2cc85df04ee 0xbd41aa89b70da1) (w 0x2aa62a3854d136f 0x276c0ee82c50c39 0x187c2d186209557 0xcc0fb818c8c3f)) (q (w 0xd601a83828067 0x942019c1690065 0xb9c19341f782da 0xc9e29f857c84a3) (w 0xf9a1c1c2eb09c5 0xb9418343e785d2 0x138e21888d2860f 0x6920d1c16b0345))) (q (q (w 0x14f42b241a582d6 0x159e29e85668acb 0x62a0c6c1690319 0x5a40c7418b82d2) (w 0x32e14c80ca831f 0x156a14cc5bd1389 0x14d42ac455b8a6a 0x155e29a85568ab3)) (q (w 0xbd20ccc1630331 0xb7c18742f585ba 0xc4616f8310861f 0x15c20bbc16102ed) (w 0xb7417945718a6e 0x15ce29b857285e7 0x109a0bcc16102f1 0x1ac4c0442781e6)))) (q (q (q (w 0x11461b084508afb 0x1cea310c5351551 0x18ec004473b8a52 0x18ce31980088c77) (w 0x12a004c6390011 0x199405e404b8c9a 0x193633380bc8c73 0x72a05ec6690179)) (q (w 0x1a5c0e546658d2a 0x72e34d81ca8ccf 0xd52334c6e106a9 0x1b9c1aa46958dc6) (w 0x1a6e37483548d2f 0x16821aac6eb06a9 0x1ddc2f245a18ec2 0x17963bc85e48dc3))) (q (q (w 0x193231cc7890c71 0x1dfc2d0464d8efe 0x19863ad86608b43 0x19e2025c75b0095) (w 0x1cac05e46798e56 0x198e3668662817b 0x1c52345c7730d15 0x1dcc33246cd8ee6)) (q (w 0x19a63b986688ccb 0x199a319c7750c65 0x1dd434a46678eea 0x194e3b186528d2b) (w 0x1a12335c7630cd5 0x1d8c34746858ec6 0x1b463b186d08d1f 0x1d3a36cc7630db1)))))))) (q (q (q (q (q (q (q (w 0x1d4432a46e38ea2 0x1b6e3a886da8cab 0x72a004c7510011 0x1d4434b41cb8ea2) (w 0x195e38e86568d2f 0x197232dc71d0cb5 0x1c7433f465d8e3a 0x1b4e38e86d28cff)) (q (w 0x1bc236ec71d0db9 0x1c7438d46e78e3a 0x18ee38e863a8dd3 0x197a34dc71d0d35) (w 0x1afc344465f8d7e 0x1a0635f86808d13 0x1962349c6bf0d25 0x1afc33746598d7e))) (q (q (w 0x1afe410801a8cdf 0x6a1aec35d0035 0xb9400d42e985d2 0x1bae40f801a85cb) (w 0x6a16dc2db0035 0xbac00d42e785ce 0xd661ac801a85d7 0x6a1b0c3610035)) (q (w 0x205400d46f18fb2 0x1c6e404801a8e2b 0x6a38ec82d0035 0x203400d472b904a) (w 0x1d4640c801a8e9f 0x6a3adc8110035 0x1e4c00d47618fe2 0x6600c83628037)))) (q (q (q (w 0xd8a3b1c7b506c5 0x541b140118022 0xd8e3e48762802b 0xe0a35fc7c90d7d) (w 0x5b4065438382de 0x1bae3e386ea8197 0xbaa16dc7b305b5 0x1eac37842eb82de)) (q (w 0x1c563e187148de3 0x1c7238dc7b90e35 0x1f2c395471d8fa6 0x1d3e3de874e8e57) (w 0x1d6a3a8c7c50ea1 0x1ebc3b0475b8f82 0x6e3c5801a8ec3 0x1882228c5a308a1))) (q (q (w 0x25c416c462185ba 0xf7c17f82e88ec7 0x1dce23e8401080e 0x4400a80191051) (w 0x1aec13b477590f6 0x15940fe860a8eef 0x101c1c085ad0ef3 0x11f43bfc8c50802)) (q (w 0x6ec0f7818e8f13 0x9720c7c19f0afa 0x7be12085c91292 0x1e2e0c0824d04dd) (w 0x1e4e2e4896f05a5 0x14d40f2836f1285 0x25ca3dac4f109e6 0x14bc3fc47d98466))))) (q (q (q (q (w 0x14bc44147f19002 0x14bc41d480990d2 0x14bc437480d9066 0x1de430348118a56) (w 0x179c1ff83810ef3 0x13c240ac47d1192 0x165435588198e6a 0x20864af825a903f)) (q (w 0x100a412c23f04ed 0xdc135482d885a 0x234e36782f2918b 0x17e2019c033025d) (w 0x225c45784f10b2a 0xf541e982b69293 0x257e51b83f4856f 0x9724b7c1f90ac9))) (q (q (w 0x25c64aa890112fa 0x4aa4b9c5e70c39 0xecc1aa497d891a 0x38c38d4981875a) (w 0x2aa62a4858a938b 0x26ba556c24b1465 0x14dc2c64aaf848e 0xf844dd4ab18a6a)) (q (w 0x33a4ddc5e9095e 0x934559c3e301e2 0x2ade0718103156b 0x156a412c82504e1) (w 0x183255cc69b0e92 0x92413b4a1f943e 0x2af60a780f89577 0x25ca55fc45b07dd)))) (q (q (q (w 0x167c13b4ac18b82 0xab40e586bc9587 0x26004866c855b 0x3b4336c42d0801) (w 0x2b1625b841e8d7b 0x2b1e07380ef05b5 0x1002564c3170675 0xe143054acb81da)) (q (w 0x2b3e18988a2959b 0x251a568c4871231 0x100420f80c101de 0x1dd423a84ad08ae) (w 0x1f3c2168acf15a2 0x2b4e2e085e707b6 0x1e456ac06f0169 0x2a3e0348a8e95af))) (q (q (w 0x2d256cc5450b15 0x1e403780110782 0x2b7603e80aa95b7 0xecc2644adf811a) (w 0x26ce06889b295c3 0x2b8e0b1816504f1 0x13ba495c0f31255 0xb8c409882b0a8e)) (q (w 0x118c2644ae585ba 0x14ec2fd887c95cf 0x118c4a44ae98a6a 0x118c4c84aeb8a8e) (w 0x2bb629d85f89323 0x108235ec3db0d79 0x178c2fe4aef896a 0x2bce2e0862295e3)))))) (q (q (q (q (q (w 0x2bd656b8a8f1051 0x2bde17082dd07dd 0x156257cc28504e5 0x79429a86690e8e) (w 0x1d1e33486ec8ab3 0xc6420f4afb877a 0x18f436a4afd8b86 0x2bfe16e802705e6)) (q (w 0x2c061ed842d0845 0x9ea581c53909e1 0x2bb2582c207040a 0x78c2ff4aed8a6a) (w 0x154c1778730960f 0x2bc61508af09613 0x154c1b38a110bf1 0x2600480e09617))) (q (q (w 0x2a4e10482051525 0x13c4586c7350ed9 0x143a587c4df0b9a 0x1dc2588c393072e) (w 0x173407e8b138cf6 0x2a2e18c8a8a962b 0x13da58bc4df09dd 0x11b258cc36d06e6)) (q (w 0x1a5c31a871101aa 0xf6c3364b1b8dca 0x9c42d7860a8cdb 0x15661b98558963b) (w 0x2bfa58fc59d09dd 0xdcc2774aff87da 0x2c8e58985ce9643 0x1012592c3190a39)))) (q (q (q (w 0x15143034b2787b6 0x2c0e29a8b029653 0x2cae2aa81e30bf5 0x2caa508ca110bf5) (w 0x1c52595c5551372 0x2cb60088019002a 0x1872583c1e5160d 0x10b448a4b2f8c5a)) (q (w 0x19e407c4b3187b6 0x2cd607684049667 0xcc57c4b3787b6 0x2ce60b884f68067) (w 0x2cee29a853909dd 0x27259ecb01100d 0x64173407780ee 0xd9c1b58894813b))) (q (q (w 0x26be15489ae967f 0x1d3a5a0c88d01f9 0x212400c8011002a 0x2bd60ac8af49687) (w 0x188a5a2c71f0931 0xf4c1f74b478b56 0x19d436282d29693 0x281650280fe9697)) (q (w 0x2d3624684790ee9 0x3f25a7c5eb0c19 0x298c2774b518cf6 0x2d4e2a983670bf2) (w 0x2bf621683db15f9 0x28de07e8a3707dd 0x14725aac5ab0a3d 0x1d0a5abc6190b56))))) (q (q (q (q (w 0x277c1694b598d76 0x22a6454827a93bf 0xf4c55f4b5b81fa 0xf6c2178400957f) (w 0x2d7e312892496bb 0x13125b0c5470b25 0xed42644b6388c6 0x3fc44684c696cb)) (q (w 0x118c2a3873096cf 0x2da644b84ee8e63 0x276189831b0139 0x21dc00c80150e55) (w 0x2db6453827696d7 0x39c1734b6f8d82 0x2dce1ed88d696e3 0xf1c5bac2fb0685))) (q (q (w 0x2de62f085f896ef 0xb625bdc2ed1499 0x2df6154854f11ca 0x22825bfc3190841) (w 0xf041a048a18626 0x147410e81a29703 0x1bc5bb41a38a46 0x2e0e48183f496ef)) (q (w 0x2e161a089530799 0xce25c3c5410705 0xce25c4c3410062 0xa742ff4b8b860e) (w 0x131448183f0971b 0x2316462826c9207 0x1c145c7c21f064d 0x2b345af4ac19582)))) (q (q (q (w 0x2e46027833a959b 0x4ba5c9c3e305d1 0x2340554b9580fe 0x2e662d38400972f) (w 0x13225cdc9090989 0x2e761d589099212 0x2e7e1618a9305ad 0x201a5d0c2a905b1)) (q (w 0x1a140bb4ba395ee 0x188a5d3c025174b 0x2c442634ba9896e 0xbd436987489623) (w 0x7b40138bab8aae 0x25941f74bad87e2 0x13bc2cb8baf8e6e 0x2d4e1b3855316a6))) (q (q (w 0x24042a982ef1129 0x2e942784895915e 0xb0c0ca8274974b 0x2ece0cb82789763) (w 0xc3a5dac69d0c76 0x143a5dbc50f032e 0x2c445dcc391071a 0x2cc01580b09623)) (q (w 0x2eee11682d88057 0x107a5dec22d0ec5 0x7ac0bb4bbf895a 0xbc406d83f49783) (w 0x25b64b685c69787 0x2f1e2628bc58e4a 0x16e428e84190a3d 0x2f2e15385fa9793))))))) (q (q (q (q (q (q (w 0x6325e6c7290edd 0xefc26c418d85fa 0x25fa5e8c4a9179f 0xf444ba497f8c52) (w 0xf9e1f385b692eb 0x162a5e9c47d080d 0x28425eac7070eb2 0x225c54c4bd78a8e)) (q (w 0x29fe0288a7e9533 0x131439088a5081d 0x2f365e684c697b3 0x2f6e3f0852f0fd1) (w 0x164a5eec8a51125 0xee450c4bdf8772 0x12444954be18466 0x2f165e284c897c7))) (q (q (w 0x2f62531ca630bfd 0x6325f2c9ad0b2e 0x2a1c27f418d85fe 0x2fa61d5833c97cf) (w 0x2fae31786cf05e9 0x1fa2458c8b10bfd 0x2fbe3f18bed8a5a 0x18725f8c55f0c19)) (q (w 0x16ec2eb4bf38922 0x147415d851e97eb 0x2fde27084fa8577 0x101a5fcc0e30de1) (w 0x39c378418d831a 0x23f42894bfb81de 0x2ffe1ed83fe97fb 0x25ca600c4350bb5)))) (q (q (q (w 0x5c44a44c038b72 0x1da42fc4c0584e6 0x10dc17e83fe8ed3 0x63621b818c980f) (w 0x27524a5c42b1295 0x19c24eac8a512ee 0x11f43074c0997ba 0x30363b583f29817)) (q (w 0x13c2548c0e91521 0x2fe2607c4df0a52 0xf5c5ec4bf981d2 0x304e22e8c118926) (w 0x2c1e1548b0705b1 0x9dc55d8195155d 0x2e442714aaf84f6 0xff423d8015077e))) (q (q (w 0xfc25c8c31b08de 0x172a224c4430892 0xb7c53ac41114ea 0x2a645724c1585c2) (w 0xfba60bc8130a5e 0x3744904c19923e 0x1d9260dc2dd05c2 0x307e2e58c1d914e)) (q (w 0x308e1208c2184ee 0x972612c4e10b6d 0x2ccc3564c278482 0xffc01c84009667) (w 0x30ae13f87d69853 0x257c07c4c2d8fde 0x30be2318af692bf 0x1b02618c15501f1))))) (q (q (q (q (w 0xb7c2084c3393c6 0x247c6174c3585c2 0x17cc60b8822923f 0x30e63b285ca986f) (w 0x202a61dcc151015 0xbfc2034c3d8822 0x27e41384c3f81d6 0x22942168c3c93f3)) (q (w 0x30f617082df0eca 0xb6a620c4010b96 0x3104621c0c101d6 0x172458684ee988b) (w 0xb8c16e852f161b 0x31260c08270988f 0x10c4625c15d09a5 0xf2c2694c4d8796))) (q (q (w 0x31462a38c46989f 0x16fc2ba83150a39 0x31563b885ca98a7 0x42490c0d11241) (w 0x134a62bc4d3078a 0x2c9262cc4a1077e 0x4416d4c5b8b86 0xbf42014c5d8032)) (q (w 0x31860c0881298bf 0x2452631c76f0b95 0x13e420249158b86 0x2a06540841089f3) (w 0xcfa632c4ab0c3d 0x2e245c54c678632 0x31a634281789717 0xf6c416c3051059)))) (q (q (q (w 0x10c462c8c5698d7 0x116440784a502b6 0x31ac4038ba3123e 0x1d9c081890105b6) (w 0x3054405881d0b96 0x30407482da98af 0x20b416d4c5798ae 0x201c1ed8c430206)) (q (w 0x202c62b87ef1836 0x20ac0838c37182a 0x3054218880a905b 0x315e3bb870a986f) (w 0x140a62cc4e1134d 0xf6c61d4c6b85fa 0x31b6242892e9877 0x16cc27f4c6f8572))) (q (q (w 0x6241808c7184e2 0x208c2a28c471026 0xfcc06885e70c1a 0xfa45d1845905c2) (w 0x172c3b389010572 0x31ce60d87ef05ba 0x201c2458c3b1889 0x20b408182db18e6)) (q (w 0x131c2c4850e905b 0x15dc24882d9102e 0x1cfc39088230ad2 0x2294524861d0d96) (w 0x1044163870b0e0e 0x182c405829d0566 0xb7c621848b16ba 0xb8c170881d0f66)))))) (q (q (q (q (q (w 0x5542f386250b72 0xacc1638a69101e 0x18942f3848b0c16 0x311640e87b30b72) (w 0x231615c8c2b1189 0xb5c33382291045 0xa7c24c82bf0e2e 0x227c2628973054a)) (q (w 0x1b2c5038723096e 0x22e437f89011016 0x23143f780dd07de 0xb7c2dc862502aa) (w 0x206c3d882e10696 0x1d7a1a5c35105ba 0xd4617182e10bbe 0xa741a886250c15))) (q (q (w 0x1bfc37a8a07113e 0xb7417080dd07e6 0x1e43c844998482 0x1ec60a78157025e) (w 0x116446284990fdd 0x311440382db0696 0x227a1a5c82d104e 0xb7417080dd12b2)) (q (w 0x31b414e82b90fde 0x3114403834b101e 0x260a1a5c82d104e 0x25a43eb44998c56) (w 0x30ac44887d6918b 0x209c1a580cb0572 0x108a1a5c2db105a 0x23c24acc5bd085e)))) (q (q (q (w 0x16843814c458b72 0x300e3128c0298eb 0xd2a63bc5bb0ba9 0xdfc201434b8206) (w 0x310c46a4c798802 0x8940dc4c7b85b6 0x96c16c819102e2 0x28f612082a7147a)) (q (w 0x101c22c8a4d0991 0x1c8407e805f05fe 0x104438588a50cf6 0x55463d83db1016) (w 0xb6c62182e105be 0x1b2c51e4a4d901e 0x19ec07e805f140e 0xb7c17084110e16))) (q (q (w 0x209c21d8a4c947b 0x2332526c103105a 0x10d44504c43886a 0x31ee41688270b7a) (w 0x188c63ec39d1711 0x2dbc1694c7f826e 0x31fa641c2a71903 0x16f420b841b083a)) (q (w 0xba42d6882d104e 0x105e3d98c7b07c6 0x12cc18984350841 0x202c4168827082e) (w 0x3360668c42882f 0xee43c8843516ed 0x205c21a8b7e8837 0x205e4098ae50a52))))) (q (q (q (q (w 0xdc0c482bd0f61 0x13ec27f83850ac2 0xc0c2de84230b62 0x106c2648817086a) (w 0x1c8c37d873508c6 0x208c4158c2f1202 0x44403880f020a 0x33640e80cd05b6)) (q (w 0x106c181c1550991 0x31c16d80111046 0x202c231881d019a 0x203c61789010e46) (w 0x202c25b88071056 0x106e18c8952819b 0x209c08384170199 0x3361a58a4d105a))) (q (q (w 0x30d220bc5690a1d 0x1ec661786f5114a 0x203c5268807019a 0x1052066c34b1056) (w 0x17521a5c2e105be 0x205e31484158b72 0x29364168827019a 0x201c61a80dd11d9)) (q (w 0xb8421984391016 0x3343f78a4d05ba 0x2312476c82d104e 0x33447686290b72) (w 0x1362066c82d104e 0x164211482d82ba 0xe042b248c5883e 0x293621a85d491db)))) (q (q (q (w 0x2312572c5bd0c4a 0x2dfe2de83db085e 0x281c61ac2a7113d 0xb8406e83f30dfe) (w 0x176c6168c4385ba 0x2b9441584350b7a 0x31ee25b8b7f100e 0x176a63fc5bd0bb5)) (q (w 0x30ae2de84351856 0x5263dcc7b0199 0x1094210839b07c2 0x16f421a834112a6) (w 0x10a2212c05100ae 0x56c26a4c8581e6 0xb8406e83f2990f 0x16ac5e44c8985ba))) (q (q (w 0x323621e880e9917 0x1872647c5a70ba9 0x16e4648c619171e 0x323440b4c9397a2) (w 0xbf427d4c8d901e 0x253408b826c992b 0x9fc4b485a30b52 0x20ac3f787d70572)) (q (w 0x1c0c4808c2f1912 0x105421d88070822 0x31ec40582e105be 0x55451e4117991a) (w 0x1056527827f0fde 0x105620a87b1100d 0x1f5c2dc86251056 0x31ec4058c8d022e))))))))) (q (q (q (q (q (q (q (q (w 0x45c60a8826822f 0x11645f184c48f63 0x55421683db0802 0x311c6308284947b) (w 0x16d42a2826d04e2 0x179c21488230c1a 0xae425b80f30b82 0x322422c882b0fde)) (q (w 0x28f44038ba3123e 0x1d9c3b789010e52 0x202c066831b0b96 0x19ec61880d10f62) (w 0x209c62a8117104e 0x10b456847b1822e 0x54c4f74a3d87b6 0x2f8e2cc8c2093df))) (q (q (w 0x1fba610c4b51255 0x2a1262ac8071836 0x2a1618e84e1033e 0x31862ae8c471025) (w 0x318263dc627101d 0x9042d04c618a8a 0x3236252892a9913 0x325e25284311255)) (q (w 0x203c4138c151016 0x33606681170f62 0x318a08bc3c509a5 0x318e07e87b18cf2) (w 0x101a64cc0d11245 0xf7c2004c9b85fa 0x317600a8c5c993b 0x317264fc93105b1)))) (q (q (q (w 0x7fc2b34c5d903a 0x317a651c5031943 0x33455a4ca587be 0x13fa55acc151016) (w 0xc046514ca789c2 0x134c16d837d0312 0xae409384a5191a 0x24045d184590252)) (q (w 0x2ad42e5876702b6 0x30dc0668c151016 0xb74170892107d2 0xf6c5c883fe86fb) (w 0x248453a880a9243 0xb8440e82df158e 0x11ec2d889b09243 0x24842038c5f17a6))) (q (q (w 0x20741be880705fa 0x12a4269437d986e 0x2a84628882a956b 0x2e4640988231876) (w 0x5224dc49b12f1 0x202c415849b159e 0xff41fc8c1518a2 0x2e44563892105ee)) (q (w 0x204c61b80cd103a 0x261224dc82306fa 0x204c29782dd05c2 0x126c403882306fa) (w 0xae4094449b81a2 0x3144415815b090a 0x3341be88130936 0x126e62a837d9046))))) (q (q (q (q (w 0x202c2528c7b09a9 0x12ec17082df0822 0x172c3b288a508fe 0xd2490cc370936) (w 0x101c094812703f6 0x97426980d10796 0x248441582a70956 0x3342e58771140e)) (q (w 0xdf43f78241186e 0xd60ad849b08fe 0x1d9414e83510c19 0x7ee12085c903de) (w 0xdec1ff85ad0c0d 0x205c413435186ee 0xaa44f5437d806a 0x24860ad84d28937))) (q (q (w 0x159a416c4ab1059 0xf84462498583fa 0x2e46239845693d7 0xd4413843d06f9) (w 0x16f421a85d8806b 0x10ec500880686fb 0xb7c4b485d50fde 0x1f5c2dc8035101e)) (q (w 0x28062de8a4c8bb3 0x96a2ecc5d91016 0x10543eb4a4d854e 0x20ac2dc8035101e) (w 0x202a20ac5d90c4a 0x1a9a61bc41518fe 0x317c1ff80d108b2 0x310c40383db05fa)))) (q (q (q (w 0xd440782a702aa 0x1a9e20a880b086a 0x23141c284ad18b9 0xffc1348ac70a06) (w 0xf6c17e8acf18be 0x118c4868c2e958f 0x16f40aa8ac7100e 0x1a9c3f7490d886a)) (q (w 0x10d461b880f121a 0x1a9e01a84151016 0x317416d84ad13d5 0xffc61482f701ca) (w 0x2b3c458845916ba 0xa9c621880707b6 0x1a9c40981550a8e 0x10d401a880f0b7a))) (q (q (w 0x30dc61684151016 0x1a9e20a880b086a 0x243620a8c2b1015 0x12b42db80c91679) (w 0x31741c182db08a2 0xbdc17e82ff0636 0xf6c1a18341159e 0x310c140880700e6)) (q (w 0xeac2de881d0f66 0x10d461b83b90f22 0x203c35384151016 0xe0e48687ef006a) (w 0xc641a080730fad 0xee43c884350706 0xd440786a70756 0x148a1c1c4151016)))))) (q (q (q (q (q (w 0xc642de81a3084a 0xe0c312882a882b 0x138420a43838bb2 0xe0e1c18822884b) (w 0x1322228cb690e05 0x31722ecc0ff133e 0x122423b82db1842 0x317c1ff80e501d6)) (q (w 0x202c61e82fd07b6 0x247c60a85cb100e 0xe0c4138035101e 0xd40aa880e8d4f) (w 0x157c0ac80868f23 0x31cc2f3860d18c2 0x34415c812d0252 0x306c1f984590fde))) (q (q (w 0xb7417088071746 0x2404353882b019a 0x209c41185cb0ece 0x11642ec40cd8706) (w 0xf6c20183ff01a2 0x1e440668c3d05fa 0x1dc43b7867b0e52 0x203c60a85cb1016)) (q (w 0xd61c18827006a 0x7ec40386bd0fdd 0x151417080d107e6 0x305c60a880b188e) (w 0xb742e587671202 0xd440988230a5e 0x3102066c383104e 0x209c60a880b07b6)))) (q (q (q (w 0x287a0fdc0cd0706 0x201c60d87ef0572 0x311c2a280cd03f6 0x225c2798171182e) (w 0xb7417185cb0ece 0xd440988230a5e 0x2e8a066c383104e 0x240406684590916)) (q (w 0xd42e58c170ece 0xd61c188271046 0xd02066c1710a05 0x67c0dd41fb862a) (w 0xe0e17e8bfe85c7 0x17661f084af0845 0xb62353c3e10845 0xafc16847918d96))) (q (q (w 0x267e1068570921b 0x287e27784591651 0x2322563c47d07fd 0x1832464c47d0c4e) (w 0x128c30c4b2988b2 0x2da615c8270967b 0xcea5d1c2a705a5 0x37407c4bff80de)) (q (w 0x305e45f8278982b 0x5400880190e35 0xb145564c1b9072 0x108c1928b92955b) (w 0x29d25c9c5c30842 0x16fc28e4a7587a2 0xdcc22183549843 0x2cc62e18b309857))))) (q (q (q (q (w 0x2c32616c4390ba9 0xf0454f4b0d8a8e 0x7741598b4e953f 0x35c06f863c969f) (w 0x30de2318a14985f 0x29a24a8c0bf12a1 0x29a62d685a70c4e 0x30ee1df83c50029)) (q (w 0x229445388bf04ed 0x7f414881dc987b 0x2daa620c60b0c0e 0x7da5b5c8770022) (w 0x1bfa131c0c304c6 0xf441f882770d76 0x9431e8c2a9887 0x96c2fe825d0bf6))) (q (q (w 0x17041f08bbe988f 0x246623d8918977f 0x17fa628cc690d31 0xe9c1934c5583d6) (w 0x315412d42218442 0x315645789550556 0x229413c80490821 0x31763b887650d76)) (q (w 0x1ea2630c38d0621 0x5945264c6984fe 0x2c8c07c4a4d82c2 0x31ce60087ba9647) (w 0x3e24bfc43d12fd 0x29ac2894b4b9696 0x2dce2168b7294d7 0x2c4e2e58b1301fd)))) (q (q (q (w 0x100263dc7b101f1 0x12442074c7f886e 0x188c2488a76991b 0xf4459483ee9947) (w 0x32a660f8ae29653 0x25a24f2c9e5081d 0x61c51a4cab8b72 0x1ea665587a8995b)) (q (w 0x32ae1ed842d18bd 0x9e2657c5b1134d 0x1ea460fc7cd183e 0x1f323d4c16502c6) (w 0xa7430647cd9952 0x1d8c22c85451953 0xee40ab84c90b26 0x13845924cb18466))) (q (q (w 0x32ce2de8c00964b 0x9e2600c5bb1801 0x189460f4cb58d76 0x1ea63d4816502c6) (w 0x31a42de840918e5 0x188c2d68428983f 0x5941e885a098e7 0x31a44bf416782ce)) (q (w 0x16e46348a4e996f 0x32e63598ae298d3 0x1eec63487b702ce 0x17c5f44167983e) (w 0xfbc07e84c905da 0x240433c87290612 0x55435986b91476 0x118c0b2816315c6))))))) (q (q (q (q (q (q (w 0x31a40b387b70b2e 0x307c3dd87a90fa2 0x232a0b1ccb70f7e 0x58c3e6416788c6) (w 0x58c52687ac82c7 0x1eee17e84048f53 0x148a3d4c9550f51 0x32e23dfc19f063a)) (q (w 0xdec1a147a98f52 0x29361bd84fa9197 0x5844a088ff15c5 0x159247fc1630f5a) (w 0x31a61c38c1f83fe 0xce265bc46115c1 0x32e617683090756 0x96a65dc48b0c15))) (q (q (w 0x122c2f3860b053a 0x59457186b312aa 0x1edc0b187ad02c2 0x18943d487d111fe) (w 0x1d0a0b0c7a90fa2 0x247412d4163940e 0x1ea611b8a5c82cb 0x1f323d6c36908d9)) (q (w 0x55416c416182c2 0x1f3624686068f6f 0x2b5a3e8c3850acd 0x328247fc15f0796) (w 0xf6c4ac4ae3870e 0xe0e216838292b3 0xaea54ec52b1539 0x10d420d42bb8b76)))) (q (q (q (w 0xd461bc83508837 0x30aa612c5bb1849 0x10dc3b94c2b8a6a 0x2c3e2958b0e8ee7) (w 0x2b3244ac4671129 0x2c0c74acd8bce 0x20563138814831f 0x2b0255cc5351571)) (q (w 0x14bc5864ac18b82 0x2cae0f08b2a961b 0x2d4a5bec22f16f9 0x16942924b5388ce) (w 0x189456645218a42 0x63e035818e8a4b 0x2c2a566c4671611 0x119c59f4b0986d2))) (q (q (w 0x1fac03987a49617 0x1fac0358828967f 0x116c23083549943 0x2c742d684f8997b) (w 0xae4245860b0c1e 0x23b420244f981da 0x2c7430785ad03f2 0x122c07682b9129a)) (q (w 0x32fe634812e963b 0x5d412f4cc18c1e 0x2fae0b08bea9987 0x2532662c6270e09) (w 0x1d22663c5e908f2 0xe0430746e78dce 0x229c4528c168e93 0x33261ec8410982f))))) (q (q (q (q (w 0x9dc0ca82871769 0x3e2665c16104f2 0xa2413a4c099812 0x218c5964ccd850e) (w 0x333e1eb840e965b 0x1b3c3348cd18926 0x1c5c24b46cf85e6 0x13ba66ac69519a7)) (q (w 0x3bc5b84cd78a92 0x17041f0842896e3 0x336e124827899b3 0x240423389fb07dd) (w 0x9c4d749fb915e 0x24041f883ef0bfa 0x14824d7c161115e 0x18442db4cdd8aee))) (q (q (w 0x15dc31146138c26 0x26e64dc895a99bf 0x2982531ca63181d 0x29862df85270a7e) (w 0x1832670c6250e09 0x79455c4ce3890a 0x172a672c58b0b22 0xaa42fe498f931e)) (q (w 0x2eee0a88bba99cf 0xb4204bc2c7012d 0x14c2104b6f96de 0x152c4a14ce9809e) (w 0x58427984f106de 0x170c18c8a6499d7 0x33b636f831094cb 0x33be1e483c30021)))) (q (q (q (w 0x1312678c5b10809 0x1ed2679c4c706d2 0x58431747b582c2 0x18ce0b086328c5f) (w 0x18f215bc161056d 0x58431a463d82c2 0x18ee0b0863a8c6b 0x1a7a34ec1610d39)) (q (w 0x58434c469f82c2 0x19960b086648d33 0x72a333c1610ccd 0x5844a141cb82c2) (w 0xab60b082ac9287 0x2c6a57fc16115fd 0x5840044b1b82c2 0x2ed60b08bb48013))) (q (q (w 0x311a557c161155d 0x5846174c4782c2 0x5860b08c50985f 0xcfa628c0e50de1) (w 0x1a440cc4cf585fe 0x1a5c3884cf78c76 0x211267dc7ad19f3 0x1a7267ec84318b2)) (q (w 0x1a0c0bc4cff8c76 0x2bec11689429a03 0x341606e89cc9a07 0x193a683c1910369) (w 0x3382684c0650c5e 0x116c4814d0b8b72 0x543ad49038926 0x343642b80190022)))))) (q (q (q (q (q (w 0x1442687c63d06a9 0x1aec4bb82790b3a 0x4ba688c7710eca 0x1d22099c12d0266) (w 0x154c4a1474986fe 0x263c2ff85e30bc2 0x7fc0fe812e9a27 0x280e0b58a029a2b)) (q (w 0x1c342344d178a42 0xc9429144698cd2 0x1b9268cc5c3033e 0x182268dc4950926) (w 0x325268ec53d0a86 0x1dc264ac5410a7a 0x9042e487778eee 0x32544314d1f857e))) (q (q (w 0x1b9436c83109a43 0x34960688b229a47 0xfd2693c0dd01f5 0xeea694c50305da) (w 0x19ec07d47478e8e 0x34b62a789429a57 0x2fa2697c5b90c35 0x325441c4d318612)) (q (w 0x2ea269aca791a67 0x34de29f85430b82 0x34e659180d10f75 0x30aa69dc5471a41) (w 0x18f46764d3d8c7a 0x34fe444887e99db 0x21fc43b85470b19 0x1aec4528a549a83)))) (q (q (q (w 0xc242e587710eca 0x212428f851d0322 0x350e29f854118b6 0x351629e85430c0d) (w 0xb9a6a3c29d04e1 0x13f201cc0390182 0x76c0eb88631252 0x24ca060c5410a7a)) (q (w 0x55416b4d4982aa 0x353611f826a9a97 0x1aec561cac30821 0x353e3b288a50ee2) (w 0x188a6a8c5bf0a3d 0x14fc2a182bf0b7e 0x150429f8c209aa7 0x350e6a1887a9aab))) (q (q (w 0x35446aa851b0832 0x9c228dc5410a7e 0x3e4068826d035e 0x10420d7c29d0596) (w 0x16642cb82790a1a 0x21fc2a3895b0b1a 0x12ac30f88770c4e 0x89429f815510ae)) (q (w 0x6bc16c851b10da 0x1b2c2d48225057e 0x22bc3b8867b0d76 0x1db43ac88a50ece) (w 0x172c3b285c11092 0x146c43680c10a56 0x14346718d409aa3 0x353c0aa827b10ae))))) (q (q (q (q (w 0x354416b82d1053a 0x14f42a180c10a56 0x1b2c28d886d044a 0x1db43ac87710d76) (w 0x35062e585c11092 0x150c14e82a71a7d 0x12fc6894d3f8a7a 0xc2c22586e1092e)) (q (w 0xf64208840f0b42 0x207413c81970c6a 0x72c34c84df115e 0x5d429986670e2e) (w 0xb6412d82c102e6 0x9045d8822505a2 0x18d20e5c51b10da 0x25d41f7802701ae))) (q (q (w 0x18341e8845918ba 0x34fc34c887f1072 0xa7415282a7053e 0x14cc2a1852b0396) (w 0x281c365881d0a7a 0x1d9445287671202 0x146c43682411762 0x20e2370c7710d76)) (q (w 0xa9c69f887f1652 0x5c4176825b053a 0x1b8443184fd09f6 0x21246a087ff0482) (w 0x1d9c50389010b82 0x14f42a185cb0ee2 0x5c44da46e18a82 0x2ca62a0853d09fa)))) (q (q (q (w 0xbb422c80dd07e9 0x21fc41c84fb0c1a 0x2ca414e82a71a7e 0x281c2a0853d0a86) (w 0x172c3b389010ee2 0x34fc06e88389653 0x172c3b8867b1862 0xa9c43f8ce310ae)) (q (w 0x344e2a1829d0a7a 0xafc29f85431751 0x150c25186229753 0x2ea41684d418a7e) (w 0x1b2c37082251a26 0x328a689c5cb0ee2 0x21b4295853f0a86 0x34fc41c83d10a36))) (q (q (w 0x218c4248c23057e 0x72c68986e11652 0x2ca44318d131092 0x1b2c35d8a07114a) (w 0x172c3b887670eca 0x12ac3db88568397 0x14fc2a18623044a 0x171c3b886cb0dc2)) (q (w 0x243428d886d0a56 0x171c3b886cb044a 0x1ede28d886d0a56 0xcf443f82ed1619) (w 0x1cc1e58cc510ee 0xc2424887a110ae 0x353c61e815102aa 0x89429f81af1266)))))))) (q (q (q (q (q (q (q (w 0x1dc433d876509be 0x21b4060852b0b8e 0x940bb41af8a36 0x1a645d38b22921b) (w 0x79c13b82c10596 0x131c42b4b298a66 0xb2c31184910956 0x2e9e29f8543057e)) (q (w 0x171c0d7823f0eed 0x1edc28d886d0a56 0x72c3ff88490182 0xf5c20647778dc2) (w 0xcf434d84910612 0x1a741d58bb90c46 0x1ddc15f82c1174e 0x13c4176836f03da))) (q (q (w 0x14fc2a18b2909e6 0x225c26f881d0a66 0x1dbc39489770ece 0x1aec0d7823f1762) (w 0x1d9445287b70ee2 0x21b4060852b0b8e 0x1b840e587ff0a36 0x1ac35f47779092)) (q (w 0x9343bb81b314f6 0x3043db829d035e 0x72c3ff86e11092 0x79c0f684f0835f) (w 0x5540a883ba8367 0x1bbc45782ad1612 0x225c0d985330cce 0x15b42b585c70ece)))) (q (q (q (w 0xa842a3858d0b26 0x215c662887f10ee 0x89429f84b702aa 0x171c3b6875909be) (w 0x24cc28d886d0a56 0x2ea416882251752 0x171c3b886cb044a 0x1b8428d886d0a56)) (q (w 0x6bc0e587ff0182 0x72e2e08ba8835f 0x14fc2a185c11679 0x1dde0aa88ac8dc3) (w 0x132c24588571072 0x25a42ea82bf0ffe 0x33843128a490c0e 0x16e429e853f0a86))) (q (q (w 0xbb42948bd68f6f 0x1cc21d834310c6 0x1b0c44b88af192a 0x89426382d90756) (w 0xb64488851b10da 0x29443ff4a7b844a 0x16e43db887f054e 0x2a9425e859294a3)) (q (w 0xafc69085290a8e 0x1b1c24887590c46 0x55452882d914f6 0x21b4112853f0a86) (w 0x1edc43f85b90a36 0x7440eb823d10ee 0x124c108894294a3 0xb5c262858d15e2))))) (q (q (q (q (w 0x1b0c39187570f06 0x5c42788aeb0e6a 0x10d403988490376 0x151c50c8b53075a) (w 0x3042ed84df0a52 0x5543ff8b7d04fe 0x89440e85330c86 0x21dc2dc851b10da)) (q (w 0x118c0e881d7047a 0x1edc43f8a511072 0x296a28dc1af10f6 0x150c28d88570c52) (w 0x6bc43d85b90a7e 0x296e21a88488a37 0x29ee14f82a50d3d 0x2ca615082a91285))) (q (q (w 0x1f9a536c30d14d9 0x1a1434c451b8a36 0x17e25d3c177167b 0x31925d4c5e108be) (w 0x9aa5ebc53f057e 0x5c412d4c658b52 0x344e06087e69947 0x327a690c56d1285)) (q (w 0x6bc3f34d3f82aa 0x34411289aa835f 0x25fa6a8c155053a 0x146c0d7887b0356) (w 0x64411289389aab 0x3544135823f02aa 0x6ac0d38d5510ae 0x302441c49398a36)))) (q (q (q (w 0x2124311849114a2 0x319449c82bf0396 0x150c06881551aa2 0x69c6aa88570a7e) (w 0x6bc43d851b0356 0x21dc4c888389273 0x1edc52888af10fe 0x8940aa82d90d86)) (q (w 0xa746aa88570182 0x69c0d5893904e6 0x69e0d7887b0a36 0x21fa2ebc5b90bad) (w 0x21ec32187b78f6e 0x69e0d387ff035e 0x21ec0d384630f6d 0x10ec41c41a7835e))) (q (q (w 0x69e0d7887b034e 0x21ec0d3897f10ad 0x69e28d81ab035e 0x6bc43d85b90bb5) (w 0x1f9c0d3851b0356 0x215c0aa89c6834f 0x175424884cb057e 0x14fc2dc8ce10c36)) (q (w 0x181c22c8d1d053a 0x6ae43f85430a7a 0x34ba0d7c987118d 0x132e29f8543057e) (w 0xa9c2658155035d 0x146e0d5827f0ffe 0x30b423f84391731 0x97441c80d10f6f)))))) (q (q (q (q (q (w 0x1ffc1538241113e 0x6ac28d885704fe 0x146e45388c68357 0x9fc3ff81ab0d4a) (w 0x6ae2eb87e70996 0x6aa265c0290d9d 0x8bc4a145d78c4a 0x24e613f87e68d9f)) (q (w 0x293a4c3c8ad0ffd 0x5c40df49918b72 0x1e846078073138f 0x22c43c083b90e66) (w 0x264441c84630bfe 0x21fc0d385470fce 0x14fc5e4886d0bae 0x215c0aa88770a82))) (q (q (w 0x294668981ab0c52 0x9dc0688c050d65 0x299c5074b999886 0x286c5ec4a67847e) (w 0x14fc2a183d11732 0x118c5338a5b08c6 0x215c0aa85b90bb6 0x151c528829d0c52)) (q (w 0x21dc29485d710fe 0x14fc5e4886d0356 0x264441c4a1b8a82 0x20e250dcd131436) (w 0x286c3ff8a47149e 0x18a442b85d710fe 0x24e450dc5b90356 0x65c0698afe9273)))) (q (q (q (w 0x225c13c8c3109de 0x1c0c23286bb0cf6 0x5542078bd90e16 0x1002528c24109be) (w 0x22cc2db845904c6 0x76c2a18597079e 0x188c2488a510a82 0x14fc2a181af057e)) (q (w 0xa9c2a3852902aa 0x2ed2528ca471072 0x5cc06988a71762 0x27342f186c102ea) (w 0x72c4ef82d31226 0xa9c1208a511092 0x14cc2a389390ffe 0x17442eb887f103a))) (q (q (w 0x2f244368a1b0ba6 0x55443b85410a7e 0x17460d5862910ae 0x24e43ff8a471a65) (w 0x18a442b85d110c6 0x6ae0d585d710fe 0x224a2e8c17104c1 0x15244a1445188a2)) (q (w 0x34c5da45d78a96 0x97249cc0d91227 0x2f0427749df853a 0x23435f4a1b89e6) (w 0x296e121825a94a3 0x11fc252842b09a5 0x2bfe343817694cf 0x1a7a5ccc45f1691))))) (q (q (q (q (w 0x10c4358420d841a 0x150c15c8ce28d63 0x10dc6274bc18a7a 0x2f065e087fe980b) (w 0x17e2621c5c11a81 0x2602670c5e10886 0x338e26284c708ba 0x344e2f182a30bf5)) (q (w 0x2f5a68ec3ad1285 0x30f43b24bd78c4e 0x34be0d5887b0b96 0x34ba699c47d1a89) (w 0x1b825ebc87f17ae 0x2f5c370c8490c4e 0x332a5ebc87f10ae 0x13c42c681e30052))) (q (q (w 0x218c2a3895b161a 0x21b42968d350a1a 0x165c2cd83d914c2 0x103c45f81910612) (w 0x229460b87590826 0x1db435d8897115e 0x172c3b887670eca 0x14cc0ed87c903a2)) (q (w 0x21dc5eb881d0a82 0x310a665c1ab10f6 0x332c4248857057e 0x34be0d58d429887) (w 0x350613b823f0b6d 0x350e2a0854307b6 0x227c4ad80c10ffd 0x351641c88770fce)))) (q (q (q (w 0x1afc038817f0371 0x69c2188427034a 0x1afe3ff81d70fce 0x354643189290a01) (w 0xa9c3ff8ab70d7d 0x1d9c4578a071a8a 0x1dc435d8d431a5e 0x17040d5887b0b96)) (q (w 0xaa411782d08d7f 0x1ffc0c085009a8b 0xa4178894110c6 0x2ed406d83f305da) (w 0x16642cb85e31762 0x20742a0853d0a66 0x1dc450386bb0fce 0x21ec2e587671202))) (q (q (w 0x21b46a286bf0356 0x17046a188391a5e 0x1dc436586bb1576 0x2f5c42b85cb0d7f) (w 0x21ec665884910ee 0x21b25ebcc430356 0x150429f852d18b6 0x131a621c1ab10f6)) (q (w 0xbb44914ccb9302 0x137c26584ee9a5f 0x21ec40e8533161e 0x7c58d44cb8356) (w 0x3e407e83d7075a 0x12426284c719e6 0x1ca40aa8413081e 0x1dbc33d88a5182e))))))) (q (q (q (q (q (q (w 0x14cc2e787710eca 0x21ec5eb8877103a 0x37449d4d438356 0x13f43ff883902e2) (w 0x14bc43180c1192a 0x1f9c2a0853d1aab 0x355e0d5887b10ee 0x355c6a181cb1091)) (q (w 0xb4c22c8ca89a87 0x14f42a18155098a 0x1b2c6a1887f17ae 0x173c3b787290ee2) (w 0x32a66ab81ab10f6 0x132a5d1c1551745 0x218c2a385f908ca 0x29844368d350616))) (q (q (w 0x103c0c883090b2e 0x74453c8c170826 0x32a42a081db0f92 0x22943b388af112e) (w 0x21dc5eb85cf0eca 0x1ffa265c1ab10f6 0x20e422c86bd1a3e 0x34dc0aa8b63098a)) (q (w 0x1dbc39484cb1092 0x21ec6548bd70b9e 0x37447144cb8356 0x310c41c884908c6) (w 0x30443187ff192a 0x21dc0d5887b0a5e 0x132c6548bd70fce 0x132e06e8bc08183)))) (q (q (q (w 0x1a5e34b871108d5 0x1a5a431c43709a5 0x25d45e0c39306da 0x132c53a84491246) (w 0x21fc060881d0a66 0x173c3b3890110ae 0x34ca265c1ab10f6 0x21fc26588390c4e)) (q (w 0x215c43f86e110ae 0x36c02186348997 0x3e420880fd01aa 0x207429983d11a36) (w 0x2b5c52846e18182 0x1cc55b81590166 0x183422c84c90756 0x14f42a18cb10f42))) (q (q (w 0x1dbc39487e7034e 0xb4c14e876d0eb2 0x173c3b886cb0396 0x55443b81ab10f6) (w 0x1b8442481cb130e 0x1dc433d8155196e 0x1dbc3948765114a 0x6ac43d88770b9e)) (q (w 0x2952370c4cb10fe 0x1923d0c0430082 0x14cc4c3cd1b0ca6 0x294600f80c1103a) (w 0x132422c82b90c19 0x295629e85430766 0x3f465887a114a1 0x19ec35d854301f2))))) (q (q (q (q (w 0x1d643b288a50ee2 0x1ca40aa8a550eda 0x6ac43d85cf0ede 0x21fe43b887f0996) (w 0x150c0e585c11a81 0x21fc42483db0a82 0x21ec2e787710d76 0x1b8637088390356)) (q (w 0x17c0c882830379 0x69c12080fd04f2 0x1ffc0aa81ab0fce 0x1dc435d867b0dc2) (w 0x6ac43d84cb0b9e 0x21ec2a0853d1aaa 0x132e3f388770356 0x3352370c3cb09ad))) (q (q (w 0x354243fc81d0a66 0x33845a4854705da 0x14f40ed81d70886 0x132c06087e70a82) (w 0x166462e4a5190ee 0x21fc38b89fb0c66 0x1d9c265881d092e 0x1d9445284110726)) (q (w 0x36c06a80c107a2 0x1d9c48088af14a2 0x29560d5887b0b9e 0x18e4146c28d0201) (w 0x1a0431e8abb0492 0x119c3d0802306aa 0x2954491897501f6 0x207429984110726)))) (q (q (q (w 0x1dc433d86bb0182 0x29441e88765114a 0x173c3b38901115e 0x6ac43d88490996) (w 0x29460bb84f68c73 0x1a3231cc6390ffd 0xb342c84a558cce 0xe3c1c983971a9e)) (q (w 0x164a5ebc76d0eb2 0xb342ff8c4386d2 0x1d643b388af0596 0x209264ac54d0eda) (w 0x151c14e82cb1252 0x17842218ce10bfa 0x3043f381db03ae 0x310a0ebc8770996))) (q (q (w 0x2f8c2fd85f9059e 0x75c43f854d192a 0x1aec0608bd701da 0x1db43ac88af0ee2) (w 0x21dc26585cf0ece 0xb4a0ebc1ab10f6 0x34ec6704825857e 0x24a643b84cb0182)) (q (w 0x21b41c9839713a9 0x21fe2488d5310fe 0x192654cabb0011 0x199c32a82a91776) (w 0xd1424b87170e32 0x32a416082c310fe 0x3f400f87a11252 0x30440e853301f2)))))) (q (q (q (q (q (w 0x1dc433d86bb0d96 0x1d944528767115e 0x6ac43d84cb0b9e 0x18e43ff883903ae) (w 0x178462341d79092 0x34c436887f032e 0x7bc13c8d53192a 0xa9c12088c717ae)) (q (w 0x304248881d0a66 0x1dc450386bb0eca 0x21242e78767115e 0x6ac43d88770996) (w 0xda42c5463983ae 0x1d9c457854d0bf2 0x6d232ac76d0eb2 0x17c14182a71946))) (q (q (w 0x90413c80fd0322 0x281c0eb82530c72 0x173c3b886bb0cf6 0x21ec26587e7034e) (w 0x1afc2e441a78356 0x21ec43b84cb0396 0x69e0d388570356 0x250a0e5ca550331)) (q (w 0x18b430f41d78caa 0x17cc248853f057e 0x69c0d584cb0976 0x126c0eb46398182) (w 0x2984436850d032a 0x9ec18482470322 0x18e46a78be304ee 0x1f240e884950926)))) (q (q (q (w 0x20742a0853303b6 0x22bc3b886bb0182 0x132c0d385cf0ece 0x7460d5887b10ee) (w 0x21242e0862d0c31 0x124429f854303a2 0x69c25d85f30182 0x14f46aa81ab0996)) (q (w 0x21ec43b87e70a82 0xf444fd40c18356 0x6ae2498942834f 0x29b20e8c46516c9) (w 0x84428841d7832e 0x116426441db8416 0xe5c1c785908997 0x14f60a887d88a67))) (q (q (w 0x25ca29fc0431a11 0xc3420845418c4e 0x2c841f745438c7a 0x111c3af463985de) (w 0x1afe0a880648cab 0x192235c34d08d5 0xe4c18847c98cb2 0x117c2f0898e8fcf)) (q (w 0xae424280328fff 0x1d1a019c5c502b6 0x22bc2a3859319c2 0x20763b687590ece) (w 0xbc40a887a10c61 0x3e407d844906da 0xe4c01a83f107e6 0x18c644983d10822))))) (q (q (q (q (w 0x339c41cc2c3155d 0xcc12387ed135e 0x110c22587df0ebe 0x18e431a83551a36) (w 0x139426f830d0a86 0xe4c01a88af112e 0x34444983d10822 0x1f9431880d501b6)) (q (w 0x1d9c4808765114a 0x17343b886bb0cf6 0x215e01a8cec9093 0x224c1e884110726) (w 0x1f9431880d501b6 0x1d9c4808765114a 0x17343b886bb0cf6 0x20743f448499092))) (q (q (w 0xb343ef80330fda 0x9ec31c815502a2 0x1e84024859d01fa 0x18c4068884918ba) (w 0x104444983930fca 0x240444b88a5006a 0x1d9c3b286bb0cf6 0x13941e885cd0ee2)) (q (w 0xfc425f8b228067 0x17343b3890107a2 0xa3614680bc8c63 0x1a0431e8abb0492) (w 0xdb417887a106aa 0xfc41f980fb0892 0x224c1e884110726 0x21262f185fa903b)))) (q (q (q (w 0x1d7a436c58b10e9 0xdb45f548778a16 0x21fe0118bea90f7 0x3ec1c98023136d) (w 0x29e4494c4490822 0x19ec3f287d70066 0xdb43b288a50ee2 0x24041e883f107e6)) (q (w 0x224a52ac5cd0ece 0xfc41f9836d1252 0x16fc0d1492987a2 0xfc18687e309c2) (w 0x1f843eb8beb14db 0x18cc6694b218612 0xd1c5368b658726 0x224c3f087d71642))) (q (q (w 0xf4445284110612 0x295406a80db0066 0x3352536c5cd0eca 0x10441c987e50fae) (w 0xea2590c443114a 0x15a404a80150786 0x21c2c586f103ba 0x1fa40838103020a)) (q (w 0x61c0ad8129025e 0x1fb415c8af90312 0xd94233836906e6 0x29b41f784591642) (w 0x1f843d585c50fbe 0x1d643b389010066 0x124452a80d10eda 0x229420883091126)))))))))) (w 0x3041e885cd0eca 0x67 0x0 0x0))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(4,25389877416323669033009156),(8,1053962173398220933),(10,1053962173398220935),(12,1053962173398220947),(13,657604719426961424),(21,7674638256168252850309),(25,54710091988563472524435541),(26,67),(28,7342691439533838475398),(37,15680047735518695325703),(59,45199187730642313031073838268944547844),(75,999912928475087002),(78,70730204196258027511496836),(94,15827675737901775355923),(96,235),(101,12081062043),(102,129757741613093),(132,1126021967399051411),(139,8302034753247350726816),(153,1004423675800354956),(176,32040223829836485148057604),(177,2941237),(178,544968543817842724),(179,12544348973408069525524),(187,1315079681447600132),(188,1315106069726666756),(197,810742502202318980),(198,68010194880076613185478804),(199,8523422683936004055175),(204,1324114368627269638),(209,9076838540037124849798),(210,126455515504774),(211,15385147574503235821645),(213,17614238573116594006839822205619388460),(215,34088887427104),(217,13134550210374361653293),(229,32040297616812779986280454),(232,12987070831176427241489),(235,13209409045030117236743),(237,13208337187768711503919),(247,544992733543440404),(250,779213455983067284),(251,102266662445202),(253,1040450275138723976),(262,15089936610131060293671),(272,16040902799),(296,1035945575865442438),(305,102266997989525),(318,31435871731117794966093862),(326,1062237786297922370295400923155),(330,1135011022027194523),(332,136903627808952),(342,37480611392548597437677612),(344,9335106447525834768546),(345,1139539361270186146),(347,262468981064678267941168398340),(349,1121527164602957921),(365,80273342496835),(369,8523224517304988532871),(370,887298196832829572),(371,896305396087570564),(372,950348591616016516),(373,124804368744580),(377,1459212463857246212),(378,1459221259950268420),(385,193520556802128),(387,1026937276964839556),(391,1468220762757849094),(392,1468229558850871302),(403,131407076245678),(421,188022797295683),(424,9445872495206566863053),(426,15053020595190753755202),(428,923326993851793540),(430,932334193106534532),(432,986377388634980484),(433,119860593524899),(446,140754200223928),(449,125908847091925),(499,619044376919506660841263349906),(522,9187532518028922773672),(523,13208945174268498165830),(524,136904701436071),(525,1121523315238346888),(528,999917878962077846),(530,9187532518029124100264),(531,14497276039),(548,1531276106215890964),(552,267426484283635827072450601028),(554,3449175),(564,262472305979671137239970709570),(565,12839492374438441771084),(588,1139548161390158005),(589,1711436586065731629),(613,1585388571379499040),(625,123709488226454),(636,1153060608197435573),(651,140754200477921),(652,140754200355041),(653,27716468789),(656,130857387475110),(658,139104932700348),(665,13577312602189103489072),(670,544997684298629137),(671,2619734905938841247748),(672,1139545960756265150),(673,1012738319093439253098075930628),(683,13429734148748914294828),(684,307042983687532610109160570929),(685,13429788191944442740780),(690,130307430383788),(691,138554371571884),(696,1648379043718479918),(697,1648378493358686254),(702,1040432680804884615),(720,1878068121400131634),(744,1387199398966370324),(747,2292182188181463838263381710028846),(748,1108005919353659542),(750,140754200305848),(754,1819522427433730106),(759,135255903944891),(777,1157556511042060466),(783,140753462083774),(784,37783101318059662709923844),(791,1751936540138848260),(792,36573843403011260618022932),(793,1769950938648330244),(794,1787965337157812228),(795,169337474949173),(796,881516070503235683983752314957),(797,1823994134176776196),(798,1842008532686258180),(799,623997044066210344282984095880),(800,15385147558008749203476),(801,68725651447861),(802,24764162152),(803,3579091736498750930976),(804,11843318661460032880688),(805,990912327162527892),(806,15384953880132746117139),(809,3252489),(810,15237452008780970213426),(811,3318025),(812,3350793),(813,3318029),(814,3318031),(815,3350799),(816,3481873),(817,3547409),(818,1751958533056086060),(819,1769972931565568044),(820,14352044320389790793794),(821,3252501),(822,120960709206164),(823,3350805),(826,3449113),(828,3514649),(829,3547417),(830,3186971),(831,3318043),(832,3350811),(834,3252517),(836,3350821),(837,3186983),(839,3252519),(841,3350823),(842,14499618272979467206722),(843,307041169819187842248950251586),(844,1783483730447679532),(845,14942340130748496445506),(846,1819512527466643500),(847,1842030525603495980),(851,9076798003793396162710),(852,810740300292784213),(855,115154169283443240294711316),(856,1013430876867526816),(858,3449143),(861,3547447),(862,120960709206197),(863,1188968444171698180),(869,3547457),(870,3187039),(871,2292174755704676234238832587186222),(872,3252549),(873,3318085),(876,3252551),(877,3285319),(878,3318087),(880,9445746397716004733073),(881,3285359),(882,14610298737421724516418),(883,2990417),(884,3318111),(885,80273342496875),(888,92368775725188),(891,1878051627853299732),(892,188570271088672),(894,4612100396326377136148),(896,32988570320904),(898,1153060609338491102),(900,9445872500154570481824),(906,1026900988382969956),(909,954843394345042004),(910,1134987379439861884),(916,3514721),(917,80273342496880),(920,1032479775865302696979031826500),(921,3449189),(922,3481957),(925,309521886228302928163606331430),(927,3481959),(931,262472305868950137102397882384),(932,1153060606586691772),(935,963850593599782998),(936,1035908187637710950),(940,3481969),(941,1008886589873487968),(943,1860053722890649650),(944,810728206269186100),(945,544992733543399456),(948,1697925787183579228),(949,12581165904211053658180),(953,9335065928322052685958),(954,1117012568181407864),(955,53332018708533),(956,9445872513899271258316),(958,270245118056071188),(959,77380587534779240031101076),(964,77380587534781988810170516),(965,8449437547607555735699),(968,238048294338592),(969,544992733677715488),(976,1540401502701559815),(980,7674633757517434462344),(982,12839492372788973043793),(984,2302073),(986,484579372508127609298420768501293839138852),(987,1153058408905744532),(989,1031445275242807444),(991,1108012517094137991),(996,1841981044291584004),(998,1153060609606910157),(1000,138554371711148),(1004,4464621029774370013201),(1011,1468229559991721990),(1016,1026919679208005684),(1023,563016479982395452),(1028,1135032458745421929),(1030,1026937271394050132),(1032,126451958227045),(1034,9335079445721628975314),(1035,16711950552),(1036,15680218908594258329636),(1038,583981373029937081151360881696309609250836),(1039,11400641839687277518884),(1040,2213848007116409045024),(1042,175934678728736),(1044,1116972980930379896),(1046,1153045214162190481),(1052,767554864691482100711636910084),(1060,1711436585125773371),(1067,3763487110841554223108),(1073,8302034753247149424800),(1078,13577299093590050144336),(1083,124826092344680293780045863),(1085,30226576895548098724544516),(1087,30225949706249592599814150),(1091,12618036870511105556559),(1092,1139548160517644476),(1093,1139548160517644349),(1094,2892057),(1095,101167217877125),(1096,846777897163497605),(1097,188022797295701),(1098,1878069770868924493),(1099,3416421),(1100,13171484235866900856880),(1101,154487692648518),(1102,423386198426517512),(1103,169330495422517),(1104,1108004270019068111),(1105,972895731106570438),(1106,3383639),(1107,3383607),(1108,18858098726),(1109,34088417493012),(1110,46733405364256),(1111,3416445),(1112,37782916796576829731733536),(1113,37783433354953239219109920),(1114,130857387319462),(1115,140753462083795),(1116,391859901523296276),(1117,20804755518),(1118,1013432525396541492),(1119,188022797295667),(1120,170979897262150),(1121,1130524467246309524),(1122,9076798002144061571207),(1123,20804255797),(1124,139104060448981),(1125,1067471872701530248),(1126,999917878962176150),(1127,6936791021115222950025),(1128,846776246486589580),(1129,1747442840008957956),(1130,972894631594459269),(1131,972894631594729605),(1132,309521886228293921513503588400),(1133,139104932954332),(1134,1121531561642467497),(1135,13208364209916567396422),(1136,977380083239649332),(1137,423388948346871828),(1138,1445724207111176252),(1139,32040039506532928642973762),(1140,140754468700348),(1141,2892087),(1142,130307430326444),(1143,139104932790456),(1144,139104933036248),(1145,8265114190719165972576),(1146,3121461),(1147,1153058408301502633),(1148,111225640025578959729721392),(1149,1445708813008764960),(1150,2941271),(1151,123706870472837),(1152,3416405),(1153,29319808824936074953621524),(1154,1878030185027371028),(1155,3448953),(1156,544988887400448032),(1157,2892119),(1158,1315079681447600149),(1159,1108012517094514854),(1160,2892097),(1161,421967749342159459622588177011004198264836),(1162,1040450275608510614),(1163,3449173),(1164,1013428677710069965),(1165,3407993),(1166,2531449),(1167,563016480385048643),(1168,1013431976714764496),(1169,544983389372448788),(1170,140754468831420),(1171,3579091732649117876256),(1172,6937425968304303876752357196316692),(1173,122060287959175),(1174,20804182054),(1175,139103322210492),(1176,2629753),(1177,66524614623264),(1178,136905708282040),(1179,2629943),(1180,51509735027119074660960470826538598421),(1181,66524010545172),(1182,990910679573176468),(1183,9335178522163913654413),(1184,169330495365156),(1185,262470492037476332793191841836),(1186,103366442524819),(1187,968383332164452484),(1188,126035128867289459990429732),(1189,1013430876867567764),(1190,1153060609606779061),(1191,1139529467276443796),(1192,999887088206897294),(1193,118761014739080),(1194,3416373),(1195,14020088513050473963612),(1196,1121518367436087446),(1197,14020088513050473963580),(1198,118761551667347),(1199,414377899525931028),(1200,66498779274588898083504276),(1201,69219120699700039325655188),(1202,3514709),(1203,16980582584),(1204,1153058410314768553),(1205,101166412488840),(1206,28253823080),(1207,130307430383781),(1208,15384967400829514850324),(1209,1153060609338359998),(1210,4464580490782332067860),(1211,3383655),(1212,9335052421375286984858),(1213,3514711),(1214,9334975842585475760268),(1215,16711950520),(1216,123314603042287727034376258),(1217,1153060609606820021),(1218,138554371571901),(1219,17614238573116593933007782423428120580),(1220,37782916774054981290737684),(1221,1108004270019068054),(1222,125909249663140),(1223,563017031751532604),(1224,16711852216),(1225,9076816019291618558130),(1226,14020088513050473570349),(1227,118761551667348),(1228,13134568226422339821604),(1229,1445688469291941908),(1230,963839047049715798),(1231,1648379043718479911),(1232,1261037034869424133),(1233,11806425173860825923616),(1234,15790975944126590918748),(1235,125909249728676),(1236,9076816018191502762162),(1237,32988570320916),(1238,37783433305411993916112928),(1239,4649875535349972493186543013738974340112859142),(1240,9298212981371668365508),(1241,959382182504931349),(1242,169328817643556),(1243,262473514794756239832709087236),(1244,7708197100478707265419444872511524),(1245,16980336855),(1246,1139536614974398660),(1247,1139536614974398628),(1248,9335160511064274591891),(1249,170428463489062),(1250,7822234720708013883476),(1251,828759099801927717),(1252,12416516149),(1253,1540282755446382662),(1254,2287666510258040471572),(1255,1544788004811014176),(1256,13208364209916567248966),(1257,9335160511064610136211),(1258,15237506058024617959494),(1259,140754200477909),(1260,136903761199188),(1261,138000387637410),(1262,990895282853150867),(1263,1387212592636117012),(1264,4612235516959112167456),(1265,227054990278726),(1266,423386199231971366),(1267,423386198426689574),(1268,136903761657940),(1269,9076798003793396162695),(1270,1400652473018236948),(1271,1585329197751713809),(1272,1585381974309830688),(1273,37783433354950489835978772),(1274,563000536660877332),(1275,20804427814),(1276,940889140318006132845229064284),(1277,15385147574503101579341),(1278,175933739221024),(1279,1531305793096949828),(1280,17181909207),(1281,8634116660276118233255),(1282,176473763905544),(1283,3547445),(1284,1711498158918287452),(1285,114860497212369227316109332),(1286,15200680126069894455316),(1287,4612172457770383466516),(1288,940942028867007175288410374204),(1289,1053946228801650850),(1290,15385147558010427047996),(1291,3023201),(1292,279807093712985204193264795680),(1293,881501563393400308432514744324),(1294,141303955292272),(1295,7221171720673890716718013046562884),(1296,1126021967399051474),(1297,14765744338),(1298,14765744343),(1299,2810165),(1300,2531609),(1301,936845489248239752),(1302,1387155418031472676),(1303,8707709976289488437393),(1304,846776246755033139),(1305,1126004373065261234),(1306,1139536614974136484),(1307,3394583760615424393224),(1308,21542207508),(1309,391858252256002086),(1310,139102651064525),(1311,18791604256),(1312,22884384788),(1313,414377900465455124),(1314,1126035162746544318),(1315,68725986992181),(1316,1153060609338491070),(1317,20805312550),(1318,1031448573509214404),(1319,136905708183736),(1320,7221260808527771840269031099957252),(1321,1121523315103932585),(1322,54710091988563471920439316),(1323,1031448573777313925),(1324,34088081997856),(1325,1387141674538803236),(1326,7674638264415596716168),(1327,8117414164280642797713),(1328,69823804902881143901438114),(1329,309519165960709828213360525348),(1330,1040455223679320279),(1331,1013428127954239648),(1332,139103322136766),(1333,31435871780660140451610662),(1335,279807698323500494243930439716),(1336,136904701575352),(1337,1108012517093335079),(1338,66526292648006),(1339,544992735825420370),(1340,544992735825420373),(1341,1842030525804879918),(1342,1035945576267300947),(1343,1108012517093875847),(1344,544992735355617350),(1345,1022420481855627428),(1346,127008962322567),(1347,1022418282630906004),(1348,1013428677844189334),(1349,127008761372838),(1350,15348200036564627947600),(1351,936845490254913671),(1352,1031425481885761669),(1353,13208337187768912715823),(1354,1040450275138142343),(1355,1013428677844287638),(1356,23958855784),(1357,1126035161672564847),(1358,13208413748962578186278),(1359,1071978770998018193),(1360,9335065929974743187604),(1361,1031448571361468580),(1362,309519165702405850142901403680),(1363,1396256638483808379),(1364,111225344864159682825683021),(1365,77380329307384902554321058),(1366,137451571470517),(1367,767554864691482108957974118404),(1368,1657386792460812336),(1369,968371786755506323),(1370,8302025743848535875744),(1371,14429888659),(1372,307042076661112988414421516332),(1373,20804255763),(1374,18791800852),(1375,1531277205727518788),(1376,9445872502903752286414),(1377,1540401502702059582),(1378,1108004270019068102),(1379,9335065929974743187652),(1380,7969930302377627287687),(1381,990910679573217461),(1382,15385147564608570695757),(1383,118761685926095),(1384,1139529467276443853),(1385,9335169512216416657528),(1386,7674638256168252833925),(1387,936845490254913669),(1388,13577871053491706593360),(1389,70730204146703035830247557),(1390,6494033124651959435400),(1391,6494033124651959386247),(1392,12987016787981905797152),(1393,16913375373),(1394,16980582615),(1395,12987070831176964505632),(1396,208924121587772),(1397,1032479775865302696979031826468),(1398,208915598762076),(1399,972895730905170070),(1400,208915598639163),(1401,1126030763626258622),(1402,9150521906049252991096),(1403,186923151433795),(1404,9150431836806961201300),(1405,277330608654923736974124138512),(1406,127008492937429),(1407,1819482839713095684),(1408,1108007568553975958),(1409,1603340298196131876),(1410,20804149295),(1411,14020966716625668907040),(1412,114861087508177387602452557),(1413,14021056788617746849869),(1414,4612231016111485501508),(1415,544994935452770340),(1416,886471457437845056170932953120),(1417,66522601127944),(1418,66527433064456),(1419,13134568226422474448964),(1420,13134550210374026240036),(1421,20605184100368234123130393486312914948),(1422,1153060608130326709),(1423,13134568226422339960883),(1425,66527433064468),(1426,1108016365720871127),(1427,990910129817288852),(1428,309517049676330112222436499502),(1429,114861087508177387602190381),(1430,1026940575633997924),(1431,76171551124786455334600894),(1432,127008023158934),(1433,20736901140),(1434,990909030104334517),(1435,990910129817288885),(1436,13134824933800324931652),(1437,1603340298196131908),(1438,1319612968828518444),(1439,136348636741648),(1440,23689691144),(1441,981902380337037398),(1442,1837520880809984078),(1443,1108016365452378302),(1444,1531274456948449348),(1445,34088887255060),(1446,1139547059999326328),(1447,76473266007791356970631330),(1448,29058400264),(1449,37782769240641937435402317),(1450,1130538762374013094),(1451,9445840982105011241158),(1452,2941239),(1453,34087410860040),(1454,1121517267924459668),(1455,139104932954300),(1456,111225787599528250737033264),(1457,12987070831177568526368),(1458,237713202851742585349885444100),(1459,3579091732647238598664),(1460,1139510223473770644),(1461,119860593524848),(1462,27716468786),(1463,34088887402544),(1464,7859209291242790887558),(1465,118211795656837),(1466,972891882479747205),(1467,118761014304901),(1468,1711436585126035547),(1469,118756383268933),(1470,563012082002665504),(1471,1121518367436087431),(1472,972891332254245000),(1473,1589821251701473300),(1474,8265114235804377546888),(1475,15436906723),(1476,118761216065669),(1477,8412688191693260423366),(1478,1711471770639106140),(1479,131407076245695),(1480,9224385468831423414426),(1481,69823657410009289765077124),(1482,8117490733720645304465),(1483,6493974569610130817159),(1484,1531292598890307652),(1485,544988887534764064),(1486,941318849084227616),(1487,108210667240147478122979360),(1488,1441220603456888864),(1489,1441220606745362485),(1490,8052998058602518856342548165001220),(1491,32038674276312695781498884),(1492,1711436585126027349),(1493,33853944789819434383802372),(1494,56494461720635688689786308427396980797),(1495,1607835650211070020),(1496,170431214927919),(1497,170431214927879),(1498,51509735027119074660946957828498800644),(1499,7261909808262209505806627541467175),(1500,13208337187768711651407),(1501,175925887344657),(1502,4464580473187327016977),(1503,120411020517574),(1504,2515281263158860604197090915557442),(1505,1531279404817883141),(1506,4464580493531446640672),(1507,4464580493531580956704),(1508,136905171460322),(1509,1711436586065690677),(1510,1697910392141512736),(1511,9445746397715736682656),(1512,1153045214162182304),(1513,9335065929974743072916),(1514,12654975401803033411664),(1516,3579091739247999860768),(1517,125355600846953),(1518,227055460081749),(1519,111225344855152483302244369),(1520,34156139369260889183354897),(1521,8255381566),(1522,37782510954696409709248544),(1523,8449491592453157060756),(1524,108864805601361),(1525,30225949706249592599789572),(1526,92367097765991),(1527,126455112474729),(1528,9335178527112722612397),(1529,1153058960070656095),(1530,140754200355000),(1531,129757876101316),(1532,99517077823622),(1533,959366237707739270),(1534,12654934865557425012774),(1535,7969930297429825036421),(1536,136904701567160),(1537,139104932839614),(1538,8302034753247149031569),(1539,1031448024491663570),(1540,423386199433150484),(1541,9445872506202488479932),(1542,267426484283635822124312592404),(1543,13134590746619634556964),(1544,436899747497435168),(1545,563003285842878496),(1546,153937332576288),(1547,227055460081702),(1548,544986138151632964),(1549,981901280825409620),(1550,3088695),(1551,130307430383757),(1552,130857387704518),(1553,8120680501),(1554,9224493560170953719986),(1555,169328817643540),(1556,990910679573217413),(1557,15053034108739421585474),(1558,1153058410315129045),(1559,15089819494550180372486),(1560,18791276564),(1561,176477455401030),(1562,169333179981877),(1563,15385147560759206117436),(1564,3375225),(1565,1053966022494265479),(1566,227055460081726),(1567,120960776315013),(1568,633901773896631326170330546338),(1569,111225344855152483034046512),(1570,16980582616),(1572,8449455562006669369492),(1573,8302034753247350751377),(1574,1013431976714756241),(1575,8302034753247350358161),(1576,959359089606967428),(1577,15503999183),(1578,15385147558008279416877),(1579,23018848306),(1580,127008962683044),(1581,130857387704535),(1582,1697904893777821703),(1583,1031443076219551892),(1584,1468229559052197894),(1585,8120434696),(1586,1112492474403037348),(1587,1040450275608395912),(1588,15906668685),(1589,129757741752484),(1590,16980385980),(1591,16980385973),(1592,8449491594652180316308),(1593,74357719556396108056346774),(1594,1544801748974714930),(1595,140754200355032),(1596,972894631594926228),(1597,8120434708),(1598,1076479072090505349),(1599,1013430876733325460),(1600,34088887402528),(1601,562984041838952480),(1602,9076798001593970114695),(1603,1153045214564942040),(1604,1878068121400131637),(1605,138005421342951),(1606,188031454339154),(1607,140754200232147),(1608,9445859000901500125390),(1609,633900867165355115403380719776),(1611,15101255815),(1612,671102870770851908),(1613,1031445275444158612),(1614,990910679572709523),(1615,66524480405536),(1616,1116972981131706488),(1618,1031443076219043987),(1619,127008962543780),(1621,125908511531156),(1622,1139536614974202029),(1623,125908377297060),(1624,7464798320405253631385951831597073),(1625,16711868600),(1626,29058547750),(1627,12987016787981436035104),(1628,118752692199493),(1629,1153060609606721724),(1630,123314344747336099095494722),(1631,8744783632612264771732),(1632,77380587534779238151618708),(1633,11363649242107861958661),(1634,1139545961628704990),(1635,140754468692149),(1636,188022327394323),(1637,8276094662233603991441755060322336),(1638,170428396429350),(1639,188022797328471),(1640,188022998655063),(1642,32040076422541273222185026),(1643,107598567378292548068548676),(1644,999919528229519510),(1645,20804059155),(1646,127006881996966),(1647,9224480049371601682607),(1648,1711436585126060123),(1649,8276094665860639745236720700375072),(1650,500916249433740747871160036878566971506754),(1651,1711436586065559597),(1652,999917878961578119),(1653,3969686470582679748221268326546125840978395172),(1654,30830486412040401280090116),(1655,8634089656273022886021),(1656,1022438075987951764),(1657,1585320401457225760),(1658,972894630789054597),(1659,30830043577577798159613956),(1660,12876304794493026664514),(1661,2515281262251981731508037960171586),(1662,7896165820435117408342),(1663,262463237744553761983627837444),(1664,1747451633954234372),(1665,18611342099260499994968268333337944110),(1666,3136225748696426758176),(1667,6789194545579271716903),(1668,2435051291319650533380),(1669,139104932970718),(1670,1008926177124515936),(1671,262470492037476332790507159556),(1672,1697917539638370342),(1673,1711436585125765173),(1674,1067474069577007252),(1675,71939720383737310022566057),(1676,1040455773166313607),(1677,119687567288493311217205314),(1678,18777495616067495222851165422361100332),(1680,18777597050402363529304283675741339692),(1681,262474119257666047147430658054),(1682,81921737293856),(1683,153937332576264),(1684,102767402561860751554420756),(1685,29058301960),(1686,20771479616327491572077834781940203566),(1687,887275652884635668),(1688,107761266991175),(1692,69219120699712129926496288),(1694,269899643983874462136911577092),(1695,66526963531824),(1696,11438107360861863166014),(1698,1441220607819104301),(1699,815249400095998013),(1700,66526963548208),(1701,175928370511920),(1702,846777897163456563),(1703,207263780880446)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2714592,get4 s2714592 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2714592 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x32f41f783671789 0x3f4021863d06aa 0x1f5c01981550926 0x24043b8867b0fca) (w 0x295406a80db0ece 0x224c1e884110726 0xce2e68765114a 0x98252ac1551789)) (q (w 0x1afa536c2a502e6 0x20743b746bf8086 0x22943b8867b0d76 0x24043f287d70eca) (w 0x1f5406e85cd0ece 0x1dc433d89290066 0x1f943eb8765114a 0x1d9c48087d501ba))) (q (q (w 0x2122019c0330b9a 0xa2c3af4b218542 0x311e313898297af 0x325629d85390ebd) (w 0x328e1c683950b15 0x1b92654c08d00b9 0x296a669c46708be 0xd142354a5b8546)) (q (w 0x347e286858a88d7 0x21ee1f8887b07e5 0x17e2045c20f0115 0x189c42c420f8b32) (w 0x1a5c1b98c429a67 0x1a1a621c5330886 0x331269ac2f50da6 0x77269bc5bf0aee)))) (q (q (q (w 0x30431f41dd8182 0xace06082b28c7f 0x26c2509c0c11425 0x30415849b18182) (w 0x2aae0608aaa8563 0x52008c0c10021 0x30400c40158182 0x2b6e0608ada8033)) (q (w 0x310204ec0c10139 0x30420a4c418182 0x10960608424882b 0x2d3a61dc0c11875) (w 0x3046774b4f8182 0x345e0608d1699df 0x1d7a060c0c11405 0x91c5eb4a03848e))) (q (q (w 0x34ee576887c97af 0x26da501c5e31405 0x35460138d43806a 0x33526a9c0110ec1) (w 0xb0c34e4d558726 0xe1c68a85649aaf 0x1c726acc12f0c1a 0x30ec0088d5b8032)) (q (w 0x35626aec3c5077e 0x5da6acc2b90bce 0x151c57585ff03ce 0xe5c46f4d5f915e) (w 0x358e18484109ac3 0x31726b2c2590bfd 0x35946af4d678482 0x3596457854715d6))))) (q (q (q (q (w 0x2f9a6b4cd67185d 0x546a94be78302 0x5a41374d538032 0x2e341384d6b82da) (w 0x13fc28185b30a8a 0x125a5c6c3ef05da 0x1bc26b6c345068e 0x7726b7c0110032)) (q (w 0xf446b44d71858e 0x3f43d086349ad3 0x1dc433d86bb01aa 0x24ca6b9c765114a) (w 0x1a726bac2c3160a 0x35cc68d4d77960e 0x295401383670982 0x2bdc1e883ef12ea))) (q (q (w 0x2bde2e387671202 0x35d46b9caf11aed 0x35de03c803c9aeb 0x2f8a6bcc2a70bfd) (w 0x22bc0d385ff0596 0xf4448083ef06de 0x35ee2cc825a97c7 0x10426bec03519a9)) (q (w 0x2bdc6be8d7f8726 0xf442e38765114a 0x26bc41c8cec9afb 0x22bc6738af10f42) (w 0x33b241cc3d10822 0x9ec4d7c049155e 0x35441c80fd0596 0xd42fe8ce70822)))) (q (q (q (w 0x22bc3b8867b0d76 0xfbc0138765114a 0xf442e387671202 0x35f4225834d12ea) (w 0x17c6ae833c9073 0xbb43b8867b01fa 0x1d9445284110612 0x1cc19e4ce78b8e)) (q (w 0x104418482ed1aba 0x5443d38765114a 0x24041f7885d19ce 0x20e41e885c70ece) (w 0x2bdc0198d7d0882 0x2f8c3748d7499cf 0xd1c1a288af092e 0x1d944528d7e868b))) (q (q (w 0x20e25f1c3d10b8e 0x1aec3658af7068a 0xd162e387670ee2 0x1384439830d16c9) (w 0xbbc434818109fe 0x3542088ce7068e 0xbb401383450fda 0x1d9448088a507de)) (q (w 0xf442e389750ece 0x356a41cc03515ee 0x1a72673c011002a 0x20126adc29f054a) (w 0xfc41a28d5d81ba 0x20e42e387671202 0x3743fb434587a2 0x35d66bd85fc9073)))))) (q (q (q (q (q (w 0x5e26bec6d305e9 0x233c19f4d359a6a 0x137c2d08d81847e 0x360e2e6876707a2) (w 0xc246768d8118b9 0xfa421f82b91b06 0xcc2e283d10812 0x164a6c0c3090b9a)) (q (w 0x360e1178bbb0776 0x33542258c471b01 0xd142f384110726 0x2f0c3b288a5006a) (w 0xbb41f880d501a2 0x1d9c48083ef05de 0x360657b83d10b9a 0x21440c082b918e1))) (q (q (w 0xbb41f880d1188e 0x17343b3890107de 0x2bdc1a285e707a2 0x13ca623c0331b02) (w 0xb1c30f4c7189be 0x361606e88009b03 0xaca6c3c0dd0ff1 0x162c4b585691b02)) (q (w 0x135426b83ab066e 0x3614242862702b6 0x124449786070a8a 0xa0c019876d0eb2) (w 0x121431385e70b8a 0x24041f88af71072 0xf4462385cd0ece 0x1fc2b24033868a)))) (q (q (q (w 0x4bc306807d066f 0x16fc1638cde868b 0x311e2b4861e95ef 0x337e2c582290ae5) (w 0x2c6a6c0c4791a19 0x362606d80fd0f42 0x12fc2318443006a 0x1dc433d86bb08c2)) (q (w 0x12542e38765114a 0x2a026c5c6310066 0x2f8c66a4a8187a2 0xcc2338443006a) (w 0x220c66f8c4297c7 0x1c6438f86e30a86 0x1a5c1b48373092e 0xfcc06d80d50886))) (q (q (w 0xdb448088a50eb2 0x1a5c3b387650eda 0x2f8c54083930b9a 0xd4019844307a2) (w 0x3542a1857297c7 0xfcc371820901b6 0x1c6438f858b1886 0x22943ac836906da)) (q (w 0x1db434b84971202 0x171c1c987670eca 0x18346998a810a8a 0x11641e882b9129a) (w 0x17cc6c580330886 0x362c5f180350bce 0x1b8e15087928d2f 0x329a38cc54709ed))))) (q (q (q (q (w 0x119c66a4be38302 0xcc66fc44308c6 0x18c26c6ca810726 0x110c25f84611b12) (w 0x19ec35d8a810726 0x17343b288a50ee2 0x18c40ad87f68c63 0x362601987ef1b1a)) (q (w 0x1db43ac82331885 0xf2c3c786310b9a 0x189c6c484d71002 0x363440286310fee) (w 0x1fbc01984590922 0x24405546318d2e 0x310e03080fc8d2f 0xcc231880f1b19))) (q (q (w 0x18d41468aba9b13 0x35a412f83f30052 0x1dbc1e88d670482 0x24043b88a070d76) (w 0x24a2146c6810ece 0x1d944528681903a 0x1aec33d87671202 0x77240ec76f0ee2)) (q (w 0x4bc094807d020a 0x30bc1f94d698566 0x335424b836d0e3e 0xa343874c2f8886) (w 0x110c617846b0e26 0x1d9c48083d11ace 0x362c2e68035051b 0x11ae31880331b12)))) (q (q (q (w 0xcc14680351b19 0x173401a846b0976 0x6041a240338c62 0xae413682730b5e) (w 0xce0198a78851b 0x2d409782370565 0x13c21a2c3c700fe 0x2a4c16a446b82e2)) (q (w 0x1c3e1bd833c8c63 0x18d2389c5b309f9 0x5cc12d4c2f85e2 0x13c0da4d89854a) (w 0x2bdc2d58a609b17 0x35ba6c6c1dd0182 0x8a44994d6f802a 0x82c0cc4d8f8586))) (q (q (w 0x364e66d8abb1b23 0x5ec04385af127d 0x9cc097826d051a 0x1540a340879122) (w 0xa6c0ee40558292 0x24fe36e8310851b 0x36c31e4d958d22 0x137c31c4d9781aa)) (q (w 0x96a6ccc8971202 0x79c0bc4d9b83d6 0x125c36686ec9b3b 0x162c11984bd0776) (w 0xd3c29a88751562 0x25d429b83530692 0x2cec62488608693 0x2d92366c0d107da))))))) (q (q (q (q (q (q (w 0xfcc07d87a10046 0x17e414e84630d9a 0x206c1a985350bf6 0x1aec3f287fd1502) (w 0x225c48087710cf6 0x8fc3b288a5115e 0x17343b385a10492 0xcc29c83d10a76)) (q (w 0x604581886086a7 0x3445b446cd82e2 0x1d641a9887d0692 0x14ec2d0823f0eda) (w 0x225c366853907a2 0x1f943fe85cd0ece 0x1d9a1a4ca790066 0x14ec1e885c71912))) (q (q (w 0xce1a480330a72 0xf21a4c2ed0679 0x5221a9c50315c6 0x189447446cd8442) (w 0x206e0be8a348ddb 0x1dd2474c04f01e9 0x30bc1f9497588e6 0xc342d08d970492)) (q (w 0x29e648083d109be 0x18ec3798d830d39 0x18e401482490a86 0x303c277875f1406) (w 0x363443884df061a 0x104444983090726 0x229448b87330eb2 0x1dec3c087830d96)))) (q (q (q (w 0x1f3c1e8895b0f0e 0x335248bc5470066 0x1ae4566897b1afe 0x2a32540c3d10d66) (w 0x143466a8acd16a6 0x3352546c5470726 0x1c1c566873f1ac2 0x9e454684110e06)) (q (w 0x341a540c3d11502 0x17c0a887a5046e 0x5c41f680fb01f2 0x9e427784f10bfe) (w 0x1aec33d8897115e 0x2a04449870b0e06 0x16542f08af710e2 0x151c48b85990bbe))) (q (q (w 0xabc15a82031102 0x1f3c25d829d1426 0x2ab2558c0330956 0x6ea4edc1dd13b6) (w 0x2fc07a8ca100ae 0x1024019817b04e6 0x2bdc2bb8b54955b 0xe4c24b4acd8b7e)) (q (w 0x22943c1841119c2 0x2b325aac72f0e6a 0xa40bb4acd833a 0x2d9626f8c0f09de) (w 0x2d943978b5517b9 0x1c7c3418acd10e2 0xa84154869f0cca 0x276c0ea8203122e))))) (q (q (q (q (w 0x224425d83d1155a 0x22042a380351562 0x245e01987cf0956 0x2fc10c8ca10369) (w 0x5c463282730c46 0x225c13c84f10322 0x224c38587030d76 0xb1c56688711502)) (q (w 0x16542f08aad13b6 0x151c48b85990bbe 0x12ac55888911102 0xcc3e784bb006a) (w 0xf4452083f2922f 0xe5c5ea84109483 0x2ab666a8393071e 0x2d961e5823915e9))) (q (q (w 0x2ab433988af19c1 0x290460480f905de 0x38c5b287a502a2 0xf440bd827301a2) (w 0xcc44085470976 0x40c04a882897ab 0x276c16381470296 0x12ac558889117aa)) (q (w 0x245c01987cf02b6 0x280c34f4917806a 0x17fc458877b1302 0x137c440854716fa) (w 0x284c1018acd10e2 0x304c01987cf053a 0xf440aa8bd90922 0x229c5534a0388c6)))) (q (q (q (w 0x9cc06889f3141a 0x150c4c04aa798ca 0x132443880d501b6 0x1c0c3918acd1862) (w 0x5ec57589db0ce6 0x18b42a38aa702e2 0x304c2488a031102 0x1f3c1e8815517b2)) (q (w 0xcc42d84630be6 0x2d3a48bc917006a 0x23411b80ad066e 0x38c4148b6515ea) (w 0x1e9459f83cb010e 0x1f3c15c889102a2 0x53c019888509ca 0x221415c892e866f))) (q (q (w 0x135a501c45910b6 0x12ac3bc860706f6 0x280a553c5e70c4e 0x3445214a038066) (w 0x56c19b80871563 0x216c50184850572 0x21e019888507a2 0x1b2c4a182c105a9)) (q (w 0x2864396854b0a92 0xb561dc82330992 0x336a19bc4b10ee9 0x348c2c586350a1a) (w 0x346c01f88a70eb2 0x19c433b8495097a 0x22e4604882905e2 0x3440718a4101f2)))))) (q (q (q (q (q (w 0x280e019845b08c2 0x2bdc44b8c0f10e1 0xe1c2c981330eae 0x276c2b283b90466) (w 0x5640b8817b0f4a 0x15145018d5904e6 0x116415c88910c1a 0x179c0aa84e50f9e)) (q (w 0x1c8a1c3c0331102 0x26041aa84c91b32 0x2bdc01f88711b2e 0x5ec12689db1052) (w 0x290c068827304da 0x124424984951122 0x22041c38bd90572 0xf4404381550bce))) (q (q (w 0xcc44287cf006a 0xe1e11987a4810f 0x6d2043c917010d 0x87410c814b11d2) (w 0x16bc57b86230442 0x6043c5826f0b52 0x15441441b5858e 0x6d407180e9022a)) (q (w 0x284c0ad82c70956 0x216c02ac4090f9e 0x19e44bd8928822b 0x6d635986b91202) (w 0x1a3c19385050331 0x77c4a186990716 0x362c0a548e993b6 0x188c47480950432)))) (q (q (q (w 0xb0c0c8815b0956 0x9dc13c82bf0582 0x16bc414803f036a 0x224406880e3047e) (w 0x4541398c6504d6 0x1f3c01a846708be 0xcc42d88670302 0x17842a68cd4812b)) (q (w 0xb2c2fe85ff0a66 0x9dc3ac8785059a 0x290c0da86fb12ca 0x34411f88e307e2) (w 0x220402a827304d6 0x60401a83d1012a 0x156019885b10ce 0x16a42d782c7165d))) (q (q (w 0x1244139826f1426 0x5545218bd901a2 0x17cc0c087cf07a2 0x285204ac4630976) (w 0x25402a411585da 0x156019808710ce 0x9da04ac06715bd 0x2212135c2b91a9a)) (q (w 0x245e01988e998de 0x3392501c55f03b9 0x12f43ac82bf1536 0x19dc13583930922) (w 0x6d445c8c0908c2 0x3444818a431862 0xae41398c651102 0x22141e881550bce))))) (q (q (q (q (w 0xd448b885b0066 0x15401988670302 0x8cc5524055810e 0x1cb44f88338810f) (w 0x9ae33d82ed0612 0x6f248bc5771791 0x284c4ed49f1846e 0x2a960eb863c9537)) (q (w 0x284a56fc88706aa 0x2cbe1398a87122e 0x1d725a7c3810acd 0x15945af4bd58d96) (w 0x2ebc2794c2f8a4a 0x312610c81bc975f 0x9da644c22f0b25 0x6440dd4b1f963e))) (q (q (w 0x112c4f94d0780be 0xd526b0caad0886 0x1246764d7f9b2e 0x229413d84111b07) (w 0x362e39c872f0d76 0x16744a486b304ed 0x362c38c84f107da 0x36361e880d501b6)) (q (w 0x3e407d86bf0821 0x2eba35fc67912f6 0xd546698baf85de 0x35406d8d970c6a) (w 0x34ae695870a9b33 0x9f26cfc05f01f5 0x2d5213ec30d032e 0x229444985430e3e)))) (q (q (q (w 0x9bc0b88c0f0e5e 0xf4406880d501b6 0x25fc02a471f8a8e 0x368603582e296ab) (w 0x368e2dc862512d1 0x9cc125817b03b9 0x2aea6d2ca1304da 0x1afe31e86bf0d72)) (q (w 0x117c1f68aad08a1 0x11462a383d108ce 0x104444985e11519 0x1aec452875f04f2) (w 0x11442ff87870ef6 0x1d7e26f854707a2 0x1d6c546c03f0c75 0xa8415488910d3a))) (q (q (w 0x8fc126875f053a 0x80c06d80d50e3e 0x1c7e3e080d11b4a 0x13c418489e30e5d) (w 0x15dc0b884dd1a2e 0x1c7c4298b2f122e 0x3446d281cd03aa 0x21642a387c107a2)) (q (w 0x1cc11b89c68e3f 0x54444b8799181e 0x1d7e4498c090e06 0xbbc3e08a131ac2) (w 0xf442a384df181a 0x30341778aac938f 0x278e22f83d10a8e 0x1e6404ac2390129)))))))) (q (q (q (q (q (q (q (w 0x1d7c0a7815113b6 0x2a023afc7c11812 0x278c4f98a0f0bc2 0x22444a2875b0ebe) (w 0x151c1e884df138e 0x54411b87988ebf 0x12441988c09037a 0x15dc0ce8acd1a2e)) (q (w 0x1f0450982af056a 0x13742b48a6e855f 0x894291852102e2 0x67c2be831d05c6) (w 0x22444a2875b00d6 0x1c7c3af8853055e 0x16e42ed88590a8e 0xabe01a885d10a2))) (q (q (w 0x1e40cd80c70ea1 0x2ac0a581bd0292 0x1cc0ac82370122 0xb1c2a38be10f3a) (w 0xb8e6b58da510de 0x250c31a82c104f9 0x12542aa85531a36 0x22944bb8ade8afb)) (q (w 0x17fc458877b16a6 0x1c7e26f846307a2 0x9cc4a18171175d 0x1c7c14e82a10552) (w 0x2f6424a8c130afa 0x15f626f83d108c6 0x9f431d8aff1b31 0x137c2be81c10586)))) (q (q (q (w 0x304c06d80d501a2 0xf442318bd9092a 0x1e8407e41c182aa 0x19ec4528d970afb) (w 0x1e1c3bd89810d76 0x304c23185ff1162 0x2b346d2471f82aa 0x35ac01a81c105c6)) (q (w 0x118c5ec849101a2 0x2d54157815507a2 0x1c0c2a141c180aa 0x15343108355142a) (w 0x304c06d80d50e3e 0xf442318bd9092a 0x2a3438a42e382aa 0xa8444889450d3a))) (q (q (w 0x2df442f82e3053a 0x36944328203159a 0x118c5ec84910382 0xabc0aa803507a2) (w 0x35ac06d80d516aa 0x2ff20e0c05501a2 0xb8e2a1830d032e 0x3541e88cbd1636)) (q (w 0x1d7e22d846101b6 0xeb44e3c30b0c8d 0x4640a449e3892a 0x56411b80910156) (w 0xa7416a87a700e6 0x312431142d58406 0x1c742d7806b0336 0xb54448894504da))))) (q (q (q (q (w 0x2f642488493058e 0xf4426f89e30ebe 0x3446b58da502aa 0x1c2c112879085ab) (w 0x9b420881bd053a 0x33742d983090662 0xb54439819d122e 0x16e46d285db1106)) (q (w 0x3446b581c110d2 0xabc0aa803507a2 0x290a0e0c05516aa 0x38c38e42d588c6) (w 0x2b3401f8da501d2 0x1d7e3e988731a46 0x29e435f82c10bc9 0x1a6c32c875f061a))) (q (q (w 0x118465e82f10dca 0xb544348a431482 0x124424a84930ce6 0x7046048c311172) (w 0xabc01a83d102aa 0x30220e0c05516aa 0x368c0e042af82aa 0xbe44c241c180aa)) (q (w 0x169463284ff09fa 0x18fa3afc181126a 0x2f9c5438791866a 0x2f8a49ac5db0302) (w 0x14423c8c4e10f22 0x34b22b6c56d032a 0x17f42f08a6f8a9a 0x16a449a4a818bfe)))) (q (q (q (w 0x353249ac18104de 0x6440cd82791426 0x3a43ad806b0376 0xd43e081b501c6) (w 0x2d1c31f475b81a2 0x1c7413d806b057e 0x38c07485690a1a 0x124427284bd19ca)) (q (w 0x1cc3d34a8d8b72 0xbb41d583b9067a 0x21cc546895f0992 0x176c4418791196e) (w 0x229c3ac872d0b72 0x19ec24a84930612 0x302445c86710cee 0x1d6c0aa8c3105aa))) (q (q (w 0x604272803507a2 0x15449a80d10ebe 0x18ac2ee41c18382 0x2f9c3c582e48bbb) (w 0x368c0e0475b9ad6 0x120c00c405580aa 0x1dac1f741c188e6 0x25942ca89a48ed7)) (q (w 0x1e2e2a383ef0ed6 0x154019897f1005 0x118c3c58800926b 0xf4449a87f7100a) (w 0x137c17149a580aa 0x19cc381857c85c7 0x20046b28a8d8d66 0xbbc68d86850c6a)))))) (q (q (q (q (q (w 0xb5406a80db134a 0xd41e8815517b2 0x201449a87f708c6 0x2b7c69149a580aa) (w 0x3f42088cb70f42 0x19ec45289770e46 0x1bfc37a89010d76 0x9f45574aff87a2)) (q (w 0x138416486bb0ff6 0x1c7c4d88a190e5a 0x18841b28367196e 0x2bfc1f782ed136e) (w 0x1c7e24a880116fa 0x2f643fc80d501b6 0x5544d282d51826 0x201449a87f708c6))) (q (q (w 0x24d602a803507a2 0x24d24d2ca1f07dd 0x154019880312ce 0xaa42fb8a5080ab) (w 0x287e3d080fa926b 0xfcc37a8aad1879 0x224c2ce8c5694a3 0x151c1e88aad08a2)) (q (w 0x3632228c45f08ce 0xf445284aaf82ee 0x2aec0208d0894a3 0x54435d80fb04f6) (w 0x30f4604870b0ce2 0xbc45568b2f9126 0x151c1e8845114a2 0x24d2228c45f08ce)))) (q (q (q (w 0xfb450882a9167a 0xe443a3493581b6 0x54416685930b1a 0x22bc3ac89351812) (w 0x224c3818707112e 0x114416082c3155a 0x151c1e8846708be 0x9ec4d7841088a3)) (q (w 0x1b2c35d88a51a8a 0xd3467087870ef6 0x22ec4ab4747955a 0x30f4385877b0d76) (w 0x3543a348bb9126 0x28323a3c54707a2 0x22ec3a38a0f16da 0x1e2c17882ef0a8e))) (q (q (w 0x2e9434c474787a2 0x276c13c81df0b3a 0x33b456680491426 0x236245dc7cf10e2) (w 0xaa41178bbb0776 0x150c31d86f30d3a 0x1ccc20888bb03ae 0x1b2c35d88a512ee)) (q (w 0x33843c3877b0f02 0x151c556834d0896 0xf443c582f105de 0x1d1c25582c30582) (w 0x9fc42d803508a2 0x16321a6c03300aa 0x250c1c8c5930722 0x17fc2f082a90592))))) (q (q (q (q (w 0x1c1c457875912ae 0x27ca1ddc5470e06 0x2ab41a6844b01aa 0xb0416183bb1126) (w 0x11443c582ef0e8e 0x23a401a83d10a8e 0xcc433885b1102 0x17e21a6c05504fe)) (q (w 0x1dac4b285950f0a 0xeee2a982ef07de 0x18d44408d5f1519 0x36c1dd8d1b0d0a) (w 0x118c16a8bd901aa 0x554433803507a2 0xcc02a827f069a 0x276c0ef817688a3))) (q (q (w 0x21c46c58af709ee 0x36c1f68b1b05c6 0x15143e783d101aa 0x179c15c84590c1a) (w 0x9ea379c033110a 0xbc445386bf0092 0x30c452088b90ce2 0x32f432986850de6)) (q (w 0xf4424884951a36 0x1afe22d846102aa 0x1cbc1f686bb163d 0x224c61e8c090e16) (w 0x18342a281550d7e 0x22142f382b908b2 0x29e420846bf8066 0x1d5c3aa8871114a)))) (q (q (q (w 0x8bc4ed8593159a 0x1a6c4a185e503be 0x125425e8d1b197a 0x11843e783d10922) (w 0x18342a2888108b6 0x22142f382b908b2 0xee43d246f38066 0x1c846ac84c702b2)) (q (w 0x224c60488a501a2 0x1afc16082c30de6 0x55401a84591102 0x219c1a68451110a) (w 0x1afe019805504fe 0x20a403880810079 0x276c0bd8271049a 0xfc171887115ee))) (q (q (w 0xbbc68d83550c6a 0x220457f83ef05da 0x124c06880d501b6 0x2f645218491092a) (w 0x22142f382b90d7e 0x219c1a6815508a2 0x9fc3e7803507a2 0x1dd21a6c03300aa)) (q (w 0x140c2d882f91446 0x33542a2838b09fa 0xd41e88881155a 0x1164019827f0302) (w 0x6e2228c45f08ce 0xb440a88225167e 0x8c1f942d185a6 0x9c40688b2f01f6))))))) (q (q (q (q (q (q (w 0x64411f82d1053a 0x1b2c1e8827b04ee 0x2404385867b0d76 0x276a35fc8930e06) (w 0xf2c3d48a1314be 0x56c3e787a5167e 0x1841548cfe8de7 0x54411980fd05b2)) (q (w 0x34406a80db0de6 0x15145dc85928de7 0x13fc281887109ba 0x8c17689b717c6) (w 0x302407d83f3059a 0x1afc16082c30de6 0x240439f87591102 0x1c0c38386cb0cf6))) (q (q (w 0x117c22888930e16 0xd41e8845908ce 0x9fc42d818109ca 0x16644fc44518066) (w 0x351c16846f3847e 0x9ec13b8191047e 0x2e32168c6cb0d76 0x60416886ff0f0e)) (q (w 0x2d9411b89da8e8f 0x5440c887a50372 0x6d45218ca104f6 0x34413380e301d2) (w 0x13943e783d10e8e 0x2d920dac27f0302 0x284c4ed8271049a 0x1e9459f83cb0f52)))) (q (q (q (w 0x28da133c15b0f9e 0x18ec6b6806105ea 0x2df434e86d30dd2 0x35406d826702a2) (w 0x2a02374c85b01a2 0xb343ac87850a66 0x290c37d89650596 0xf4444086e907e2)) (q (w 0x10431d46e98066 0x54413c8d7301fa 0x19ec45782670de6 0x35406d86cb0d76) (w 0x238c385870301a2 0xb0416186e91126 0xd442d8451036a 0xcc13f818109ca))) (q (q (w 0x3440198746836b 0x118c1e8815505aa 0x1e845da8cec84cf 0x3f420886f3160e) (w 0x1aec33d88a50f0a 0x1bfc37a89650d96 0x16cc6a388b088a3 0x26dc27f836706de)) (q (w 0xb0c22883ef05da 0x36c24a82670582 0xb545ec80d101aa 0x6d40aa84631826) (w 0x139413f803507a2 0x23a442d41b58302 0x347c13d42678066 0x19c433b88a70eb2))))) (q (q (q (q (w 0x9f46cb8c311172 0x22044ed8acd10e2 0x32f430685450abe 0x1f3c1e88459097a) (w 0x125424885e702aa 0x32841a0427d8066 0x132418083090756 0x1c2c39684ff0822)) (q (w 0x9c416885b3049a 0x9f455881550302 0x6041e882b90d7e 0x12ec21f8155110a) (w 0xcc13383e90812 0xb462bd862284fb 0x16d451187750972 0x32244a144518b52))) (q (q (w 0x19dc1c984bd0eb2 0x34461888b91812 0x15744ed845104e2 0x220430685450abe) (w 0x1164230845b0572 0x179c0aa80330f9e 0x276c30084508d7f 0x25cc4df8a3509fa)) (q (w 0xae413885a90b66 0x11462f387cf01a2 0x30c445c826b12bd 0x1afc5ec849108a2) (w 0x9f415f82c10586 0x99c25d8155087e 0xd340c081b5110a 0xf4420483e904fe)))) (q (q (q (w 0x6d60198055006a 0x145a133c4ab09a5 0x200c135c5b90c52 0x9f60da87f70066) (w 0x321a1a6c21f0565 0x23c440246bf890a 0x200c13e85b908c6 0x33da374c033036a)) (q (w 0x9ec2088adf0092 0x1b0445388a512ee 0xb4c10180d501b6 0x182c14e82b31696) (w 0x1ba440285d30bce 0x1164231846108b6 0x5543d7803507a2 0xcc02a880304fa))) (q (q (w 0x2df45574055836a 0x18d417188010a8e 0xeec68d83550d0a 0x3545ec8493092a) (w 0xf440aa82d501b6 0x2f64249871e85c7 0xb5406d80d50be6 0x174e3fc83d102aa)) (q (w 0x6d402a803505c6 0x4e409242e384fa 0x1e3c03981590156 0x7cc0ff880117c2) (w 0x3441598b5f0a8a 0x290c16381550f5e 0x189460182c71556 0x2f6424882e3100a)))))) (q (q (q (q (q (w 0x5543d783d100aa 0xcc401827d0b72 0x1b3c16c4055836a 0x20043fd86cb13c6) (w 0xacc44985770e16 0x29243058491053a 0x201431285e71806 0x1164231846108b6)) (q (w 0x4e62dc81550f5e 0x174c5be83bb1285 0x2f6424984951002 0x300c402815507a2) (w 0xb0c09c8bd90922 0x55402a82bf0582 0xd40da880304fa 0x331202ac03307a2))) (q (q (w 0x1dd20dac5750b7e 0x120c4ba427d8aea 0x1274253877485c7 0xcde25c83368777) (w 0x174e23884811aa5 0x224c6518cdf0c85 0x1e0c45287590822 0x151c1e8895b0ef6)) (q (w 0x1540198827054e 0x224c6518cde8d9f 0x1aac45287590822 0x374321825d0d4a) (w 0xa9c41386cf0b32 0xcc1e880550a8e 0xa0a355c0331102 0x1aac43346cf84a6)))) (q (q (q (w 0x309a355c033110a 0xe6412846e981a2 0x1aaa128c33f0686 0x88431146ab8c52) (w 0xc0428146f38296 0x2a8c0dc46f58306 0x22fc12e471f82fa 0x19e44b289288e8f)) (q (w 0x1dae35286ad114a 0xa9c41380dd113e 0x1e2e2d889b08f0b 0x15401987851109) (w 0x25c2355c6ab09ca 0x18a435547858052 0x1ea62d284fe8d57 0x30dc12d84ed1af1))) (q (q (w 0x118c1538955115e 0xe4c6c148bb8482 0xf44208889304f2 0x23660ab8be0917f) (w 0x1044474c39319bd 0x227c35288a51126 0x1aac1e8880f0c86 0x1545238055054e)) (q (w 0xc241dc864691e3 0x255453689428c8f 0xe4c494c2c10586 0x22b4521867306da) (w 0x305452088b91812 0x37448188691056 0x21740aa805507a2 0x69249ac6ab11e2))))) (q (q (q (q (w 0x64413c41a58426 0x118401489b692eb 0x1dac52184951282 0x1dae6048a411206) (w 0x217441580dd02aa 0xf4449a84e511e2 0x1642355c6ab00aa 0x250a478c3ab044a)) (q (w 0x132249ac46708be 0x26aa4d7c1530772 0xf2c3d281510466 0x1164255815b09ae) (w 0x1aac42d88810c86 0xcc06e8885054e 0x221402a8a4700aa 0x23a41f846ab8066))) (q (q (w 0x22944b284111126 0x1bda474c6a50d5a 0x321a4b2c6b308b2 0x9ac35549db8956) (w 0x23a61e888e88d57 0x10f40ad84ab1925 0x374474889e93f3 0x23a601a8055054e)) (q (w 0xbbc1c984931251 0x22e460488ad0ce6 0x3744158c151482 0x23a442e815500aa) (w 0x3740aa876b0d56 0x1aac474885d1056 0x346a355c05507a2 0x5ac0db476b8d1e)))) (q (q (q (w 0xc2c68748e982d2 0x65c67f4929861a 0x28d61dc8590941b 0x97c43d802907e5) (w 0xb5a43dc9551202 0x26da51bc1570466 0x19f434149b788c2 0xa7c0bc845b0202)) (q (w 0xfc4001864d054a 0x240443d825d04be 0x19f61e8824112aa 0x97412f82a502f1) (w 0xfc400089b694a3 0x19f61e889010cfa 0x26de11c823703b9 0x28da53ccc571125))) (q (q (w 0x23ee1dc815711f6 0xcc355862710b5 0x250c11485929503 0x974516829f09da) (w 0xfcc12080dd14da 0x12f44aa89010eb2 0x290c339867708c2 0x37441383d101f2)) (q (w 0x554249849500aa 0x29b60198a811102 0x19cc480867d07e5 0x37441383d101f2) (w 0x554249849500aa 0x19f653680331502 0x19f402a80dd055d 0x12043ba467d9502))))))))) (q (q (q (q (q (q (q (q (w 0xc3451d4a6d88e2 0x8cc5ef4a81832e 0xd162468344951b 0x2922551c2c11aad) (w 0x2ab62df8577058e 0x2abe24282b3125d 0x1a7a558c55f1249 0x1b4417a4aff8406)) (q (w 0x290c2208bc0963f 0x5443ba8a411172 0x135c3d283c5077e 0x17cc1e884910dc2) (w 0x1b8642d815b104e 0xb2c3858a07113d 0x374604889314f2 0x12143704a798482))) (q (q (w 0x1b8653c80dd10b6 0x255434f82a5113d 0x19cc65e82c10586 0x2cbe24a88ad1486) (w 0x1b8459ec1551862 0x209c35583d114f2 0x15406e867d0066 0x19f431286aa8cfb)) (q (w 0x1bde37b86b29697 0x2d4e0b882ed194d 0xf9a5aac2b30c15 0x131a1f3c0cb0206) (w 0x2cf250bc58b142e 0x29e406e803507a2 0x11245e08410967b 0x24044bd83f307e2)))) (q (q (q (w 0xafc46386b30d72 0x124459e85b912e6 0xf4401a80dd14f2 0x19f435585f300aa) (w 0x281c31b43f39696 0x103c22c870b0c16 0x18de06e83d111c6 0x22b446384bf0ded)) (q (w 0x18dc248861d057e 0x3741e885e70b72 0x231c4b28c408c6f 0x186430e82bf043e) (w 0xc5429146198922 0x6441848a3a8d57 0x25ca37bc51f0a3a 0x186e2f3861b074a))) (q (q (w 0x292a471cd2b1125 0x11346a949658d76 0xac45588aaa9697 0x772558c973058e) (w 0x5c46534b659466 0xc040c484fe96db 0x2ebe02b8522974b 0x2ee642c852f10a1)) (q (w 0x329a5e0c5770a3d 0x1ff25f0c3010306 0x2bd25f3c5a10482 0x1d925fec7750782) (w 0x227a5eec5cb17ba 0x2f9a606c9411b3a 0x1a045f3c53b0a72 0x1aec33d8901114a))))) (q (q (q (q (w 0x1dc43b387650ede 0x1a061e880350b96 0x217e432852d10bd 0x2d4e4918b531275) (w 0x16fc0ee80c11781 0x26f617c89bc9783 0x182a5fac28117e9 0x2143ba4c4988f2)) (q (w 0x315e094812f020e 0x2092632c2c51ae1 0x7fc0924825829e 0x324e1e080ac9913) (w 0x303a66fc3271491 0x85c11d48999132 0x280a11dc0b5015a 0x15743e645eb8bd6))) (q (q (w 0x145c31b87de8f9b 0x182a501c6250b72 0x300c30d85251696 0x352c16c82bf053a) (w 0x2d2e0aa85b90bce 0x174c26a87091179 0x280c3ea45d397a2 0x2f4655682b29407)) (q (w 0x2f443054cc19982 0x33961bd877897a3 0xacc30585eb0c1d 0x337e30d8cde8bd7) (w 0x17aa672cce50c0d 0x42c14d4ced890a 0x347e2b58d208537 0xf1c690c07f0711)))) (q (q (q (w 0x34ae2ae82f9091a 0x216c31388790dc1 0x249e0ab89268dc3 0x18343d2829d0772) (w 0xcdc5a6855d1a56 0x34b62f384910972 0x29926a6ca030fd5 0x12b466c4a658862)) (q (w 0x2c962e18b2499b3 0x299a04bc4b9012d 0xb8415b4a6782b6 0xb8616e8bea856f) (w 0x2f243fc2df10fd 0x17743af40bd8492 0x1d7e6b58da48bbb 0x29ba5f5c2df1a45))) (q (q (w 0x14d42eb4a6f8a6a 0x24a616f89288baf 0x240a68fc5371a3d 0x146c9490387ae) (w 0xd1603983449a47 0x33aa44cc5291131 0x300c2284b039606 0x22fe01a88be88a3)) (q (w 0x2c72675c2b91289 0x10c43f44f989f2 0x2f61ec80bc90ff 0x2522eec27f0bb9) (w 0x18a44fc409582b2 0x2c7622c8a4293f3 0x310228cc62b0a31 0x68a69bc9731a6e)))))) (q (q (q (q (q (w 0x2c746204d5785ce 0xabc2488973155a 0x179c31287df02aa 0x16ec1e887ab0a32) (w 0x25cc4538a4a963b 0xabc61884910ce2 0x2aec1788ade9497 0xafc3f089a50c72)) (q (w 0x225c45388a512ee 0x19c44b98ab11202 0x22e428585090ce6 0x292c61884910926) (w 0x179c1e882af02aa 0x1f7a4d2c7ab0fca 0x1f8c4d28d5f84d6 0x2c7431285b9006a))) (q (q (w 0x124455849a59406 0x35861148d4a963b 0x1d144a087fd0d29 0xbbc01a853109d6) (w 0x14c443a83f28a63 0x124c24a85051482 0x19cc4aa8155055e 0x18dc3fc45319862)) (q (w 0x292c0248bea8c6f 0x12540aa88b90ffa 0x2cf23a2c2af0926 0x1d146b2c241192a) (w 0x1cb431b8531196e 0x55461886710cf6 0x16ec28289a507a2 0x31042928d808a63)))) (q (q (q (w 0x25cc56685750566 0x29e42f384911a16 0x18de2dd87f70f82 0xc2429181911495) (w 0x55429888b909c2 0x18944d285bb0c6e 0x18de1e88d648a63 0x16e4525850900a9)) (q (w 0x19c431b87fd0ff6 0x1d160aa8c311172 0x29e42dc85e70c31 0xf443a287f70f82) (w 0x9ac4d285310c4a 0x186640d81dc8a63 0x14c64d28da30a61 0xf9a3a2c3170679))) (q (q (w 0x21e459e43e7820e 0x2696298885b0a62 0x200c4d284bb0dc1 0x34ac1c346e18a62) (w 0x5221c3c3371a5a 0x14c444049a58122 0xf141df80109497 0x2d665ac851294f3)) (q (w 0x34b625c8575153d 0x28dc05080470115 0x197c02f8b3f0466 0x32f433086c9067e) (w 0x19e418482ed097a 0x22e45208a430cee 0x102421f81551862 0x209c43c83d107d2))))) (q (q (q (q (w 0xabc52584950976 0x31bc42d40478a62 0x11e29886e1008e 0x286535859d1475) (w 0x229422d87211995 0xabe1e8840f17b2 0xd54208890b196d 0x36c1e88d9710ae)) (q (w 0x546ab453181aa 0x1b862dc8c530022 0x137c294863915bd 0x240444b873f12f6) (w 0x1acc35b86b90fc6 0x16cc12682770dc2 0x2f641388493047e 0x1f843f48c2f03f2))) (q (q (w 0x1eac3f287d707a2 0x179c4a68459124a 0x331c6b7861b057e 0x18942dc82b90a4a) (w 0x18e458e8bd88c73 0x55406a894d08b2 0x11c06883d101b6 0x18942dc8d4d0bce)) (q (w 0xb1c16846398f56 0x24c64942d18972 0x1faa370c07d0d6f 0x15d45e446398c72) (w 0x18e43ef490b89c2 0x12642d185168c73 0x1fac50186390c56 0x352c61e86c08933)))) (q (q (q (w 0x168e18a8d2c8a2f 0x229c45286750af9 0x249636086c50c73 0x5546a587fd0a62) (w 0x145c24a849301ba 0x215a28bc8391b0a 0x36c208827b0092 0x145a4a6cabb07a2)) (q (w 0x1ff228bc047006a 0x126429483f301ba 0x492501c0471b0e 0x7fc04a87610206) (w 0x2d7c617847915b6 0x5641598cc1068a 0x1ebc3fd878f155a 0x344112823301ba))) (q (q (w 0x4e45ec40959b0a 0xf4406e81550ffa 0xb0c09ccc030922 0x25428b82bf0582) (w 0x20e401a8d851406 0x2563128499008e 0x1d842f584790031 0x2f84542890b155a)) (q (w 0x7fe2f387cd0f5e 0x104465b84931251 0x1b2445287291126 0x132228bc3d10d82) (w 0xa2422c827711d6 0xb4c14e82ad0c16 0xb0409c48eb8be6 0x8a42c488eb057e))))))) (q (q (q (q (q (q (w 0x1fec28b8b4b045e 0x36c2f38d8503fe 0x1543f780d502aa 0x11c06e87fd0932) (w 0x11c41c80950c4a 0x10f40ad85d2812b 0x254315804701ba 0x200a04ac4991b46)) (q (w 0x4e604a804701ba 0x56407e80610f49 0x11643858d590cf6 0xabc5ec840f1b2e) (w 0x209c43c80d107a2 0x7fe04a8155008e 0x183451185630021 0x9346298829169a))) (q (q (w 0x5ec13885b30b6a 0x2bdc2988a9b007e 0x7fc24884950926 0x5543e7882701a2) (w 0x21c42f380470572 0x126433e88670a52 0x1a7a0ffc09510f2 0x1862157c22f0452)) (q (w 0x11442d9824b058e 0x7fc0c0838704e2 0x1f3c02380d10572 0x4e444080950932) (w 0x4e4637809510b6 0x11c2e28284808f 0x4e61df8ab4812b 0x7fe3ea87e51679)))) (q (q (q (w 0x1f8c3d58aad155d 0x189c023803317da 0xb9a0ffc1ff0fbe 0x2a6c2bb8c21063a) (w 0x32b404a87ab19d6 0x1f8c5ed84e1174a 0x11c01981ff17da 0x12543d08856812b)) (q (w 0x5545ee841101fa 0x1aec1e880d501b6 0x1d9445287710cf6 0x14ac17041ff8b96) (w 0x132402181ff06ce 0x3540aa841101fa 0x22943b8867b0066 0x9c3b787290eca))) (q (q (w 0x1d9c48083f107de 0xbaa1c3c3d10b96 0x114600a80190022 0x1dc424cc67b1861) (w 0x14140ff85178b96 0x204442f4531808e 0x18662d5860a8ba7 0x14c45dc8c6f0d01)) (q (w 0x217e02380330ba6 0x253415f85bf0a81 0x2f7420884910726 0x1dc43b286bb114a) (w 0x14c45dc885f0b96 0xcc2e9850507a2 0x14bc3e14531808e 0x14b43fd485f8f96))))) (q (q (q (q (w 0x14b442c48eb9002 0x24ec3fe881c9217 0x248c1768ca702e2 0x11c0ff85cb006a) (w 0x1fda4a6c5310a0a 0x14c44a6883916a6 0x18dc475494d808e 0x20e434046378066)) (q (w 0x172c3b2894d0c6e 0x2d4c0234637808e 0x2aaa340c0dd0a62 0x16fc5e081d50956) (w 0x206c34087af0c4e 0x18dc298809509c2 0xbd43698aa28c6f 0xa4152836d1576))) (q (q (w 0x24ec61383f110f6 0x1dc450386bb1246 0x32546b387671202 0xf442e587650482) (w 0xcc31b88eb01ba 0x11c01a853109ca 0x11c6978be28c6f 0x1a0604a85310c6e)) (q (w 0x32f243dc8751039 0xe1c06a80db0a86 0x21d442c886f110e 0x7fc429494d87a2) (w 0x7fe019894d0a5a 0x36c45f823f16d1 0x604282894d81aa 0x1dc435d8765114a)))) (q (q (q (w 0x14c431b80d10b96 0x1a060238681012a 0x21ec296886b1039 0xcc34080350b96) (w 0x28c413c487b808e 0x21bc20885090572 0x1dc435d818107a2 0x3442e58765114a)) (q (w 0x254298863710f6 0x1a0602386810066 0x604340852d1299 0x1d9445287710d76) (w 0x18dc43d80d10b96 0x11c01980950a62 0x914599825e808f 0x91644d80f8812b))) (q (q (w 0x30b2298c62513ad 0xd4445e46378c56 0x11f40a784db09aa 0x179c3128bd086a3) (w 0x136e44680f889ab 0x8443324681898e 0x22360ad8c0490f7 0x226e25480930295)) (q (w 0x22f60f581e10b25 0x9f24a6c04310ad 0x158c19b86231446 0x11d4243877484fb) (w 0x280e10a81dc866f 0x28c60fc81f30371 0x32ea31bc5bb0c6d 0x12c46a94a418bce)))))) (q (q (q (q (q (w 0x32c43ca4a4b8972 0x295e0c18a56955f 0x16fc31384ab1a6d 0x89c6a54ab58bce) (w 0x2b7e2428ab495b7 0x1ec43d78c310fee 0x9e468380fa963b 0x172c3b886bb0cf6)) (q (w 0x2c74120893b02e2 0x199a58ec5c50506 0x33dc34683d9192a 0x1e840f382870332) (w 0x3ec613820b0042 0x281c45288c704f2 0x1dc43b286bb0cf6 0xd4120893b0b96))) (q (q (w 0x2d2e07287609667 0x141458e8b330fa9 0x277607289dc963b 0x2ad25a9c7cf1569) (w 0x12145a986370f72 0x122c26a4637808e 0x30c442d88310f82 0x17440db44d5808e)) (q (w 0x14920dbc2250592 0x186c2588d0d13be 0xb622e8c6251806 0x277e152826103c2) (w 0x135658e863709a9 0x13945a9c3650ac9 0x1254528827d0d36 0x104420983cf07ae)))) (q (q (q (w 0x66400080490916 0xb64342868f1116 0x277c0db8aa30d32 0x216c0aa85e70b7e) (w 0x141443c883d0506 0x19cc4aa8047006a 0xafc33c86c9114a 0x64446382c30582)) (q (w 0x229c31b824104f2 0x6de58e84d50ce2 0x11b463086db0e21 0x33cc26383d70092) (w 0x12442078413098a 0x16ec2e881551806 0x9e415f8637036e 0x229c452872d118e))) (q (q (w 0x19cc338867b12aa 0x141402385f309aa 0x31120dbc241163a 0x2c740db880311c2) (w 0x16ec29841b7808e 0x1fac3128bf484fb 0x348a0dbcb1d036e 0x135634c863b0d1e)) (q (w 0x1e22298c48b16a9 0x10dc64d45d1886e 0x174623e85d10c6f 0x288236dc1550f25) (w 0x1c4624585e907ba 0xf7c1ee836305cd 0xc5418e82ff05ee 0x10ec1a083430802))))) (q (q (q (q (w 0x29fc0b582e894a3 0xcb42d883df0a46 0x294420084070062 0x306a018c5bb0876) (w 0x11f455a4a519892 0x2d5631385d0963b 0x14c62f38aad0a61 0x2443ef82370445)) (q (w 0x5443cc8d690aee 0x231c15f87c1029e 0x2f4612082790322 0x3f45eec7a119ed) (w 0x9e41618bd117eb 0x1aec33d88a5118e 0x216c2e587710eca 0x1414120803516aa))) (q (q (w 0x34424580d301b2 0x2b7c4184b55836e 0x2b7e0238b550f72 0x3f413c82c317b9) (w 0x2d560aa8241118e 0x8dc04882c70445 0x5646b48577033a 0x104424a894c97a3)) (q (w 0x28c42b2494d881e 0xbdc66e82b31112 0x10144a787bb0656 0x253c19a848b0bce) (w 0x4b24a7c48b080a 0xacc0818889183e 0xbdc0c7819d05ca 0x10143dd894f05fe)))) (q (q (q (w 0xf3c518c48b0bce 0x3f402f894d12d6 0x1dc433d850502aa 0x3441418765114a) (w 0x34224b5c0d301b2 0x1fa465880350f42 0x25341e787bb17b6 0x19ec35d848b01fa)) (q (w 0x1ca43b288a50ee2 0x172c3b687590ede 0x34c06c80d102aa 0x172c2f3850512d6) (w 0x7724b5c1b715be 0x22245eeca330ac6 0x185c2bb87750566 0x16c41ee86f718a6))) (q (q (w 0x179c51885b5079e 0x1fac3e785310b7e 0x25ac141824101a2 0x22945aa4531836e) (w 0x1dc43b286bb0cf6 0x14c4403883d0b96 0x34c06c8505008e 0x342a298cadf036e)) (q (w 0x14c237bc5750972 0x149452847cf84fa 0x1ee455686f70566 0x11c3e786250bce) (w 0x14f43c745318a62 0x138454f82bf0fe2 0x15d462983150c46 0x1d8237bc8010b7e)))))))) (q (q (q (q (q (q (w 0x115c0c782ff021a 0x354c1ee87bb080a 0x354a086ca4b0dee 0x1d64658418f890e) (w 0x172c3b7876d0e52 0x1e3c2d889bd0fe2 0x179c5e88a31021a 0x20043d78b1d0fee)) (q (w 0x34414187d50916 0x200c02387f3036e 0x11d40c7410d8a62 0x1fcc13e810c831f) (w 0x103a086c0470a62 0x5646b441b787b2 0x121e119878c84fb 0x5237bc08d0159))) (q (q (w 0xffa3e7c377073a 0x309a4b5c47507ba 0x1d1a518c0f91452 0x19cc3388955114a) (w 0x34442e6474781f2 0xd8c1ee85b69497 0x7da528c16d02de 0xb1c62041f7858a)) (q (w 0x166c5ac42c58bce 0x148a56fca3b04f2 0x167c56f497592ea 0x16b41ff40a18142) (w 0x3643d0863a95bf 0xb0c160869d01a6 0x231c6c48b2301fa 0x281c33d86bb0482)))) (q (q (q (w 0x17343b288a50ee2 0x684191852696ab 0x1b5417941a18af2 0xf3c64689728647) (w 0xafc06884050b4e 0x281c35d88c7184e 0x149e3b288a50ee2 0x353c4ea82bf188d)) (q (w 0xefc26845798eca 0x25ce1e284d08dab 0xba24f6c9ed118d 0x129c0da4b5986c6) (w 0x22942488412836b 0x182a2bcc7650af2 0x68400a4adf95be 0x8bc35d8bb48343))) (q (q (w 0x36406982c30582 0x6bc3f18c9f0ee2 0x4342e58a310482 0x13e43f287d70faa) (w 0x29040aa87e9053a 0x301618b833e9483 0x2a8a520ca410fbd 0x307e16c82d3045e)) (q (w 0x56456b8a8f0de1 0xeb46678cfa951f 0x17cc67984c5098e 0x1fa43f287d7008e) (w 0x3b46ac4c4782aa 0x2d543ea4c498916 0x1e340aa81591892 0x2f6c3f485e71962))))) (q (q (q (q (w 0x1dbc3b687290eb2 0x1f5c3f087e50b96 0x11b667c846c98c3 0x32fc4444b199632) (w 0xc2c46f4c6f8916 0xf3c69c4c8d8ad6 0x2cc10c8a9e9927 0x34402f830904fa)) (q (w 0x19ec07c80fd0822 0x24c3b288a50ee2 0xf046b74c9b8782 0x22946234cbb878e) (w 0x173c3b787290eca 0x34ac64d8d6e988f 0x122c3d585cf1926 0x1e340ac84910e22))) (q (q (w 0x31842f387e91962 0x1db43ac876f0e52 0x311e0aa8c470b9e 0x9962db82650f75) (w 0xf7c1ee801505d1 0x314c5d2860104ca 0x316408689bd09f6 0xbf42f384e10b7e)) (q (w 0x12ec5208bed0fc6 0x99662387ab18c2 0x21b2300c0410c69 0x25d2436c5350a6e) (w 0xf040fd49758612 0x1a6c6ad8c1e83f7 0x364069863c9483 0x103c1eb87ac988f)))) (q (q (q (w 0x1d9445284c7098a 0x21da3d6c76f0e52 0x32c42b889d50816 0x125424985e51a12) (w 0x18ec3a6870d0f5a 0x1e8467b86330c5e 0x36406982c30582 0x30c446380fd04f2)) (q (w 0x179c01a80470be6 0x22943b8867b0d76 0x1d643b787290eca 0x55412085cf0eda) (w 0xd40db80088817 0x7c2e78765114a 0x16d44a7886e8bcb 0x5c427782710a16))) (q (q (w 0x17cc2368b1906da 0x15143e588750322 0x258c43285e71112 0x6ca386c2b90916) (w 0x2fac4a187630a16 0x1c3426483b51a06 0x219463781590f46 0x200424582b912c6)) (q (w 0x104410582c110ea 0x241ec8cdb1576 0x1d9c44b85e7006a 0x7c068876f0e52) (w 0x1e842f28493092a 0x3f43b288a50d76 0x173c3b8867b1862 0x1c3602382650816)))))) (w 0x56464d83451aa5 0x1ebc3c7848b0e22 0x68b 0x0))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(4,25389877416323669033009156),(8,119860593524869),(10,119860593524871),(12,119860593524883),(13,657604719426961424),(21,7674638256168252850309),(24,9187519001181854236820),(25,66527433515093),(26,67),(28,7342691439533838475398),(35,16979255381),(37,15680047735518695325703),(42,6235476935654773530676),(59,45199187730642313031073838268944547844),(67,309519165702405850142901272593),(69,1216014784571498502),(74,238710573607583763),(75,113811198836890),(78,8043748802220791185540),(80,468430991934406694),(94,1932092070642745363),(96,1040433780048076967),(101,12081062043),(102,129757741613093),(132,1126021967399051411),(134,139103724535895),(138,15385471835326009483324),(139,8302034753247350726816),(153,1004423675800354956),(156,1013430876934627488),(176,32040223829836485148057604),(177,2941237),(178,544968543817842724),(179,12544348973408069525524),(187,1315079681447600132),(188,1315106069726666756),(197,810742502202318980),(198,68010194880076613185478804),(199,9335047913926496256052),(204,1324114368627269638),(208,74357461319995124302078087),(209,9076838540037124849798),(210,126455716831366),(211,15385147574503235821645),(213,17614238573116594006839822205619388460),(215,34088887427104),(217,13134550210374361653293),(218,139103724904655),(219,188022797295635),(224,123709890871443),(229,32040297616812779986280454),(232,12987070831176427241489),(235,13209409045030117236743),(237,13208337187768711503919),(238,102266259734690),(247,544992733543440404),(250,779213455983067284),(251,105015441514642),(253,1040450275071107208),(255,846820508370514277619798130709),(262,15089936610131060293671),(263,1711436585126035507),(272,16040902799),(285,62870489056614781230874760),(290,423386198426517524),(296,8486475169086804394118),(305,102266997989525),(306,9335011860384760733783),(307,1013430876934635680),(309,2040033),(318,9335043388883439091857),(326,619027450555899340452879679642),(330,1135011022027194523),(332,136903627808952),(333,9224358429639392583858),(342,37480611392548597437677612),(343,1842034377115516977),(344,1139514621721690274),(345,139100905914530),(347,32039670540121858879045636),(349,1121527164602957921),(354,1153060607593275554),(360,137455463948463),(362,4612122914325990211604),(365,80273342496835),(368,3689691126247949647876),(369,1117016417478754424),(370,887298196832829572),(371,896305396087570564),(372,950348591616016516),(373,124804368744580),(377,1459212463857246212),(378,1459221259950268420),(385,193520556802128),(387,1026937276964839556),(391,1468220762757849094),(392,1468229558850871302),(401,1837514832556367876),(403,131407076245678),(411,9335169515514951745656),(418,4204034872568743933890997827621604896002015248),(420,114362497957957),(421,188022797295683),(422,1139542110183596194),(424,633901772974213053842530402337),(425,76170776127303093832450181),(426,15053020595190753755202),(428,923326993851793540),(430,932334193106534532),(432,986377388634980484),(433,119860593524899),(446,140754200223928),(449,125908847091925),(451,544988887400505429),(456,13577312604388730724400),(477,1117016417612955768),(499,75566940541929766276989083),(505,761166618121920597),(517,9334597494033059864629),(522,1121523315976626344),(523,13208945174268498165830),(524,136904701436071),(525,1121523315238346888),(528,999917878962077846),(530,1121523316177952936),(531,14497276039),(548,1531276106215890964),(552,124809201172684),(554,3449175),(564,262472305979671137239970709570),(565,13134824933800324931682),(566,307041169708493863709275947074),(579,92368641335345),(588,29058932756),(589,1711436586065731629),(613,1585388571379499040),(618,67298455096062616455718899196929032196),(621,23689691156),(625,123709488226454),(636,140754468642997),(651,8120967188),(652,139104932913377),(653,27716468789),(656,130857387475110),(658,139104932700348),(659,7647102322349469481921068197707829),(664,1139537711398051893),(665,13577312602189103489072),(670,544997684298629137),(671,2619734905938841247748),(672,1139545960756265150),(673,1012738319093439253098075930628),(683,13429734148748914294828),(684,307042983687532610109160570929),(685,13429788191944442740780),(690,130307430383788),(691,138554371571884),(694,13208377720715449483311),(696,1648379043718479918),(697,1648378493358686254),(700,13909998010263126335558),(702,12618969216239284781063),(720,1878068121400131634),(721,15503843473),(744,1153060607929000084),(745,126459139006569),(747,279807395833728110513388732462),(748,1108005919353659542),(750,1121522216397611177),(754,2454429081982990353138364901826566),(757,9445872502353861918882),(759,135255903944891),(768,14647012053542475210756),(777,1157556511042060466),(780,1153060608063275196),(781,1153060609338237118),(783,140753462083774),(784,37783101318059662709923844),(791,1751936540138848260),(792,7261894951168312449306245361688608),(793,1769950938648330244),(794,1787965337157812228),(795,1031448024491663508),(796,1896242498112847879),(797,1823994134176776196),(798,1842008532686258180),(799,76171514145718916993065096),(800,15385147558008749203476),(801,68725651447861),(802,24764162152),(803,60148228926889306540474385),(804,11843318661460032880688),(805,990912327162527892),(806,15384953880132746117139),(809,3252489),(810,15237452008780970213426),(811,3318025),(812,3350793),(813,3318029),(814,3318031),(815,3350799),(816,3481873),(817,3547409),(818,1751958533056086060),(819,1769972931565568044),(820,14352044320389790793794),(821,3252501),(822,120960709206164),(823,3350805),(826,3449113),(828,3514649),(829,3547417),(830,9150346227178059522133),(831,3318043),(832,436900846270414868),(834,3252517),(836,3350821),(837,3186983),(839,3252519),(841,3350823),(842,14499618272979467206722),(843,6494042131851214160008),(844,1783483730447679532),(845,14942340130748496445506),(846,1819512527466643500),(847,1842030525603495980),(851,9076798003793396162710),(852,810740300292784213),(853,1108012517094449318),(855,115154169283443240294711316),(856,1013430876867526816),(858,3449143),(859,932333093527847048),(861,3547447),(862,120960709206197),(863,1153060607929073880),(869,3547457),(870,8818579617206003564698),(871,16644513845),(872,3252549),(873,3318085),(874,9445746397716005191887),(876,3252551),(877,544992736026542140),(878,3318087),(880,932340241360101512),(881,4612231011161065611296),(882,14610298737421724516418),(883,2990417),(884,169334790389813),(885,80273342496875),(886,139104932823228),(888,92368775725188),(889,75566940559948561356423318),(890,129757741392005),(891,7674566190327542120583),(892,188570271088672),(894,4612100396326377136148),(896,32988570320904),(898,1153060609338491102),(900,9445872500154570481824),(902,626462039642913424279601864736),(903,1067465824917815432),(904,139103120875733),(905,129757741473956),(906,1026900988382969956),(908,107599010140684363212816420),(909,954843394345042004),(910,1134987379439861884),(911,8449626694393858932872),(916,3514721),(917,80273342496880),(920,1032479775865302696979031826500),(921,3449189),(922,3481957),(925,309521886228302928163606331430),(927,3481959),(930,936862535100989575),(931,3468379732013882802196),(932,1153060606586691772),(935,963850593599782998),(936,1035908187637710950),(940,3481969),(941,69217792390001096586739844),(943,828761848916811924),(944,810728206269186100),(945,544992733543399456),(948,1697925787183579228),(949,89162190343223924555874370),(953,9335065928322052685958),(954,1117012568181407864),(955,53332018708533),(956,9445872513899271258316),(958,270245118056071188),(959,77380587534779240031101076),(962,126033652911562739270451205),(964,77380587534781988810170516),(965,1135033014340387012),(968,76171514154727767931265193),(969,544992733677715488),(976,1540401502701559815),(980,135805055565988),(984,2302073),(986,484579372508127609298420768501293839138852),(987,1153058408905744532),(989,1031445275242807444),(991,1108012517094137991),(996,1841981044291584004),(998,1153060609606852813),(999,1076480171736342663),(1000,138554371711148),(1004,4464621029774370013201),(1011,1468229559991721990),(1016,1026919679208005684),(1023,563016479982395452),(1028,1135032458745421929),(1030,1026937271394050132),(1032,126451958227045),(1034,9335079445721628975314),(1035,16711950552),(1036,15680218908594258329636),(1037,1139536614974136489),(1038,13909322460971963793428),(1039,11400641839687277518884),(1040,2213848007116409045024),(1042,175934679556156),(1044,1116972980930379896),(1046,1153045214162190481),(1052,1008905279020638229),(1060,1711436585125773371),(1067,3763487110841554223108),(1071,125355265302633),(1073,8302034753247149424800),(1078,202317321011280),(1085,14352066847183013888044),(1087,3689691127350883926025),(1091,12618036870511105556559),(1092,1139548160517644476),(1093,1139548160517644349),(1094,1013431976714739857),(1095,101167217877125),(1096,846777897163497605),(1097,188022797295701),(1098,1878069770868924493),(1099,3416421),(1100,34156213174254881670037540),(1101,8301967182756507205777),(1102,423386198426517512),(1103,169330495422517),(1104,1108004270019068111),(1105,972895731106570438),(1106,3383639),(1107,3383607),(1108,18858098726),(1109,34088417493012),(1110,46733405364256),(1111,3416445),(1112,37782916796576829731733536),(1113,37783433354953239219109920),(1114,130857387319462),(1115,140753462083795),(1116,391859901523296276),(1117,15385147562959034818613),(1118,13577312602188096577573),(1119,846844682385747892728970231812),(1120,170979897262150),(1121,1130524467246309524),(1122,9076798002144061571207),(1123,20804255797),(1124,139104060448981),(1125,1067471872701530248),(1126,999917878962176150),(1127,6936791021115222950025),(1128,846776246486589580),(1129,1747442840008957956),(1130,972894631594459269),(1131,972894631594729605),(1132,4169450606599229636625),(1133,139104932954332),(1134,1121531561642467497),(1135,13208364209916567396422),(1136,977380083239649332),(1137,423386199433052168),(1138,1445724207111176252),(1139,32040039506532928642973762),(1140,101166882300067),(1141,1035926878462746676),(1142,130307430326444),(1143,139104932790456),(1144,13577744987886713684072),(1145,8265114190719165972576),(1146,3121461),(1147,1153058408301502633),(1148,111225640025578959729721392),(1149,508960090515554321),(1150,2941271),(1151,123706870472837),(1152,3416405),(1153,3579078225700204052500),(1154,1878030185027371028),(1155,3448953),(1156,544988887400448032),(1157,1008872844031746144),(1158,1315079681447600149),(1159,1108012517094514854),(1160,2892097),(1161,421967749342159459622588177011004198264836),(1162,1040450275608510614),(1163,136904701657263),(1164,1013428677710069965),(1165,3407993),(1166,2531449),(1167,563016480385048643),(1168,1013431976714764496),(1169,544983389372448788),(1170,176477454991367),(1171,3579091732649117876241),(1172,262474421489161483201370275844),(1173,122060287959175),(1174,20804182054),(1175,139103322210492),(1176,2629753),(1177,66524614623264),(1178,2535563671855448907461402672087084),(1179,2629943),(1180,51509735027119074660960470826538598421),(1181,66524010545172),(1182,990910679573176468),(1183,1824013929413140486),(1184,169330495365156),(1185,262470492037476332793191841836),(1186,103366442524819),(1187,968383332164452484),(1188,126035128867289459990429732),(1189,1013430876867567764),(1190,846781818058660489623374995460),(1192,999887088206897294),(1193,118761014739080),(1194,3416373),(1195,14020088513050473963612),(1196,1121518367436087446),(1197,14020088513050473963580),(1198,118761551667347),(1199,414377899525931028),(1200,66498779274588898083504276),(1201,69219120699700039325655188),(1202,29059702822),(1203,16980582584),(1204,1153058410314768553),(1205,1139531116745236676),(1206,28253823080),(1207,130307430383781),(1208,15384967400829514850324),(1209,9445746397716005191885),(1210,11438089338217015337010),(1211,3383655),(1212,9335052421375286984858),(1213,3514711),(1214,9334975842585475760268),(1215,16711950520),(1216,123314603042287727034376258),(1217,1153060609606820021),(1218,138554371571901),(1219,17614238573116593933007782423428120580),(1220,37782916774054981290737684),(1221,1108004270019068054),(1222,125909249663140),(1223,563017031751532604),(1224,16711852216),(1225,9076816019291618558130),(1226,14020088513050473570349),(1227,118761551667348),(1228,13134568226422339821604),(1229,1445688469291941908),(1230,963839047049715798),(1231,1648379043718479911),(1232,1261037034869424133),(1233,11806425173860825923616),(1234,8191210148874247422097),(1235,125909249728676),(1236,9076816018191502762162),(1237,32988570320916),(1238,37783433305411993916112928),(1239,1585329197751697425),(1240,1135033015347019972),(1241,959382182504931349),(1242,169328817643556),(1243,837766848812695697),(1244,7708197100478707265419444872511524),(1245,16980336855),(1246,139103590695117),(1247,1139536614974398628),(1248,9335160511064274591891),(1249,170428463489062),(1250,7822234720708013883476),(1251,31133418946813199999688736),(1252,12416516149),(1253,1540282755446382662),(1254,2287666510258040471572),(1255,1544788004811014176),(1256,13208364209916567248966),(1257,9335160511064610136211),(1258,15237506058024617959494),(1259,140754200477909),(1260,136903761199188),(1261,140752589652184),(1262,990909028627644563),(1263,11807303344999421444116),(1264,4612235516959112167456),(1265,4169428084752130891808),(1266,423386199231971366),(1267,423386198426689574),(1268,136903761657940),(1269,9076798003793396162695),(1270,279256165802983444),(1271,1585329197751713809),(1272,6789190041979778637960),(1273,37783433354950489835978772),(1274,563000536660877332),(1275,20804427814),(1276,137455665463521),(1277,15385147574503101579341),(1278,175933739221024),(1279,1531305793096949828),(1280,17181909207),(1281,860289795288826018),(1282,176473763905544),(1283,3547445),(1284,1711498158918287452),(1285,114860497212369227316109332),(1286,2150190453584585906418744278794244),(1287,4612172457770383466516),(1288,940942028867007175288410374204),(1289,103915996954786),(1290,15385147558010427047996),(1291,279807698323500492044639010848),(1292,279807093712985204193264795680),(1293,881501563393400308432514744324),(1294,141303955292272),(1295,12618969216239284682759),(1296,1126021967399051474),(1297,14765744338),(1298,14765744343),(1299,2810165),(1300,2531609),(1301,936845489248239752),(1302,1387155418031472676),(1303,8707709976289488437393),(1304,32988905865236),(1305,1126004373065261234),(1306,111225344864159682556985361),(1307,1441214009675595793),(1308,21542207508),(1309,391858252256002086),(1310,139102651064525),(1311,18791604256),(1312,53171412006152339592386521243465400352),(1313,414377900465455124),(1314,1126035162746544318),(1315,68725986992181),(1316,1153060609338491070),(1317,544996035031523366),(1318,1031448573509214404),(1319,136905708183736),(1320,9224480039474923405475),(1321,1121523315103932585),(1322,544992736026787920),(1323,1031448573777354885),(1324,34088081997856),(1325,1387177408666705956),(1326,7674638264415596716168),(1327,8117414164280642797713),(1328,69823804902881143901438114),(1329,309519165960709828213360525348),(1330,127008694296791),(1331,123709488275664),(1332,139103322136766),(1333,31435871780660140451610662),(1334,9335169517714511872120),(1335,309519165997544756919495245870),(1336,136904701575352),(1337,1108012517093335079),(1338,66526292648006),(1339,544992735825420370),(1340,123709689569413),(1341,1842030525804879918),(1342,1035945576267300947),(1343,1108012517093875847),(1344,463918595878305799),(1345,1022420481855627428),(1346,127008962322567),(1347,1022418282630906004),(1348,1013428677844189334),(1349,127008761372838),(1350,13577312604388730871825),(1351,936845490791792785),(1352,1031425481885761669),(1353,13208337187768912715823),(1354,1040450275138142343),(1355,1013428677844287638),(1356,23958855784),(1357,99517480665250),(1358,13208413748962578186278),(1359,1071978770998018193),(1360,9335065929974743187604),(1361,222108462866476),(1362,8296391996328656499407974377340932),(1363,1139536065151598752),(1364,111225344864159682825683021),(1365,9445840973305092604066),(1366,140754468790447),(1367,500954135271504618338392143912578189107284),(1368,77380587615848981528486050),(1369,968371786755506323),(1370,1139537714419040418),(1371,14429888659),(1372,307042076661112988414421516332),(1373,20804255763),(1374,18791800852),(1375,1531277205727518788),(1376,9445872502903752286414),(1377,1540401502702059582),(1378,1108004270019068102),(1379,9335065929974743187652),(1380,7969930302377627287687),(1381,990910679573217461),(1382,127008492609705),(1383,118761685926095),(1384,1139529467276443853),(1385,9335169512216416657528),(1386,7674638256168252833925),(1387,936845490254913669),(1388,13577871053491706593360),(1389,1441205211233640465),(1390,6494033124651959435400),(1391,77380587498748243787415740),(1392,12987016787981905797152),(1393,16913375373),(1394,16980582615),(1395,12987070831176964505632),(1396,208924121587772),(1397,1032479775865302696979031826468),(1398,208915598762076),(1399,972895730905170070),(1400,208915598639163),(1401,1126030763626258622),(1402,9150521906049252991096),(1403,137454457438383),(1404,9150431836806961201300),(1405,277330608654923736974124138512),(1406,127008492937429),(1407,1842068461975978028),(1408,1108007568553975958),(1409,484580867950477526198262923972349360717860),(1410,20804149295),(1411,14020966716625668907040),(1412,114861087508177387602452557),(1413,14021056788617746849869),(1414,4612231016111485501508),(1415,544994935452770340),(1416,886471457437845056170932953120),(1417,66522601127944),(1418,66527433064456),(1419,13134568226422474448964),(1421,20605184100368234123130393486312914948),(1422,1139537714418983074),(1423,1787984032748314628),(1424,208915598770235),(1425,66527433064468),(1426,130857387729111),(1427,990910129817288852),(1428,309517049676330112222436499502),(1429,114861087508177387602190381),(1430,1026940575633997924),(1431,382494994657707949527098180014142451351572),(1432,127008023158934),(1433,544991635843751956),(1434,990909030104334517),(1435,990910129817288885),(1436,13134824933800324931652),(1437,1603340298196131908),(1438,477434892654387253),(1439,136348636741648),(1440,23689691144),(1441,981902380337037398),(1442,1837520880809984078),(1443,1108016365452378302),(1444,1531274456948449348),(1445,7859123705255805616180),(1446,1139547059999326328),(1447,138554371514540),(1448,29058400264),(1449,130307430121549),(1450,299613529878659492925854359584),(1451,9445840982105011241158),(1452,65894242622850078675615876),(1453,34087410860040),(1454,1121517267924459668),(1455,139104932954300),(1456,111225787599528250737033264),(1457,12987070831177568526368),(1458,75564874335436931207626914),(1459,3579091732647238598664),(1460,1139510223473770644),(1461,119860593524848),(1462,127008962543653),(1463,34088887402544),(1464,7859209291242790887558),(1465,118211795656837),(1466,972891882479747205),(1467,118761014304901),(1468,1711436585126035547),(1469,118756383268933),(1470,563012082002665504),(1471,1121518367436087431),(1472,972891332254245000),(1473,1589821251701473300),(1474,8265114235804377546888),(1475,15436906723),(1476,118761216065669),(1477,8412688191693260423366),(1478,63145226386079993468115362949943173202),(1479,131407076245695),(1480,9224385468831423414426),(1481,69823657410009289765077124),(1482,8117490733720645304465),(1483,6493974569610130817159),(1484,1531292598890307652),(1485,544988887534764064),(1486,941318849084227616),(1487,108210667240147478122979360),(1488,1441220603456888864),(1489,1441220606745362485),(1490,125909249466501),(1491,32038674276312695781498884),(1492,1711436585126027349),(1493,33853944789819434383802372),(1494,56494461720635688689786308427396980797),(1495,9076838540037124710535),(1496,170431214927919),(1497,170431214927879),(1498,51509735027119074660946957828498800644),(1499,7261909808262209505806627541467175),(1500,1026943868463816800),(1501,175925887344657),(1502,4464580473187327016977),(1503,120411020517574),(1504,8523413677835724071074),(1505,1531279404817883141),(1506,4464580493531446640672),(1507,4464580493531580956704),(1508,136905171460322),(1509,1711436586065690677),(1510,1697910392141512736),(1511,9445746397715736682656),(1512,76473081477272186739916945),(1513,9335065929974743072916),(1514,3023169),(1515,1860040527677202491),(1516,3579091739247999860768),(1517,125355600846953),(1518,5132068671379934140420398895186082),(1519,111225344855152483302244369),(1520,127008962322565),(1521,1040457421158785193),(1522,37782510954696409709248544),(1523,229260254863442),(1524,108864805601361),(1525,32040297760945562395926534),(1526,92367097765991),(1527,126455112474729),(1528,9335178527112722612397),(1529,1153058960070656095),(1530,465557791212007738595025175794494252138500),(1531,129757876101316),(1532,99517077823622),(1533,959366237707739270),(1534,74961444515354237002195064),(1535,7969930297429825036421),(1536,136904701567160),(1537,139104932839614),(1538,972891332119953543),(1539,1031448024491663570),(1540,423386199433150484),(1541,9445872506202488479932),(1542,11364509455477562056708),(1543,13134590746619634556964),(1544,436899747497435168),(1545,563003285842878496),(1546,153937332576288),(1547,227055460081702),(1548,544986138151632964),(1549,981901280825409620),(1550,3088695),(1551,14906410425567597264928),(1552,130857387704518),(1553,8120680501),(1554,9224493560170953719986),(1555,169328817643540),(1556,990910679573217413),(1557,15053034108739421585474),(1558,1153058410315129045),(1559,1139547610224754860),(1560,18791276564),(1561,176477455401030),(1562,169333179981877),(1563,15385147560759206117436),(1564,3375225),(1565,123709689569415),(1566,227055460081726),(1567,120960776315013),(1568,77380587633858430155210914),(1569,153933775511559),(1570,16980582616),(1571,1842008535035191302),(1572,1139536064345972896),(1573,8302034753247350751377),(1574,1013431976714756241),(1575,8302034753247350358161),(1576,959359089606967428),(1577,15503999183),(1578,15385147558008279416877),(1579,614084758006532751171349807224),(1580,127008962683044),(1581,130857387704535),(1582,1697904893777821703),(1583,1031443076219551892),(1585,8120434696),(1586,12819202210),(1587,1040450275608395912),(1588,15906668685),(1589,129757741752484),(1590,16980385980),(1591,76473782489599975722582164),(1592,13134550211474074664996),(1593,74357719556396108056346774),(1594,1544801748974714930),(1595,140754200355032),(1596,972894631594926228),(1597,8120434708),(1598,1076479072090505349),(1599,1013430876733325460),(1600,34088887402528),(1601,562984041838952480),(1602,9076798001593970114695),(1603,1153045214564942040),(1604,8744603462786767601812),(1605,138005421342951),(1606,108203030288100962368938063),(1607,140754200232147),(1608,9445859000901500125390),(1610,227056332455986),(1611,15101255815),(1612,671102870770851908),(1614,990910679572709523),(1615,66524480405536),(1616,1116972981131706488),(1617,13577312604388730724423),(1618,1031443076219043987),(1619,127008962543780),(1620,7305658333200229924999),(1621,125908511531156),(1622,1139536614974202029),(1623,125908377297060),(1624,7464798320405253631385951831597073),(1625,16711868600),(1626,29058547750),(1627,12987016787981436035104),(1628,118752692199493),(1629,119860794556561),(1630,123314344747336099095494722),(1631,8744783632612264771732),(1633,11363649242107861958661),(1634,1139545961628704990),(1636,188022327394323),(1638,170428396429350),(1640,188022998655063),(1641,119688268305299409180672066),(1642,32040076422541273222185026),(1643,107598567378292548068548676),(1644,120410953269398),(1645,20804059155),(1646,127006881996966),(1647,9445872511700381974702),(1648,1711436585126060123),(1649,8276094665860639745236720700375072),(1650,9445872513899271258321),(1651,1135026966690889852),(1652,999917878961578119),(1654,9445872502354197463202),(1655,1013429776952729733),(1656,1022438075987951764),(1657,1585320401457225760),(1658,972894630789054597),(1659,30830043577577798159613956),(1662,7896165820435117408342),(1663,262463237744553761983627837444),(1664,1747451633954234372),(1665,18611342099260499994968268333337944110),(1666,3136225748696426758176),(1668,2435051291319650533380),(1669,139104932970718),(1670,1008926177124515936),(1671,262470492037476332790507159556),(1673,1711436585125765173),(1674,1067474069577007252),(1675,8781690619463803961513),(1676,1040455773166313607),(1677,119687567288493311217205314),(1678,18777495616067495222851165422361100332),(1679,279808000370424893023302664236),(1680,8707854109071898083473),(1681,170444033146899),(1682,81921737293856),(1683,153937332576264),(1684,102767402561860751554420756),(1685,139103590523025),(1687,887275652884635668),(1688,107761266991175),(1689,141304223629408),(1690,3689691126249694732292),(1693,208924121587804),(1694,269899643983874462136911577092),(1695,66526963531824),(1696,11438107360861863166014),(1697,32040223973969267557703684),(1698,1441220607819104301),(1699,815249400095998013),(1700,66526963548208),(1701,175928370511920),(1703,207263780880446),(1704,32040223973969267557703701),(1705,981897982156111924),(1706,32040076422541273087926338),(1708,9335079442970500661396),(1709,1819512527668027438),(1710,1135006070466060309),(1711,16711483488),(1712,1441214009675595823),(1713,188029843726418),(1715,1697904893777846279),(1719,119860593524904),(1722,114859316620739711664037924),(1723,7231862348606625349765),(1724,1711436585126035509),(1725,1387176309222187044),(1726,1824012829767278596),(1727,262470492295739762522475110406),(1732,1387164214124494893),(1735,66528037167136),(1736,1324114369768120326),(1738,1328617970402385926),(1739,1842018981268070406),(1741,11363685274753373192237),(1743,18791604244),(1744,1040432680335081607),(1745,139104932503721)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2714592 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2604286822f11f1 0x1a2c3cf8d230cce 0x1944327865902b2 0xae44b1806518de) (w 0x82c16083450916 0xf6466d8abb0822 0x124c3868cb10012 0x1e8400f85e50922)) (q (w 0x11c61880fd01a2 0x1aec2f3803504ca 0x1d9445287710cf6 0x1db43ac876f0e52) (w 0x258a1a2c40b0b9e 0x102e24580ed0572 0x2cca1a2c1550689 0xe54286885701b2))) (q (q (w 0x1b7434843958092 0x193e17e833c8bcb 0x1c3603580710e55 0x7c02183d90011) (w 0x3f407c840f0826 0xbb44b0434b8696 0x151458784ef02e2 0x13da277c4df0c1a)) (q (w 0x13ea3d6c0210046 0x9e243bc37b06ee 0x1aec33d88a517ea 0x34c3b887650586) (w 0x2ccc2e58c2301b2 0x253e01a87fb0482 0x3443dd83cf0821 0x9e4618848b0a12)))) (q (q (q (w 0x1d9435d867b114a 0x21942e582410ee2 0x253c296852b1002 0x10424a7c345021a) (w 0x241ec8d231b2a 0xd2c00f87a1092a 0x1aec33d88a501fa 0x31ec2e587710eca)) (q (w 0x2f321a5c5d30a0a 0xf5c34985cb1302 0x103c16180490332 0x229461e8c170826) (w 0xd14023834a92c3 0x1424209434b84a6 0x13124b1c8a5182e 0x19c43908c311366))) (q (q (w 0x9c258cc9631367 0x30c40688ab10c06 0x2c643d8c4910f62 0x16cc17e87a90a06) (w 0x6044d3816f0b62 0x26ca1a2c34504ca 0x21ac43787b112c2 0x16cc0b785b1068a)) (q (w 0xbf44d385030f52 0x3164132834b0302 0x253c132834b0302 0x11b2132c155006a) (w 0xba21a2c4c519e6 0x5bc4d3434b8022 0x60408647b182d2 0x9943ef494f98b2))))) (q (q (q (q (w 0xc241fc833892c3 0x15e440a877f19ca 0x10dc23e85e70c4e 0x2fb42e782650fbe) (w 0x189c1628a6887f3 0x15e60ae8138858b 0xfe43bfc2c5180d 0x9943ef87ab08fa)) (q (w 0x20561ee8a2287f3 0x26ce1a180530671 0x18ea1fcc3f90fc5 0x2a9a534caa31766) (w 0x18ea553c47d02b6 0x97455180d301b2 0x2d5412082cb1b12 0xc342094ab183ae))) (q (q (w 0x1dc45038ab09633 0x25dc42a880f114a 0x13ba558c5cf0eca 0x1fdc24582b901da) (w 0x1d9c44b8ab109df 0x2ac613285e70b9e 0x1dc435d88c709dd 0x9942e78767112e)) (q (w 0x174c55385e71562 0x2ac60af8c4e89df 0xa7431385270b9d 0x994428847d125e) (w 0x149c27c87f88a4f 0x24bc0fe85650702 0x214423e88c90c4e 0x13be2e9826509de)))) (q (q (q (w 0x18da293c30d13a9 0x32bc60348c981a2 0x7bc16580f893ab 0x1dc435d88c70cf6) (w 0xe542084b558b9e 0x13ec11785450b1a 0x10146788a69079e 0x2d5406880d301b2)) (q (w 0x231c13c885905fa 0x1aec42a880f0482 0x1d643b288a50ee2 0x99424585cf0eda) (w 0xe5420587f6872b 0xe56132890b04ca 0xe5423e88c916a9 0xd42205c3f909de))) (q (q (w 0x3440c080f90c4e 0x19ec21b863713aa 0xe5423e85cf0ee2 0xd461fc84ef0816) (w 0x1c343958c3b0685 0x27544b583df0306 0x14b421b82fd180e 0x13bc1ca847d06a2)) (q (w 0x2a9c429435187f2 0x1dfa1cac26506a2 0x994429847d0f8a 0x68a1a8c351072a) (w 0xab21cac5a90b66 0x4341a843f98366 0x1a44651893e8817 0x241ec8d230822)))))) (q (q (q (q (q (w 0x3e407e87a1003e 0x34cc306814f0a8a 0x141402385e71892 0x19ec35d880f06a2) (w 0x1d643b288a50ee2 0x122c12985c90eda 0x99420584f90572 0x1efa132c2651772)) (q (w 0x9c2277c5b10b4e 0xac2386c60d12de 0x18320d0c7730342 0x179c3bc42b18702) (w 0x68438647798e12 0x16d42d883dd05ee 0x2a845e985a70b5a 0x3b43d5843708fa))) (q (q (w 0x686132840b06a2 0x1dcc0b586ab14a1 0x16b42d884ef05ee 0x10dc5508bd30b4e) (w 0xd4420581a101da 0x253c4b041a184ca 0xce2132c1a106a2 0x39c1748c3b063a)) (q (w 0x10dc0c68c0712d6 0x102c0c4826508fa 0x5a427d894f0abe 0x6842708c5905fa) (w 0x1994350418d86a2 0x9963a485648343 0x5d4333829f04b5 0x36240cc8cf70d1a)))) (q (q (q (w 0x128c218841e86a3 0x159621988168817 0x1ff2355c9070f01 0x15145e5470d9796) (w 0x1dfe3138ac08ee7 0x321a3dfcbd50b1d 0x2a6458b48c988e2 0x41c1628456920f)) (q (w 0x242e2f484710f72 0x242a49fc52d1075 0x5bc2db490b8e22 0x11c3fa494f82da) (w 0x6343ed49618fe6 0x634023871a92d7 0x1b5625086d492df 0x2f3a4eac0470fb9))) (q (q (w 0x27543ed4aa18942 0x2d0c0238c1a93ab 0x270e60e89c296ab 0x102a5e6c5c11989) (w 0x129435f440b8b82 0x205623b88148d7f 0xc7e2ba831f1841 0x2f3e07e801f01f1)) (q (w 0x2f4e0cb830d0141 0x19d455d8bcf0c79 0x2fd636086c5114e 0x1c8407e809b098d) (w 0x3f2611cc3d0ce2 0x2aec13d8bcf0c02 0x74439686bb0cf6 0x1a7c611849506aa))))) (q (q (q (q (w 0xaa415082270d32 0x180660982d305ae 0x3f40e880411a1d 0x2aec13d8495179e) (w 0x229c61e86750e52 0x180436086c50d92 0x2bc434c46019826 0x2a8c5b74c23960e)) (q (w 0x1704251854096df 0x31262f3860c8a83 0x144a627c45d06a9 0x318607e80410086) (w 0x2bee113822915f5 0x2c124a5c0ed1295 0x2c1649985cb183a 0x3f4123804119fd))) (q (q (w 0x2c1413b827b179e 0x1dc435d8abb0cf6 0x16d420f4c1d8b96 0xba420f4c878b52) (w 0x2cdc38d4c9385ce 0x284259bc45908c6 0x1e064b687811532 0x156a485c49f1215)) (q (w 0x2aa22adc69f0e96 0x1784537496d8766 0x1dcc2814a998bc6 0x98412e81710b32) (w 0x9044f64773854e 0x11c0c6883093db 0x59615381649553 0x326e0b5816f0a45)))) (q (q (q (w 0x328e3de85c30632 0x32be25984ad1aa5 0x33063fa818d12c1 0x13fc27e8c45169d) (w 0x2d3e0b78169039e 0x33162dc862519bd 0x4c00780170de1 0x179c1ed894e998f)) (q (w 0x2f362518bcc9997 0x13b420384590bfd 0x17046654ccf85da 0x45e24181169997) (w 0x1234306855d197d 0xe8c1d38c72997f 0xf541f843a38b82 0x5bc0b4898c874f))) (q (q (w 0x1bc21eac4fd0ace 0x3c00b898d84fe 0x73c1ea4c738026 0x130a1eac16f02d2) (w 0x1040cc4b839706 0x25bc665874e8333 0x4c00b800f1052 0x3745b487ae99bf)) (q (w 0x2da60b4816d01a2 0x3e25dbcbb70a21 0x5545b487710cf6 0x1f12672c52d0b8e) (w 0x337c3dc8ce51946 0x5c007882912de 0x1a7c1914cdf8026 0x2124231832388ca))))))) (q (q (q (q (q (q (w 0x1d9c01388af0bfe 0x173c3c08207045e 0x1f1c0aa86db0ec6 0x5c00788290a5e) (w 0x337c3e985470026 0x5a40b687af1a8e 0x346c53b484981a2 0xbcc21686d10f7a)) (q (w 0xbb42cd840714ef 0x13dc278845908ca 0x1c6c3e387b31292 0x225c0098017001e) (w 0x165c2328a7689ef 0x1e044ad85ff199e 0x1d9c45784f704b2 0x37406c871b0b9e))) (q (q (w 0x1ecc29785471092 0x20a466f87d30f8e 0x3440098017001e 0x212622e8b7889ef) (w 0x13dc53bc3d50f85 0x22bc50544f799be 0x282e2e587671202 0x5a43b389011a51)) (q (w 0x1ee42318a0b0a8a 0x20a427b87c30f62 0x1f4c0098017001e 0x3c41485cb19be) (w 0x2c8a5bcc013002e 0x13dc5bc852f02aa 0x4c00b800f1052 0x2de61208cc289ef)))) (q (q (q (w 0x6ec47480730479 0x73c3d5827f047b 0x13dc0e9816b02d2 0x20662ca881891d3) (w 0x1abc130881f0bf5 0x1d8406c82a702ea 0x17cc1ea871511d2 0x1abe009800f002e)) (q (w 0x11c3a78435169d 0x5c3e189a70f72 0x5bc0b48013001e 0x2de240fc4f70fa6) (w 0x3643d68739140e 0x225c4cc8cc2969f 0x3fa4ccc17512aa 0x207c4cc8673169e))) (q (q (w 0x3fe06c86af02aa 0x1ee40238a010e9d 0x23743d5481f934e 0x5c3a784350b7a) (w 0x176a46ec013001e 0x11c38d843b131a 0x13dc0098017001e 0x266621d8c44931b)) (q (w 0x1ebc46e80470e36 0x3c35787d301fe 0x3fe27b8013002e 0x1abe0b7816909f9) (w 0x1f4c1ea85470e29 0x2806009800f002e 0x5ac0b481cf0479 0x19e4618423d83a6))))) (q (q (q (q (w 0x3641208cc30d5a 0x23a43b086af0e2a 0x3c00b80ff0a8a 0x43465140ff8026) (w 0x3c00b881e821b 0x1abe0b781690026 0x89433d8a3f0371 0x5a42fd89e10f0e)) (q (w 0x1cc00d481f82d6 0x5c11282330372 0x5ac0b48013001e 0x104286835091d3) (w 0x9e420880fd0b1a 0x22944aa86750eb2 0x1b0c36286c7114e 0x26ac16c80d30d82))) (q (q (w 0x1ef40d782c311d2 0x165c2dc894f07b6 0x291c38d881f0bbe 0x8f413f87610482) (w 0x1f4c3e387b30f56 0x13dc1ea87151402 0x5c009800f02aa 0x207e1e882d486a3)) (q (w 0x237406880ed0f72 0xa7415387af04e2 0x5a40b687d306a2 0x352a1a8c15509ee) (w 0x24de13b88dd926e 0x74e0e982bf1989 0x22474c8e90f55 0x2da449b8abb0482)))) (q (q (q (w 0x9ec61880fd0082 0x1b0436288a70cea 0x23a40aa87b31a96 0x4344c68ca28f67) (w 0x1eca49bc4f70b76 0x24dc07f84f703a6 0x16b452840ff86a2 0xf3c37c841086a3)) (q (w 0x1f4c3098309054e 0x43463b8ca30a46 0x14a43e285bb0576 0x5b421d87b10e2a) (w 0x23a40aa816f02d6 0x3fc11e827f0ec2 0x5c007801309ee 0x1f4c0e988ac81ff))) (q (q (w 0x1ee459e8a471946 0x8f413f876101fe 0x1f1c009800f002e 0x5c37884f702aa) (w 0x104207fc013001e 0x18a43e0410d944e 0x11644ed41d381fe 0x1ee406e82a70dfa)) (q (w 0x331c4b48c2d0ec2 0x3fc3e081d30b76 0x74e009800f002e 0x1f040e985190fa5) (w 0x3fc3e0843d01fe 0x31cc4bf87c083a7 0x177c4fc423d81fe 0x227c50387871796)))))) (q (q (q (q (q (w 0x30b438d44f7854e 0x16e40e9854709ee 0x3c07f87c10c52 0x8f43b080170026) (w 0x4c00780170fa6 0x99456f41d394ee 0x1de211ec47d1816 0x1abc3c4823d023a)) (q (w 0x18ac0e7843908fa 0x8f607f87c103a6 0x11c3a784330d7d 0x1f04315823d0f72) (w 0x3c00981d301fe 0xf5442f41d3802e 0x4e408b8362847b 0x10c44a783e102b6))) (q (q (w 0x177c22c85c10946 0x1f042a3895b0bfe 0x173c3b388af01fe 0x5c00781d31052) (w 0x56c35842658026 0x8cc0a882d889ef 0x116408a85008a33 0xf2c08b84d30ace)) (q (w 0x146400d815f0862 0x1b2c13287c30946 0x73c2e787710ece 0x3fc3e0816f02d2) (w 0x74c41485f30f72 0x4560098017001e 0x20a2132c5f307a9 0x5c00781d31646)))) (q (q (q (w 0xeac35843d58026 0xf540a782cf0b26 0x1db43ac80ff0f82 0x151c50584590b9e) (w 0x5c00781d31052 0x34413842cf8026 0xa740b4816d059e 0x4c00780170e2a)) (q (w 0x4563dc811504ca 0x1f04132cc6d0fa5 0x4543e982b901fe 0x14b454587c4822b) (w 0x74c414816f02d6 0x5ae0098017001e 0x5ac08a847f1295 0xd4208ac0ff0f82))) (q (q (w 0x101c200813905ee 0x6c0af847f086e 0x171c3b886cb0a32 0x1c6c0768271053a) (w 0x5a40b6823d0066 0x20a408a87bd12de 0x4c007801703a6 0x31fa0b4c0ff0f82)) (q (w 0x3b423f81690b4e 0x25bc11e80330e36 0x3fc3e081150f7a 0x5c00781d31052) (w 0x1fc1b141158026 0x56c23f889b025e 0xafc068871b102a 0x3d44638c27113e))))) (q (q (q (q (w 0x25bc3e982a70812 0x6c00780170026 0x1aec50382a70a32 0xaf42e587710d96) (w 0x25bc3e981d9039e 0x74c41481150ec2 0x1f040098017001e 0xa9c132416981fe)) (q (w 0x1dc45038c27053a 0x20a43dc80dd0b9e 0x5ac08a876103a6 0x5c00781690e9e) (w 0x5b607f87c10026 0x146400d847f1561 0x5ac2e787710d96 0x3fc3e0842b0946))) (q (q (w 0x1f4c15381d31052 0x5a43a7816d1996 0x3c00981150ec2 0x10407d400f802e) (w 0x3fe22f85fc8027 0xd840aa840b1a19 0xba41ac835d05ce 0xaa45514115801e)) (q (w 0xb9c2054169983e 0x30720b5c00f05d2 0x2b9441482db0dd6 0x5b608a82d7045e) (w 0x3c17482eb1a81 0x1b0445385e70b82 0x33844c0416d82da 0x2cdc26284c90b0e)))) (q (q (q (w 0xa9c15087610d3e 0x1b2c457872905a6 0x1dc43b3876f045e 0x1bac6c785cb1266) (w 0x3c08a82e505b6 0x74e1208c82839f 0xd740b581cf1a19 0x1c74007836106b2)) (q (w 0x1704562416d82da 0x1dd417482e7086a 0xd641b0835d02da 0x291c38d416d801e) (w 0x10d464941cf885e 0x7662e0800f096e 0x32dc17a8b491301 0x1c6c5e789570992))) (q (q (w 0x19ec48088af0e52 0x1d9c3b7842d0da6 0x5a42ef869f0ee2 0x24c430e8b7d0b96) (w 0x2cdc0ec88290c5a 0xb9416d86eb0be6 0xd740b58d0d022a 0xb0c15f836106b2)) (q (w 0x3c25b8c930582 0x1d420ecc16d0b82 0x7b4530858d0a5a 0x1a7460f81df045e) (w 0x64402080d50c76 0x9e45e78c3101fa 0x1b2c35d867b0eb2 0xbac2e587710eda)))))))) (q (q (q (q (q (q (q (w 0x3c17382db0dd6 0x8f4216871a847b 0x20a411f824b0ad2 0x179c60185b70c46) (w 0x12dc64981d90e3a 0xba417582c30582 0x5ac68685c1022a 0x3c1b0835906ba)) (q (w 0x263a0ecc16d057e 0x3442ef8b2708b2 0x291c518861d0e36 0x324c0e788290c5a) (w 0xb942f982a7096e 0x5ac68685c1022a 0x3c1b0835906ba 0x7643b0816d057e))) (q (q (w 0x17042168c9282d7 0x2db459641cf801e 0x14b42978a2d0ea2 0x3743398b2312aa) (w 0x8fc0e7871b182a 0xba417282eb0b6e 0xd641ae85c1022a 0x1d842f3800f06c2)) (q (w 0x1c74601882903b2 0x12dc0b682bf02d6 0x35406d863a822b 0xb9c172833e82d7) (w 0x73e217840282db 0x76637286d9176d 0x8f629789b11659 0x1bea132c07d0249)))) (q (q (q (w 0xaf61f889f31032 0x26c421d896f1051 0x250a167c2eb07fe 0x8ac1188351892a) (w 0x7442c984c708ba 0x8ae0a983b9135e 0x8c6232845d06a1 0x164c5e284c70412)) (q (w 0xb945f442098b16 0x8ac00d807305ce 0x1d643b388af1a26 0x17343b787290eda) (w 0x14bc4b7871d0a8e 0x1bac16d81151686 0x3c1ac835d06c2 0x2cac104422b8de2))) (q (q (w 0xb6c375822b0b26 0x1d643b78729112e 0x1d9c4578d130eda 0x1c742a3852f0b9a) (w 0xd7408a8b4312de 0x826007836106b2 0x265415581731af5 0x34340aa82088457)) (q (w 0xd8421d84371052 0x826007835906ba 0xb94167871507fe 0xd8408a8b4305d2) (w 0xb3e007835906ba 0xce419f80730799 0xd7417382e505b7 0x11fc378800f06b2))))) (q (q (q (q (w 0x25bc4d842cf859e 0x10ec1048829165a 0x2d0c17282eb059e 0xd641ae8361022a) (w 0x8f433e4209801e 0xb9437582eb1052 0x4545aa871b1686 0x3c1ae835906c2)) (q (w 0x10f45238d0c859f 0x1c7438d86f1059e 0xd8408a820916aa 0xb3e007835d06b2) (w 0xa9c28c81511409 0x17c039801b01ba 0x2d5438e82cf067e 0xb9437882090e36))) (q (q (w 0xd741b0811505ce 0xfca104c00f06b2 0xffc38a871b0a52 0xb6c26787510bba) (w 0x1bac47b8a710672 0x2d0c17482e705ca 0xd741b0827f022a 0x8243b0800f06b2)) (q (w 0x290c068875e859f 0x16ec291819d02aa 0x118c38a85290ea2 0xf4402a871d1362) (w 0x10f438d8b551a1a 0xbac13f82cf0876 0x2d0c17382e50dd6 0xd641ae8361022a)))) (q (q (q (w 0xb3e1048761001e 0x1a0a16dc4591669 0x5dc13b858b10f6 0x2c3419e80290756) (w 0x83c14581e70b2a 0x151c4a485ff12ae 0x1aec17389b10e2a 0x1d643b388af0ee2)) (q (w 0x26bc00d80730eda 0x10dc68682e905b6 0x1ca437580550e36 0x1d8411e85c70ede) (w 0x1c7417582e50412 0x20a408a8b4312de 0xd641ae8361059e 0x3b4201401b801e))) (q (q (w 0x8f402a871b0036 0xbac167882912de 0x2d0c17482e50dd6 0xd641ae8361022a) (w 0x6e1048761001e 0xffa0f3c5bb0345 0x6c37842098876 0x8f62b385008037)) (q (w 0x1042167c2bf17e5 0x189c46442db8b2e 0xd4652689b085cb 0xac62d5837f0561) (w 0x18c21b1c0d30c65 0x1dc436584df03b6 0x9da0edc76512ee 0x221eac6670582)))))) (q (q (q (q (q (w 0xfce01a8abb118e 0xa3c3da81e1174d 0x1c0ed8c9f0f26 0x1d9c44b84df0006) (w 0xc5d340078b9a 0x17d427841db8516 0x6cc5cf82ad03b6 0x325422580070516)) (q (w 0x2c8c06980b90b42 0x225c3b886cb09be 0x17343b289770ece 0x2dac008801a800f) (w 0xf1461d801903b7 0x112e03486f68857 0x4361e8810d113d 0x133e4aa88af1ae9))) (q (q (w 0x131c10382c10461 0x8c616c82d30992 0x161e691876b036d 0x13222eecc8f0801) (w 0x28a407e45f588ca 0xb6c2fc4613936a 0x1a9450388a50f0e 0x96c2cc895a8c57)) (q (w 0x1ce439a8a070f06 0x73a318c547181e 0xe9421041cf87b6 0x2ebc0d143a58742) (w 0x122423b80108c67 0x7b40f28c9e8cfb 0x2fc06381248d5f 0x1afe1c98bea818f)))) (q (q (q (w 0x68611a82c10341 0x8d2369c24102c9 0x199c31d86a31886 0xb6416982070d3a) (w 0x49c14a812e8d47 0x1b664578772852b 0x1bae3b88767140e 0x218a37cc4770801)) (q (w 0x39c20046fb88fe 0x2c2c48446fd87be 0x1cc3c7471b88c6 0x1d3e07889148e3b) (w 0x27604e83130021 0x30238ec71d0685 0x206c487876113a6 0x13845f08d190b86))) (q (q (w 0x3063f887d511d6 0x11341cd83791aa5 0x305c53984128ea3 0x15d4290476b914a) (w 0x238462288048ee7 0x13623bcc3e90b8a 0x25821d2c3a5026a 0x1de63bc880515ca)) (q (w 0x76665b8b1103b1 0x2e4c07980f11925 0x1ece67482e88f13 0x151c3dac529162d) (w 0x20661d688e68f8f 0xce240dc1070291 0x217e57e83190ea2 0x23aa431c4db0991))))) (q (q (q (q (w 0x1fc417e838310be 0x32bc46647f1885a 0xcce199840690bf 0x5543fb84591739) (w 0x11cc6a9487b8fee 0x21ee43d8379077e 0x226e1df8a651aa5 0x188a464c3bf1aa5)) (q (w 0x22dc45146cd8d9a 0x232423987f6916f 0x22da474c7f706f2 0x180245bc39d0732) (w 0xf6c20f48f782aa 0x250a484c5bd085e 0x31940a44887910e 0xa74092807d014a))) (q (q (w 0x2f6424a86210bfe 0xfbc1f8802701a2 0x13243918901115e 0x1fcc1e8815902aa) (w 0x1d4422c87af08ee 0xf3440084530882 0x200c1d587791aa6 0x23a425d837910f6)) (q (w 0x26bc4888518814b 0x317c17e878a8c43 0x9e2498c43b0f17 0x1d3410785730a0e) (w 0x22bc3ac858f11b2 0x1c9c53786670d76 0x304c161872d0e46 0xaa41508601135e)))) (q (q (q (w 0xf043c782330c42 0x11641d587fd0fde 0x1de447480a50716 0x20040aa887b1006) (w 0x242424740a591d2 0x141e1bc835f0732 0x307c2a3854d1af9 0x49414e88b1142a)) (q (w 0x20041e6815900f2 0x30c406881cf0fe6 0x1cb439186cb0cf6 0x11641d587fd0992) (w 0x113c20f832908a6 0x1a9c0788361003a 0x55421a89eb0f5e 0x1fd42838d530b7a))) (q (q (w 0x17cc47484bb014a 0x1d4443d88030ef2 0x3c43b040a586f2 0x200c0608cc08653) (w 0x6a060c5f30ef2 0x2e24210806901e2 0x1de44018cc10682 0x35441f843618be6)) (q (w 0x2f8400d444f87de 0x16dc02b80c9072a 0x26f46a983e119b2 0x2c9427085230aea) (w 0x33042e088010632 0x179c2f987791006 0x65c06a8d08872b 0x292c5e780f901fa))))))) (q (q (q (q (q (q (w 0x55421687f30fde 0x179c65887710cf6 0x1dbc39484310fee 0x33042e7876d0eb2) (w 0xe543fd88010182 0xe562f987791006 0x2954263845b11cd 0x188c15f8d490b06)) (q (w 0x32c43c78d2b195e 0x1fec2e085e70ad6 0x32dc1ca8569164a 0x1dbc3b687290eb2) (w 0x1fdc3f981550b9e 0x1ff43f78431085a 0x20040608cc10812 0xe562f987791006))) (q (q (w 0xf6c1c18acf031d 0x17cc3bc88031982 0x34ac6a9418f872a 0x1ca4658878f08f2) (w 0x1db43ac85e70ede 0x2b3c06088010b92 0x17cc3bc88031982 0xf041b04453872a)) (q (w 0x141e695878e86c3 0x27419d806f0f65 0xfbc1768507195e 0x11e422983cf07c6) (w 0x33043d7845910f6 0x1d9c48087f3072a 0x1dbc3948cb10f1e 0x17243b687590bce)))) (q (q (q (w 0x1de44018801031e 0x2720c7c0c10be6 0x33040c787af144a 0x63e2f987791006) (w 0x63c5df83611aa5 0x1e3c6608395195e 0x179c3b787291962 0x20042e4876d0eb2)) (q (w 0x3042f987791006 0x179c658878f1a56 0x1db43ac876f0e52 0x1de440188010b92) (w 0x33b20c7c0c10be6 0x2f342a08627043e 0x33043d7818f0fee 0x63e2f987791006))) (q (q (w 0xec19e80a517a1 0xa0c00d81bf006e 0x1f5403980f301e2 0x1ebc11282330f1e) (w 0x1de44018cc10632 0x152c15640378be6 0x15a40aa858d193e 0xb0c2a086230fee)) (q (w 0x1fe43fe82bf0582 0x1d642f38cc10b82 0x3040c785cd0eda 0xee2f987791006) (w 0x10c431383cb1059 0xd863c782838fee 0x12dc01d853d1a92 0x1de440180c11982))))) (q (q (q (q (w 0x194201bc0370be6 0x342403280b907aa 0x2c8c58a8bcf18c2 0x1fe426f87fd0fde) (w 0x25dc3b8867b0d76 0xdc3fd85c90eca 0x3042f987791006 0x8cc114822f031e)) (q (w 0xec0aa82828077 0x200c66082330f1e 0xd8201dc5f30ef2 0x200c660815502a2) (w 0xfe205cc5f30ef2 0xb645cf8283850e 0x25dc01d80b905ae 0x1d9c3b286cb112e))) (q (q (w 0x1fec26f85c90ee2 0x1fe406087fd006e 0x17cc3bc8803031e 0x15a462d87fa806f) (w 0x6cc2c684dd09be 0x1ff4156403b8a96 0x31242468d5286c3 0x12dc2a286230aea)) (q (w 0x33641b082110b1a 0xa7414385c10632 0xb6416b82bf0076 0x225c3b687590d96) (w 0xdc2e787710ece 0x3040c787f90bce 0x17cc3bc88031982 0x1fec5cf82ac86c3)))) (q (q (q (w 0xb64143803b06c2 0x33043fc87fd05ae 0x1d9c44b87710d96 0x1db43ac876512ee) (w 0x200c060818f0b9e 0x217a01dc5f30ef2 0x33041ed842d147a 0xd862f987791006)) (q (w 0x6442c0846b0371 0x1fec26f851311be 0x32bc21483090632 0x17040c787f90182) (w 0x17cc3bc88031982 0x1f540398225006e 0x2c5a1cac2330f1e 0xadc0ec82f10b02))) (q (q (w 0xa2c14485a107a6 0x137c5888c61055a 0x330420487fd0fde 0xdc1b087f30ff2) (w 0x1d9c44b87710cf6 0x1dbc394876512ee 0x200c060818f0b9e 0x8a411785f30ef2)) (q (w 0x185462d418f8076 0xcf421482b10e92 0x1dfa0ecc5c10632 0x63c3fb828b8946) (w 0xf1c0ec87fb07ab 0x33041ca835706ca 0x25dc3b38897006e 0x200c06085cf0eca)))))) (q (q (q (q (q (w 0x1f5403985f30ef2 0xa7401d82330f1e 0x330428283d483b3 0xd5c2f987791006) (w 0xbec174435786ca 0x1fec18c84ef067a 0x1cc3d783c706ae 0xec119878f0faa)) (q (w 0x200c66081d907c6 0x1fea1abc5f30ef2 0x1fdc65b818f063e 0xf841ab8d5309c6) (w 0x1fcc66081d90b62 0x1dbc394803706c2 0x1de440180c10b9e 0x444146418f8be6))) (q (q (w 0x2bc05982b300fa 0x354c1e083a30af6 0xe5431185b507c2 0x179c2e087af195e) (w 0x25dc3b38897006e 0x1f5403982250eca 0x200c66082330f1e 0x28aa01bc5f30ef2)) (q (w 0xdc1e3807300fe 0x1f540c78793057e 0xec11282330f1e 0x1de440180c10b9e) (w 0xde40080b90be6 0xee210892b0651 0x113a057c1550ec5 0x101205cc3d10926)))) (q (q (q (w 0x30617e83df01ca 0x32bc17b848907fd 0xf6c216831b0842 0x6cc5d3411181e6) (w 0x76601b8804831f 0xd0a146c0eb1695 0x4441464357814a 0x2fc17343619956)) (q (w 0xe564848b7f12b2 0x2882194c0f30651 0xe422b43a388ee 0x26dc3ea403987fe) (w 0x101604680b087ab 0x1002227c5ed1921 0xf6c2168111051a 0x78c60e411188b2))) (q (q (w 0x310410f870483c7 0x2d72146c5e70c3a 0xf6c2178c29072a 0x225c4578a10872b) (w 0x2a4c6308cfe88a7 0xcb4653446b89be 0x13840d681b10a46 0x3641b1432d8b76)) (q (w 0xa440f88a0286c7 0x364010893a8a0f 0xf1c22545139342 0xbce01182f28ae7) (w 0x1606415818d100d 0x26a22c1c3e51325 0x7f4138460187ca 0x1caa328c18709fa))))) (q (q (q (q (w 0x3c3e547058036 0x1cae074803c801f 0x1d2607180e90e09 0x1d463ee80330fb5) (w 0x1dfe41e80471099 0x1ece237847b1add 0x17fc103836b1285 0x2c1c57882d905a6)) (q (w 0x1dc435d87a08f97 0x364242fc765114a 0x6a2f2c3110bca 0x9cc0c4826d049a) (w 0x2a744cf88de90f7 0x2f3c02483f291d3 0x1aec6a780f904f6 0x9ea49bc7710cf6))) (q (q (w 0x19ac31a80e10026 0x9dc6c882788027 0x165420b86228cd7 0x230413d44178bbe) (w 0x4140a4459587a2 0xb9624e82e49183 0x1b5248cc4371231 0x12cc45b46d58862)) (q (w 0xe8e1ee83a2916f 0x1e222adc5350ab5 0xf1444d47898b86 0x179602485e49137) (w 0x2524a5c5e7197d 0xb0c582409581a6 0x71e0e38afa929f 0x340a0ffc03503fd)))) (q (q (q (w 0x2bb461141c7838e 0x25862958c6092af 0x11aa3e5caed0f95 0x2f840b6446b8a56) (w 0x14b4439496f950a 0x3ec43f8a74931b 0xfc41b687710cf6 0xf442e587671202)) (q (w 0xd440e487f9246 0xc1c98d429327 0x229453a887f1126 0x1baa001c5cb0eca) (w 0x1bae2e580dd1a5e 0x92413680d110fd 0x15dc4ba8a13047e 0x10441848c210b7e))) (q (q (w 0xf4437587d5050a 0x22943b886bb001e 0x1fb42e285cb0eca 0x2fbc27084e5008e) (w 0xb82375c03317b6 0x1514066436f86de 0xbb41f68d79099e 0xa52066c2a7115e)) (q (w 0x220a14acae31a2a 0x8fc45f487f931a 0x34406d80d50ca2 0x13f417c89930ace) (w 0x1dc435d818117c6 0x14b443e8765114a 0x202443f84e11106 0x264a328c033008e))))))))) (q (q (q (q (q (q (q (q (w 0x21f4328c6511aba 0xa4c6c0470b96 0x984491836d09d6 0x37432187ff15d2) (w 0x1dc45038033054e 0x11c2e58767115e 0x1e7a275c6eb131a 0x54419e8beb0796)) (q (w 0x3ec07c805f0086 0xfc4176836d08be 0x1dc433d83d11246 0x14144c687671202) (w 0x224c1c983090ba6 0x29d42e58765114a 0x21d24c9c0330dd6 0x33524cfc8610a5e))) (q (q (w 0xbb41f789a188be 0x1e8c03983cb067a 0x240425d852f112a 0x268623389a09353) (w 0xcf417689b787de 0x26a43cd80730796 0x10c07e8151133e 0xb7c06d80d510ae)) (q (w 0x224c18483931326 0x12ec2e9850514ea 0x1dc433d83d10066 0x1d9445287671202) (w 0x264e375898d0b96 0x24041e884bb136d 0x224c1c982df0ece 0x29d42e58765114a)))) (q (q (q (w 0x3f4165898e933f 0x124021859904f6 0x3541f68857117e 0x1aec4cf881d01b6) (w 0xe4c16f87710cf6 0x172c3b288a51126 0x1bac4c68a750a0a 0xe4c16f89a084f7)) (q (w 0x24041e880d1171a 0x224c53a8767115e 0x6042e58765114a 0x11241b6800285bf) (w 0x23ac16f892307e2 0xcc25d889304f6 0x22943b3890107a2 0x1bac4c685cb0eca))) (q (q (w 0xe4c984e509d6 0x329c13882ed1931 0x60414e823f10d6 0x1ff45748c950a5a) (w 0x13ac4c9800310ea 0x1d9c3b288af0dd6 0xf4402380330b96 0x1d601780748007)) (q (w 0xfbc1f88aed1aa1 0xb7e29a870c84f7 0x1ffc5d48bad1691 0x24041e8834708be) (w 0x13ae2e58767115e 0x2d22375c2a91775 0x117c5d484eb09ce 0x1d9c45789010066))))) (q (q (q (q (w 0x40c0ed44eb8b96 0x110c2fe470d820e 0x189c14644438bc2 0x11c41947ff8946) (w 0x2f624c6c8431247 0xf445ec499382aa 0x784278499f88c6 0x26a618084fe9343)) (q (w 0xa26144828704ed 0x243e2e184e1121d 0x32722b9c07f0ae5 0x1afc20749b781ca) (w 0x142445f46bf8822 0x103c24a85e4917f 0x9fc53849d38822 0x11c0c6883493b7))) (q (q (w 0xc1467884fe93d7 0xa9c64f43058306 0x2806159888893f3 0x40c09285070291) (w 0x25ac3f6495192a2 0xce41bf8b8a92d7 0x2aec14785a086ff 0x199431782470176)) (q (w 0x940f58a1b0d06 0x225c26f8c71162e 0x18be08b809c8177 0x301a501c1071721) (w 0x3072502c3dd08de 0x70e0e481c30582 0x4ac0a2844d091d 0x9ac00188848393)))) (q (q (q (w 0x1fb432885ca891f 0x1792328c88510fa 0x336c55d8a750a12 0x41c3664a0b8066) (w 0xc3453546cd8bda 0x17b4258861c9423 0x11843648a40942b 0x290c33c84950586)) (q (w 0xf4407c8c09115a 0x220c06e81551206 0x123c42e882b10fa 0x3e45978c089207) (w 0x286e0aa80dd07a2 0x240c3bc87d31535 0x6fc0ce817b0ca2 0x19443bc827f037a))) (q (q (w 0x191a510c7ed1206 0x2b343d38d170922 0x7340ea82370aee 0x21743f681551106) (w 0x5ec6d041d5891e 0x191e3af8a9b0e92 0x1de413f87d303aa 0x288432887ed1206)) (q (w 0x1c0414e894483ab 0x1cc00d87a70466 0x75402f807100d6 0x1de413f81551106) (w 0x217432887ed1206 0x284c54141d5891e 0x6ec10987d30c7e 0x21a40c0827f037e)))))) (q (q (q (q (q (w 0x220c0ea88730a52 0x240c02a86510ef2 0x1d6a247c87d0fda 0x123c038806b0e92) (w 0x754439852910d2 0x9fc43e80551106 0x19443f689030ef2 0x12bc319842880ab)) (q (w 0x13ea0eac3e10b86 0xd02247c2f90e1e 0x14ac483463f862e 0xa740b88a628ca3) (w 0x9be2a3826d04de 0x17d2387c2c105a5 0x125424983551302 0x8343a945f599c6))) (q (q (w 0x19a633488d2841b 0x2faa3a9c15515cd 0x21244c0475b99c2 0x14fc2ca48d38a8e) (w 0x22942be453f96b6 0x1cb439086bb0cf6 0x2a8c34f816b0bea 0xb04161880116fa)) (q (w 0x5541e884631486 0x15f63f787fd0ef2 0x18d42fa80411681 0x32022cac6990d3e) (w 0x30ca481c2a1048e 0x6540c98d4b10ae 0x36c29f85950452 0x290c5be849501aa)))) (q (q (q (w 0x23dc23183d1133e 0x17d229fc1551206 0x64c2cac72917ea 0x8a46a58a590d92) (w 0x1654364419382aa 0x2f3c29f80128b2b 0x1cb435d867b1576 0x351434c869f0bea)) (q (w 0x1de40c981551206 0x1652009c7fd0fde 0x4c36086c50c72 0x1de43f787fd02aa) (w 0x229c4528ac28027 0x18e60b5869c8a7f 0x215e1f0870d08ad 0x241e18080710685))) (q (q (w 0x17b442b80a50652 0xc6c189809d0d4e 0x1a9e2de8caf0f5e 0x16c44d883010075) (w 0x17cc65786a7083e 0x1c7201dc5bd0ef2 0xdec28146a78756 0xbe44a983390362)) (q (w 0x1bd41bd89068363 0x262c01d83290deb 0xc6c37a811507c6 0x16f4659803b0362) (w 0x4541f184228077 0x1c45ba46f58652 0xc6c25b86f48e3b 0x12dc21046f58b7a))))) (q (q (q (q (w 0x1c7437ac3290dea 0x1a6c1548c1e8e3b 0x2c84287856b1a3e 0x1b2c45789771092) (w 0x2f7c3ae87570eaa 0x1fec18484df0a52 0x1bd4038841b067e 0xddc3c781570466)) (q (w 0x1ff41b2871d078e 0x151c13587f70fde 0xdde3bc803b0ff2 0x29422b80cb0b6d) (w 0x32e2f683e10b7a 0x16dc2fc81f7082d 0x1cd423189770f06 0xbfc58b87f30e5e))) (q (q (w 0x17b4065834305da 0x2e1c1f08529195e 0xc2418c809d0ff6 0x16f413587f70f5e) (w 0x1de401d87f90a8e 0x32e038800d06ee 0x2c5c39b87290ea5 0x151c13587f70a52)) (q (w 0x32bc20f41f78ef2 0x4220bc5bd0b62 0x105c15d8575177e 0xeac3f981f70ff6) (w 0xcfc1a082ed05fe 0x9ac3fb80710196 0x1bd41bb803b0ff2 0x101a01dc7d51002)))) (q (q (q (w 0x3f4068805f06ae 0x9ac3fb81551862 0x1a7c1178ba08197 0x1b2439685f503ef) (w 0xb0c06586790cf6 0x1ff440080130582 0xec3fa87790fde 0xbb413587f702aa)) (q (w 0x1d4c4d786a686af 0x1fcc23187d505da 0x9ac3fb877906ae 0x1fdc0aa8a3e86ef) (w 0x358c19f441784d6 0xd5c3f983d105da 0x105c452803b0fea 0xddc39687210cf6))) (q (q (w 0x27dc4a643579002 0xdde35a845519ee 0xddc1ec89d319b5 0xbf43fc85470f6a) (w 0x2f3c3f987a10196 0x4c2be82c301fa 0x1fdc0aa87790fde 0xd5c01d87f504d6)) (q (w 0x1ad433a84551002 0xb0c0fb40cb8e66 0x1c942fa80130582 0x1ff440080cb0d8a) (w 0xec3fa87790fde 0xee13587f702aa 0x2ea2065c2c31a95 0x7de3a583550aae))))))) (q (q (q (q (q (q (w 0x24043908cb70171 0x2e624a8703114a 0x9ac3fb857d0025 0x10d43fa85c511c2) (w 0x18b2009c8010076 0x118c0ec403b8bce 0x56c37d4357898a 0x130c1b585f886ef)) (q (w 0xb0c332441788ca 0x112401382f488ab 0x4c61c880288af 0x1ca40aa84c68afb) (w 0x172c209876f071a 0x200c24a857d114a 0x2f3a2bec7f70026 0x105c1aa863d02aa))) (q (q (w 0x103c024859707ae 0x1ff460b81b70826 0x1dc433d857d0fde 0x1d944528767115e) (w 0x1fdc2e5876f0e52 0x200c2048cc1100a 0x2a642d044178026 0x1434285820b0b16)) (q (w 0x336c1248cc90a5a 0x217c00483d91a46 0x318c07c8bcf0d22 0x12fc25e869b126e) (w 0x1fbc3fe846308ca 0x19ec35d87670afa 0x1d643b288a50ee2 0x330440285cb0eda)))) (q (q (q (w 0x124c00988030812 0xc0a25fc7f7082e 0x200c2e5876f0e52 0x15f625f87f70026) (w 0x2f3c32c885f00c9 0x15f4260898118c6 0x105c24984bf135e 0x1dc433d87ef0ffa)) (q (w 0x1fdc2e5876f0e52 0x105e40080131006 0x9dc2fc82c314dd 0x2bc42cf859707ae) (w 0x1dbc3948356897f 0x55400988030b96 0x1fc40888bc686af 0x1fdc0aa83570fe6))) (q (q (w 0x105c3fa80131006 0x1fe434f88d286af 0x2c1c40083611b1e 0x22bc01b880515e2) (w 0x29543b887670d96 0x1fcc3f881110b9e 0x105c3fa87ef0ffa 0x1fdc0aa80131006)) (q (w 0x151c58f8956806f 0x1dc436581551b1e 0x20042e58767115e 0x239c06d8ba91692) (w 0x1c6c3a9838f01f2 0x105c3f787fd08c6 0x1dc433d815506ae 0x1ca43b388af1202))))) (q (q (q (q (w 0x1fdc01b85cb0ede 0xde0ec80131006 0x1fcc05283dd0801 0x4c40187f50006) (w 0x3441e288c9006e 0x19ec01b815101f2 0x4c40185cb0ee2 0x2941e5878e814b)) (q (w 0x11fc62540a5806e 0xd5e25583768223 0x1fcc23f84ab1241 0x200c01b87f50006) (w 0x1fcc21b80a50026 0x4c40187f50006 0x226c01b40a5806e 0xf2c01b4361814a))) (q (q (w 0x56c3668d5286ef 0x14f415f83c5077e 0x2942e080370946 0x4c401880111d6) (w 0xd861b083770f1e 0x2921afc35f089d 0xdc41680370862 0x2ffc3b0437786c2)) (q (w 0x128c3d78c970c5e 0xbb401b815d014a 0xf3c1f183e11832 0x4c4018361014a) (w 0xdc1bb84cd08b2 0xac2f783d4882f 0x11cc6a980930742 0x170425187af0906)))) (q (q (q (w 0xca401b815d014a 0x128c20b8a97083e 0x13341b080a50b82 0x1fca015c03706ee) (w 0x128c266802b0222 0xd8401b8377014a 0x57435880a48057 0xae1b0802b006e)) (q (w 0xdc052836109ed 0x3e406a87f28223 0x1a6433d8a670c6a 0x2df403180610ee2) (w 0x318c0e185cb129e 0xdc3f787fd02a2 0xd840098803014a 0xac3c7811108b2))) (q (q (w 0x18ba009c1d91002 0x270c2e6402b8862 0x11c42408b42806f 0x12742538b42814b) (w 0x76647883408223 0x2202dc05b067d 0x634491432999b6 0xdde48e889e86c3)) (q (w 0x1c541ee8293019d 0x2440468b2d03ba 0x33e3e181430126 0x2cb41d1829703b9) (w 0x1f0c049813d0122 0x2cb209ec07f00fa 0xa5e40a82938972 0x33c09e83a38292)))))) (q (q (q (q (q (w 0x56403e8079023e 0x2cb2067c07f0232 0x2cb208cc49f0952 0x33a08fc4b5095e) (w 0x33e03e87c318ca 0x2cb2053c0a70751 0x25e23b811b012e 0x15ec11180a90751)) (q (w 0x4dc02cc05900ae 0x25c4ee8715002a 0x1e406781590122 0x29a054c10700fe) (w 0xe64059405380a6 0x87c10a805300ba 0x54054814b0436 0x27740948715020e))) (q (q (w 0x1e403f8159012e 0x192a029c091019e 0xa5c029405d88ee 0x12e40a4405380fe) (w 0x14c0ee810518ca 0x2cb4049807d0f86 0x1fc0ac80cf00ba 0x1fc0ac83a280a7)) (q (w 0x39438a808d0226 0x1f0c632807900a6 0xf444c9405380fa 0x1244023886908c6) (w 0x464428811f1086 0x14e029883300fe 0x42412781231465 0x2cb40ee87150be2)))) (q (q (q (w 0x1f0c0498091011a 0x14c03c807f00fa 0x2cb402c871480bb 0x52c083810303ba) (w 0x1f0c02e81491182 0x1e403f807d02b2 0x1f0c03e8c6500a6 0x2144523886880a7)) (q (w 0x4c23c81c100b3 0x288c072883301c6 0x1760628093165a 0x7740fe83350711) (w 0x134c2838291016a 0x25e0e083c90256 0x25f2053ca470025 0x214405388690566))) (q (q (w 0x38c419805d012e 0x14c0ac87c301ca 0x50404880930206 0x25e523883280bb) (w 0x704054c8510912 0x2cb440a8096818b 0x4c4348851018a 0x49c50982b30382)) (q (w 0x24c048805d024a 0x40c02981590f86 0xde41cd8b2c80bb 0x49c283844d0162) (w 0x210a04bc7c3024a 0x46408f81c9008e 0x20cc0ac814500a6 0x21440538868818b))))) (q (q (q (q (w 0x4840628483091a 0x5640298145012e 0x5545b340a79066 0x21441e48118818b) (w 0x2c402f83ab018a 0x29c09585070156 0x25c06880e501c6 0x1f0c02e81450922)) (q (w 0x176081805302b2 0x4a04bc3c30381 0x19c415a88a7118e 0x21440aa80fd18ca) (w 0x2ac058805f012e 0x2fc0638951024e 0xafc02e813b027e 0x40c02981590f86))) (q (q (w 0x25e226829280bb 0x20540098a1b1065 0x24c0488b2d1426 0x1f0c43080970292) (w 0x284a04bc1591026 0x264c0098491134a 0x122441983d11436 0x204c3e18861012e)) (q (w 0x52204bc45902b2 0x21440e080930952 0x3c40938843012e 0x40c0298159017e) (w 0x2a4596409780ba 0x24c0a3844d0382 0xacc4348a130026 0x56408181430122)))) (q (q (q (w 0x12ac42840a78f86 0x49c0728833148e 0xacc0098869014e 0x51c0a180911426) (w 0x14c0ac87c3012e 0x16204bc05d0206 0x2cb441981c1091a 0x113400980e50126)) (q (w 0x234409281470286 0x17404b80c70256 0x16602981590206 0x20fa02ec6dd061d) (w 0xd7a04bc84f00aa 0x118c1f840a7895a 0x3ac07287048153 0x2c607588d48157))) (q (q (w 0x1c1205fc19713cd 0x127c50140c5992e 0x2c042d48ab2818f 0x33e07880e50206) (w 0x24ac06780b10e09 0x20ea067c42d07b6 0x251a089c18d008e 0x4662f684ad0212)) (q (w 0xb8208fc2a3184d 0x82c5064121807e 0x48e12088c704f2 0x24f2093c5c10bb1) (w 0x11fc37e413788f6 0x3c4271413b8e0a 0x4fe2378aca827b 0x220a0a0c06f1aed)))))))) (q (q (q (q (q (w 0xc3ed41138226 0x1ee400187bc8287 0x4de21b8136828b 0x51e42280031069) (w 0xdac1de86e70aad 0x85604e84288393 0x2112016c02d06b9 0x2aa4420421b93d6)) (q (w 0xa4e1b088428523 0x7d427e81fd1911 0x7f63df82d883eb 0x309214bc6010031) (w 0x20ea170c5ed07ca 0x319a187c883148e 0x16645e54361886a 0xe6631487de86d7))) (q (q (w 0x352a1d1c26b10b9 0x273c20943c39472 0xf560ce8cdc8793 0x6a20bc23303f9) (w 0x22ca00dcc3f136e 0x1a7a227c5e10926 0xdac12e449f8552 0x129e509826c86d7)) (q (w 0x12a631e87290be9 0x129a260c63d0be9 0x22bc4dc44a781a2 0x2452266c547112e) (w 0x10d447944d38b62 0x123460d44f78b8a 0x3a44e2450788f2 0x19e450f86be8aaf)))) (q (q (q (w 0x119c22f88a7114a 0x227c32186a50d5a 0x15415383d101ba 0x16de282857d808e) (w 0x1522f7cb0b1285 0x26da0b3c04702ce 0x11403b45f188ee 0x33dc2a9865b0082)) (q (w 0x9e46bc817516de 0x22bc2678c550cc2 0x1b0436186c7114e 0x5440d782d90586) (w 0x1161538241006a 0x1de12680e704e1 0x39e20380ef0501 0x133e6ad8aa31ac1))) (q (q (w 0x10be1ed842f07fd 0x188a300c0430d7d 0x1534107462f9916 0x1a7c2fa86a28c97) (w 0x96c57482d903c2 0x22bc33c87290d82 0x1acc35c88a712aa 0xa9c06c80d302aa)) (q (w 0x2f2c61585fc8cb7 0x229457482db0d3e 0x19c40f08495115e 0x184c380889d0ce6) (w 0x33dc020804901fa 0xb0c160865b04f2 0x55401a82a7035e 0x17f606c80d30482))))) (q (q (q (q (w 0x8943d380730371 0x184c380851902e2 0x64467b8041124a 0x17f406c80d3006a) (w 0x184e0aa81af0586 0x10ec00d89810995 0xfc0218a3b07ae 0x307c0f0863b0d3e)) (q (w 0x1b0412d80fd05b2 0x229c4aa86790e52 0x184c13c86b30d72 0x3640698241006a) (w 0x14142fe809710fa 0xb0c20482530a62 0x220c0aa81af0582 0x94c29885050bfa))) (q (q (w 0x184e46e88c68997 0x18ec01f843b0035 0x1a4601a887d1546 0x16ec2ba84b90c5d) (w 0x220c24486908c5f 0xafc40a862f19ce 0x94c29880970c26 0x5645ca46138812)) (q (w 0x339c11984890f4e 0x1a4640a862f1106 0x21409781310259 0x24c56e40858912) (w 0x220c11987a702b2 0x1a44632808519ce 0x17c112800f102a 0x231c35c867901fa)))) (q (q (q (w 0xa7415286130592 0x34c06881550996 0x17f4204809701b2 0x21612985310a0a) (w 0x1a6c1b2881519cd 0x12412284950926 0x199c317868d0cd6 0x141443e80971546)) (q (w 0x14c40aa8409006a 0xafc120827904a6 0x229c46382c10586 0x309a265cc310ce2) (w 0x277c26585fd854e 0x19cc33c89550d92 0x2160aa80851862 0x20ec41b869f0be9))) (q (w 0xb4c16182c114a6 0x19e43648155006a 0x24040b3867b0e5a 0x191a265cc310ce6) (w 0x20ec41b85f515fe 0x1a7c16181928c27 0x18be0aa80350bea 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,123703179010133),(3,2454429084703590005661436813246483),(4,25389877416323669033009156),(7,163),(8,119860593524869),(9,1474612),(10,119860593524871),(12,119860593524883),(13,990910679572594801),(21,68010268689594547740885152),(22,7637681711578803675270),(24,9187519001181854236820),(25,66527433515093),(26,67),(27,544992733677658150),(28,340319257460493890709275695937201821098118),(29,141304090525920),(34,2535563674576122360447924307116049),(35,16979255381),(37,15680047735518695325703),(41,125354057506916),(42,138546787311701),(44,125354191757412),(45,972885282859843719),(46,1824005133320118278),(58,756695456772333702),(59,959370086870974611),(66,9187518973136522108981),(67,309519165702405850142901272593),(69,1216014784571498502),(74,29139474317331),(75,138552828133500),(78,981902929958592674),(80,468430991934406694),(82,9335065932723589333078),(83,1153056759973896407),(84,12544348973407935283220),(85,14295408774),(87,544992736026525744),(88,118761551708293),(92,56992942494036995742595860604524339232),(93,4650127341642997458499982912847999035603329030),(94,1932092070642745363),(95,3800452665382594322439),(96,125908847075475),(98,123709487726724),(99,137454054760658),(101,175928370397231),(102,126038965866607537734197269),(103,14899929301),(115,66498890031618932321091717),(127,14020088513048997437500),(132,1126021967399051411),(134,391859901523525685),(136,1013432526067826774),(137,68177842012247),(138,968354193227153521),(139,1013431976446238880),(140,8117553798961452826756),(143,1387177408666705940),(144,4981071301650388500484),(145,6287809451552621418574275821060100),(147,120411020517526),(153,1004423675800354956),(155,123709353992340),(156,1013430876934627488),(157,8302007727798946414724),(158,123709488226451),(159,8302021240249244074165),(160,882795696851394693),(161,1013426475666186327),(162,1013427578130948217),(163,8486515701484524347494),(176,32040223829836485148057604),(177,2941237),(178,563016477431971876),(179,1531277205459083284),(180,122113314260296803700695072),(181,1824004582758588422),(182,7969723103255637049476),(187,1315079681447600132),(188,1315106069726666756),(197,810742502202318980),(198,139102516093015),(199,484579704875981214395804131905206527238148),(201,309519165886895822622431887407),(204,1324114368627269641),(208,33853833942706960963305488),(209,9076838540037124849798),(210,126455716831366),(211,15385147574503235821645),(213,17614238573116594006839822205619388460),(215,34088887427104),(216,8449581675991717585065),(217,13134550210374361653293),(218,139103724904655),(219,188022797295635),(224,123709890871443),(225,66524883148832),(227,2271892346101135253292024943034417),(228,33853944789822183766851600),(229,32040297616812779986280454),(231,1121514519011033236),(232,12987070831176427241489),(233,68723637919776),(234,8523413695980551848104),(235,13209409045030117236743),(236,911189158214006937398591471720),(237,981897982155833478),(238,102266259734690),(241,36573917050357823320760352),(243,9187519004479382159494),(247,544992733543440404),(250,8449626694393254854804),(251,555403963680349886941672969790262272868396),(253,1040450275071107208),(254,34156213174242234534854688),(255,103371644088197543654760469),(260,1121517267790217412),(262,13540410107939457957927),(263,1711436585126035507),(266,609133602755144512689226924182),(269,1139537163924217958),(272,16040902799),(277,114859316620751259287593005),(280,479170744280076426255796122605866929455136),(285,62870489056614781230874760),(286,76170776262433076107640996),(290,423386198426517524),(296,8486475169086804394118),(305,102266997989525),(306,6936754982421592703121),(307,1013430876934635680),(309,2040033),(311,3732411555168788437774706762621020),(317,63145226128563981892316692146670911564),(318,9335043388883439091857),(321,59153161093694333277846272570313572398),(324,20804247611),(325,1139537164663185614),(326,9445872511699845349538),(328,1139533865389334624),(329,1139536064412590180),(330,9298226487219660783764),(331,74357276762474696936931475),(332,136903627808952),(333,9224358429639392583858),(342,37480611392548597437677612),(343,1842034377115516977),(344,1139535514053419196),(345,139100905914530),(347,32039670540121858879045636),(349,1121527164602957921),(350,2535568626940742411793932958859284),(354,1139534415548539042),(359,1153058960069877823),(360,137455463948463),(362,4612122914325990211604),(365,188024743452742),(367,1711466822836895851),(368,9187519006130058969235),(369,1117016417478754424),(370,139103322202328),(371,896305396087570564),(372,950348591616016516),(373,124804368744580),(377,1459212463857246217),(378,1459221259950268420),(385,193520556802128),(386,8449599694786327117957),(387,1026937276964839556),(391,1135023661846896693),(392,1468229558850871302),(399,127008761372879),(401,20771337609745775837220521830676529156),(403,131407076245678),(404,767548214234352103452540190724),(406,9187519006127777194121),(409,8117540287063730061449),(411,9335169515514951745656),(418,58488547095799759462919609156178034720),(420,114362497957957),(421,65894242622850079749456006),(422,1139542110183596194),(424,1135033015347060932),(425,76170776127303093832450181),(426,15053020595190753755202),(427,15101239504),(428,923326993851793540),(430,932334193106534532),(431,1153056759973920987),(432,1121523315238273160),(433,1769950940997263366),(437,114859316620748507757060116),(439,4021840605965778468868),(443,66526158225461),(446,140754200223928),(447,8412710711890688999622),(449,125908847091925),(451,544988887400505429),(456,13577312604388730724400),(458,9187478468785342161058),(460,141303955652704),(465,138555176222816),(466,5192888661883874720889247201091775),(467,1531274456545263635),(477,1117016417612955768),(481,436883251936886804),(484,3579091739247999762464),(490,127006881996969),(499,75566940541929766276989083),(505,11437359662154890919940),(508,59153161093694333277846271470600618030),(514,7674638256168252833927),(517,123709488251078),(522,1121523315976626344),(523,34156213174242234534723601),(524,136904701436071),(525,1121523315238346888),(528,999917878962077846),(530,1121523316177952936),(531,14497276039),(533,123709689569486),(535,1121517267924459716),(545,1711436584253612092),(548,1531276106215890964),(549,936836693155217543),(551,37782916796576830470152224),(552,124809201172684),(553,126035128867289459990233148),(554,1751958533391728684),(555,841897153395224078634550132805),(564,262472305979671137239970709570),(565,32704221404321027032063902597648055912538197606404),(566,307041169708493863709275947074),(579,92368641335345),(583,1031448573240721544),(588,29058932756),(589,1711436586065731629),(591,15089999660526044921902),(595,6789217068525882195989),(596,583945313115939300434293363241300890009604),(607,7708083209995092938367213058506818),(608,479138344104290253687573984152316280881156),(613,41376907053609326029308219586412642324),(614,126035128889807458127020068),(615,1000352269977598028001736826924),(617,1040456322989613206),(618,67298455096062616455718899196929032196),(621,23689691156),(625,123709488226454),(629,4612231015561058508885),(631,127007754363015),(635,9187487473229710016608),(636,140754468642997),(643,1139532215988371540),(649,1261074419674251269),(651,8120967188),(652,175929444237329),(653,27716468789),(656,130857387475110),(658,139104932700348),(659,15237506058024617959431),(664,1139537711398051893),(665,13577312602189103489072),(670,544997684298629137),(671,227054990180414),(672,139103322169534),(673,1012738319093439253098075930628),(683,954862636805177428),(684,307042983687532610109160570929),(685,37480722248663321169739820),(690,16711950551),(691,138554371571884),(694,13208377720715449483311),(696,1648379043718479918),(697,112710680453255),(700,1013430876934627473),(702,477437641433456693),(704,558512880086581315),(705,9076816019291618295955),(707,6937351639313526013236104986640403),(714,53337808911876694850844181255770341382),(720,1878068121400131634),(721,15503843473),(731,1040389793878024245),(744,1153060607929000084),(745,126459139006569),(747,279807395833728110513388732462),(748,1108005919353659542),(750,9445854483007281995924),(754,459410047710519335),(757,9445872502353861918882),(759,4237604392511168465614293986215336967884095532),(760,120411020501139),(762,8276094665860639745236720230613024),(766,169333179719700),(768,6936846558568128991572802887278601),(777,2157926595627770522703739762198289686683819005355411996704),(780,1153060608063275196),(781,1153060609338237118),(783,140753462083774),(784,508960090381320209),(789,11400650846885726838854),(791,871547570758212266241705852972),(792,37783101291044111051563044),(793,9076838540037124849815),(794,1787965337157812228),(795,1031448024491663508),(796,262468980437398880948345544710),(797,1823994134176776196),(798,1842008532686258180),(799,972891882613964935),(800,15385147558008749203476),(801,68725651447861),(802,24764162152),(803,8523224523902729658530),(804,11843318661460032880688),(805,14020088508101262155827),(806,15384953880132746117139),(807,1031441426616467592),(808,544994935452770372),(809,3252489),(810,15237452008780970213426),(811,3318025),(812,3350793),(813,423353137667056060519086456408088338874389),(814,3318031),(815,3350799),(816,3481873),(817,3547409),(818,1751958533056086060),(820,262470492258846274375257702404),(821,1396277519539650566),(822,120960709206164),(823,3350805),(826,3449113),(828,3514649),(829,3547417),(830,121510330744965),(831,3318043),(832,436900846270414868),(834,3252517),(836,3350821),(837,3186983),(839,3252519),(841,3350823),(842,14499618272979467206722),(843,6494042131851214160008),(844,1783483730447679532),(845,14942340130748496445506),(846,1819512527466643500),(847,1842030525603495980),(852,810740300292784213),(853,3121273),(855,66527768715296),(856,1013430876867526816),(859,932333093527847048),(861,3547447),(862,120960709206197),(869,3547457),(870,9076834034239883690144),(871,16644513845),(872,3252549),(873,68727597342756),(874,1153045214430683343),(876,126041880920606571743322132),(877,544992736026542140),(878,3318087),(880,932340241360101512),(881,4612231011161065611296),(882,14610298737421724516418),(884,169334790389813),(885,175930249420817),(886,139104932823228),(888,92368775725188),(889,75566940559948561356423318),(891,7674566190327542120583),(892,986407079945846932),(894,990910679572979859),(896,32988570320904),(898,9798992004),(900,9445872500154570481824),(902,113263389139078),(903,175925887459360),(904,139103120875733),(905,129757741473956),(908,107599010140684363212816420),(909,940937193163787259717503000608),(911,8449626694393858932872),(916,3514721),(917,7231938918596048126085),(920,1032479775865302696979031826500),(922,3481957),(925,309521886228302928163606331430),(927,3481959),(930,936862535100989575),(931,3468379732013882802196),(932,12147925126),(935,1040450275608510611),(936,963886879765110888),(937,1585335794821406800),(940,3481969),(941,63140865368411049205159431708470730758),(943,828761848916811924),(945,544992733543399456),(948,1697925787183579228),(949,15238118617401183158359),(953,127007486165158),(954,1117012568181407864),(955,53332018708533),(958,270245118056071188),(959,1139547059529613432),(960,37783396461468940560269372),(962,126033652911562739270451205),(964,8523395679932774629508),(965,9298190456225833517204),(968,76171514154727767931265193),(969,544992733677715488),(976,1540401502701559815),(980,135805055565988),(982,13134568226422339477509),(984,15369674915),(985,1013431426489106600),(986,13134590746619634556996),(987,1153058408905744532),(989,1031445275242807444),(995,13134644792563942072388),(996,1841981044291584004),(997,63144820480369490933441471402446651424),(998,1153060609606852813),(999,1076480171736342663),(1000,138554371711148),(1004,4464621029774370013201),(1011,1468229559991721990),(1023,9335160510515190096034),(1028,1135032458745421929),(1030,1026937271394050132),(1032,126451958227045),(1034,1794261),(1035,16711950552),(1036,2292174757820923670924331210866754),(1037,999919526551486606),(1038,13909322460971963793428),(1039,4612122915425703165972),(1040,2213848007116409045024),(1042,175934679556156),(1044,1116972980930379896),(1052,1008905279020638229),(1060,1711436585126076507),(1071,207263780380679),(1073,436899746758787092),(1078,202317321011280),(1083,125909249695949),(1085,69217939977471082215030897),(1087,1135033558257049705),(1091,3813571725788089097428966604677465285943738412),(1092,1139548160517644476),(1093,1139548160517644349),(1094,1013431976714739857),(1095,101167217877125),(1096,846777897163497605),(1097,188022797295701),(1098,1878069770868924493),(1099,3416421),(1100,34156213174254881670037540),(1103,169330495422517),(1104,1108004270019068111),(1105,972895731106570438),(1106,3383639),(1107,3383607),(1108,18858098726),(1109,34088417493012),(1110,46733405364256),(1111,3416445),(1112,37782916796576829731733536),(1114,130857387319462),(1115,1153040266292764879),(1116,391859901523296276),(1117,15385147562959034818613),(1118,13577312602188096577573),(1119,56830784626775991107241926982824509444),(1121,1130524467246309524),(1122,9076798002144061571207),(1123,20804255797),(1125,1067471872701530248),(1126,999917878962176150),(1127,6936791021115222950025),(1129,8276163990502839726534314276036674),(1131,972894631594729605),(1132,4169450606599229636625),(1133,139104932954332),(1135,13208364209916567396422),(1137,423386199433052168),(1138,1445724207111176252),(1139,32040039506532928642973762),(1140,7424248316578778289887558092046406),(1142,130307430326444),(1143,139104932790456),(1146,3121461),(1147,37782843009597785174949905),(1148,111225640025578959729721392),(1149,508960090515554321),(1150,2941271),(1151,123706870472837),(1152,3416405),(1153,68723637968928),(1154,1878030185027371028),(1156,1121518367436087494),(1157,139103322202196),(1158,1315079681447600149),(1159,127008962699430),(1160,2892097),(1161,421967749342159459622588177011004198264836),(1162,1040450275608510614),(1163,136904701657263),(1164,123709354033357),(1165,3407993),(1167,563016480385048643),(1168,1013431976714764496),(1170,176477454991367),(1171,3579091732649117876241),(1172,262474421489161483201370275844),(1173,122060287959175),(1174,20804182054),(1175,139103322210492),(1176,9298280535365206507668),(1177,66524614623264),(1178,2535563671855448907461402672087084),(1179,1697904893912137760),(1180,51509735027119074660960470826538598421),(1181,66524010545172),(1183,954829648503300180),(1184,169330495365156),(1185,262470492037476332793191841836),(1186,103366442524819),(1187,968383332164452484),(1188,126035128867289459990429732),(1189,1139523418284359828),(1190,846781818058660489623374995460),(1191,8120557600),(1194,3416373),(1195,119697677108564913964826656),(1196,1121518367436087446),(1197,14020088513050473963580),(1198,118761551667347),(1199,414377899525931028),(1200,886449697400281293001247162375),(1201,1860044377377456215),(1202,29059702822),(1203,16980582584),(1204,1153058410314768553),(1205,756672915240050772),(1206,111225344864159682825822285),(1207,69823915664401032931328136),(1208,15384967400829514850324),(1209,9445746397716005191885),(1210,11438089338217015337010),(1211,3383655),(1212,9335052421375286984858),(1213,3514711),(1215,16711950520),(1216,123314603042287727034376258),(1217,1153060609606820021),(1218,138554371571901),(1219,17614238573116593933007782423428120580),(1220,37782916774054981290737684),(1222,1139536064413335652),(1223,563017031751532604),(1224,16711852216),(1225,436900847076171858),(1226,14020088513050473570349),(1227,118761551667348),(1228,16980582613),(1229,1445688469291941908),(1230,963839047049715798),(1231,4612122919274128515104),(1232,107598382910851810972803117),(1233,11806425173860825923616),(1235,125909249728676),(1236,125909249327237),(1237,32988570320916),(1238,37783433305411993916112928),(1239,1585329197751697425),(1240,1135033015347019972),(1241,118761216049287),(1242,169328817643556),(1243,120960776315027),(1245,16980336855),(1246,139103590695117),(1247,1139536614974398628),(1248,9335160511064274591891),(1251,31133418946813199999688736),(1252,12416516149),(1253,1540282755446382662),(1254,2287666510258040471572),(1256,13208364209916567248966),(1258,139102583947432),(1259,140754200477909),(1260,136903761199188),(1261,1121523315305259177),(1263,11807303344999421444116),(1264,4612235516959112167456),(1265,4169428084752130891808),(1266,423386199231971366),(1268,136903761657940),(1270,34088887427092),(1271,1585329197751713809),(1272,6789190041979778637960),(1273,37783433354950489835978772),(1274,563000536660877332),(1276,563016477431955488),(1277,15385147574503101579341),(1278,175933739221024),(1279,1531305793096949828),(1280,9335178530960543432866),(1282,125909182669013),(1283,3547445),(1284,1711498158918287452),(1285,11437526309089294532627),(1287,4612172457770383466516),(1288,31435871780660140451348487),(1289,103915996954786),(1290,140753998930110),(1291,279807698323500492044639010848),(1292,279807093712985204193264795680),(1294,141303955292272),(1297,14765744338),(1303,8707709976289488437393),(1304,32988905865236),(1306,111225344864159682556985361),(1307,1441214009675595793),(1309,391858252256002086),(1310,139102651064525),(1311,18791604256),(1312,53171412006152339592386521243465400352),(1313,414377900465455124),(1314,1126035162746544318),(1315,68725986992181),(1316,1153060609338491070),(1319,136905708183736),(1321,1121523315103932585),(1323,1031448573777354885),(1324,34088081997856),(1325,1387177408666705956),(1326,7674638264415596716168),(1327,8117414164280642797713),(1330,127008694296791),(1332,6287809451552621441090624690470916),(1334,9335169517714511872120),(1335,309519165997544756919495245870),(1336,136904701575352),(1338,66526292648006),(1340,123709689569413),(1341,1842030525804879918),(1342,1035945576267300947),(1343,1108012517093875847),(1344,463918595878305799),(1345,1022420481855627428),(1347,1022418282630906004),(1348,1013428677844189334),(1349,127008761372838),(1350,13577312604388730871825),(1351,936845490791792785),(1352,1031425481885761669),(1354,1040450275138142343),(1357,99517480665250),(1358,13208413748962578186278),(1359,1071978770998018193),(1360,9445746394417134690464),(1361,222108462866476),(1362,8296391996328656499407974377340932),(1363,139103523578069),(1364,1139533859148005463),(1365,9445840973305092604066),(1366,140754468790447),(1367,500954135271504618338392143912578189107284),(1368,1013431976714764433),(1370,1139537714419040418),(1371,14429888659),(1372,307042076661112988414421516332),(1373,20804255763),(1374,18791800852),(1375,1531277205727518788),(1376,9445872502903752286414),(1379,9335065929974743187652),(1380,7969930302377627287687),(1382,127008492609705),(1383,118761685926095),(1384,1139529467276443853),(1385,9335169512216416657528),(1386,7674638256168252833925),(1387,936845490254913669),(1388,13577871053491706593360),(1389,1441205211233640465),(1392,12987016787981905797152),(1393,16913375373),(1394,16980582615),(1395,12987070831176964505632),(1397,1032479775865302696979031826468),(1398,208915598762076),(1399,972895730905170070),(1400,208915598639163),(1401,1126030763626258622),(1402,9150521906049252991096),(1403,137454457438383),(1404,9150431836806961201300),(1406,127008492937429),(1409,484580867950477526198262923972349360717860),(1411,14020966716625668907040),(1412,114861087508177387602452557),(1414,4612231016111485501508),(1415,544994935452770340),(1416,886471457437845056170932953120),(1417,66522601127944),(1418,66527433064456),(1419,13134568226422474448964),(1420,1540287703718486023),(1421,20605184100368234123130393486312914948),(1422,1139537714418983074),(1424,208915598770235),(1425,66527433064468),(1426,130857387729111),(1428,309517049676330112222436499502),(1432,127008023158934),(1433,544991635843751956),(1436,13134824933800324931652),(1437,1603340298196131908),(1439,136348636741648),(1441,981902380337037398),(1442,1837520880809984078),(1443,1108016365452378302),(1444,1531274456948449348),(1446,1139547059999326328),(1448,29058400264),(1449,130307430121549),(1450,9335034403677772824780),(1451,9445840982105011241158),(1452,65894242622850078675615876),(1454,1121517267924459668),(1455,139104932954300),(1456,111225787599528250737033264),(1457,12987070831177568526368),(1458,75564874335436931207626914),(1464,7859209291242790887558),(1465,118211795656837),(1467,118761014304901),(1469,118756383268933),(1470,563012082002665504),(1471,1121518367436087431),(1472,972891332254245000),(1473,29319919527918515213860884),(1474,8265114235804377546888),(1475,15436906723),(1476,118761216065669),(1477,8412688191693260423366),(1479,131407076245695),(1483,6493974569610130817159),(1484,1531292598890307652),(1485,544988887534764064),(1487,108210667240147478122979360),(1489,1441220606745362485),(1490,125909249466501),(1492,1711436585126027349),(1493,33853944789819434383802372),(1496,170431214927919),(1497,170431214927879),(1498,51509735027119074660946957828498800644),(1499,886463599641382996314285588558),(1500,1026943868463816800),(1501,175925887344657),(1502,4464580473187327016977),(1503,120411020517574),(1504,8523413677835724071074),(1505,1531279404817883141),(1506,4464580493531446640672),(1508,136905171460322),(1509,1711436586065690677),(1510,139104194666711),(1511,18790744069),(1513,57181517570055),(1514,3023169),(1515,1860040527677202491),(1516,3579091739247999860768),(1517,125355600846953),(1518,5132068671379934140420398895186082),(1522,37782510954696409709248544),(1523,229260254863442),(1526,92367097765991),(1527,126455112474729),(1528,9335178527112722612397),(1531,129757876101316),(1532,99517077823622),(1533,959366237707739270),(1534,74961444515354237002195064),(1536,136904701567160),(1537,139104932839614),(1538,972891332119953543),(1540,423386199433150484),(1542,11364509455477562056708),(1543,13134590746619634556964),(1544,436899747497435168),(1545,563003285842878496),(1546,153937332576288),(1548,544986138151632964),(1549,981901280825409620),(1551,14906410425567597264928),(1555,169328817643540),(1556,990910679573217413),(1559,1139547610224754860),(1560,18791276564),(1561,176477455401030),(1562,169333179981877),(1563,15385147560759206117436),(1565,123709689569415),(1566,227055460081726),(1567,120960776315013),(1569,153933775511559),(1570,16980582616),(1571,1842008535035191302),(1572,139104060407996),(1574,1013431976714756241),(1575,1010196854899879905402200621122),(1576,959359089606967428),(1577,15503999183),(1578,15385147558008279416877),(1579,614084758006532751171349807224),(1580,127008962683044),(1581,130857387704535),(1582,1697904893777821703),(1583,1031443076219551892),(1585,8120434696),(1586,12819202210),(1588,15906668685),(1589,129757741752484),(1590,16980385980),(1591,76473782489599975722582164),(1592,13134550211474074664996),(1594,1544801748974714930),(1595,140754200355032),(1596,972894631594926228),(1597,8120434708),(1598,1076479072090505349),(1600,34088887402528),(1602,9076798001593970114695),(1603,999917878962077875),(1606,108203030288100962368938063),(1608,9445859000901500125390),(1610,227056332455986),(1611,15101255815),(1613,135255433986211),(1615,66524480405536),(1616,1116972981131706488),(1618,1031443076219043987),(1620,7305658333200229924999),(1621,125908511531156),(1622,1139536614974202029),(1624,7464798320405253631385951831597073),(1625,16711868600),(1626,29058547750),(1627,12987016787981436035104),(1628,118752692199493),(1629,119860794556561),(1630,123314344747336099095494722),(1636,188022327394323),(1638,170428396429350),(1639,7707850503865366739109016880250917),(1640,188022998655063),(1641,119688268305299409180672066),(1642,32040076422541273222185026),(1643,107598567378292548068548676),(1645,20804059155),(1648,1711436585126060123),(1651,1135026966690889852),(1652,999917878961578119),(1655,1013429776952729733),(1656,1022438075987951764),(1657,1585320401457225760),(1658,972894630789054597),(1659,30830043577577798159613956),(1662,7896165820435117408342),(1664,1747451633954234372),(1666,3136225748696426758176),(1668,2435051291319650533380),(1669,139104932970718),(1670,1008926177124515936),(1671,262470492037476332790507159556),(1673,1711436585125765173),(1677,119687567288493311217205314),(1678,18777495616067495222851165422361100332),(1679,279808000370424893023302664236),(1680,8707854109071898083473),(1681,170444033146899),(1682,81921737293856),(1683,153937332576264),(1685,139103590523025),(1688,107761266991175),(1690,3689691126249694732292),(1693,208924121587804),(1694,269899643983874462136911577092),(1695,66526963531824),(1700,66526963548208),(1701,175928370511920),(1706,32040076422541273087926338),(1708,9335079442970500661396),(1709,1819512527668027438),(1710,1135006070466060309),(1711,16711483488),(1715,1697904893777846279),(1719,119860593524904),(1723,7231862348606625349765),(1724,1711436585126035509),(1725,1387176309222187044),(1727,262470492295739762522475110406),(1732,1387164214124494893),(1735,66528037167136),(1739,1842018981268070406),(1741,11363685274753373192237),(1743,18791604244),(1745,139104932503721)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2714592 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d7c13685b3122d 0xa84309827f01da 0x3c01a84cb053a 0x19ec396827f02aa) (w 0x30c4339890102ce 0x26ac11789d88997 0x24040b384cb0552 0x276c0aa8c310ce6)) (q (w 0x184e52980128997 0x267c2488acd0c8d 0x55400786131076 0x18f2309c01304fe) (w 0x17fc2fa84650b0e 0x229c45288af0e52 0x1b0c3648925003e 0x153c16c87010d82))) (q (q (w 0x7141548613045e 0x7e0aa80350a0a 0x165439482c10c5d 0x55401a86c9124a) (w 0x161e1608902838b 0xd447b8abb1a11 0x19ec07e87a1179e 0x1c84452872d0d76)) (q (w 0x16560aa85870c5e 0x165416184d51545 0x229407e8bcf0f42 0x1cb439086bb0cf6) (w 0x5542c380350c5e 0x1244566875e89ab 0xf4423189930c27 0x9fc4ed843b106e)))) (q (q (q (w 0x4c00f84d501a2 0x184c4cf401f8a0a 0x276c0aa843b1076 0x132c00f827f01a2) (w 0xa7460f401f8026 0x7c21d80968997 0x2140098da313b6 0x8cc493401f8812)) (q (w 0x14843e783408c27 0x90465a4667867e 0x6408a8b548d23 0x120423e8011002a) (w 0x1a8e1ee86f8822b 0x151c2298ccf0999 0x29fc54a44cd915e 0x10d426984148d4f))) (q (q (w 0x1ad6312828c89a7 0x52235fc3c70685 0x992373c091058e 0x40c3738a9b1426) (w 0x1f454d426581c6 0x1d4a37ac6e7024a 0x1cb41f784111972 0x19c433d8901114a)) (q (w 0x1be61e884630ce6 0x1c841f78b7b0ea5 0x253438188a51202 0x35437c80fd00be) (w 0xf440aa8a4301b6 0x276c3ed850508c6 0x25c4ed87dd0026 0x2e2237cc013188a))))) (q (q (q (q (w 0x1be41cc46fb94f2 0xe660098c7713b6 0x2b3c5df841b1add 0x1cb433d80fd00be) (w 0x1fb43ed815516c6 0x16c420f8491188a 0x16ec18c89db082a 0x10542b287de882b)) (q (w 0xe6600989db0732 0xe6448c813f0029 0x11bc00c413f8026 0x246409f87050dfa) (w 0x4fe009839911ae 0xd0409d80510ee5 0x235c09f83bf062a 0xba209dc0130732))) (q (q (w 0x16ec353803101de 0xd2a09fc3df0b62 0xd2e1e283bf1876 0x79c23d83150021) (w 0xd2c353813f05d2 0x4ec2d883dd07be 0x4c4ed85bb001e 0x29fc19f413b8732)) (q (w 0x445ac413f863a 0x79c18a8489082b 0xf741ef83f7027e 0xfde2dd89db0b62) (w 0x1be6201800f16e1 0x62173c00f05cd 0x1be417b82e708ee 0xfdc46b8315063a)))) (q (q (q (w 0x1c564ed87de8df3 0x276c3ee80f109a5 0x1fb45be84d489a7 0x14140aa87e50fd2) (w 0x276c22c8c770c4a 0x1cb2269c71509a6 0xe6c264862312ca 0x64402883410756)) (q (w 0x314c2ba85ab0a42 0x31e423b801480a3 0x1c562dd845900a2 0xcfc1bc80690799) (w 0xff438a43cd8672 0x11643828051079a 0x16ec37c83f711ae 0x4c1cc813b09a6))) (q (q (w 0x4c4ed87df02aa 0x15c33340518276 0xbfc073404f809e 0xf743e7851c80af) (w 0x3b420084070b62 0x3b401840e78b76 0xbac0f3403181ce 0x176c02b86fd0062)) (q (w 0xb9a018c9db0b76 0x1bf402b8031063a 0x16ec2ed839900a2 0x1fb2018c01313b6) (w 0x1f943ee87e909aa 0x15e00a81da80a3 0x39e24181c108e6 0x4a02bc01900ad)))))) (q (q (q (q (q (w 0xc209dc0310f22 0xf5432341c1886a 0x25144488705063a 0xa7428c879883b7) (w 0x1c2c13682370d96 0x12444e58749037a 0x22d4184831d0662 0x6741ea8acd0aee)) (q (w 0x1f7c13f88590c8e 0xc400987c11082 0x10f401841c18382 0x10f441841c18382) (w 0x25a20e0c0310382 0x10ec0e041e78b76 0x5420a41c18062 0xf3621a87dc8733))) (q (q (w 0x10d442543f78062 0x134e21a8096882b 0x1fa220ac4150061 0x105620a81c1003e) (w 0x118c0aa8b7d00a1 0x70420a85f30a0a 0xc421d87db0812 0x1e5a028c1c1003e)) (q (w 0xf541dc833113e2 0xa7450988b1033a 0x5542a381db001e 0x10d4417884308c6) (w 0x10ec13f800f0382 0x17cc09d803100a2 0x1441fb8013082a 0x10ec21a882e80a3)))) (q (q (q (w 0xfa431284d28277 0xfda0edc03100a2 0x134c02381db03ce 0x144018801307d2) (w 0x70400f89e880a3 0xc601880510276 0x15a028c43b09a5 0x341414e852508f2)) (q (w 0x16ec601828d057e 0x189400780310482 0x182c22680568383 0x76e2f386250a4a) (w 0x15dc2ba81c10566 0x76a0e0c155001e 0xafc682829d0972 0x5540e08a491a16))) (q (q (w 0x189401882410b76 0xc412985310276 0x14c421e88408277 0x13da0e0c03104a6) (w 0x141409d81c10866 0x29455a413b8be6 0x123402b40a5836a 0x4ec62241c188f2)) (q (w 0x79e14f89cc8277 0xd041ce8bbf00ad 0x109459281b1065a 0x2e120d8ca710632) (w 0x1c7c0fa841902b2 0xf9c061824f1782 0x26c402b82fd05c2 0x314c0d8813b0b76))))) (q (q (q (q (w 0x25bc2708bc90c22 0x94c63b8281065a 0x30e0078a710062 0x30c17c88cb17ed) (w 0xc41298281065a 0x93c14b40c394e2 0x30c2f883068363 0x160a006c019001a)) (q (w 0x176c104840304c6 0x15f20fac3e50b76 0x93e418884110aa 0x214131ca47105d) (w 0xa5e09d8031012e 0xb8654581ad06c1 0xb8414bc297049d 0xc412985050502))) (q (q (w 0x6c400681f505c3 0x362dd85db0032 0x6c60188505052d 0x440d88319177d) (w 0xa0406182e1060e 0x16ec2ed803104a6 0x441ee80b083eb 0x7d4006831d05ce)) (q (w 0x6b467a816c8023 0x4464d8523033e 0x94c006828103ea 0x362dd85db0062) (w 0x32008c6a70345 0x1040e5400d98a6 0x19ec46380fb0416 0xaac151870b0d76)))) (q (q (q (w 0xf4408684111476 0x210442a883101ba 0x98c420416d8482 0x4ec04b80310347) (w 0x93c00f828083eb 0x176c01882530a0a 0x34320fac1f50b76 0x12bc60d4263895e)) (q (w 0x19ec6cf833e852f 0x130c5c1872d05da 0x118c2578ce685c3 0x98c14b80dd05c2) (w 0x2e2c24883ab0736 0x16ec0fa8319083e 0x16c4061813b0062 0x16ec4504263801a))) (q (q (w 0xa5c2578450852f 0x16c42dd8319083e 0x98c40a8450852f 0xa9c04342e1801a) (w 0x214421879702aa 0x8cc02240878062 0x21c42a88510f32 0x7ec1cd8623057e)) (q (w 0x15d429081ad0682 0x6c05b84590502 0xc4129850506ba 0x16ec2ed816f0b56) (w 0xb8418a80c3052e 0x342d882630162 0xa040cf8772808b 0x176c0188253008a))))))) (q (q (q (q (q (q (w 0x11617083150b76 0xa0442c801f1095 0x16ec2ed803104a6 0x116022800d052e) (w 0xe8c42780850501 0x342ed8297008a 0x4ec01882530b76 0xbdc2448208801b)) (q (w 0x2144274045801a 0xe8c018804507b6 0x16c43a740878276 0x1c40358a8b06b2) (w 0x21c04b841b035a 0x1f4c00685bb0bb6 0x293c04b40878276 0x16ec04382811802))) (q (q (w 0x21e09d803104a6 0x5be54581ad0835 0x1c4291895d05cd 0x6c417b813f035a) (w 0x16ec0068a7102de 0x8cc2a381fc835b 0x1e5c4258155054e 0xd0c1d583c7010a)) (q (w 0x5bc0d882f7035a 0x3401882bb0ad2 0xbaa0d6ca71010e 0x2454038806b01e2) (w 0x16c402281f50836 0x210a0d8c00d008b 0x6c40b781ad010a 0x34061803114e2)))) (q (q (q (w 0x6b603986be810b 0x2554457822b1285 0x7f436185e10762 0x151c119851913c2) (w 0xa9c42a803510b2 0x2f220d8c1510062 0x161c16181b10ad2 0x6b43cc81511902)) (q (w 0x141412782f7054e 0x341b280310482 0x2140618851010e 0x2140b78a70810b) (w 0x360068045001a 0xc412982810bb5 0x3613585bb001a 0x227c35288a712e9))) (q (q (w 0x27b2022c241021a 0xc4436b8363054e 0x104420783930bca 0x3402880350a0a) (w 0x72a042c0310276 0x97c61381730546 0x19ac105868d06c6 0x1c2c35d8a07118e)) (q (w 0x90401a8505010a 0xc409d800d00a2 0x7e00f87da810f 0x10f4282816d148e) (w 0x3402884350876 0x1c0a061c0310276 0x124042808717ce 0x21601882530186))))) (q (q (q (q (w 0x10d421d843d0345 0xc409d800d00a2 0x3ec2338600810f 0x3741f8844917ce) (w 0x20c20b6c90104a6 0x25ec0b6801f803e 0x279435986b90cf2 0x21c061808504f2)) (q (w 0x10f401882410a0a 0x4ec00680510876 0x21c1e8801e810b 0x3421d843d010a) (w 0x10ec21e801e810b 0xa9c022401f801a 0x7c523885109c2 0x34028843d0b76))) (q (q (w 0x21c04280310276 0x7e26d8ae6801b 0xc62fd88f5184d 0x1161558d9b0bf5) (w 0xa2c5e688b70749 0x9fc00940518946 0x164c1b48d1e810b 0x11fc4db40878b1a)) (q (w 0xf8c07884228187 0x15c61d863e8277 0xf4423183ee82db 0x6b640b87de82df) (w 0xd7a0d8c2c108a9 0xe420041f58b82 0xd7a01cc5e908ea 0x7ee00685b9093a)))) (q (q (q (w 0x69c2fc84e704f5 0x69e1e888af1202 0x69c2cc88bf04f1 0x59c5058a75004e) (w 0x1aec231803302de 0x22943b389010ee2 0x35ba0d3c5cb0eca 0x2f6c1e283bf140a)) (q (w 0x4fc03a424f8fd6 0x31642df84e10686 0x1d65ed8bef05fa 0x4fe0ca81970c71) (w 0x24ac21080f10de1 0x1bc2131c42d16e6 0x1bf40c5427b9256 0xbc2b0847b0de2))) (q (q (w 0x13841a184fb1362 0x2fbc12782fd18b2 0x62e21b87eb17b6 0x9fe4dd8d2b1add) (w 0x314214bc4430f95 0x11945be42bb81d6 0x1cb40b4862f0d36 0x55433c867b0d92)) (q (w 0xb2445842e18582 0x19240b442e79432 0x11944a1869b045e 0xb0c1608a6f05ce) (w 0x26041dc87c885cf 0x3f45e78bd305ce 0x1fa460989e305c2 0x1f7c0aa87d70fca)))))) (q (q (q (q (q (w 0x15fc29387e285cf 0x1fac2fc800d0b0a 0xb6c20985cb097a 0x19e445788a50ede) (w 0x263a175c6730ce2 0x104c07084bd054e 0xcc3b288a505b6 0x1f8c00687eb0b96)) (q (w 0x3e4002866f17a6 0x1f944c0804305d6 0x172a188c1550fae 0x343f5831590be) (w 0x104405c8992865b 0x1f9407083d108c6 0x17ea002c00502aa 0x1b0c45288af05b6))) (q (q (w 0x1205cc2d90d82 0xbac07c80b9054e 0x55460989810cde 0x1f8c29487e50fae) (w 0x1fa42c28589065a 0xc4407e40058086 0x5541868c1305d6 0x304c18840b98002)) (q (w 0x1f8c00687eb162a 0x2e600081550172 0x172c3f1800d0fd5 0x19e4175876f061a) (w 0x405c800501fa 0x50c3f5400582aa 0x4a05cc43d086e 0x3b615380e181da)))) (q (q (q (w 0x89465d8ab7151d 0x50e51b8d4b0f1a 0x1843788b770f19 0x3f407c816b156e) (w 0x19ec213814302d2 0x1f5c264872d0d96 0x1aa421a835b0fca 0x1fa43ed846302aa)) (q (w 0x61411d41438fda 0x1bc417d806f007a 0x2adc5fc815900fe 0x8ee22488e682d3) (w 0xee43c6842702d1 0x1fa421a81430756 0x1f6c3f684630d52 0x5a613780128287))) (q (q (w 0x50c17b8489085d 0x9be21d89968287 0x81c44342db81c2 0x2e8c16c859f0486) (w 0x1b2412e89df08ba 0x19e44aa8641114a 0x55415386730ce2 0x9bc06880f904bb)) (q (w 0x1f8c3f287d702aa 0xb6c3ee8365001a 0xef2137c1430fda 0x3f43a98061000a) (w 0x2294377867b0e42 0x18d420886950e16 0x35449484951a36 0x290c6098bd901b6))))) (q (q (q (q (w 0xd943f287d702aa 0x118c1e8800d0fc6 0x1f7413787db0fda 0x126437f40058286) (w 0x8ea0a1c7dd02ce 0x240439684c5071e 0x7c339867b06ce 0x1f943eb895f01f2)) (q (w 0x8ee231840902aa 0x2fe2137c0f317f1 0x35bc25a84210642 0x291c009826f0bb2) (w 0x9be2de80050fda 0x2dfc5fd82810531 0x9be13787db096e 0x43e0a6810f0295))) (q (q (w 0x19cc12e84650c81 0x1f8c3f287d701c2 0x1f6c07687dd001a 0x34407c80d10286) (w 0xf34137414b82aa 0x52e3f6814b0812 0x4fc3f4864b04f1 0x1aec4578b0715e2)) (q (w 0x1f5c39687230d96 0x118c00687e30fca 0x53465b87e8829b 0x35bc04e8aee829b) (w 0x7a12ec7ab0bb2 0x118c0a6895f06ce 0xecc2a688b0803f 0x7e00f87ec829b)))) (q (q (q (w 0x9be56785ad05a1 0x1c9c03080890095 0xc240ac8ae70f1a 0x2efc36683551302) (w 0x18d41378d6f0882 0x2a6c10186990d3e 0x1eac3f287d718ca 0x3c407986f1003a)) (q (w 0x12e3f484b704ba 0xc9c09281350c45 0x16bc2da8acf0e1a 0x61404082b504e2) (w 0x2df409f804b039a 0x12dc11d87e901aa 0x3cc37887e50fae 0x161c23186a901e2))) (q (q (w 0x97400687e302aa 0x1f6c00f85bd086a 0x140a581550fda 0x12e25a8d6e803f) (w 0x3242c14081889a 0x2dfc48486f1013a 0x2042de87ab12b2 0x2d7465582ff170e)) (q (w 0x14006801f039e 0x934009401f8296 0x178422e89ac8103 0x8bc59089428113) (w 0x1cd416c8b9f0f06 0x133458b86c30e7a 0xe2c3f485290a8e 0xbb417e8d6f0fc2)))))))) (q (q (q (q (q (q (q (w 0x1f5c21d84070d46 0x343f180050fca 0x119422e84590296 0x3263f684630fb6) (w 0x250c55181930fd1 0x1a8c6b7838b0d36 0x11743f287d70876 0x1f6c15082a908ca)) (q (w 0x1f7400280c908c6 0x5543f6814b003e 0x154c1da88b08193 0x1aec45287a0824b) (w 0x1cb439080fd02d6 0x165431782e11546 0x12543f4814b96fa 0x20543ed8143133e))) (q (q (w 0x11043f287d70b0e 0x52a0c2cd6f0fba 0x304c3f287d70b0e 0x1f741c581430fd2) (w 0x7c0648155030a 0x1fa20a1c7ed000a 0x34c32d8a6916fa 0x161c51882c301b2)) (q (w 0x1f943eb8241035e 0x1f74153800d0fc6 0x5543f680c9003e 0x1e8428483288297) (w 0x2f3c25f841105ce 0x2294618859501fa 0x1c8435d867b115e 0x161c317872d0e46)))) (q (q (q (w 0x12ec3f287d716fa 0x52c1c5800d0fc6 0x3240aa8005030a 0x7c3ee81430fda) (w 0x63441b40058fd2 0x7846bd401f90fa 0xa9435782d91796 0x50e31384d68193)) (q (w 0x50a0a5c5630711 0x12ac1e5848502ba 0x6e413481bc8287 0x64e15a8012830b) (w 0x4a0bdc17b0025 0x9b400941cd911e 0x80e1388012839f 0x4a11dc2730025))) (q (q (w 0x38c00940e981d2 0x3be077801281c7 0x4a0bfc17f0025 0x92c009424d919e) (w 0x6060c080128497 0x4a0c3c1870025 0xae400941898312 0x9a612986a884bb)) (q (w 0x4a136ca130025 0x2a1c00942719506 0xa0655b801284e7 0x4a14ccad30025) (w 0x260c00942b595f2 0xb6e35e80128573 0x4a170cbf90025 0x13e400942e79522))))) (q (q (q (q (w 0xc46129883885d7 0x4a190ca9b0025 0x251400943279ab2 0xcb66d180128653) (w 0x4a198ccad0025 0x94c298435b974a 0xe2637e801286c3 0x357216fc25305bd)) (q (w 0x1cac009439b84a6 0xef63a48012874b 0xa521e2c87b0025 0x1dc009425384a6) (w 0xa562ab801280ef 0x4a1eac4a70025 0x1bd4009426584ca 0x98e131801287cb))) (q (q (w 0xba2009c1850025 0x20d20c2c3df09de 0x26a21f3c83d001a 0x1e1413043ef89c2) (w 0x1dc4503876701be 0x11dc244805687ef 0x106606c8bb4882b 0x16fc311803b0c3d)) (q (w 0xf9c02388448077 0x15d453687fe8837 0x142212cbcd0b82 0x10f62a086270862) (w 0x1504218842500a1 0x1744313800f0efe 0x14613588850c4e 0x10dc02885f30f15)))) (q (q (q (w 0x15a40fe4425826e 0x21c40c2840083fb 0x1fac36188970f6a 0xbb461f85470a32) (w 0x1b0c28c4185880e 0x2ac40c287a48887 0x4dc1dd843708fe 0x15d444c8870830b)) (q (w 0x1340b644498ad2 0xc5c0b884490752 0x16d41a580150406 0xe24200801b0d46) (w 0x8cc0c2829d054e 0x3c23f8ab10f4a 0x151c09b83bb086e 0x144440842510ce))) (q (q (w 0x5431487b6802b 0x1361df842a802b 0x1461368a5f0641 0x8f20c2c2810189) (w 0x6240e683010b66 0x56c0c2811705ce 0x29940fa423d8862 0x7d625184d9009a)) (q (w 0x127a1a5c27309fd 0x1b9c13643898542 0x5cc31843bf87ca 0x11940a641738556) (w 0xf6c21680b087cb 0xf6c2168ace884b 0x2554457836a8857 0x30fc072835886d7)))))) (q (q (q (q (q (w 0x10c461f80c486b3 0x10c41ed840101ca 0x11bc09e80188893 0xb200cc44908f6) (w 0xb61fe833b19d2 0xb420182ff0189 0x15c026809d0942 0x11bc1ed8431001e)) (q (w 0x6600c844908f6 0xb623884810139 0x2682062c24b0535 0x11c02a413d83ca) (w 0x7960c0850280ab 0xa6e1a38bab1751 0xaca19dc1b11a01 0x181c30481c105a2))) (q (q (w 0x33461b43fd8bce 0x33623189f5054e 0x582224c2ed1aed 0x31542ff85e30a8e) (w 0x2b220b0c8af131e 0x11f4148444d8782 0xf7c1ee839888a3 0xd7403587448733)) (q (w 0x11562d28b4686bb 0x1341ab446f8972 0x11d642d8a0506af 0x394652447982aa) (w 0x1136034844c88f7 0x2cfa23ec0eb1941 0x122c44282a70c42 0x11f4678448188b2)))) (q (q (q (w 0x10dc42d84810182 0x328223ec88105fa 0x16c423e847b0162 0x122424589b08163) (w 0x269c0178ca10182 0x932058c2fd0162 0x1fac17e81e5130a 0x204244848b049b)) (q (w 0x11f605880e10182 0x122c4d885b30499 0x2c407082fd0912 0x33c41ad8ca0849b) (w 0x38417e847d049a 0x16c41440b18162 0x1dc00980ef07f6 0x159c4c281f30406))) (q (q (w 0x30144144013870a 0x80c03b80ef07f6 0x16cc0098605066e 0xbf40c081e5134e) (w 0x269a009c7eb0162 0x38467887eb0302 0x250a009c01305fa 0x6bc2c382c31826)) (q (w 0x53443c882716fa 0x11d444088850026 0xe2c215884d08f2 0x22141538459082a) (w 0xc4c19f405b8026 0x3ac18287ea80ef 0x123c18e80c10e0a 0x2c417e84e11362))))) (q (q (q (q (w 0x274420640ef80b6 0x15ac18588a512ee 0x255436c414d892a 0x33c40688013110a) (w 0x3e20f2c05b05fa 0x34423c81e50ce6 0xbf40b889a719e2 0x36425441e580b6)) (q (w 0x2544da8a310d5a 0x1ca45e784c0849b 0x82c20c43058cf2 0x1ab4463827904be) (w 0xa8c15583050d72 0x2561208095049a 0x1eec35980d11209 0x2a040cb83cf04f2))) (q (q (w 0x22040f28241012a 0x221423c8879104e 0x3bc43884750026 0x16e02d8383109a) (w 0x1a0204ac0d90489 0x254184864f0756 0x11d406c80b108f2 0x27c3d240958026)) (q (w 0xd741ba82250782 0x22c02b84c9037a 0x19741b283b30fd6 0x9e45518a410322) (w 0x1b3c12088ab0586 0x21e441382fd0f62 0x1254000801d0162 0x1c4424580c10926)))) (q (q (q (w 0x198433888a70922 0x277c33d872d0cee 0x1b2423c867312aa 0x11d402d80950cf2) (w 0x30c400980d91102 0x600980d908ea 0x4426848b0705 0x1dc19b400180b6)) (q (w 0x2c417e8383085a 0x122c02d407780b6 0x193433f8100812b 0xb045348aa307b2) (w 0x334445382411156 0x1b244ef8671114a 0x3e433989550cf2 0x16c1b0887101df))) (q (q (w 0x11d40008077109a 0x209c43c84790026 0x1ec452b835c83cb 0x34ac02b87eb05fa) (w 0x27bc26387a50756 0x16c440847508f2 0xa9426742458e42 0x3d401f863b183e)) (q (w 0xf7c06980010d82 0x1dc04a80d10f76 0x209c43c847908ea 0x3d600981e51102) (w 0x15143d28d5b082d 0x280413e82411762 0x18ec1b2805705a2 0x150c18689291302))))))) (q (q (q (q (q (q (w 0x229c4528cd10822 0x34c00087b101ea 0xf3c1ee85ad0b4e 0x21c404a80d10f76) (w 0x11d403b884d06c2 0x2204413887908f2 0x3d602d801303ca 0x15a431182bf0a35)) (q (w 0x16b42d3801301ea 0x2540f280d10f76 0x222c2af8c64849b 0xafc12686c105a6) (w 0x16b407a85690c46 0x79406887bb0b4e 0x16c23c87b1012a 0x7961e0805681eb))) (q (q (w 0x8943d2855d17f9 0xb4c6a58a371116 0x304440847508f2 0x163a126c05b0916) (w 0x8cc03089af1a7a 0x56412287a50772 0x169c31186f30ad2 0x34406987bb19e2)) (q (w 0xbf44f180f901fa 0x11d40008479104e 0x21341b088711102 0x1c8433880f500ee) (w 0x122c06080130eaa 0x1c442f3824d057e 0x188a060c6c100b6 0x8bc152855103fa)))) (q (q (q (w 0x2ed42d383551302 0xafc0cb87bb0c7a 0x2ec416080d101a6 0x90407788c704f2) (w 0x25466885e713c6 0x423c8879104e 0xd84438888108ea 0x229c03b884d00b6)) (q (w 0x25600980c1114a 0xf3c068848b0f75 0x1cb433d840f01f2 0x11e443c8981098e) (w 0x40db863d1102 0xd844388b19104e 0x213404a849100b6 0x3344009847500ee))) (q (q (w 0x11d403b884d114a 0x11b422080568003 0xe7c2f983e91a56 0x2c443c88270c9e) (w 0x1e9467984c500b6 0x131c1d683ab13de 0x124423c80010e42 0x623a8881012a)) (q (w 0x15e202dc05512d5 0xbf43f0407788fe 0x101c0b882ed0e32 0x27e414e80ed056a) (w 0x1b2c2e281510a32 0x17243b388970ee2 0x1fa404ac48700b6 0x1f7403b878d08fe))))) (q (q (q (q (w 0x93c03a40778032 0x1d603b85c50132 0x11fc03a85790f19 0x93c17e89b280eb) (w 0x6342e2818b17b6 0x100203bc0190fba 0x2663d981370732 0x3443b8867b1579)) (q (w 0x1d403b85c90132 0x26603a87b304ce 0x2641e580950f19 0x1dc3f480750f66) (w 0x1d621b80190fba 0x1254263838d0825 0x1dbc3948765114a 0x1d43ef81550b96))) (q (q (w 0x3f4021863c80ef 0x11741aa8413179e 0x1f940db84c519e6 0x1dc433d805b0fae) (w 0x1dbc3948765114a 0x1d43ef81550b96 0x61c101404380ee 0x34c5da81ca812b)) (q (w 0x70c120892d0192 0x7440324099929e 0x55455189430cae 0x2c1c23289868163) (w 0x253c49b80b10dd6 0x2f3c07e83150386 0x16c1f487d70fca 0x22bc3b8867b0d96)))) (q (q (q (w 0x172c3b787290ece 0x10c249807702aa 0x1f82021c0750fbe 0x2f3c62f80b708d6) (w 0x23143f182bb0de2 0x1f5c3f28afd084a 0x10c3ee842d07b6 0x71c1d7823480b7)) (q (w 0x2242638cf31302 0x1a7c350805b0922 0x81c06482c10cca 0x1ca40aa8ba305b2) (w 0x1dbc365867b12ee 0x25542e587710eca 0x1f942e082a71236 0x1f7403a87df0fae))) (q (q (w 0x12bc025405b8086 0xea4049878c8097 0x1f7424482da80eb 0x27413140778086) (w 0x1f743d580770096 0xb6a03bc05b0086 0x10c3ee807708ee 0x1fb202dc6ab00b6)) (q (w 0x314203bc05b0916 0x19b4614804b1256 0x1fb42168ad100ee 0x10c3ee83db00b6) (w 0x12e21c88168087 0x134202dc0430fd6 0x9ac3f54077809a 0x24e2dc86b48113)))))) (q (q (q (q (q (w 0x10c3f5862505d5 0x1fac21d88ef1392 0x16c3ef40b18086 0x10c3f580b1000a) (w 0x96c0f5858c8087 0x145202dc2a5045e 0xa141e240b182c6 0x194068825d007e)) (q (w 0x318c5918bcf182a 0x172c3b8867b0b8a 0x5543f480430fb6 0x116c3f689810cb2) (w 0x27bc26284c716c6 0x1ca43f48bef02aa 0x1f5c3f285cb0ede 0x30628280430fb6))) (q (q (w 0x12cc256855d1add 0x1404989d511b6 0x10c3d580c10fd6 0x1704251828c8183) (w 0x10c3d589d50c4e 0x128c218897281db 0x29c36a8d6e81df 0x3be2e0850501de)) (q (w 0x14643c6815f0d61 0x2fbc2e487710d96 0x3bc31487eb0fd2 0x14643c683cb0a0a) (w 0x17243b886cb0fd2 0x18a43f5850517de 0xa1411e40f581de 0x1fb425180f5054e)))) (q (q (q (w 0x1f7c07680ef0c52 0xc04440ef8182 0x1f7c07780898fba 0x30602187db0182) (w 0x3be2f683e1018d 0x4ba07ac2a706ed 0x2e6a0b1c07901d2 0x118c00687eb02aa)) (q (w 0x246a0c3c0430fb6 0x61c3ef40cd819a 0x1fac3ee80550006 0x62e02187db001a) (w 0x7741f0810b12f1 0x314c30a855f1ade 0x17ac27089bd1892 0x2c9410e87ab0566))) (q (q (w 0x3043f1818b121e 0x10c402680108217 0xc642e184e114ca 0x61c08587ec8023) (w 0x1f8c0c580110fbe 0x13840ea40c18182 0xc7c6b7410b8632 0x42e08584e1137a)) (q (w 0xf3c48083d50151 0x172c21487670b6a 0x118c1348633050a 0x8743ef810b0fda) (w 0x2c9448783190022 0x138406084910f56 0x1f6c00687eb0b86 0xafc01d40118086))))) (q (q (q (q (w 0x2a600684bb146e 0x1eac04980050359 0x272085c0c10922 0xbc19f834310ee) (w 0xc041f085b109fe 0x24ac174402f8f56 0x12443d583e3005e 0xb841a5402f8182)) (q (w 0xbc46283010312 0x61e2e080c10922 0x1dc450387ed186a 0xa1402187db0b96) (w 0x170446280f10de2 0x304248802f119a 0x30540c3418b8b8a 0x62c07687df02aa))) (q (q (w 0x172c3b8867b050a 0x1bc402187db0b8a 0xbc46288cd01e2 0xbe2e080c10922) (w 0xbe017810b0fd5 0x239c076c38b04fd 0x1fa45f78cb10f1a 0x116c23087ed0bce)) (q (w 0x1f5c3f284c90ea6 0x1ca43b687590812 0x10c3ed85cb0ede 0x10d43f581550022) (w 0x30401784310fbe 0x62417081408217 0x1fa41dc8c150f1a 0x19ec00583010216)))) (q (q (q (w 0x10c3ed85cb0ee2 0x1f7c21a87eb02aa 0x1bc2005c02f0862 0x2d2406a80db0242) (w 0x305447380f90502 0x10c3ed87d70fca 0xecc3f4410b8812 0x240427284bd0216)) (q (w 0x172c3b8867b0ece 0x1f7c21a87eb02aa 0x486060802f0862 0x132422d846111cd) (w 0x3043eb87e50242 0x10c43ef81550812 0x1f6c2e5876f0e52 0xbc21a87eb0086))) (q (q (w 0x121c299400b8016 0x1fb407687e917de 0x1db43ac838f0ea6 0x1f6c2e5876f0e52) (w 0x10d43f580110086 0x30401784310fbe 0x2fb43a8400b8016 0x25d453a40118086)) (q (w 0x16fc27d8545041e 0xbb400887e309c2 0x1aec48088af02de 0x172c23187710ece) (w 0x1f7402a80030fbe 0x4602187db0016 0x443f580051abd 0x2e021800b13aa))))))))) (q (q (q (q (q (q (q (q (w 0x9cc280825d0fa1 0xc040c481cd0476 0x365c5a240118016 0x1bc4085803f068e) (w 0x13943eb82810022 0x1d9c48087710cf6 0x1ca40058459098a 0x1f6c06887dd0ede)) (q (w 0x13141c780f90086 0x11641428155070e 0x1dc433d85c50016 0x1f6c2e5876f0e52) (w 0x2c22c83030086 0x462e5876f0e52 0x1dc433d81551829 0x10c3ed802f8b96))) (q (q (w 0xa9c14b40118022 0x27fc10140c1871e 0x11c1e685d481db 0x1fac00286250b72) (w 0x4602187db0022 0xc3f580b90359 0x443ef80430fb6 0x1f742b282848173)) (q (w 0x42e00887df0172 0x2c24184731add 0x9ea090c0110fbe 0x2e43ee843101e2) (w 0x321c17380110fbe 0x48404e84e30942 0x1eac085848308e6 0x2e43ee84310016)))) (q (q (q (w 0x1fb205cc0110fbe 0x10c3ed848504d2 0x443ef800b08b2 0x2741bf400b8172) (w 0x10c3d5848308e6 0x10c449084310016 0x19143f540118946 0x14a431485470b26)) (q (w 0xb943f1835f0fda 0xf2c026848714ca 0x10c425180110756 0x17043f4800b0fc2) (w 0x84414385d68023 0x1d8c2c985910a66 0x1d643b886cb1a96 0x1dbc39484c70eda))) (q (q (w 0x32ea05cc1550b9e 0x1fb405c84871376 0x2f6c5e2846308b6 0x1fa400587e10fae) (w 0x1f6c00887df02aa 0x2e3a05cc3ab0086 0x146018d0b073a 0x2e43f540f1801a)) (q (w 0x12dc00887df01e2 0x7e406882028173 0x2d7c61789c91486 0x228c1598c87079e) (w 0x2b0410f83a108b2 0x12dc6018d0b0126 0x141e6862506fa 0x102400587ab001a))))) (q (q (q (q (w 0x1f6c00887df02aa 0x15fc60740f18086 0xad436f8171176e 0x3e460a80d11b2e) (w 0x1d9c44b87d7178a 0x1d944bb84df12c2 0x1f6c2e787710cf6 0x2c3f087eb0086)) (q (w 0x365c63d410b82aa 0x25840858cbd0243 0x1f843eb87e509be 0x1dc433d84090016) (w 0x1fac2e7876512ee 0xe2c0aa80430fb6 0x15d405480748217 0x1b2c05c810b0fc6))) (q (q (w 0x2c5ed85cf0ee2 0x1f7c3f480f10fd6 0x97203ac3130022 0x1dc433d8075182a) (w 0x1fac0058bdb0b9e 0x55402187db01e2 0x97203ac0110fbe 0x3052054c29d06ee)) (q (w 0x173c3b880b98cf6 0x55402187db0217 0x3440ac83268283 0x704658878d1646) (w 0x1ca40aa85e700ea 0x173c3b687590ede 0x1fac0058bdb0282 0x1fa400887df01e2)))) (q (q (q (w 0x2d8c424881880eb 0x1d9c45785470ea6 0x173c3b78729196e 0x2ce415a418782aa) (w 0x151459180d107da 0x12cc26281c10c1a 0x179c05480750922 0x1ca40a081870fda)) (q (w 0x173c3b3876f112e 0x55407887eb17b6 0x1f5c3f280110fbe 0x10c3ed800b0fc2) (w 0x1ac2008c7e90812 0xd343074075809a 0x12143138bcd0a82 0x1f6c00880888153))) (q (q (w 0x12540d340898086 0x172c3b288a51126 0x2f6c3a840f180aa 0x2243ef80050fd6) (w 0x10c005801113aa 0x189c1728076800b 0x452005c4310946 0xb04091401188e2)) (q (w 0xd8446380d30436 0x11c2f9801f006a 0x2260be80048087 0x19aa07fc5e101fd) (w 0x1a2c4968d270082 0x19ec5038c0d0d06 0x1062e587710d76 0x30642e585970ed1)))))) (q (q (q (q (q (w 0x50618c840a822b 0x15a020c2410081 0x179c30d8a150f9a 0x21020bec6250b72) (w 0x275c417826b0eee 0x18942dc8005065a 0x76c14e877c830f 0x61c15f861b1806)) (q (w 0x210406e824102aa 0x275c135832d105e 0x61e31285b9000a 0x1df20c5c545142d) (w 0x29ec4c041a781ba 0x188c25c8b42835b 0x5fc00241c3948a 0x6fe0df800482ff))) (q (q (w 0x120bdc17b0009 0x604002419f833e 0x6760ce80048303 0x219a0b7c16f00a9) (w 0xc2c49a41c78002 0x6ee0dd8004839b 0x80a0eac2a70dd1 0xe404e41db81d2)) (q (w 0xe618d83db147a 0x30a0fec00d1089 0xef409740c3886e 0x1e940018794825f) (w 0x5543cc42078f2e 0x40c07181288423 0x12b4259805681c7 0x4a624585068207)))) (q (q (q (w 0x1210fc36908d1 0x21400241b98372 0x8d602a8580810b 0xa5200fc055003d) (w 0x128c088423d81c2 0x7ee31481fa8223 0x842122c21b0835 0x14a4646421182a2)) (q (w 0x93e29d82de849b 0x29a12dc1590ae5 0x11fc44640a78b82 0x7d621881f484c7) (w 0x152133c5c104dd 0x65c508426989d6 0x9ce16e866884df 0xea00bc01704c9))) (q (q (w 0xa9c1b5403b801a 0x9e629588e884cb 0x184a13dc45d089d 0x5641df427f8772) (w 0x1460ac8050850b 0x7fa143c00f07f9 0x5541e141ff8006 0xa5e26f8960852b)) (q (w 0x1211cc2390009 0x1cc0024237846e 0x1b6036800480e7 0x12033c0670009) (w 0x66c002406b80d6 0x60e0c180048337 0x12038c0710009 0x6f400241a98352))))) (q (q (q (q (w 0x19442ac83f4800b 0x2ee29589010176 0x6f649981e305a5 0x239a0f1c18109fd) (w 0x18d44ab42a39092 0xad614b8b9f0557 0x97a02cc0590f35 0x3ee06c80fb0042)) (q (w 0x2b5212fc2111625 0xea03dc07b0472 0x18ea01dc2c70aee 0x108a15dc16b074e) (w 0x21aa16dc4290656 0x35e216ec879001a 0x266c60f42df88c6 0xb9e629825085c3))) (q (q (w 0xbae0c1830106a5 0x24b2181c4a5105d 0xc4e2cd84110a16 0x10241b0818d0489) (w 0x5e60128178862b 0x46218dc67d187d 0x10ac18d8bbf08ee 0xc7e22187988233)) (q (w 0x2ed433f81010179 0xb0c55186ad02ea 0x18c4359828f0bc2 0x90401889ed0bfa) (w 0x151c0b982a704ca 0x344298855101e 0x113418f40bd90b2 0xffc22c84150c82)))) (q (q (q (w 0x26cc15383510b62 0x1c1405e885105fa 0x34407080eb01ca 0x2f62f9885b10b2) (w 0x39618b806b067d 0x394382807105cd 0x1482072c40307be 0x176a075c31d033e)) (q (w 0x6940dd4101810a 0xe4c20741a5837e 0x139c2ff428f8822 0xc760338b9685cf) (w 0xb421881351511 0x7d42a0800f0016 0x237c10682788017 0x8e4100402d953a))) (q (q (w 0x13f209ac08900fa 0x6fa044c55f0112 0xd520fac1f303f2 0x5fc10141f9855e) (w 0x9dc1de8705047e 0x2e62106c28101e6 0x2b213cc0db05ea 0x1c141d5807900da)) (q (w 0x15a411080f30b22 0xafc16686230de6 0x1e625b814f0b82 0x81413a81c9041d) (w 0x1a7c16182d7044e 0x2c1c264838f03ee 0x1aec3658b9b0e36 0x1dbc39489010ee2))))))) (q (q (q (q (q (q (w 0x118c5768af1123e 0x2b62e58767115e 0x15a0e4c4450ca9 0x1014059807f011e) (w 0x7de11b81dc811f 0x1ee2398cef00f5 0xa2c2a088251541 0x1b438242058c4e)) (q (w 0x83e1198a3480db 0x231a085c1550215 0x14b4113cb230596 0x214c188837710b2) (w 0x172c3b886bb005e 0x2e313800a805f 0x119c0f584ed1a69 0x9941fb826112e2))) (q (q (w 0x281c3b382a70c86 0x1d20f5c0dd0ee2 0x1d622c815b01de 0x1aec06e822706ed) (w 0x21fa113c5cf0ee2 0xbc113843d01ea 0xb041178912805f 0x1aec36d80af03de)) (q (w 0x5542898d8f0482 0x14b42e487710cf6 0x2ed40698b22815f 0x144c05782a5053e) (w 0x19ec0aa82411b1e 0x14b42e487710d76 0x20d440388371076 0x48a057c02f1062)))) (q (q (q (w 0x313422c8af118aa 0x9040f780d901a6 0x81428c883f0f2a 0x10c42518807106e) (w 0x22bc3b886bb0d96 0x20ec29685c90ece 0x48e0178835015e 0x48c153800b107d)) (q (w 0x2102017c0af005e 0x152057c0330216 0x48e42c884b019a 0x214c12280cd10e5) (w 0x2bc2e981230a5a 0xa440f5885c815f 0x2be01780ae8247 0xa741538c6d012d))) (q (q (w 0x14b442541ef86ee 0xbc0f780ae840b 0x4d62af8134815f 0x34220f7c3011aed) (w 0x10c06982a51776 0x75c07c851301fa 0x1b2c4178835100e 0x22943b8867b0d76)) (q (w 0x5542e4876512ee 0x75c28980988087 0x554021883f0bfa 0x20d440388371062) (w 0x19ec35d86cb105e 0x1d9c4578771140e 0x17243b28977114a 0x135a021c02f015e))))) (q (q (q (q (w 0x242c0ad8099809a 0x89e31384850956 0x1784207828f092d 0x2ed438b80450b2e) (w 0x3ec16080d306c6 0x231c2fe8bb103ae 0x20dc113883f0482 0x1aec4178835100e)) (q (w 0x22bc3b88a070cf6 0x1d944bb88a50ece 0x12ec01780af0b92 0x2bc41a893f0086) (w 0xc841688056805f 0x97469581351376 0x1c32021c5e70b82 0x2cc0a483c1078e))) (q (q (w 0x2bcc379822101e6 0x1e4c64f82bf044a 0xaaa057c1590b82 0x2e7c14b8bc301aa) (w 0x307c5eb869c8293 0x152c59182b702d6 0xd46388b0f05e2 0x137c3b388970d96)) (q (w 0x1dc433d82971b1e 0x89e2e3876512ee 0x1c12130c55d1891 0xd6c4de821501e6) (w 0x80a132c5b30b6a 0x3c0c082651a4a 0x9964dd828104ba 0x15c4a5825b0779)))) (q (q (q (w 0x14c03981590d6e 0x99213ac25d0f36 0x12dc4dd827502aa 0x1dbc3948cb10b82) (w 0x179c2e3876d0eb2 0x1c1407982da84cb 0x2040f1c1e306b6 0x2432145c5b30b6a)) (q (w 0x5ac3438c1f0366 0x2c4414b82271646 0x251a157ccb70557 0xf3c15b8429003a) (w 0x91c5eb820d1766 0x2c4405783f90582 0x1dc435d85c1196e 0x1dbc3948767112e))) (q (q (w 0x137c2b685e7001e 0x12dc2e3876512ee 0x76039828104ba 0x1adc123c56300ad) (w 0x5ec11c807d0402 0x1e410686f318ca 0x1cc0ac801d00f3 0x1d643b886bb0b82)) (q (w 0x179c00785c70eda 0x26ec140825d096e 0xd410882ae803b 0x225c3b8867b0d96) (w 0x1ca43b289770ece 0x7426f85c70ede 0x1b7a00ec02f04ca 0x2edc0aa81970242)))))) (q (q (q (q (q (w 0xd3c29b85390a22 0x1d944bb80350066 0x116c55c41218b8e 0x26bc28c856b03da) (w 0x3192100c20f151a 0x3c30e8c910dc2 0x16b40f1426582b2 0x1cc0f1c2650b56)) (q (w 0x170443482010f4e 0xa0c29e42018502 0x132c10142838a32 0x994068816b0b5e) (w 0x89c03981711646 0xa5c58882830f4e 0x32dc25b820109be 0x7431681551b1e))) (q (q (w 0x170401785c50242 0x1dc433d86cb006a 0x1d944bb8767112e 0x1db43ac876f0e52) (w 0x7b42ad401d8b8e 0x15a447c858d076e 0x363c15f82c115e6 0x54428c853d0466)) (q (w 0x1db43ac87710d96 0x10c3cc41218b8e 0x179c00788510242 0xa0a090c4b710ba) (w 0x1d9c44b87710d96 0x1d944bb84df0ada 0x1fc0a542018b8e 0x854632832f091a)))) (q (q (q (w 0x1bcc214842305b6 0xb045eb820d079e 0x26ec0ac80af07f2 0x1aec3b285c104ba) (w 0x171c3b388970ee2 0x1cc25b85e7001e 0x137c42a885d0297 0x26ec03c420d8f32)) (q (w 0x8340a7801704ba 0x15b4100879900e6 0x179c25b812109be 0xbc00e885510ba) (w 0x25dc3b886bb0b82 0x171c3b687590eca 0x1adc0e0401d801e 0x34414283270236))) (q (q (w 0x1cc02181591646 0x32c40aa879d096e 0x7442988730bce 0x1d643b78729005e) (w 0x7600785c70eda 0x1b444a184571731 0x2df45e28957071e 0xd46c78cb71736)) (q (w 0x1ca448087710d96 0x2bc42f98d3b0ede 0x171c3b388af08c6 0x63a08dc15500f3) (w 0x137c58680290ada 0x1d944bb8767112e 0x363c4ab41218b8e 0xaa40bb81550d0a))))) (q (q (q (q (w 0x151c2ff87310052 0x1b2c231811b15d6 0x171c3b388af0ee2 0x884079810e8237) (w 0xafc101861f077a 0x12dc28c853d053a 0x170414081e2821f 0x1e640c7c073096e)) (q (w 0x60425b828b021e 0x171c3b886cb0b82 0x17142f9862d0236 0x12dc0398264821f) (w 0x256c2ef85190f32 0x151c5908c0f0242 0x2154429810f10a2 0x742f9862d0236))) (q (q (w 0x1b2c2e0802f0b8a 0x1d9c45788970ee2 0x344618401d8b8e 0x974145810f8406) (w 0x21940c0811b896e 0x171c3b8867b0b82 0x17401641e39106 0x1b6c5dd82c11546)) (q (w 0x2ec1f580f8805b 0xb045eb8d4907a6 0x1e8c016805d87f2 0x2e7c14b8b110296) (w 0x21bc43a84df02aa 0x1aec36580350066 0x1d9c44b87710cf6 0x1dbc394876512ee)))) (q (q (q (w 0x17205dc1e30b8e 0xd43b388970d76 0x19ec14b86cb173e 0x1ca40aa8b110ee2) (w 0x1d944bb84df0ede 0x4f40d0405d8b8e 0x1743b186db005a 0x5545cf82971622)) (q (w 0x2ec439887d09be 0x19ec365803303c6 0x25dc3b388970ee2 0x171c3b787290eca) (w 0x2e64013829a805b 0x2c1c1c788e701f2 0x5543a98b630e36 0x19ec36580350066))) (q (q (w 0x1dbc39489010ee2 0x22bc2f984631a76 0xe92013c5c70ece 0x251c04e817f0106) (w 0x1c4382405d867a 0xa0402e80bb80d6 0x2e6415a82ed0f8a 0xe3c47380d50882)) (q (w 0x2d8c5e180f90756 0x9c44a81550ea6 0xb42f984631a76 0x19ec36580350066) (w 0x1d9c45789010ee2 0x1dbc394876512ee 0xbc00e88590b8e 0xe5c56c8c48803b)))))))) (q (q (q (q (q (w 0x9e22c845b11ce 0x80a016c2ef19ad 0x66c0e183bd0b52 0xc8411b81b9043a) (w 0x604695813518ca 0x1cc12e85e70f7a 0x210c26f82aa80bb 0x179c658879700ba)) (q (w 0x25dc3b388970cf6 0x32dc3b687590eca 0x1b2c3b7872902aa 0x202c42385c70ee2) (w 0x151c151405d8066 0x1d4c5b18079075a 0x55465b805d012e 0x202c4238845005e))) (q (q (w 0x1d9c45780331082 0x742e3876f0e52 0x76019801d1096 0x57c1a084730055) (w 0x3c1e580731562 0x1c4175405d8862 0x325c0c283bd00f3 0x117c2fb8086826b)) (q (w 0xe442f78592810f 0x16cc076413d9752 0x3b628184fd05da 0xa84043813d0a8a) (w 0x146411986eb053a 0x9b410140879b1e 0x15c0bf8c8704ce 0x3bc0c283bd0056)))) (q (q (q (w 0x128c0ad8117192e 0xbc0d0c431001e 0x179c15c41e3803a 0x8dc19042018c4e) (w 0x112c046807d0166 0xbac382408d80e6 0x5c04683bd0167 0x544043420d80e6)) (q (w 0x81c1e5820c810f 0x5142e28181010e 0x211c0ad84ab1016 0x1c12043c0970066) (w 0x5c04683bd1aee 0x146410383cb00e6 0x2c8417681710242 0x210c2a387c7181e))) (q (q (w 0x25c255815b010e 0x211c0a285c50402 0x225c48087710d96 0x1db43ac8767115e) (w 0x211442580330b92 0xbc019801d03c6 0x60412e810e803b 0x21e25b85c10516)) (q (w 0x118c0c789af0f39 0x1ca4043887f0c5a 0x172c3b8876f0cf6 0x14b442985d30b8a) (w 0x21fa043c01d005e 0x20442e080ad0236 0x19ec2e9818102aa 0x21c42c85cb0ee2))))) (q (q (q (q (w 0x174a043c01d005e 0x10f400e802f026a 0x81410d4087810e 0x118c1c340ad808e) (w 0x2072087c853108a 0x14b4425887503fe 0x172c3b288a5021e 0x740568097006a)) (q (w 0x9a407840ad810e 0xc102814681e3 0x7600e8087015a 0x179c65880430f29) (w 0x1d643b787290f72 0x1462021c5cf0eda 0x1e5454689af0bee 0x10c41f862d031e))) (q (q (w 0x1db436587290eb2 0x17142e787710ede 0x20d441d852d005e 0x1e52021c01d1062) (w 0x179c65881550296 0x1ca441b802f0be6 0x15b43b687590ede 0x137c2e4876512ee)) (q (w 0x7441a883b0a5a 0x256c2ef80ae810f 0x1cc0908155096e 0x2a346078b210f2a) (w 0x1d64043883f0a8e 0x1d9c3b68897115e 0xbc02188330b92 0x20d441d852d106e)))) (q (w 0xbc0d0801d1062 0x14340ec81b88087 0x336c66481910612 0x2f3c07e800900be) (w 0x19ec35d81d701f2 0x1d944bb88a50ee2 0x14b42e7876d0eb2 0x43c8070302))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,136354811519096),(1,123703179010133),(2,101166882275464),(3,2454429084703590005661436813246483),(4,25389877416323669033009156),(5,16980386007),(6,2040039),(7,163),(8,1139534415615606897),(9,1117018615964434484),(10,123709353525368),(11,999887088072663092),(12,15101255893),(13,990910679572594801),(14,126458065264725),(15,68177841971287),(19,275393404590403573044766971635329601369154484966096962),(21,68010268689594547740885152),(22,107598567378292548068614221),(23,126458065264693),(24,4612235516959581970452),(25,66527433515093),(26,67),(27,544992733677658150),(28,76472749417889753648914594),(29,127008627212463),(32,4464571487980989358084),(33,126458267336825),(34,114859316620756203868667949),(35,16979255381),(37,16711950549),(38,15101280465),(39,8523377665533124206727),(40,8117351107837740326964),(41,125354057506916),(42,8322211925),(43,14631420108),(44,125354191388688),(45,911216960371609822567739047981),(46,123709958054033),(51,9731907719),(53,1122439),(54,80274080735366),(56,1122437),(57,1187977),(58,15101255773),(59,9445746397716005208280),(60,138553834242181),(61,8302030223805441515653),(64,12013690932),(66,16711622708),(67,38053532904740756455155708050937380896),(68,139103590695085),(69,1216014784571498502),(70,7674575205773469605940),(71,65894131807253458274287751),(73,1139547609822363810),(74,8449455560357066211380),(75,138552828133500),(76,9445746397716005208224),(78,981902929958592674),(80,468430991934406694),(82,9335092956520376451158),(83,140752925188311),(84,1139540463198068898),(85,14295408774),(88,11400583290142939725862),(89,9298190418837941321862),(92,238049972101152),(93,1196169),(94,554662427453093633602519564375),(95,3800452665382594322439),(96,7708107968795214563182757821194272),(97,15101239443),(98,9224358429639392583732),(99,137454054760658),(100,940931155286215545139826630688),(101,175928370397231),(102,8449171802239359688757),(103,14899929301),(112,14295408692),(113,990895282853142580),(114,68312278765553823035981972),(115,15101305038),(116,10000310324),(117,15973802119),(118,841870561786871402707760619572),(119,15101288663),(120,544997134073258069),(122,68727597604917),(125,1387262620415180805),(127,1711436583985127484),(128,136905708208180),(129,14967038156),(132,1126021967399051411),(133,544992736026730549),(134,391859901523525685),(136,123710025072726),(137,68177842012247),(138,4612231013362102345796),(139,1013431976446238880),(140,986407080080089250),(143,1387177408666705940),(145,113949523603860668749094965),(146,309515538777373061912037949457),(147,120411020517526),(148,139103053660244),(151,8117414157132474925108),(153,1004423675800354956),(155,123709353992340),(156,1013430876934627488),(157,1108007568621101203),(158,284383376888055926244030212271090913694069323976785964),(159,262474421304599456974683562005),(160,127008694264018),(161,16980385937),(164,2329661140580745563536457048728819026141166686243666526229),(166,124825760307802113252712527),(176,4649875535183961005245089999778648950145589252),(177,8117414157132810461236),(178,563016477431971876),(179,1531277205459083284),(180,3732404118460760474107254697328692),(181,1824004582758588422),(182,8302016736649012117639),(183,1531277205459083332),(185,4612194981816908029997),(187,1315079681447600132),(188,1315106069726666773),(189,11611185204),(190,139104932896958),(191,11074052148),(192,15369281588),(193,15369281669),(194,123709487611956),(195,139104932773974),(196,125905155432500),(197,586817734834426487486341054496),(198,139102516093015),(201,12684992564),(204,1324114368627269641),(205,11745419399),(206,15503581351),(207,15503515783),(209,8265105231898758266933),(210,1035929080371937414),(211,382838957232504864),(212,12416508069),(213,17614238573116594006839822205619388460),(214,2292174757820739162940201010372654),(215,34088887427104),(216,213862125658156),(217,13134550210374361653293),(218,139103724904655),(219,188022797295635),(220,96768164659336),(221,101166211170440),(222,11806461201007570829344),(223,101166882259080),(224,16980353230),(225,75566940595972961268645974),(226,97020909219057457177485356),(227,136353737015396),(228,1860040528415645746),(229,32040297616812779986280454),(230,170158797820731854187705256459707433205804),(231,846777896961998900),(232,12987070831176427241489),(233,68723637919776),(234,169334790922293),(235,13209409045030117236743),(237,846774597487468596),(238,102266259734690),(242,119860794851473),(243,2287662006658413101076),(245,207266331140149),(247,8449347457471455756421),(250,130304477339784),(251,837766849014022289),(252,279806488733480985624857493553),(253,16711950555),(254,136903559790678),(257,846774597487591476),(259,9150598488138068394000),(260,1121517267790217412),(263,13577312605488242499601),(264,15033565217),(269,1139537163924217958),(271,262472305979671137240172052546),(277,114859316620751259287593005),(280,479170744280076426255796122605866929455136),(282,68177841807427),(283,11879702673),(284,11879686289),(285,846777896022474804),(286,81922609545268),(290,1139537163924963430),(291,1139541012484047021),(293,12550823988),(294,13208377720165559361615),(295,208915598762037),(296,8486475169086804394118),(297,9298226487218318508085),(301,13758505095),(302,16980090932),(303,1008885489488527368),(304,1139536614571745468),(305,123709958037649),(307,118761685901487),(309,2040033),(310,103915527094324),(311,3837386691975114801159),(312,1022420481855488052),(313,32039855012066195602448388),(314,9335079441865552330768),(316,841897154317583800318164566037),(317,4612172460519565484064),(318,9335043388883439091857),(319,508960090515537937),(320,14429610036),(322,8191084036539003576372),(323,140754468913388),(324,20804247611),(326,9445872511699845349538),(327,188022327492687),(328,1139533865389334624),(329,1139536064412590180),(330,53330475089940),(331,108209191577182775024025607),(332,9335169512216416157748),(342,37480611392548597437677612),(344,1139535514053419196),(345,139100905914530),(349,122416283436329225825599492),(350,2535568626940742411793932958859284),(354,1139534415548539042),(359,1153058960069877823),(362,4612122914325990211604),(366,8053940326),(367,14020088505352818696245),(368,1000289707807971364137158836244),(369,1117016417478754424),(370,139103322202328),(371,114852565022341691370676284),(372,950348591616016516),(377,1459212463857246217),(385,1013432525932642388),(386,71282386854973059135045576567541612550),(387,1026937276964839556),(391,1135023661846896693),(392,1008859098793811989),(393,12618969118933311479861),(394,1139477233024032821),(397,118761551675525),(398,792721505079361671),(400,95669055668276),(401,20771337609745775837220521830676529156),(404,103366442246196),(408,1139536614974136372),(409,8117540287063730061449),(413,3911160138226731360260),(418,58488547095799759462919609156178034720),(420,114362497957957),(421,8449491592452016078900),(424,1135033015347060932),(426,15053020595190753755202),(427,15101280469),(428,66498890031623878579757190),(432,139103723774005),(439,4021840605965778468868),(443,66526158225461),(452,1842040974185308206),(458,9187478468785342161058),(460,117112150016204),(461,1134975281522974741),(465,138555176222816),(477,1117016417612955768),(478,10000318516),(484,3579091739247999762464),(498,4612194978516762591264),(499,116556286443604),(503,127008962281605),(505,11437359662154890919940),(522,14832804046),(528,999917878962077846),(531,14497276039),(533,14430150863),(535,1121517267924459716),(542,139103657795799),(548,6051198668645304672325),(552,9335047914476721348704),(553,126035128867289459990233148),(554,130857119236286),(564,262472305979671137239970709570),(566,307041169708493863709275947074),(567,130857119113406),(573,125908578640019),(583,1031448573240721544),(589,1711436586065731629),(608,479138344104290253687573984152316280881156),(614,8458299659200478544801664596746300),(651,8120967188),(652,175929444237329),(656,130857387475110),(665,13577312602189103489072),(670,544997684298629137),(671,227054990180414),(690,16711950551),(691,138554371571884),(694,13208377720715449483311),(696,1648379043718479918),(702,477437641433456693),(707,8389091360),(720,1878068121400131634),(721,15503843473),(731,1040389793878024245),(747,279807395833728110513388732462),(750,9445854483007281995924),(754,459410047710519335),(762,8276094665860639745236720230613024),(766,169333179719700),(780,1153060608063275196),(781,1153060609338237118),(784,508960090381320209),(789,11400650846885726838854),(792,37783101291044111051563044),(794,1787965337157812228),(795,1031448024491663508),(797,1823994134176776196),(798,1842008532686258180),(799,972891882613964935),(800,15385147558008749203476),(801,68725651447861),(804,11843318661460032880688),(808,544994935452770372),(809,3252489),(812,3350793),(814,3318031),(815,3350799),(816,3481873),(817,3547409),(818,1751958533056086060),(826,3449113),(828,3514649),(829,3547417),(836,3350821),(839,3252519),(840,29058572326),(841,3350823),(842,14499618272979467206722),(843,6494042131851214160008),(844,1783483730447679532),(845,14942340130748496445506),(846,1819512527466643500),(847,1842030525603495980),(849,120411020501140),(861,3547447),(869,3547457),(871,16644513845),(872,3252549),(873,68727597342756),(878,3318087),(881,4612231011161065611296),(882,14610298737421724516418),(885,175930249420817),(886,139104932823228),(891,7674566190327542120583),(893,1013429777422925957),(896,32988570320904),(898,9798992004),(900,9445872500154570481824),(903,175925887459360),(905,129757741473956),(909,940937193163787259717503000608),(916,3514721),(925,309521886228302928163606331430),(927,3481959),(931,3468379732013882802196),(937,1585335794821406800),(940,3481969),(941,63140865368411049205159431708470730758),(949,15238118617401183158359),(954,1117012568181407864),(958,270245118056071188),(959,1139547059529613432),(960,37783396461468940560269372),(964,8523395679932774629508),(976,1540401502701559815),(980,135805055565988),(982,13134568226422339477509),(995,13134644792563942072388),(1004,4464621029774370013201),(1011,1468229559991721990),(1028,1135032458745421929),(1030,1026937271394050132),(1034,1794261),(1036,2292174757820923670924331210866754),(1037,999919526551486606),(1039,4612122915425703165972),(1040,2213848007116409045024),(1060,1711436585126076507),(1071,207263780380679),(1073,436899746758787092),(1078,202317321011280),(1083,125909249695949),(1092,1139548160517644476),(1097,188022797295701),(1098,1878069770868924493),(1099,3416421),(1106,3383639),(1107,3383607),(1108,18858098726),(1109,34088417493012),(1110,46733405364256),(1111,3416445),(1112,37782916796576829731733536),(1116,391859901523296276),(1117,15385147562959034818613),(1118,13577312602188096577573),(1121,1130524467246309524),(1123,20804255797),(1126,999917878962176150),(1129,8276163990502839726534314276036674),(1132,4169450606599229636625),(1133,139104932954332),(1137,423386199433052168),(1138,1445724207111176252),(1139,32040039506532928642973762),(1142,130307430326444),(1147,37782843009597785174949905),(1149,508960090515554321),(1150,2941271),(1151,123706870472837),(1152,3416405),(1156,1121518367436087494),(1158,1315079681447600149),(1159,127008962699430),(1160,2892097),(1161,421967749342159459622588177011004198264836),(1170,176477454991367),(1172,262474421489161483201370275844),(1174,20804182054),(1175,139103322210492),(1176,9298280535365206507668),(1177,66524614623264),(1178,2535563671855448907461402672087084),(1179,1697904893912137760),(1180,51509735027119074660960470826538598421),(1181,66524010545172),(1184,169330495365156),(1185,262470492037476332793191841836),(1187,968383332164452484),(1188,126035128867289459990429732),(1191,8120557600),(1194,3416373),(1195,119697677108564913964826656),(1197,14020088513050473963580),(1198,118761551667347),(1201,1860044377377456215),(1203,16980582584),(1206,111225344864159682825822285),(1211,3383655),(1215,16711950520),(1216,123314603042287727034376258),(1218,138554371571901),(1220,37782916774054981290737684),(1222,1139536064413335652),(1224,16711852216),(1225,436900847076171858),(1226,14020088513050473570349),(1227,118761551667348),(1228,16980582613),(1230,963839047049715798),(1233,11806425173860825923616),(1235,125909249728676),(1237,32988570320916),(1239,1585329197751697425),(1241,118761216049287),(1242,169328817643556),(1245,16980336855),(1246,139103590695117),(1247,1139536614974398628),(1248,9335160511064274591891),(1251,31133418946813199999688736),(1264,4612235516959112167456),(1265,4169428084752130891808),(1271,1585329197751713809),(1273,37783433354950489835978772),(1277,15385147574503101579341),(1278,175933739221024),(1283,3547445),(1284,1711498158918287452),(1287,4612172457770383466516),(1290,140753998930110),(1294,141303955292272),(1297,14765744338),(1303,8707709976289488437393),(1304,32988905865236),(1307,1441214009675595793),(1309,391858252256002086),(1310,139102651064525),(1311,18791604256),(1313,414377900465455124),(1315,68725986992181),(1319,136905708183736),(1324,34088081997856),(1325,1387177408666705956),(1326,7674638264415596716168),(1330,127008694296791),(1332,6287809451552621441090624690470916),(1341,1842030525804879918),(1342,1035945576267300947),(1348,1013428677844189334),(1350,13577312604388730871825),(1359,1071978770998018193),(1361,222108462866476),(1362,8296391996328656499407974377340932),(1363,139103523578069),(1364,1139533859148005463),(1365,9445840973305092604066),(1366,140754468790447),(1367,500954135271504618338392143912578189107284),(1373,20804255763),(1375,1531277205727518788),(1379,9335065929974743187652),(1383,118761685926095),(1387,936845490254913669),(1389,1441205211233640465),(1392,12987016787981905797152),(1393,16913375373),(1394,16980582615),(1398,208915598762076),(1400,208915598639163),(1401,1126030763626258622),(1402,9150521906049252991096),(1403,137454457438383),(1409,484580867950477526198262923972349360717860),(1411,14020966716625668907040),(1412,114861087508177387602452557),(1414,4612231016111485501508),(1416,886471457437845056170932953120),(1417,66522601127944),(1418,66527433064456),(1419,13134568226422474448964),(1420,1540287703718486023),(1421,20605184100368234123130393486312914948),(1422,1139537714418983074),(1424,208915598770235),(1425,66527433064468),(1428,309517049676330112222436499502),(1432,127008023158934),(1433,544991635843751956),(1437,1603340298196131908),(1439,136348636741648),(1446,1139547059999326328),(1448,29058400264),(1449,130307430121549),(1451,9445840982105011241158),(1456,111225787599528250737033264),(1457,12987070831177568526368),(1458,75564874335436931207626914),(1467,118761014304901),(1470,563012082002665504),(1472,972891332254245000),(1475,15436906723),(1484,1531292598890307652),(1487,108210667240147478122979360),(1489,1441220606745362485),(1496,170431214927919),(1500,1026943868463816800),(1502,4464580473187327016977),(1505,1531279404817883141),(1506,4464580493531446640672),(1511,18790744069),(1513,57181517570055),(1514,3023169),(1515,1860040527677202491),(1516,3579091739247999860768),(1518,5132068671379934140420398895186082),(1522,37782510954696409709248544),(1528,9335178527112722612397),(1540,423386199433150484),(1543,13134590746619634556964),(1544,436899747497435168),(1545,563003285842878496),(1546,153937332576288),(1551,14906410425567597264928),(1560,18791276564),(1561,176477455401030),(1562,169333179981877),(1563,15385147560759206117436),(1566,227055460081726),(1569,153933775511559),(1570,16980582616),(1571,1842008535035191302),(1572,139104060407996),(1575,1010196854899879905402200621122),(1577,15503999183),(1579,614084758006532751171349807224),(1580,127008962683044),(1581,130857387704535),(1582,1697904893777821703),(1585,8120434696),(1586,12819202210),(1588,15906668685),(1589,129757741752484),(1591,76473782489599975722582164),(1594,1544801748974714930),(1598,1076479072090505349),(1602,9076798001593970114695),(1603,999917878962077875),(1610,227056332455986),(1615,66524480405536),(1620,7305658333200229924999),(1621,125908511531156),(1624,7464798320405253631385951831597073),(1625,16711868600),(1627,12987016787981436035104),(1630,123314344747336099095494722),(1636,188022327394323),(1638,170428396429350),(1640,188022998655063),(1641,119688268305299409180672066),(1642,32040076422541273222185026),(1645,20804059155),(1648,1711436585126060123),(1656,1022438075987951764),(1659,30830043577577798159613956),(1662,7896165820435117408342),(1666,3136225748696426758176),(1668,2435051291319650533380),(1671,262470492037476332790507159556),(1673,1711436585125765173),(1677,119687567288493311217205314),(1678,18777495616067495222851165422361100332),(1679,279808000370424893023302664236),(1680,8707854109071898083473),(1681,170444033146899),(1685,139103590523025),(1688,107761266991175),(1693,208924121587804),(1695,66526963531824),(1706,32040076422541273087926338),(1715,1697904893777846279),(1724,1711436585126035509),(1727,262470492295739762522475110406),(1732,1387164214124494893),(1735,66528037167136),(1739,1842018981268070406)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2714592 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x241ec8007036d 0xa5c45280f9179e 0x1dc433d876512ee 0x21c41980078b9e) (w 0x5542e78765029a 0xbc2e28831087e 0x14b4021882f100e 0x21e00e88351076)) (q (w 0xa742a287130405 0x6e411282d90b1a 0x336c66481910a1a 0x3f4068800900be) (w 0x1aec36580f9179e 0x1db43ac87710cf6 0x22944bb81d70302 0x2b629685cf0eca))) (q (q (w 0x12ac11e80170165 0xf2c0398143011a 0x1ee40a781510f2a 0x2b641d8807015a) (w 0x1c14586817f0891 0x23400b883f047a 0x12ac1e580730286 0x1c0a781510f2a)) (q (w 0x93426f88070f72 0x14b42e7876512ee 0xbc04380ad1066 0x20d441d8043105e) (w 0xf1c0f24007803a 0xbe03981be803b 0x2f12021c1911259 0x9e65b84c7004e)))) (q (q (q (w 0x1c14043c18307dd 0x15c0ee83e11382 0x67c27089bd0112 0x2c4a056c90f033a) (w 0x24ec02081550042 0x2b407a80dd10ba 0x141427284e118a6 0x185c5ee40218b7e)) (q (w 0x14842d986190c1a 0xacc2f385bf0a46 0x70402b80430083 0x26ec2e587710d76) (w 0x17c039825e8087 0xdc1658b2280bf 0x5c402f81bb0322 0xde06e83771276))) (q (q (w 0x37401b85171771 0x3c2e280210d9e 0xacc5b24021800e 0x12c401d8c650b6a) (w 0x26f40e080571446 0x314c04b85e70112 0x1c00784e1019a 0xde01085cb0246)) (q (w 0x359c06b80df06dd 0xf440b3816f05be 0x22bc480884300aa 0x44c425405f8ece) (w 0x1d9c02f852f1176 0x48c01b810b0b96 0xba2010c0210b96 0x2a2437d83e3009e))))) (q (q (q (q (w 0x10c453283190282 0x26f4088828c806f 0x25a02fc6270022 0x1384629805f01ea) (w 0x1c01b80030b7e 0x31c04c405f801e 0x44255815b058a 0x4631385e7036a)) (q (w 0x14bc2e781eb012e 0xdc425805f1086 0x84001800f000e 0xde00780368043) (w 0x16fc2708c530159 0x67c1de805080bf 0x314c29185770382 0x26618c85bf18b6))) (q (q (w 0x13fc2a282ed0229 0x2b6270818109fa 0x15a057c9bb04e9 0x2ce1e083c71376) (w 0x13cc183817103b5 0x2cc19e82ed0562 0x1cc04c85b309ba 0x3c003805f0632)) (q (w 0x8412e8767112e 0x307c0cc8ccc8133 0x1a6c4a1869301fa 0xcf41768abf1302) (w 0xec19081df0176 0xeac1d684b70502 0x8446c78cb7004e 0x1024282825d0132)))) (q (q (q (w 0x1aec3658319006a 0x1d9c48087710cf6 0x1dbc3948cb1015e 0x172c3b687590bce) (w 0x84007800700be 0xbb4039833c8167 0x21b459d879f0756 0xc6465880af0166)) (q (w 0x1c02f80210bce 0x1ca43b38897001e 0x172c3b687590ede 0x15c2b183208167) (w 0x26ec01d8c490716 0x116422d849111ce 0x26bc4f78cb7053a 0x218405781550a32))) (q (q (w 0xd420480b30a5e 0x3c003805f0042 0x1dbc39487710d96 0x26c49940af8b96) (w 0xebc34d80fd1546 0x172c3b8867b006a 0xe2c123409b82aa 0x116c059c8e71892)) (q (w 0xeac26484c708b2 0x33617682ef067a 0x131c22c84610165 0x8e405a40b38992) (w 0x26a06bc15900fa 0xeac06b87a3076a 0x77c0668abf0166 0x26ec01d80bb0642)))))) (q (q (q (q (q (w 0x55412e84b70502 0x1ca4057887510ca 0x172c3b3876f1202 0x8418c80350812) (w 0x26e007800700be 0x14f46c782c10559 0x1e6410881df0a32 0x216401080990642)) (q (w 0x1b2c25b803b10a2 0x17c5dc85cd0ee2 0x1c04d8855001e 0x26e0cf87048133) (w 0x28ba057c90f07de 0x8cc2c587a70a8a 0x239c2998397044a 0x21f45e284c708b6))) (q (q (w 0x35c3d340b3996e 0x202405983ab0772 0x2aac05d817b015e 0x12dc01d828104da) (w 0x1dbc3b687290eb2 0x217444181550b96 0x3c2e280990c5a 0x102401080070b7e)) (q (w 0x234c13c4099806a 0x1a7c07c89430da2 0x1c6c58383ad12ae 0xd40aa87531b1e) (w 0x24043b8867b0d96 0x34ec578876f0e52 0x118c2e58767115e 0xd245cc40b38be6)))) (q (q (q (w 0xe3c14088e70176 0x5543a98b630756 0xc640598865112a 0x22bc3948d3b015a) (w 0x172c3b3876f1202 0xd42048021000e 0x33604c84630be6 0x2d5a06fc281015d)) (q (w 0x35c3cc40f58b7e 0x162c2c683ab0466 0xa0405d80f50ad2 0x37c4288bb90a8e) (w 0x12dc01d8aab02f6 0x172c3b687590632 0x17cc31680cd10b2 0x16fc00785c50132))) (q (q (w 0x70a04cc021000e 0x26f463283210aee 0x179c2df84e10112 0x7044768c48819b) (w 0x1cc2d180d70686 0x32c401387970756 0x97406688430a5e 0x1ca43ac843f02aa)) (q (w 0x179c2e5876f0eda 0x25c425880b108e 0x1c00785c500aa 0x212a013c0990042) (w 0x26401380b301e2 0x10446aa876a804f 0x2b4452845f08ce 0x172c5dc876509c2))))) (q (q (q (q (w 0xa4442e803307a2 0x9c40788551082 0x26401080070b7e 0x19c0798ca8804f) (w 0x4f204cc325033e 0x8cc37581511b1e 0x24043b886cb006a 0x22bc590876d0eb2)) (q (w 0x1a059c5c70ece 0x292066c027006e 0x9c0018007001e 0x37e6298056814b) (w 0x11640ad812b020e 0x2b8c1c08985015a 0x13840c084fd09fe 0x29404b8021000e))) (q (q (w 0x8dc47f40ad804e 0x23406b87050642 0x12ac00b83cb00e6 0x3c059815b040e) (w 0x151c29788470042 0x25c42580ad1086 0xc06685c5014a 0x3c02f4021804e)) (q (w 0x9e010883f000e 0xec02185a3155d 0x1ca43ac8319096e 0x3c2e7876f0eda) (w 0x179c41d8831000e 0x84013880d107e 0x8940178794804f 0x1b2c3678d3f0a32)))) (q (q (q (w 0x172c369877102e2 0x20c42e28027054e 0xc52013c0211076 0x84013882f0a0a) (w 0x151c0bc402f800e 0x1a7c5908a5b023e 0x17d406482290d12 0x281c36581551a7e)) (q (w 0x1ca43b388af0ee2 0x25c15385cb0ede 0x20dc013882f005e 0x8441d8831100e) (w 0x1a3c6918634804f 0x1c01b8026805f 0x2ab41238aaa8087 0x20bc18180a91376))) (q (q (w 0x3c31381b5062a 0x9c00385bf0a0a 0x359c0e540278042 0x256c3488d130b2e) (w 0x1dc450385470456 0xa9c2e58767115e 0x23612081650676 0x33dc6b38597008a)) (q (w 0x364069892d0416 0x10c41788c71666 0x281c4578027107e 0x172c3b887670d76) (w 0x20dc00385050482 0x9e010883b100e 0x2641de812904f9 0x12dc3ca803b0b46))))))) (q (q (q (q (q (q (w 0x1db439487591962 0x17c40685cb0ede 0x9c003800f0bce 0x10e01088311076) (w 0x21245908d1d0b15 0x20342b4854712da 0xc6405780f51066 0xa0419081df02f6)) (q (w 0x12dc45787590076 0x172c6c787670eda 0x554021862d107e 0x20dc003800f0b8a) (w 0x20c441d8027100e 0x15dc07540438042 0x38c068870504fa 0x4a40aa8b2302c6))) (q (q (w 0x1e5412e81590b46 0x1db439487591962 0x179c00785cf0ede 0x1160038021004e) (w 0x2bdc30180c503b9 0x15c63284b1142a 0x26f462984fd0662 0x11440684e10302)) (q (w 0x9c2f385bf001e 0x8441d8831000e 0x24411b8222808b 0x2462bb819d058e) (w 0x8c44a783890be9 0x77c06b83ab02aa 0x3c03980910642 0x9c4038837000e)))) (q (q (q (w 0x1ca43b886cb0042 0x2ca2052c5cb0ede 0x131c64f84950926 0x8cc1dc81d11b1e) (w 0x1ca4052879502ae 0x201c41b85cb0ede 0x10c41788311076 0x10e0108045107e)) (q (w 0x42022c007006e 0x10c41d8007001e 0x1ec38240118042 0x8e403e831d025e) (w 0x12ac00b832104da 0xba03dc09102ba 0x3f45e7869910be 0x5443758d8f0b0e))) (q (q (w 0x1dc433d86bb0d96 0x1ec3ca402f8b96 0x3c008883f005e 0x201c41b80070a0a) (w 0x20bc021883b004e 0x26f2003c021008a 0x251c642401189c2 0x252010c00f0e0a)) (q (w 0x1bc0f740278326 0x44426c40438312 0x189c1728709009a 0x1be2328ae0808b) (w 0x1ee25881070509 0x25601a816b1861 0x107a033c06700d9 0x170451e81030072))))) (q (q (q (q (w 0xe6216800f07b6 0x4644a3895d0139 0x3c215842d0636 0x12dc067800680db) (w 0xde41ac8332814b 0x2cc419f8339009e 0x3c17b842d0632 0x2a60c18502809f)) (q (w 0x83a056c24303cd 0x24a057ca3717aa 0x2d2059c00f096e 0xf1c03f86cb13fa) (w 0x2cfc3d2872d02b2 0x7da062c8fb098e 0x35c09580b5020a 0x1e940ac83c700fe))) (q (q (w 0x3141cb80af167e 0x3c1c583ad0eea 0x116c0fc829480ff 0x55406e80ad08c2) (w 0x2b44dd807e815b 0x90422c8d05053a 0x1d7203fc87902aa 0x55416485910172)) (q (w 0x55412081a7015f 0x1a6c53d82e0816b 0x2d41d68981018b 0xb0c25b8af30ad2) (w 0x21e42f3807f057e 0x116c06e815515ca 0x1fe120803508c2 0x1fe03f8ae51101)))) (q (q (q (w 0xe2c14e82610ee9 0x219c4dd80ad1a0a 0x21e403f84590a52 0x2d61208881104e) (w 0x1040c888a91861 0x12dc4dd803b0eea 0xc6406e80ad0716 0x12ec22c80b510e2)) (q (w 0x3c440882710f2 0x116c0628cbc8083 0x2082062c24108c2 0x140c119829d02e2) (w 0x157417c87a51892 0x32644088671a56 0x3122066c241034d 0x2e43ae858f0a8a))) (q (q (w 0xec15980cd0592 0x1dd4064852910e2 0x15a4062838b075a 0x12dc4dd8af301ba) (w 0x21e425d84590482 0xafc2f38881104e 0x10603f8041001e 0x13a41d6856f0b1d)) (q (w 0x1d644338941015a 0x1b0c363805f12aa 0xb0c05a82d710e2 0x8a4413887900fe) (w 0x55400788810082 0xe441e404195ca 0x2e0402b40418082 0x10202fc00f013a)))))) (q (q (q (q (q (w 0x71a020c4590166 0x33a03fc8710a52 0x118c41e80ad896e 0x40a05ac041110a) (w 0xe5421780c985ee 0x38e0078459019f 0xb0411780251225 0xb645d889b50bfa)) (q (w 0x1b2c35d8a071746 0x2d82012c241054e 0xee443b88330a52 0xbec3ca83430466) (w 0x10842d8809d16ee 0x2760078127119a 0x5c44aa81d50079 0x8cc28c88210d86))) (q (q (w 0x2ddc04182fb0f2a 0x15a01ec241054e 0x15a041ca23159e 0xf8420e862318fa) (w 0xafc01e80830b5a 0x943ae809d03a6 0x1c441d8807106e 0x12dc213813b0e0a)) (q (w 0x10d40aa85bd08b2 0x118c1f380e308c6 0x31201ec0b501c6 0x37416180af075a) (w 0x21f444180cd115a 0x16c4041409d9056 0xd0c28184ff06f6 0x14a443483010306)))) (q (q (q (w 0xa9414f8d1f013a 0x4ec3828071019a 0x16f422c84b7084e 0x118421a88831056) (w 0x21cc071883f08b6 0x10401e8155001a 0x3c067403d816a 0x7ec25180768083)) (q (w 0x20c4038c4330c52 0x10601e84590082 0x17a03bc4590165 0x1c145bb808307c2) (w 0x10d421380730276 0x255436185190f32 0xa9c2de84b70bfa 0x116442c83a30622))) (q (q (w 0x1c401e804100ee 0x1d442d404188b2 0x2a201ec03d0082 0x8dc34b40418602) (w 0x1c605c872c80bf 0x21c203ac897181d 0x1e1c02b8025009e 0x151c6bc842b0232)) (q (w 0x10b44338039110a 0x209c43c803d0002 0x3c42d888102aa 0x239c1e98a42809f) (w 0x32dc26284c9075a 0x55403880dd02aa 0x21e444088270812 0x216c027883d007a))))) (q (q (q (q (w 0x13241e98818809f 0x1cb41f88cb7098a 0x1c6339867b1202 0x1cb426280c10991) (w 0x19e433d88af0d92 0x3c0ee40778ce6 0x27600782b28107 0x2aaa054c00f04d9)) (q (w 0x3c19040af801e 0x2d60078b1c8167 0x1e2205cc00f04f9 0x3c63240c1801e) (w 0xae007802a818b 0x142066c00f0509 0x3c0494051801e 0x33e00789468127))) (q (q (w 0x15a007c00f00f5 0x2c027407b818e 0x1e94251805c8017 0xa9c32086c30a32) (w 0xf4440800b110a 0x13c00c883d01ba 0x13e32188308017 0xffa02ec0711861)) (q (w 0x1b420a89090192 0x1b61ed842b086a 0x20fc1cd80711829 0x55401a840910fa) (w 0x151c020883280e3 0x4ec6bc87050a8a 0x9425b8787084e 0x1c45238835106e)))) (q (q (q (w 0x31142de800d02aa 0x1060368035086a 0x1594020804f10b9 0xf40368435188a) (w 0x1b4187403d8016 0x1594622803d10b2 0x21ca005c00b086a 0x9ca01ec835148e)) (q (w 0x77c05740418052 0x124424a803b1286 0x3482027c5bf0976 0x1dd412983c705ee) (w 0x9fc3d285a302b2 0x209c22c8465009e 0x2c440884d10f2 0x221415384bb0c5a))) (q (q (w 0xecc027406d902a 0x151c0368be51162 0xb0c068800110ce 0x161c6098a31107a) (w 0x18b41538a4703a6 0x21e44138361110a 0x21340aa84bb1102 0x34c684406d8016)) (q (w 0x30c407d80fd151a 0x225c33d8a070eae 0xdcc1b68b170e72 0x3342038c24102aa) (w 0x11b4223844518ea 0x2f4c02a824100e2 0xb0c0d6407189be 0x554455877d10c6)))))))) (q (q (q (q (q (q (q (w 0x34245a840af8482 0x132446c872d018f 0x311c1aa89810a92 0x55405780d901a6) (w 0x219c0388c11015f 0x1dfc03f8bd30002 0x278c43c8827110a 0x22040aa806d10e2)) (q (w 0x17d2000c00b109a 0x364069807f154a 0x20f4385872d0e86 0xa9c52380251462) (w 0x209c03688710002 0x2c426888110f2 0x268c607400182aa 0x3e412b8255098e))) (q (q (w 0x19ec44b85a10e42 0x1c2c38188a50d96 0x11b4223844519a2 0x1b60aa89e309be) (w 0x24a433d8a0701f5 0x167c1eb83d90e5a 0x1b41e48bd9098a 0x20541ab406d82aa)) (q (w 0x326000885b00ff 0x224a071c64905b1 0x1a9418588a519aa 0x1541538c35021a) (w 0x21e4413887101e3 0x154321845f08ce 0x21e42db800b109a 0x20f4000800b109a)))) (q (q (q (w 0x54c62140018192 0x3d622a851e8193 0x2e2083c4650249 0x39c62b410b8916) (w 0x4364b3883e81cf 0x21ca087c187109d 0x1b208ac00d1332 0x2bc036c493068e)) (q (w 0x2038c52900e2 0x16c41a841199332 0x10ec17e83430412 0x46c03888688237) (w 0x15400d803f00d6 0x278c43e80350876 0x2ba038c3a302aa 0x5544f1852917a6))) (q (q (w 0x218c1d589b2815f 0xbf449880d10156 0x1b405740ab8876 0x116424480ab10d2) (w 0x21f41d1815500e2 0x45402a80350232 0x1b6000800b021e 0x1cc0ac8c6900bd)) (q (w 0x9fc15f879502fa 0xa7404e8491035e 0x554376809311b6 0x96403a898c80e3) (w 0x22ac2a2855f0d66 0xa1c0628277035e 0x1c4094861b057e 0x91412085b90c4a))))) (q (q (q (q (w 0x43c02a883f001a 0x20c40aa800b0002 0x4087805500da 0x10ec2ee406d8016) (w 0xa74248874701a2 0x20ec50e86ed0126 0x122c0aa888300aa 0x216444180551076)) (q (w 0x4036800b021e 0x1c6135800080db 0xc5c20a406d80da 0x2ec08d833f04a2) (w 0x10ec00682fd08f6 0x15c1e0863e80eb 0x2494623409384b6 0x2761538a31183e))) (q (q (w 0x3640698b190981 0x94518870b0e5a 0xc8a055c155054e 0x35e40ba87c70ada) (w 0x1ce43a187871642 0x14a42a3863102e6 0x2114421802509be 0x4006800b108e)) (q (w 0x9601a8155054e 0x27634d809d06a9 0x20544cb80570716 0x21ac5188c1301a2) (w 0xa9c0aa83e5006a 0xf9401a809c815f 0x125424982a702aa 0x45668480fc813b)))) (q (q (q (w 0x8cc06c80d3018d 0x27840188787032e 0x14dc12788610e76 0xd415385350a76) (w 0x27604e80aa8063 0xd401280af0062 0x2c0aa843b00ea 0xfa42f98001001a)) (q (w 0x1cc049402580da 0xbfc3cc80b70e0a 0x39428c88c714d2 0x133402b86c30d66) (w 0x5d405e8815132e 0x904294863102e6 0x10ec03a8b8710a2 0x214c40788551082))) (q (q (w 0x3400582a7004a 0x96000806d0be6 0x119409280770229 0x304c153830d1252) (w 0x15c4058403182aa 0x18d43a68d89032e 0x90468d86951286 0x1aec534407789be)) (q (w 0x18ac6bc8d890f0e 0x24e12084650aa6 0xd5403b80bf0c79 0x15c1c580310126) (w 0x34c1618815132e 0x304c2c380d101b2 0xa9c0aa8a31035e 0x216421d807510ca)))))) (q (q (q (q (q (w 0x21bc41188751096 0x4006800b004a 0x4025806d0be6 0xc601e8852804b) (w 0xc441b88070139 0x2c0d1800d0be6 0x40368a47004a 0x117c23380f0807b)) (q (w 0x203c42a88310c86 0x2c0d18031007a 0x942f98001001a 0xc3c42c400180da) (w 0x4012806d0be6 0x3254078400180e2 0x90461a80350d4a 0x190c22f846707a2))) (q (q (w 0x30d43528c950afa 0x15452383d10482 0x9610d88728017 0x213a018c0a51089) (w 0x294420403d814a 0x1b612089388097 0x2172038c0a5108d 0x2c8c00040759552)) (q (w 0x1e5c04880b880ef 0x2942f38cb10916 0x55403b80d1000e 0x1db43ac876f0e52) (w 0x210203bc0010b9e 0x1dc00380a5016a 0x210a03bc0010062 0x1dc01e4093814a)))) (q (q (q (w 0x29442540778002 0x1de03b8001013b 0x37a055c0a50001 0x14bc04984e10022) (w 0x400388151096 0x1dc0558845109e 0x1e9c13180748023 0x104c0a881550922)) (q (w 0x33dc3d0804918c6 0x364069892d0586 0x1dc435d8b33118e 0x8d42e58765114a) (w 0x1260008409012e 0x1de629857508dd 0x400883150091 0xa9414f806c8023))) (q (q (w 0x1261208bb1006a 0x26d40f082c100d9 0x30c40248c9f05a6 0x554503867b0d96) (w 0x1aec1208bb1006a 0x12600085cb0ee2 0x2972057c01f108d 0x42c00e80b1846e)) (q (w 0x2d6039881502b2 0x2ac00080af0091 0x47409b40118022 0x11402684d10222) (w 0x10dc49782e50c4e 0x1c148818d08a2 0x1160088001014a 0x44024c07f10b9))))) (q (q (q (q (w 0x460008045000e 0x2b5c3828069011d 0x6fc33d8a3e808b 0x34fc0b88771044a) (w 0x171436985cb0d9e 0x55400882a70002 0x1dc40a8056809b 0x23e2328c4e80d3)) (q (w 0x10c418186fb0181 0x6600c8a650632 0x4e4461839900f5 0x56c23f8437026e) (w 0x6600c882f00f7 0x33dc4ca859718b9 0x1d9c457824f011a 0xb0c00080350482))) (q (q (w 0x7242b5821e811b 0xc4c036805b117a 0x584069808d0a5a 0xb04161892d01f6) (w 0xd4463800b0bfa 0x1aec15382410da6 0x22943b88a070cf6 0x93c3b687590eca)) (q (w 0x42e58767115e 0x403f80068017 0x44026800b10b2 0x6606880188017) (w 0x34400c807b1069 0x1e0200cc0dd0016 0x24c176852b133a 0x11fc21b8637080e)))) (q (q (q (w 0x400c80a5000e 0x3440058011054e 0x2c02680010096 0x1dc450385fc8017) (w 0x2c00880010b96 0x2e00e80448003 0x46000825d1111 0x213c00cc0e11955)) (q (w 0x16ac16740458002 0x269c1f983450f52 0x1ca45e78cd105fa 0x1dbc35d867b114a) (w 0x173c59187710eca 0xfa42968bd313c6 0x220c0aa887d1056 0x11425d85c50c5a))) (q (q (w 0x92026c0010302 0x10240c0804d18b2 0x1160248001008a 0x2b1a00cc0010031) (w 0x34c42c5404d886e 0x1cc0e185690a1e 0x25dc5468797018a 0x173c3b687590eca)) (q (w 0x21040c6884b0a5a 0x16ac2d884dd009a 0x269c2a2855f0aba 0xbf463587a919fa) (w 0x63400c818109ca 0x40200cc001008a 0x6400940458002 0x1ea452740138002))))))) (q (q (q (q (q (q (w 0x4042818105fa 0x6440dd40138026 0x13613884fc8033 0x17d434d8389183d) (w 0x9241ec8c95051e 0x318c5e787a10012 0x5546188d8f00de 0x19ec35d86cb006a)) (q (w 0x33443b787290ee2 0x42e58765114a 0x33c4244856680b7 0x4c2f980e1004e) (w 0x31ac4d380010b66 0x38403d401385fa 0x1b60008859004f 0x9e000802710a5))) (q (q (w 0x4e00081810025 0x26a046c98509f9 0x7d40264087810e 0x40c081bf03e2) (w 0x26e0098006809b 0x24044578a0901d9 0x26c44040ab8002 0x16c40ed8020815f)) (q (w 0x414085a50b66 0x15c2bd8af2816f 0x179c4dd80c50166 0x157408180b98002) (w 0x179c12e860d17e2 0x118c02a8885109a 0x4009883d08b2 0x26fc04480b8817b)))) (q (q (q (w 0x213412e84b7016e 0x4c41e8055110a 0x172044c0010302 0x213205bc1550812) (w 0x20f404480b7103e 0x2f40aa88790026 0x123c0468202816f 0x2ec06785b50b62)) (q (w 0x170425b82810042 0x8600080790302 0xfc13b83050d71 0x20430e8705057e) (w 0x42d4823f0b5e 0xb641f281f8811b 0x12540468203053a 0x7142c38c130922))) (q (q (w 0x8442683d11326 0x17cc316807916fa 0x2dc06880d50112 0x4c41e84bb017a) (w 0x2bc0aa818110f2 0x86000809b006a 0x22600080851965 0x1ac19a83bd0695)) (q (w 0x2ca035c0010302 0x6fc02681bb0426 0x114000818100d6 0x10a026c5b9008b) (w 0x21402640438002 0x43a010c0010042 0x864059404d80aa 0x15c03e8317153e))))) (q (q (q (q (w 0x5c033825b0dee 0x1c12033c00102b2 0x2c03383bd0086 0x10e0008159002e) (w 0x16e400080850089 0x10e00e8042808b 0x80a033c001039d 0x411d406b8002)) (q (w 0x23600080e080fb 0x5da040c0010101 0x4125409b8002 0x2de000825c815f) (w 0xa02054c0010151 0x414c40b98002 0x2fe00082ac817b 0x2ca004c0010011))) (q (q (w 0x419440b38002 0x31e00081688183 0x5a066c0010199 0x41de40178002) (w 0x34e00080e8819f 0x612028c00100a1 0x404240d98002 0x3760008180810b)) (q (w 0x5ea06fc00102fd 0x448640e18002 0x6000800e81cb 0x290a007c02110b1) (w 0x3a60ca813f126a 0x117c07f829d0155 0x159444040ab915e 0x3b60078409013a)))) (q (q (q (w 0x212c001826b1101 0x4c007883b01da 0x25c026877e8007 0x25e0fe884c801f) (w 0x216a076c0071079 0x34c03c40f18096 0x18c07b407981b2 0x126c34e813f0c76)) (q (w 0x19d413b8abb0b32 0x6540cb88a7115e 0x296436086c30d8a 0x5442c3823305ae) (w 0xdc21e807880c7 0x213203cc02101e2 0x1e60098079000e 0x2cc06282171035))) (q (q (w 0x5c06b804315ea 0x81c1e5815f0956 0x21e401a8063167e 0x1c42d800300aa) (w 0x1024009802101da 0x21c0dc40c580f2 0x17b408481f30176 0xbe41dd80570ace)) (q (w 0x314c27f84fd05c6 0x22e2043c0dd09c2 0x15409f80e90616 0xec41aa40d387a2) (w 0x38c233845f1b2e 0xaa42a78b7d1356 0x290a074c23302a2 0x34c0b580a1039a)))))) (q (q (q (q (q (w 0x1545e980e91546 0x54416082c307a2 0x142461986ea8143 0x5441e8805501a6) (w 0x117c1858cd481a7 0x290c45c8c0908ce 0x347a074c3d100aa 0x1cfc05585150dd6)) (q (w 0x16642ce86cb13f6 0x28ec38587030e0e 0x15400180350822 0x334c5be40ab87a2) (w 0xc340b586350d3a 0x36c06a80ab0616 0x54405080d301d2 0x1540018021006a))) (q (q (w 0x2ca001c2c10586 0x35c57a881b042e 0x81c1e580170086 0x12ac0ad8003167e) (w 0x21c43880c5057e 0x1024003885b10f2 0x3740108079008e 0xe022801301da)) (q (w 0x22a007c007001d 0x4e051809f00c2 0x2e40ac89bb0015 0x1c1406f807c8043) (w 0x33c0354043819e 0x1162108c8701e6 0x21a2023c1131101 0x15600188670526)))) (q (q (q (w 0x26a002c2370009 0x31ba030c6650d06 0x214203cc003016e 0x154432805b00fe) (w 0x24c00380a507d2 0x2d202ac00310ce 0x2746588797011a 0x1db43ac876f0e52)) (q (w 0xa442f3852b0b92 0xc01e8aa70072 0x22f41b382728073 0x2c0c2eb80610ca2) (w 0x6f45e782c11106 0x5546688b9f1622 0x1dc433d86cb09be 0x25dc4528767112e))) (q (q (w 0x1d643b787290eca 0x6341f485c90eda 0x634024852b003e 0x1c02a80350072) (w 0x213405e8884803f 0x8dc0594039803e 0xeac010803d81ae 0x27bc26380498f4a)) (q (w 0x1fe05c80bb1102 0x116c4d780490991 0x21e465b807f11ce 0x213405c80bb1102) (w 0x6cc14480be8093 0x15b40aa869b183e 0xb626f8529005a 0x1c840d98bd7017d))))) (q (q (q (q (w 0x82043c723112e 0x146416c87a5044a 0xf4c016408b9102 0x1c8c35d8897010e) (w 0x21e401a80490e5a 0x3c40aa808b01da 0x14a42b68505087a 0x213444280391102)) (q (w 0xb602a84df003e 0x143c62483930315 0xe2c2b583ad169a 0x55429484df005a) (w 0x2204282843d01e2 0x221405b884d00aa 0x843d2402d803e 0x12429982250466))) (q (q (w 0x25dc394875500fe 0x14a401a802d0e82 0x10f4078815501da 0x15401c88810a0a) (w 0x8600f884d110a 0x25dc3948b110091 0x55401086c10d92 0x220421e852901e2)) (q (w 0x15426f80350a0a 0x3b400f884d110a 0x77c5a940218072 0x33442b680bf1636) (w 0x25dc1448c31179e 0x1d5435d867b114a 0x236454680e30eba 0x1e942a282330772)))) (q (q (q (w 0x137c04680b50022 0x10243bf85e710f2 0x14a45e9815513c6 0x844428055008e) (w 0xb6001801f006a 0x1dfc0168aa710b5 0x7c44280210812 0xb04371401f8006)) (q (w 0x3f401182728043 0x151c586806f1092 0x22bc03883e9013a 0x2c443b8867b0ece) (w 0x137c3b2897702aa 0x14ac2e4876f0e52 0x118c0a480f88047 0x24043b8867b0d96))) (q (q (w 0x1d944bb8767115e 0xb60aa852b0b92 0xd4016802301d9 0x272011c055003e) (w 0x23420382ed0f8e 0x1d9c44b843708fe 0x7c003852b0b92 0x8e011804b00aa)) (q (w 0x1c3a016c0ad1099 0x139c67040398542 0x22bc48088e71732 0xb0c56d4047912a) (w 0x1d4c1d780468093 0x32433d872d098a 0x118c4808bc30576 0x55401c80490d3a))))))))) (q (q (q (q (q (q (w 0x32404a40478dd6 0x12434e80470ce6 0xe60aa86eb0072 0x2bd2023c0231101) (w 0x7405c803d807a 0x236405387a5167e 0x11c29485470c5a 0x21342f984bb08c6)) (q (w 0x7c011802d01da 0x112023c50500aa 0x15c06f82670152 0x3bc06c81170056) (w 0x3c421884a302b6 0x8e011884d008e 0x23c4a183891779 0x2c1c0d5402b88ba))) (q (q (w 0x2c440e8802b098a 0x1b2c26f8021173e 0x25dc3b388af0ee2 0x17243b787290eca) (w 0x255a010c1570a56 0x19432c8653011e 0x9241ec8c950042 0x2e7c58a8bcf0012)) (q (w 0x137c0aa8b111862 0x1dc433d86cb0066 0x1d944bb8767115e 0x2f4c2e4876f0e52) (w 0xd403680218a56 0x178458484688057 0xaa424d88bd0bfe 0x1162a38b2100c2)))) (q (q (q (w 0xa4022807b10a9 0x2c34607824d0ada 0x225c26f802b0a8e 0x1d944bb8767115e) (w 0x1724046876d0eb2 0xd4010852b0066 0x7c295803301da 0x30da010c02300aa)) (q (w 0x104438188af05ce 0xf4426f830d04de 0x23400a402988c6 0x218c0728948802b) (w 0x154c0e883b50e46 0x6c44a1808f0d06 0xb0c0aa82a90712 0x12541d789c68057))) (q (q (w 0x1c0417984528067 0x1bac11686d10d86 0x41c4a186e50aaa 0xae16181550056) (w 0x394009837109e9 0x1c8c4318663112e 0x154c0e883b50e5a 0x250c047865d0d06)) (q (w 0xb241c48aa30362 0x11616181550552 0x12f400981e909e9 0x258c44b866105e6) (w 0x1b0436186c70e02 0x1554375822d0da2 0x23c4a186e50cbe 0x23dc16184df08ca))))) (q (q (q (q (w 0x1baa009c1550066 0x4944a1855511ca 0xcc01580450026 0x55426f88f70586) (w 0x35c05880b28027 0x1e9459f8159003a 0x304c2c388150026 0xd400a885b02aa)) (q (w 0x8443c801f00aa 0x343a00ac3e90046 0x23dc0228029024a 0x36c2c38c1309be) (w 0x12540aa82d501aa 0xa61e884631326 0x400b801d0079 0xa43d28b3f02b2))) (q (q (w 0xb544c980d10922 0x21e401a815508c6 0x8c00a80ed07a2 0xae0108055003e) (w 0xf2019c0a100c5 0x1e9459f83cb002e 0xcc01ec15b0956 0xac42d88810a52)) (q (w 0x7c01a801501da 0x8c010887900aa 0x7e06b80b2802b 0x86039801d0122) (w 0x151c0f682c1017d 0x14bc54687d90a32 0x843cb8049013a 0x5540528007102a)))) (q (q (q (w 0x1dc4365876d0eb2 0xc04980710b96 0x6a011c0150062 0x27400dc0bb02da) (w 0x30c23f86a3132e 0x8c0258437011a 0x16c4374023800e 0xfa40528025004e)) (q (w 0xa3c2f24025800e 0x241ec8cc919b6 0x3f45e7893710be 0x19ec35d81551862) (w 0x263b288a50ee2 0xbc40a80210f31 0x1c01a807510aa 0x1a8c09b801a804f))) (q (q (w 0x10dc04680c308fe 0x2403680270037 0x172c1f48035004a 0x1e0118015000e) (w 0x33c03381a900d5 0x8e003802c8013 0x3ac29085b30011 0x91a004c31918b6)) (q (w 0x70430680b31376 0x2dc00485750aee 0x5443888850bce 0x1c8a004c007109a) (w 0x2362012ccb7112a 0x9e23185470072 0x8404c80cf0001 0x26bc48880268057)))))) (q (q (q (q (q (w 0x24231802b0f4a 0x21c44338879006a 0x220400a83e7109a 0x260018023000e) (w 0x21c4004803701e1 0x26003884d002a 0x33c44f7876b0e41 0x10541b282f7009e)) (q (w 0xafc161807700d2 0x18b42c38c1311ee 0x12ec2df8879110a 0x8e046888102aa) (w 0xec041856300d1 0x4b409981050262 0x1e4008848b18d2 0x1e9401185e7016e))) (q (q (w 0x12ec40a808d0042 0x1c43880350012 0x32a008c003002a 0x2df402781f9038a) (w 0x1254440862d004a 0x118c2c38c131326 0xf9c007877f07a2 0xd425d81550022)) (q (w 0x54438886710f2 0xc00380090812 0x4400d885a8023 0x1d6a00dc0071102) (w 0x14fc4578895051e 0x1b0c49288a5187a 0x861e882d70d82 0x56c05980a901cd)))) (q (q (q (w 0x15dc0ce80f48047 0x1b743f340278b7e 0x2a8c60488b9007e 0x8c0ef80d1019e) (w 0xafc03b80270166 0x21e401e82330042 0x3c440854710e2 0x102400a801b07ce)) (q (w 0x216c25588670012 0x2600180070022 0x216c00481510079 0x132003c0070022) (w 0x66c00240098112 0x38406f80830e0a 0x20a002c0af0102 0x6ec0df819b03e2))) (q (q (w 0x2bc002807d034a 0x16042800d018e 0x2642007c2370105 0x434008c007010a) (w 0x14200ac007010a 0x422c801d0162 0x160ac8073000a 0x1f1c278806f0081)) (q (w 0x19cc33d88970e5a 0x1e5400280d11862 0x9ec4f185870026 0x224418882f02aa) (w 0x137c294854712fe 0x20d441d88371066 0x21401a800d0022 0x460018015000e))))) (q (q (q (q (w 0x3a004c0070012 0x74005810501ae 0x1cc00080cd002e 0x1e8c24880d102b2) (w 0xf4401489931486 0x21bc43a80891096 0x55401a800d10ca 0x1c008800908c6)) (q (w 0x224003400b8006 0x30401f8042801f 0x1884551829d02d6 0x1c042803511ee) (w 0xf440aa8a4316fa 0x4e008800908c6 0x402f801d003d 0x1e6c05d805302b2))) (q (q (w 0x290c068801300b2 0x554430884307a2 0xc004801108c6 0x14068805c8003) (w 0x1c01a81550f2e 0x42a3852911b2 0x24231800b001e 0x278c6bf40138022)) (q (w 0xf4413d8bd31486 0x118c01a85290026 0x3c00080250a8e 0x44004800b02aa) (w 0x1a6c55180208027 0x9ec24a858703f2 0x4c53e80971326 0xd400385c5001a)))) (q (q (q (w 0x151c2318b7d07d2 0x5540078001004a 0x4e00880090016 0x27cc11f80d1018d) (w 0x2bb41e8877b192a 0x151c29d884705ba 0x171400780010026 0x442318007010a)) (q (w 0x2162000c00b0012 0x2142005c08512fe 0x1eb2001c00312fe 0x238c3818065112e) (w 0x334c66a86531126 0xa3a007c46708be 0x62009c24d11fa 0x283c15e898902e2))) (q (q (w 0x140688013001e 0x2f4c019879900e6 0x2154420852907a2 0xc2a3897f10a6) (w 0xd4042800d0112 0x1c000800b0022 0x12 0x0)) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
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
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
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
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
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
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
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
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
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
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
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
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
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
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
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
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2816 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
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
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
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
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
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
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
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
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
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
  have u63 := (R u127 Z3211 127)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2714592 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4046 u120 120),(R u1 Z3 1),(R u1 Z3 1)⟩,Z1128,(R Z2166 u122 122),Z3198⟩,⟨⟨(R u78 Z290 78),(R Z4162 u120 120),(R u78 Z290 78),(R u78 Z290 78)⟩,(R (R (R Z1441 u76 76) u91 91) u96 96),Z2369,Z3449⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),(R u100 Z1754 100),(R Z2592 u122 122),Z3716⟩,⟨Z924,(R u101 Z1937 101),Z2863,Z3876⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4094,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 Z1171 85),Z2218,(R u127 Z3262 127)⟩,⟨Z378,(R u32 Z1504 32),Z2413,Z3545⟩,⟨(R u78 Z716 78),Z1809,(R Z2643 u116 116),Z3758⟩,⟨Z981,(R u101 Z1996 101),(R (R (R u57 Z2929 57) u58 58) u59 59),Z3913⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4124,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u57 (R u27 Z1239 27) 57),Z2276,Z3331⟩,⟨(R u65 Z437 65),(R u32 (R u27 Z1554 27) 32),Z2444,Z3614⟩,⟨(R u79 Z770 79),(R (R u100 Z1869 100) u116 116),(R u101 (R u85 Z2745 85) 101),Z3791⟩,⟨(R u21 Z1044 21),(R u100 Z2044 100),(R u127 (R u121 Z3037 121) 127),Z4000⟩⟩,⟨⟨⟨(R u12 Z146 12),Z4142,(R u12 Z146 12),(R u12 Z146 12)⟩,(R (R Z1314 u28 28) u58 58),Z2340,Z3395⟩,⟨(R Z484 u14 14),(R u37 (R u1 Z1677 1) 37),(R u121 Z2516 121),Z3661⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 Z1898 101),Z2798,Z3835⟩,⟨(R u21 Z1077 21),(R u121 Z2102 121),(R u57 Z3111 57),(R Z4026 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4082,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u21 Z1133 21),Z2170,(R Z3206 u122 122)⟩,⟨Z307,(R u21 Z1452 21),(R u78 Z2373 78),Z3496⟩,⟨(R u78 Z651 78),Z1765,Z2604,Z3722⟩,⟨Z929,Z1957,Z2878,Z3881⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4098,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u32 Z1191 32),Z2222,(R u127 Z3296 127)⟩,⟨Z395,(R u32 Z1515 32),(R u79 Z2417 79),Z3566⟩,⟨(R u78 Z720 78),(R u100 Z1845 100),Z2648,Z3762⟩,⟨Z1017,Z2009,(R u121 Z2938 121),(R Z3981 u20 20)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4128,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u57 (R u27 Z1251 27) 57),(R u37 Z2287 37),Z3339⟩,⟨(R u65 Z446 65),(R u32 Z1608 32),(R (R Z2461 u44 44) u64 64),Z3618⟩,⟨(R u79 Z774 79),(R u37 Z1876 37),Z2765,Z3816⟩,⟨(R u21 Z1057 21),Z2052,(R (R (R (R Z3074 u28 28) u58 58) u59 59) u64 64),Z4008⟩⟩,⟨⟨⟨(R u100 Z174 100),Z4146,(R u100 Z174 100),(R u100 Z174 100)⟩,Z1328,(R Z2351 u14 14),Z3408⟩,⟨(R u78 Z502 78),(R u101 (R u65 Z1703 65) 101),Z2554,Z3668⟩,⟨(R u85 (R u65 Z862 65) 85),(R u37 Z1907 37),Z2806,Z3860⟩,⟨(R u21 Z1082 21),Z2117,(R u121 Z3137 121),(R (R Z4030 u20 20) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4086,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u21 Z1144 21),(R (R (R Z2194 u11 11) u44 44) u59 59),(R u127 Z3239 127)⟩,⟨(R u79 Z334 79),(R u85 Z1475 85),Z2382,Z3505⟩,⟨(R u78 Z699 78),(R Z1788 u36 36),(R Z2616 u59 59),Z3746⟩,⟨Z936,(R u37 Z1961 37),(R Z2884 u64 64),Z3904⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4115,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1198,(R u100 Z2254 100),Z3318⟩,⟨Z403,Z1533,(R u127 (R u79 Z2424 79) 127),Z3572⟩,⟨(R u79 Z753 79),(R u100 Z1853 100),(R (R Z2672 u20 20) u36 36),Z3776⟩,⟨Z1029,Z2021,(R u121 Z2942 121),Z3989⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4133,(R u65 Z117 65),(R u65 Z117 65)⟩,(R Z1282 u91 91),(R u101 Z2310 101),Z3352⟩,⟨Z459,(R (R u32 (R Z1628 u28 28) 32) u64 64),Z2482,Z3635⟩,⟨(R u32 (R u12 Z794 12) 32),(R u37 Z1882 37),Z2769,Z3823⟩,⟨(R u85 Z1064 85),(R u57 Z2067 57),Z3085,Z4013⟩⟩,⟨⟨⟨(R u100 Z183 100),Z4151,(R u100 Z183 100),(R u100 Z183 100)⟩,(R Z1339 u122 122),Z2358,Z3432⟩,⟨(R u79 Z551 79),Z1732,(R Z2563 u58 58),Z3694⟩,⟨Z883,(R u37 Z1912 37),(R Z2830 u63 63),Z3864⟩,⟨(R u85 Z1104 85),(R (R Z2140 u44 44) u58 58),(R u121 Z3150 121),Z4037⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4090,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1159 85),Z2201,(R u127 Z3258 127)⟩,⟨Z353,(R u85 Z1490 85),(R (R Z2408 u15 15) u63 63),Z3521⟩,⟨(R u78 Z705 78),(R u100 Z1799 100),Z2639,Z3754⟩,⟨(R Z959 u20 20),(R u101 Z1985 101),(R u57 Z2925 57),Z3909⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4119,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1220,Z2261,Z3323⟩,⟨(R u1 Z414 1),(R u78 Z1545 78),(R u127 (R u79 Z2428 79) 127),Z3578⟩,⟨(R u79 Z764 79),(R (R u100 Z1865 100) u116 116),(R u37 (R u21 Z2719 21) 37),Z3783⟩,⟨(R Z1038 u116 116),Z2031,(R u127 (R u121 Z3026 121) 127),Z3996⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4137 u120 120),(R u65 Z129 65),(R u65 Z129 65)⟩,Z1305,Z2329,Z3359⟩,⟨(R u12 Z473 12),(R (R u32 (R Z1632 u28 28) 32) u64 64),Z2486,Z3645⟩,⟨(R u79 (R u78 Z805 78) 79),(R u101 Z1890 101),Z2777,Z3829⟩,⟨(R u85 Z1069 85),(R u57 Z2080 57),(R Z3101 u122 122),(R Z4021 u20 20)⟩⟩,⟨⟨⟨(R u78 Z284 78),Z4156,(R u78 Z284 78),(R u78 Z284 78)⟩,(R (R (R u27 (R Z1365 u11 11) 27) u28 28) u59 59),(R u78 Z2365 78),Z3437⟩,⟨(R (R (R u12 (R Z588 u11 11) 12) u28 28) u44 44),(R u100 Z1750 100),Z2586,Z3710⟩,⟨(R Z906 u20 20),(R u101 Z1933 101),Z2851,Z3871⟩,⟨(R u85 Z1109 85),Z2152,(R (R Z3179 u58 58) u64 64),Z4042⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4047,(R u1 Z5 1),(R u1 Z5 1)⟩,Z1129,(R Z2167 u122 122),Z3199⟩,⟨⟨(R u78 Z291 78),(R Z4163 u120 120),(R u78 Z291 78),(R u78 Z291 78)⟩,(R (R (R Z1443 u76 76) u91 91) u96 96),(R u78 Z2370 78),Z3488⟩,⟨(R u79 (R u78 Z645 78) 79),Z1757,(R (R Z2593 u116 116) u122 122),Z3718⟩,⟨Z925,(R u101 Z1938 101),Z2869,Z3877⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4095 u120 120),(R u1 Z39 1),(R u1 Z39 1)⟩,Z1180,Z2219,(R u127 Z3263 127)⟩,⟨Z379,Z1507,(R u127 Z2414 127),Z3546⟩,⟨(R u78 Z717 78),Z1810,(R Z2644 u116 116),Z3759⟩,⟨(R Z983 u91 91),(R u101 Z1997 101),(R u121 Z2935 121),(R Z3914 u120 120)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4125,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u57 Z1242 57),(R u37 Z2278 37),Z3333⟩,⟨(R u65 Z440 65),(R u32 (R u27 Z1558 27) 32),(R (R Z2456 u44 44) u64 64),Z3615⟩,⟨(R u79 Z771 79),(R (R u100 Z1870 100) u116 116),(R u101 (R u85 Z2746 85) 101),Z3792⟩,⟨(R u21 Z1046 21),Z2046,(R u121 Z3039 121),Z4002⟩⟩,⟨⟨⟨(R u12 Z152 12),Z4143,(R u12 Z152 12),(R u12 Z152 12)⟩,Z1317,Z2341,Z3399⟩,⟨(R u78 Z491 78),(R u37 (R u1 Z1678 1) 37),Z2537,Z3663⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 (R Z1904 u69 69) 101),Z2799,Z3854⟩,⟨(R u21 Z1078 21),(R u121 Z2106 121),(R u57 Z3112 57),(R Z4027 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4083,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 Z1140 21),Z2181,(R Z3207 u122 122)⟩,⟨(R (R Z326 u5 5) u15 15),(R u21 Z1456 21),(R u78 Z2374 78),Z3498⟩,⟨(R u78 Z654 78),Z1782,Z2610,Z3724⟩,⟨Z930,Z1958,(R Z2880 u64 64),Z3899⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4099,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1192,Z2250,Z3302⟩,⟨Z400,Z1518,(R u127 (R u79 Z2418 79) 127),Z3568⟩,⟨(R u78 Z721 78),(R u100 Z1846 100),Z2649,Z3763⟩,⟨Z1020,Z2011,(R u121 Z2939 121),(R Z3982 u20 20)⟩⟩,⟨⟨⟨(R Z113 u11 11),(R Z4129 u120 120),(R Z113 u11 11),(R Z113 u11 11)⟩,(R u121 Z1268 121),(R u37 Z2290 37),Z3341⟩,⟨(R u65 Z449 65),(R u32 Z1609 32),Z2462,Z3619⟩,⟨(R u79 Z775 79),(R u37 Z1878 37),Z2766,Z3817⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u100 Z2055 100),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),(R Z4010 u120 120)⟩⟩,⟨⟨⟨(R u100 Z177 100),Z4148,(R u100 Z177 100),(R u100 Z177 100)⟩,(R Z1336 u122 122),(R Z2353 u14 14),Z3415⟩,⟨(R u78 Z503 78),(R u101 (R u65 Z1704 65) 101),Z2557,Z3670⟩,⟨(R u85 (R u65 Z868 65) 85),(R u37 Z1908 37),Z2812,Z3861⟩,⟨(R u21 Z1083 21),Z2126,(R u121 Z3138 121),(R Z4031 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4087,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 Z1156 85),(R (R (R Z2195 u11 11) u44 44) u59 59),(R u127 Z3242 127)⟩,⟨(R u79 Z335 79),(R u85 Z1478 85),Z2383,Z3506⟩,⟨(R u78 Z702 78),(R u100 Z1796 100),(R Z2618 u59 59),Z3749⟩,⟨(R u27 Z953 27),(R u37 Z1969 37),(R Z2885 u64 64),Z3905⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4116,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u32 Z1202 32),Z2255,Z3319⟩,⟨Z404,(R u78 Z1536 78),(R u127 Z2425 127),Z3574⟩,⟨(R u79 Z754 79),(R u100 Z1857 100),Z2700,Z3778⟩,⟨Z1032,Z2025,(R u121 Z2943 121),Z3991⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4134,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1288,(R u101 Z2311 101),Z3353⟩,⟨(R u12 Z462 12),(R (R u32 (R Z1629 u28 28) 32) u64 64),Z2483,Z3639⟩,⟨(R u12 Z795 12),(R u37 Z1885 37),Z2770,Z3825⟩,⟨(R u85 Z1065 85),(R u57 Z2070 57),Z3097,Z4014⟩⟩,⟨⟨⟨(R u100 Z186 100),Z4152,(R u100 Z186 100),(R u100 Z186 100)⟩,(R Z1340 u122 122),(R u78 Z2359 78),Z3433⟩,⟨(R u79 Z556 79),(R Z1734 u36 36),(R Z2565 u58 58),Z3696⟩,⟨Z901,(R u37 Z1913 37),(R Z2832 u63 63),Z3866⟩,⟨(R u85 Z1106 85),(R (R Z2141 u44 44) u58 58),Z3158,Z4039⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4091,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u85 Z1166 85),Z2209,(R u127 Z3259 127)⟩,⟨Z372,Z1496,Z2409,Z3522⟩,⟨(R u78 Z706 78),(R u100 Z1800 100),Z2640,Z3755⟩,⟨Z968,(R u101 Z1986 101),(R u57 Z2926 57),Z3910⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4120 u120 120),(R u65 Z71 65),(R u65 Z71 65)⟩,(R (R Z1230 u96 96) u120 120),(R u100 Z2263 100),Z3325⟩,⟨(R u1 Z415 1),(R u78 Z1546 78),Z2435,Z3579⟩,⟨(R u79 Z767 79),(R u100 Z1866 100),(R u37 (R u21 Z2720 21) 37),Z3784⟩,⟨(R Z1039 u116 116),(R Z2033 u36 36),(R u121 Z3027 121),Z3997⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4138,(R u65 Z130 65),(R u65 Z130 65)⟩,(R (R Z1310 u28 28) u58 58),Z2330,Z3378⟩,⟨(R u12 Z474 12),Z1659,Z2487,Z3647⟩,⟨(R u79 (R u78 Z807 78) 79),(R u101 Z1891 101),Z2778,Z3830⟩,⟨(R u85 Z1073 85),(R u121 Z2093 121),(R (R Z3102 u116 116) u122 122),(R Z4023 u20 20)⟩⟩,⟨⟨⟨Z285,Z4157,Z285,Z285⟩,(R (R (R u27 (R Z1366 u11 11) 27) u28 28) u59 59),Z2366,Z3439⟩,⟨(R (R (R u12 (R Z589 u11 11) 12) u28 28) u44 44),(R u100 Z1751 100),(R (R Z2588 u116 116) u122 122),Z3712⟩,⟨Z920,(R u101 Z1934 101),(R u127 Z2852 127),Z3873⟩,⟨(R u85 Z1110 85),Z2156,(R (R Z3180 u58 58) u64 64),Z4043⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4048,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u21 Z1130 21),(R Z2168 u122 122),Z3204⟩,⟨⟨(R u78 Z293 78),Z4165,(R u78 Z293 78),(R u78 Z293 78)⟩,(R (R (R Z1445 u76 76) u91 91) u96 96),(R u78 Z2371 78),Z3491⟩,⟨(R u79 (R u78 Z647 78) 79),Z1758,Z2594,Z3719⟩,⟨Z926,(R u101 Z1939 101),Z2871,Z3878⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4096 u120 120),(R u1 Z43 1),(R u1 Z43 1)⟩,Z1182,Z2220,(R u127 Z3291 127)⟩,⟨Z383,(R u32 Z1511 32),(R u79 Z2415 79),Z3563⟩,⟨(R u78 Z718 78),Z1811,(R Z2645 u116 116),Z3760⟩,⟨(R Z988 u91 91),(R u101 Z1998 101),(R u121 Z2936 121),Z3915⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4126,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u57 Z1245 57),(R u37 Z2281 37),Z3335⟩,⟨(R u65 Z441 65),(R u127 (R u79 Z1595 79) 127),(R (R Z2458 u44 44) u64 64),Z3616⟩,⟨(R u79 Z772 79),(R u37 Z1873 37),Z2753,Z3794⟩,⟨(R u21 Z1048 21),(R u100 Z2048 100),Z3052,Z4004⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R Z4144 u120 120),(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,Z1322,Z2343,Z3401⟩,⟨(R u78 Z492 78),(R u101 (R u65 Z1692 65) 101),Z2541,Z3665⟩,⟨(R u21 (R u1 Z847 1) 21),Z1905,(R Z2802 u120 120),Z3858⟩,⟨(R u21 Z1080 21),(R u121 Z2109 121),(R Z3129 u63 63),(R Z4028 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4084,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u21 Z1142 21),(R (R Z2191 u44 44) u59 59),(R Z3209 u122 122)⟩,⟨(R u79 Z331 79),(R u21 Z1461 21),(R u78 Z2375 78),Z3500⟩,⟨(R u79 Z657 79),Z1785,Z2613,Z3742⟩,⟨Z932,(R u37 Z1959 37),(R Z2881 u64 64),(R Z3900 u20 20)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4100,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u32 Z1196 32),(R u100 Z2251 100),(R (R Z3316 u96 96) u120 120)⟩,⟨Z401,(R Z1525 u14 14),(R u127 Z2420 127),Z3569⟩,⟨(R u78 Z722 78),(R u100 Z1848 100),Z2652,Z3764⟩,⟨Z1023,Z2019,(R u121 Z2940 121),Z3983⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4130,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u121 Z1271 121),(R u101 Z2304 101),Z3345⟩,⟨(R u65 Z450 65),(R u32 Z1614 32),Z2473,Z3620⟩,⟨(R u79 Z776 79),(R u37 Z1879 37),Z2767,Z3820⟩,⟨(R u85 Z1060 85),(R Z2061 u120 120),(R (R (R (R Z3076 u28 28) u44 44) u58 58) u59 59),Z4011⟩⟩,⟨⟨⟨Z179,Z4149,Z179,Z179⟩,(R Z1337 u122 122),(R Z2354 u14 14),Z3417⟩,⟨(R u78 Z504 78),Z1712,Z2560,Z3689⟩,⟨(R u85 (R u65 Z873 65) 85),(R u37 Z1910 37),Z2813,Z3862⟩,⟨(R u21 Z1085 21),Z2135,(R u127 (R u121 Z3143 121) 127),(R Z4032 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4088,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1157 85),(R (R Z2196 u11 11) u59 59),(R u127 Z3245 127)⟩,⟨(R u79 Z343 79),(R u85 Z1481 85),Z2387,Z3517⟩,⟨(R u78 Z703 78),(R u100 Z1797 100),(R Z2620 u59 59),Z3750⟩,⟨(R u27 Z954 27),(R u37 Z1970 37),(R u57 Z2923 57),Z3907⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4117,(R u65 Z68 65),(R u65 Z68 65)⟩,(R Z1205 u20 20),(R u100 Z2257 100),Z3321⟩,⟨Z405,(R u78 Z1543 78),(R u79 Z2426 79),Z3575⟩,⟨(R u79 Z756 79),(R u100 Z1859 100),(R u37 (R u21 Z2710 21) 37),Z3780⟩,⟨Z1036,Z2026,(R u121 Z2944 121),Z3992⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4135,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1294,(R u101 Z2316 101),Z3355⟩,⟨(R u12 Z463 12),(R (R u32 Z1630 32) u64 64),Z2484,Z3641⟩,⟨(R u32 (R u12 Z796 12) 32),(R u37 (R Z1888 u5 5) 37),Z2771,Z3826⟩,⟨(R u85 Z1066 85),(R u57 Z2074 57),(R (R Z3099 u116 116) u122 122),(R Z4017 u20 20)⟩⟩,⟨⟨⟨(R Z188 u76 76),(R Z4154 u120 120),(R Z188 u76 76),(R Z188 u76 76)⟩,(R (R (R u27 Z1363 27) u28 28) u59 59),Z2361,Z3434⟩,⟨(R (R Z562 u76 76) u91 91),(R Z1735 u36 36),(R Z2566 u58 58),Z3707⟩,⟨Z903,(R u37 Z1914 37),(R u127 Z2849 127),Z3868⟩,⟨(R u85 Z1107 85),(R (R Z2143 u44 44) u58 58),Z3167,Z4040⟩⟩⟩,⟨⟨⟨⟨Z35,Z4092,Z35,Z35⟩,(R u85 Z1168 85),Z2211,(R u127 Z3260 127)⟩,⟨Z374,Z1500,(R u127 Z2411 127),Z3524⟩,⟨(R u78 Z709 78),(R u100 Z1801 100),(R Z2641 u116 116),Z3756⟩,⟨Z969,(R u101 Z1987 101),(R u57 Z2927 57),Z3911⟩⟩,⟨⟨⟨Z87,Z4121,Z87,Z87⟩,(R (R Z1232 u96 96) u120 120),(R u100 Z2266 100),Z3327⟩,⟨(R Z429 u11 11),(R Z1548 u96 96),Z2437,Z3602⟩,⟨(R u79 Z768 79),(R (R u100 Z1867 100) u116 116),(R u101 (R u85 Z2736 85) 101),Z3786⟩,⟨(R Z1040 u116 116),(R Z2034 u36 36),(R u121 Z3028 121),Z3998⟩⟩,⟨⟨⟨Z139,Z4139,Z139,Z139⟩,(R (R Z1311 u28 28) u58 58),Z2332,Z3388⟩,⟨(R u12 Z475 12),(R u37 (R u1 Z1666 1) 37),Z2488,Z3649⟩,⟨(R u79 Z812 79),(R u101 Z1894 101),Z2796,Z3832⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u121 Z2096 121),(R (R Z3104 u116 116) u122 122),(R Z4024 u20 20)⟩⟩,⟨⟨⟨(R u78 Z287 78),Z4158,(R u78 Z287 78),(R u78 Z287 78)⟩,(R (R u27 (R Z1367 u11 11) 27) u59 59),Z2367,Z3441⟩,⟨(R (R (R u12 (R Z590 u11 11) 12) u28 28) u44 44),(R u100 Z1752 100),(R (R Z2589 u116 116) u122 122),Z3713⟩,⟨Z922,(R u101 Z1935 101),(R Z2855 u120 120),Z3874⟩,⟨(R u85 Z1111 85),Z2161,(R (R Z3181 u58 58) u64 64),Z4044⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4081,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u21 Z1131 21),(R Z2169 u122 122),(R Z3205 u122 122)⟩,⟨(R Z296 u69 69),(R u21 Z1449 21),Z2372,Z3495⟩,⟨(R u79 (R u78 Z648 78) 79),Z1763,Z2601,Z3721⟩,⟨Z927,(R u101 Z1941 101),Z2875,Z3879⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4097,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u32 Z1190 32),Z2221,(R u127 Z3293 127)⟩,⟨Z392,(R u32 Z1513 32),(R u127 Z2416 127),Z3564⟩,⟨(R u78 Z719 78),Z1817,Z2646,Z3761⟩,⟨Z1016,(R u101 Z2000 101),(R u121 Z2937 121),Z3916⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4127,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u57 (R u27 Z1248 27) 57),(R u37 Z2284 37),Z3337⟩,⟨(R u65 Z443 65),(R u127 (R u79 Z1599 79) 127),(R (R Z2460 u44 44) u64 64),Z3617⟩,⟨(R u79 Z773 79),(R u37 Z1875 37),Z2764,Z3810⟩,⟨(R u21 Z1052 21),(R u100 Z2050 100),(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64),Z4007⟩⟩,⟨⟨⟨Z173,Z4145,Z173,Z173⟩,Z1326,Z2346,Z3403⟩,⟨Z495,(R u101 (R u65 Z1698 65) 101),Z2553,Z3666⟩,⟨(R u21 (R u1 Z849 1) 21),(R u37 Z1906 37),(R Z2803 u120 120),Z3859⟩,⟨(R u21 Z1081 21),Z2112,(R u127 (R u121 Z3132 121) 127),(R Z4029 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4085,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u21 Z1143 21),(R (R (R Z2193 u11 11) u44 44) u59 59),(R Z3210 u122 122)⟩,⟨Z333,(R u21 Z1462 21),Z2376,Z3501⟩,⟨(R u78 Z698 78),(R Z1787 u36 36),(R Z2615 u59 59),Z3745⟩,⟨Z934,(R u37 Z1960 37),(R Z2883 u64 64),Z3901⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4114,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u32 Z1197 32),Z2252,Z3317⟩,⟨Z402,(R u78 Z1532 78),(R u79 Z2421 79),Z3570⟩,⟨(R u78 Z723 78),(R u100 Z1849 100),Z2658,Z3775⟩,⟨Z1026,Z2020,(R u121 Z2941 121),Z3984⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4131,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u121 Z1280 121),(R u101 Z2307 101),Z3351⟩,⟨Z455,(R u32 Z1620 32),Z2475,Z3632⟩,⟨Z777,(R u37 Z1880 37),Z2768,Z3822⟩,⟨(R u85 Z1061 85),Z2064,(R (R (R (R Z3078 u28 28) u44 44) u58 58) u64 64),Z4012⟩⟩,⟨⟨⟨(R u100 Z180 100),(R Z4150 u120 120),(R u100 Z180 100),(R u100 Z180 100)⟩,(R Z1338 u122 122),Z2356,Z3420⟩,⟨Z505,Z1729,(R Z2562 u58 58),Z3690⟩,⟨(R u85 (R u65 Z875 65) 85),(R u37 Z1911 37),Z2816,Z3863⟩,⟨(R u85 Z1103 85),(R (R Z2138 u44 44) u58 58),(R u127 (R u121 Z3144 121) 127),Z4036⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4089,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u85 Z1158 85),Z2200,(R u127 Z3246 127)⟩,⟨(R u79 Z346 79),(R u85 Z1482 85),(R (R Z2406 u15 15) u63 63),Z3519⟩,⟨(R u78 Z704 78),(R u100 Z1798 100),Z2636,Z3752⟩,⟨(R u27 Z956 27),(R u37 Z1972 37),(R u57 Z2924 57),Z3908⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4118,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1214,(R u100 Z2260 100),Z3322⟩,⟨Z406,Z1544,(R u127 (R u79 Z2427 79) 127),Z3577⟩,⟨(R u79 Z762 79),(R u100 Z1862 100),(R u37 (R u21 Z2716 21) 37),Z3782⟩,⟨(R Z1037 u116 116),Z2027,(R (R u121 Z2945 121) u122 122),Z3995⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4136,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1296,Z2325,Z3357⟩,⟨Z469,(R (R u32 (R Z1631 u28 28) 32) u64 64),Z2485,Z3644⟩,⟨(R u32 Z797 32),(R u101 Z1889 101),Z2776,Z3827⟩,⟨(R u85 Z1068 85),(R u57 Z2076 57),(R (R Z3100 u116 116) u122 122),(R Z4020 u20 20)⟩⟩,⟨⟨⟨(R (R Z272 u5 5) u14 14),(R Z4155 u120 120),(R (R Z272 u5 5) u14 14),(R (R Z272 u5 5) u14 14)⟩,(R (R (R u27 (R Z1364 u11 11) 27) u28 28) u59 59),(R u78 Z2362 78),Z3436⟩,⟨(R (R u12 (R Z586 u11 11) 12) u28 28),(R u100 Z1749 100),(R Z2567 u58 58),Z3708⟩,⟨(R Z904 u20 20),(R u101 Z1932 101),(R u127 Z2850 127),Z3870⟩,⟨(R u85 Z1108 85),Z2148,Z3178,Z4041⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4093,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 Z1170 85),Z2217,(R u127 Z3261 127)⟩,⟨Z377,(R u32 Z1501 32),(R u79 Z2412 79),Z3525⟩,⟨(R u78 Z714 78),Z1808,(R Z2642 u116 116),Z3757⟩,⟨Z972,(R u101 Z1995 101),(R u57 Z2928 57),Z3912⟩⟩,⟨⟨⟨Z88,Z4122,Z88,Z88⟩,Z1235,(R Z2272 u76 76),Z3328⟩,⟨(R u65 Z434 65),Z1553,Z2439,Z3613⟩,⟨(R u79 Z769 79),(R (R u100 Z1868 100) u116 116),(R u101 (R u85 Z2742 85) 101),Z3789⟩,⟨(R Z1041 u116 116),(R u100 Z2042 100),(R u127 (R u121 Z3036 121) 127),Z3999⟩⟩,⟨⟨⟨Z141,Z4141,Z141,Z141⟩,(R (R Z1312 u28 28) u58 58),Z2335,Z3390⟩,⟨Z479,(R u37 (R u1 Z1672 1) 37),(R u57 Z2490 57),Z3651⟩,⟨(R u78 Z818 78),(R u101 Z1895 101),Z2797,Z3833⟩,⟨Z1076,(R u121 Z2100 121),Z3105,(R Z4025 u20 20)⟩⟩,⟨⟨⟨(R u78 Z288 78),Z4159,(R u78 Z288 78),(R u78 Z288 78)⟩,Z1435,(R u78 Z2368 78),Z3447⟩,⟨(R (R (R u12 Z591 12) u28 28) u44 44),(R u100 Z1753 100),(R (R Z2591 u116 116) u122 122),Z3715⟩,⟨Z923,(R u101 Z1936 101),Z2862,Z3875⟩,⟨(R u85 Z1112 85),(R Z2164 u122 122),(R (R Z3184 u58 58) u64 64),Z4045⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
