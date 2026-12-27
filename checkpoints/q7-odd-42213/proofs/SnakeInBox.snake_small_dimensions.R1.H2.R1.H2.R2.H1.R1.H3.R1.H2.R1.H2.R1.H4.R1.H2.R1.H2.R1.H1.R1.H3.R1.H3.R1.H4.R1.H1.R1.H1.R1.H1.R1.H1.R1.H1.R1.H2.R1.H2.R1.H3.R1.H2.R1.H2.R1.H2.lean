import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1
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
private def s2739457 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1597603) (lf 57349) (lf 57349)) (lf 101716705222823) (lf 1679555) (lf 9298226494919463764140)) (node (node (lf 92919001325701) (lf 136354743648356) (lf 92919001325701) (lf 92919001325701)) (lf 1450033) (lf 123709085556881) (lf 16712130791)) (node (lf 1677910035) (lf 279253416822489110) (lf 15101304989) (lf 141304358969585)) (node (lf 1351843) (lf 1135011022429913260) (lf 1062975421309026468) (lf 3318163))) (node (node (node (lf 4630585349) (lf 98967321215016) (lf 4630585349) (lf 4630585349)) (lf 385059) (lf 3984911095072614285324) (lf 140203907735727)) (node (node (lf 1187857) (lf 139654620758136) (lf 1187857) (lf 1187857)) (lf 132503030849705) (lf 14161584277) (lf 13946306041455445753914)) (node (lf 83573018345606) (lf 136901614297241) (lf 69825498701903) (lf 3252619)) (node (lf 95119098552453) (lf 8523341871) (lf 9076870068535266394278) (lf 10939924496))) (node (node (node (lf 4764803079) (lf 15772057652) (lf 4764803079) (lf 4764803079)) (lf 7315267629) (lf 7449862223) (lf 62129655382064)) (node (lf 14161191059) (lf 12282405043) (lf 16711950489) (lf 141304224768189)) (node (lf 102814874558611) (lf 12685107355) (lf 6510329936) (lf 3309863)) (node (lf 56628540153895) (lf 1613893) (lf 9150666052579048063144) (lf 98966247473176))) (node (node (node (lf 13745036271623) (lf 15436636262) (lf 13745036271623) (lf 13745036271623)) (lf 7449485359) (lf 5436465169) (lf 811091)) (node (lf 10268876947) (lf 103916265447589) (lf 53332555816989) (lf 69826371108926)) (node (lf 8117414157133615939724) (lf 4094009373) (lf 1876069) (lf 3293509)) (node (lf 6715398561535624495238) (lf 6912794631) (lf 68726792429613) (lf 13087506460)))) (node (node (node (node (lf 1204357) (lf 15302156388) (lf 1204357) (lf 1204357)) (lf 128104984289445) (lf 1794255) (lf 62129856897071)) (node (node (lf 756688309946753158) (lf 131956831289446) (lf 756688309946753158) (lf 756688309946753158)) (lf 7583703087) (lf 1008921229322190992) (lf 16577781943)) (node (lf 3691192343) (lf 105015642742935) (lf 16980353229) (lf 141304224751841)) (node (lf 1351717) (lf 516155) (lf 61029808136231) (lf 3309933))) (node (node (node (lf 2508919334607006007301) (lf 125355600674856) (lf 2508919334607006007301) (lf 2508919334607006007301)) (lf 1532077) (lf 15906480325) (lf 131407143362735)) (node (lf 6493974569610265067656) (lf 132503030833297) (lf 120960373522580) (lf 17114816731)) (node (lf 13745439023113) (lf 136901614182553) (lf 778331) (lf 3350935)) (node (lf 125905424130181) (lf 139650796044462) (lf 9076870067985174806694) (lf 13087408144))) (node (node (node (lf 4765048839) (lf 139650057355316) (lf 4765048839) (lf 4765048839)) (lf 11879686309) (lf 14966989007) (lf 141303419347177)) (node (lf 1220629) (lf 12282388627) (lf 6241869907) (lf 139104127525053)) (node (lf 119859250946194) (lf 12550824091) (lf 15101305041) (lf 3244331)) (node (lf 88858040197222780681601030) (lf 15369609413) (lf 1117024664621449384) (lf 125354526933016))) (node (node (node (lf 22541666164741) (lf 16913031292) (lf 22541666164741) (lf 22541666164741)) (lf 7449600047) (lf 7583965261) (lf 2056439)) (node (lf 86321931657349) (lf 846777897163571364) (lf 68725987057693) (lf 141304358887615)) (node (lf 51678791516174) (lf 68723570810925) (lf 59380406698020) (lf 3244363)) (node (lf 1384489) (lf 5436399685) (lf 13429788191944442740780) (lf 15771861020)))) (node (node (node (node (lf 1335431) (lf 1925283) (lf 1335431) (lf 1335431)) (lf 6789194545579406164104) (lf 1053962173398220994) (lf 69826438291503)) (node (node (lf 112710479126669) (lf 16108052592) (lf 112710479126669) (lf 112710479126669)) (lf 3288702993) (lf 1728595) (lf 17249018041)) (node (lf 3691192343) (lf 9076626847213796245654) (lf 9298167940976811278492) (lf 1157564759124410592)) (node (lf 55528894308389) (lf 8523341879) (lf 60480052314150) (lf 3285391))) (node (node (node (lf 13221568645) (lf 136350717116456) (lf 13221568645) (lf 13221568645)) (lf 1925295) (lf 8707854109071898083468) (lf 1974385)) (node (lf 7674638256168252850312) (lf 1080961229026328720) (lf 6308905030) (lf 2072701)) (node (lf 1677885448) (lf 1116994424628641944) (lf 140202833862875) (lf 3293461)) (node (lf 125906229436549) (lf 507964) (lf 136905372803303) (lf 131951059927056))) (node (node (node (lf 13355786375) (lf 126456051843126) (lf 13355786375) (lf 13355786375)) (lf 11611185293) (lf 16040714439) (lf 9445818464107210014896)) (node (lf 15944596496389) (lf 29140480991253) (lf 14967087323) (lf 1139548160517701820)) (node (lf 51131384569869) (lf 4094124085) (lf 15101206689) (lf 3178801)) (node (lf 96218610196615) (lf 1630279) (lf 2056427) (lf 136349643374616))) (node (node (node (lf 2751602697) (lf 15772418144) (lf 2751602697) (lf 2751602697)) (lf 16040468655) (lf 6510223377) (lf 2056419)) (node (lf 10268876933) (lf 846777897163456660) (lf 12839492374438441861148) (lf 9445881521099734106302)) (node (lf 123705863938193) (lf 103916399665309) (lf 128108474425509) (lf 3178833)) (node (lf 26940786647049) (lf 5369282628) (lf 139104396091597) (lf 139648446742556)))) (node (node (node (node (lf 873787397950718084) (lf 16912449571) (lf 873787397950718084) (lf 873787397950718084)) (lf 8560118009301034123400) (lf 7315529805) (lf 140203907735783)) (node (node (lf 113809185431687) (lf 136355548954736) (lf 113809185431687) (lf 113809185431687)) (lf 62125695639569) (lf 1728659) (lf 8389615707)) (node (lf 450583) (lf 101717107974297) (lf 6510338139) (lf 3162371)) (node (lf 88253503491431971867082756) (lf 4228341815) (lf 128108608413863) (lf 3187075))) (node (node (node (lf 13221798021) (lf 13087703092) (lf 13221798021) (lf 13221798021)) (lf 1417261) (lf 7449747535) (lf 62129722499121)) (node (lf 3422724115) (lf 3557187603) (lf 51682550005782) (lf 68727664902236)) (node (lf 12416393367) (lf 4094124083) (lf 1843297) (lf 3309861)) (node (lf 1368103) (lf 1614019) (lf 132506789388457) (lf 85772107743256))) (node (node (node (lf 13355901063) (lf 138550679928886) (lf 13355901063) (lf 13355901063)) (lf 15906218125) (lf 8781650092566125265038) (lf 9445818463007429755056)) (node (lf 10182728842672787832836) (lf 29140413874196) (lf 16846119067) (lf 69826438225983)) (node (lf 103914654638229) (lf 68723570860061) (lf 6913040483) (lf 3277117)) (node (lf 127004935774343) (lf 581639) (lf 62129722662957) (lf 10940022812))) (node (node (node (lf 92918464454791) (lf 139653010145376) (lf 92918464454791) (lf 92918464454791)) (lf 12819226767) (lf 132506252353743) (lf 1859763)) (node (lf 12147990677) (lf 34088551858214) (lf 123709890977949) (lf 9408965512754617893054)) (node (lf 303139) (lf 139100905971885) (lf 130307497435301) (lf 3244381)) (node (lf 26391030824968) (lf 647245) (lf 139104127590573) (lf 12080930868))))) (node (node (node (node (node (lf 155655) (lf 15033172003) (lf 155655) (lf 155655)) (lf 128104984289447) (lf 1794253) (lf 1957999)) (node (node (lf 92919001391241) (lf 138553766936676) (lf 92919001391241) (lf 92919001391241)) (lf 3288719401) (lf 132505178579089) (lf 16712130743)) (node (lf 30238247673875) (lf 105015777091751) (lf 139103322218701) (lf 141304358969569)) (node (lf 1368227) (lf 1135011022429847708) (lf 1062977070777794724) (lf 3309923))) (node (node (node (lf 2483200005) (lf 100066832859176) (lf 2483200005) (lf 2483200005)) (lf 1342104577880981538) (lf 14027432133) (lf 132507191861423)) (node (node (lf 360314359609671688) (lf 139654889193596) (lf 360314359609671688) (lf 360314359609671688)) (lf 132503030849681) (lf 1810629) (lf 17114833147)) (node (lf 100065759912082) (lf 101716973658265) (lf 6510338127) (lf 3260675)) (node (lf 125905692598437) (lf 140200551866551) (lf 8781695141208057757862) (lf 92368640737296))) (node (node (node (lf 4764852231) (lf 131953475846196) (lf 4764852231) (lf 4764852231)) (lf 4094009381) (lf 7449731087) (lf 132507192107241)) (node (lf 10403111059) (lf 12550840499) (lf 16644833432) (lf 139105067180221)) (node (lf 102265051635858) (lf 16845873339) (lf 6510313552) (lf 3326247)) (node (lf 56627600613383) (lf 6778626117) (lf 1080992019110461608) (lf 100065759117336))) (node (node (node (lf 22541666164743) (lf 1925315) (lf 22541666164743) (lf 22541666164743)) (lf 4228243495) (lf 62128917192783) (lf 811059)) (node (lf 99516339626131) (lf 103916265447573) (lf 68725718605853) (lf 141304358985967)) (node (lf 8117414157133615890572) (lf 8389107757) (lf 55531981545509) (lf 3342661)) (node (lf 8486322024707362447522) (lf 127007486173319) (lf 68726792233005) (lf 123155772080156)))) (node (node (node (node (lf 1335429) (lf 15435874339) (lf 1335429) (lf 1335429)) (lf 128105521160357) (lf 1925327) (lf 69826572574799)) (node (node (lf 756688309946753156) (lf 136354877866086) (lf 756688309946753156) (lf 756688309946753156)) (lf 3288703017) (lf 1080978823360118928) (lf 2039929)) (node (lf 204823) (lf 7010591510958326464662) (lf 14832738461) (lf 141304224686305)) (node (lf 29140078370853) (lf 8523341883) (lf 60480052543558) (lf 3342701))) (node (node (node (lf 9463472261) (lf 126455112319016) (lf 9463472261) (lf 9463472261)) (lf 1925293) (lf 13758931085) (lf 140203773255855)) (node (lf 7674566190327676371080) (lf 132503030800529) (lf 6376022087) (lf 17114816699)) (node (lf 1677901844) (lf 833265998702641304) (lf 8523604047) (lf 3211529)) (node (lf 99517413499013) (lf 4228358193) (lf 132506789404901) (lf 123154966773776))) (node (node (node (lf 9597689991) (lf 13087719478) (lf 9597689991) (lf 9597689991)) (lf 12685025453) (lf 16040730831) (lf 141303419347121)) (node (lf 15944596496403) (lf 12550824083) (lf 8255152219) (lf 1153060609606910172)) (node (lf 1286173) (lf 16845856923) (lf 15101304993) (lf 3260715)) (node (lf 88859811084653856798556166) (lf 125907840311429) (lf 1941739) (lf 126454038577176))) (node (node (node (lf 1677795333) (lf 17047249022) (lf 1677795333) (lf 1677795333)) (lf 11879702695) (lf 5436448785) (lf 2023651)) (node (lf 99516339658901) (lf 846777897163571348) (lf 68725718491165) (lf 141304358756543)) (node (lf 51681207468046) (lf 68723570810909) (lf 55531914428452) (lf 3260747)) (node (lf 26940786663461) (lf 4765294601) (lf 139104396091621) (lf 131951865233436)))) (node (node (node (node (lf 1597575) (lf 16107044899) (lf 1597575) (lf 1597575)) (lf 8560118009301034123428) (lf 1679437) (lf 13503521126143398363182)) (node (node (lf 112711552966797) (lf 16644923512) (lf 112711552966797) (lf 112711552966797)) (lf 7583703085) (lf 745555) (lf 1153058410315186360)) (node (lf 188435) (lf 9076653869361651826838) (lf 1826911) (lf 1157564759124345056)) (node (lf 55528088969221) (lf 516143) (lf 135805726957799) (lf 3309935))) (node (node (node (lf 11074117765) (lf 138549740404776) (lf 11074117765) (lf 11074117765)) (lf 1532067) (lf 1695823) (lf 62129856946257)) (node (lf 7674638256168252833928) (lf 1466419) (lf 6308904982) (lf 68727732019261)) (node (lf 10268893333) (lf 1116994424494424216) (lf 140202833862863) (lf 3178789)) (node (lf 6641602578041397330052) (lf 4161241136) (lf 132506789404841) (lf 136349106503696))) (node (node (node (lf 11208351879) (lf 15772074038) (lf 11208351879) (lf 11208351879)) (lf 15906218149) (lf 13893165199) (lf 8892402629997261095088)) (node (lf 29139004497941) (lf 33538661720085) (lf 14832853203) (lf 1153060608667254972)) (node (lf 103914654638235) (lf 4094124061) (lf 17248821409) (lf 3211569)) (node (lf 127005338443943) (lf 647239) (lf 1941613) (lf 138548666662936))) (node (node (node (lf 2751668233) (lf 131956428636256) (lf 2751668233) (lf 2751668233)) (lf 12819226791) (lf 7583965201) (lf 2056403)) (node (lf 12147957909) (lf 1499191) (lf 12839492372788972978204) (lf 9445881521099733975230)) (node (lf 88521156264080) (lf 139100906021045) (lf 130307766132933) (lf 3293521)) (node (lf 26391030841380) (lf 4698177544) (lf 139104396091565) (lf 11274616867)))) (node (node (node (node (lf 1089541) (lf 16912769148) (lf 1089541) (lf 1089541)) (lf 8560118009301034107016) (lf 6241755205) (lf 132507192058063)) (node (node (lf 113811198713999) (lf 138554572243056) (lf 113811198713999) (lf 113811198713999)) (lf 7583703057) (lf 14698569875) (lf 8389615675)) (node (lf 3691175943) (lf 136901614297269) (lf 6510338127) (lf 3187075)) (node (lf 88255274378863047984037892) (lf 8523341883) (lf 127008828350631) (lf 3219847))) (node (node (node (lf 1105927) (lf 123157382692916) (lf 1105927) (lf 1105927)) (lf 3288703013) (lf 6375989319) (lf 62129789829200)) (node (lf 5570207763) (lf 3959873587) (lf 2040033) (lf 68727664902204)) (node (lf 12416393353) (lf 4228341811) (lf 53332690051153) (lf 3326245)) (node (lf 30239724216359) (lf 1630403) (lf 136904835899561) (lf 10200834072))) (node (node (node (lf 13356032135) (lf 139650191573046) (lf 13356032135) (lf 13356032135)) (lf 1433647) (lf 1712209) (lf 1007715)) (node (lf 10182836929063844724740) (lf 32988905898004) (lf 9224371956933029675162) (lf 69827176546398)) (node (lf 103914386137229) (lf 4094074925) (lf 1594330349893869602) (lf 3350935)) (node (lf 127005875364007) (lf 6912794631) (lf 68727060930637) (lf 92369446043676))) (node (node (node (lf 92919001325703) (lf 126459138850916) (lf 92919001325703) (lf 92919001325703)) (lf 16040583343) (lf 123709085573265) (lf 1728691)) (node (lf 12147925125) (lf 34088551858198) (lf 16980353243) (lf 141304359002361)) (node (lf 319523) (lf 139100905971869) (lf 1062977070778040516) (lf 3277149)) (node (lf 97318121824421) (lf 745549) (lf 130307497500845) (lf 12214255651))))) (node (node (node (node (node (lf 1161947396767268868) (lf 15033720928) (lf 1161947396767268868) (lf 1161947396767268868)) (lf 128105521160359) (lf 1925325) (lf 69826572574823)) (node (node (lf 684626317392527492) (lf 139653278580836) (lf 684626317392527492) (lf 684626317392527492)) (lf 62125695688745) (lf 132506252353681) (lf 17114783975)) (node (lf 1677910035) (lf 101717107859607) (lf 123709890863261) (lf 141304358904033)) (node (lf 1466531) (lf 1564735) (lf 1892455) (lf 3342691))) (node (node (node (lf 4630683653) (lf 13087604776) (lf 4630683653) (lf 4630683653)) (lf 1433773) (lf 15906513101) (lf 140203773452495)) (node (lf 360314359609655304) (lf 97318390276241) (lf 1810581) (lf 16980599003)) (node (lf 100065759912070) (lf 136901614280873) (lf 8523620447) (lf 3293443)) (node (lf 99517145063557) (lf 140200551833775) (lf 9076843046387410583718) (lf 98965710602256))) (node (node (node (lf 2617434119) (lf 136351522422836) (lf 2617434119) (lf 2617434119)) (lf 7315234853) (lf 4058707078566841466894) (lf 141303419363565)) (node (lf 14161207443) (lf 12148170899) (lf 1794139) (lf 141304224653501)) (node (lf 119857237680274) (lf 12819325107) (lf 17248821471) (lf 3162411)) (node (lf 56628540203047) (lf 6778560517) (lf 1117020816129425576) (lf 13087473688))) (node (node (node (lf 1677795335) (lf 16107724912) (lf 1677795335) (lf 1677795335)) (lf 3154436111) (lf 53331750412305) (lf 679987)) (node (lf 10537312403) (lf 101716973625493) (lf 68725987057741) (lf 141304358985919)) (node (lf 4228046863) (lf 8389107741) (lf 59930162274341) (lf 3162443)) (node (lf 8486285992611741450374) (lf 113263053914246) (lf 13429734148748914294828) (lf 125354795368476)))) (node (node (node (node (lf 1597573) (lf 15436374118) (lf 1597573) (lf 1597573)) (lf 128105521225897) (lf 1794243) (lf 69826572574767)) (node (node (lf 86321394720901) (lf 138553901154406) (lf 86321394720901) (lf 86321394720901)) (lf 26941055115281) (lf 1080987069898670224) (lf 17249018103)) (node (lf 30238247673863) (lf 9076653869361651925158) (lf 16980353181) (lf 141303956250849)) (node (lf 55528357437477) (lf 4228309039) (lf 60480052543526) (lf 3211631))) (node (node (node (lf 10000343173) (lf 15771959336) (lf 10000343173) (lf 10000343173)) (lf 1433763) (lf 15906611405) (lf 8855513644349823500462)) (node (lf 7674638247921714299016) (lf 797232803100295312) (lf 6376022039) (lf 16846119099)) (node (lf 13745371906056) (lf 1116994424628740264) (lf 778319) (lf 3178773)) (node (lf 125906229502117) (lf 4161241136) (lf 136904835916005) (lf 125353990062096))) (node (node (node (lf 10134560903) (lf 123157516910646) (lf 10134560903) (lf 10134560903)) (lf 15906250925) (lf 14027448463) (lf 141303419314353)) (node (lf 29138736029715) (lf 6863008549520194945170) (lf 6241869851) (lf 1153060609606910140)) (node (lf 33537050976269) (lf 9224227824150620029082) (lf 123709890896033) (lf 3309867)) (node (lf 88859811120685952352403462) (lf 15369543813) (lf 1958123) (lf 15771828248))) (node (node (node (lf 2751537157) (lf 125359358771296) (lf 2751537157) (lf 2751537157)) (lf 12819243183) (lf 62128917192781) (lf 2023635)) (node (lf 10537345173) (lf 828761849185206420) (lf 12839492374438441861196) (lf 140204578824383)) (node (lf 88521223381137) (lf 68723570745373) (lf 486444291670442020) (lf 3293515)) (node (lf 22542605918217) (lf 5436399625) (lf 132507057823949) (lf 136349911810076)))) (node (node (node (node (lf 1335443) (lf 16107462768) (lf 1335443) (lf 1335443)) (lf 8560081976655523119240) (lf 5436448837) (lf 13503584177088541343790)) (node (node (lf 918828892453707908) (lf 16913358972) (lf 918828892453707908) (lf 918828892453707908)) (lf 3288670225) (lf 679955) (lf 2056315)) (node (lf 3691175955) (lf 9076653868811560468630) (lf 6510338139) (lf 1157564758855909600)) (node (lf 55528894341157) (lf 8523341871) (lf 131407277777095) (lf 3342703))) (node (node (node (lf 13221601413) (lf 139649252048936) (lf 13221601413) (lf 13221601413)) (lf 1925307) (lf 5436465223) (lf 62129856946225)) (node (lf 1204243) (lf 3691421747) (lf 5503500310) (lf 68727731888189)) (node (lf 10805780631) (lf 1531963) (lf 123160269373646) (lf 3195173)) (node (lf 8412490009117514285188) (lf 507952) (lf 136904835915945) (lf 138548129792016))) (node (node (node (lf 13355835527) (lf 131953610063926) (lf 13355835527) (lf 13355835527)) (lf 12684992653) (lf 16040845519) (lf 9445818464107209818288)) (node (lf 29138736029701) (lf 32988906012708) (lf 16846135515) (lf 2089087)) (node (lf 103914386186381) (lf 8389107771) (lf 9445746397716005126304) (lf 3326257)) (node (lf 100616656707719) (lf 6912860231) (lf 68727060930661) (lf 139648178307096))) (node (node (node (lf 79790579942186610048679940) (lf 136354475212896) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 11745419407) (lf 62128917192721) (lf 2056371)) (node (lf 99516339626117) (lf 34638307680295) (lf 12839492374438441746460) (lf 9445881521099197104318)) (node (lf 123156108116120) (lf 139100906021021) (lf 130307766132901) (lf 3178845)) (node (lf 22542538801160) (lf 5369282568) (lf 132507057627309) (lf 11275624488)))) (node (node (node (node (lf 1409359877) (lf 17046683683) (lf 1409359877) (lf 1409359877)) (lf 385069) (lf 7315497029) (lf 132507192058031)) (node (node (lf 113261375783055) (lf 139654083887216) (lf 113261375783055) (lf 113261375783055)) (lf 91882494582086001678942224) (lf 1810643) (lf 8523833435)) (node (lf 100615582834835) (lf 101717107875993) (lf 8523620447) (lf 3195139)) (node (lf 88255274414894044026257412) (lf 69823216672815) (lf 131407143297191) (lf 3277179))) (node (node (node (lf 1543577607) (lf 125356405981236) (lf 1543577607) (lf 1543577607)) (lf 4094042157) (lf 7449731143) (lf 62129789829168)) (node (lf 10134659219) (lf 3691405331) (lf 1843353) (lf 68727664771132)) (node (lf 6789122479188201341064) (lf 12819341499) (lf 53332622934096) (lf 3211559)) (node (lf 56628003282983) (lf 1728707) (lf 136905372803241) (lf 10939990040))) (node (node (node (lf 7305658333200028598407) (lf 15033983072) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 3288719399) (lf 6510223439) (lf 1007699)) (node (lf 10182836931262867980292) (lf 101716973740181) (lf 1810525) (lf 69827176546366)) (node (lf 8117288054694580748428) (lf 4094074909) (lf 15504023779) (lf 3178821)) (node (lf 127005338427527) (lf 6912860231) (lf 68727060930605) (lf 98966515908636))) (node (node (node (lf 84122371432581) (lf 15772450916) (lf 84122371432581) (lf 84122371432581)) (lf 16040452239) (lf 132505178595473) (lf 1126035161941164210)) (node (lf 6641530511650192507012) (lf 30239925518358) (lf 15101305037) (lf 141304359002353)) (node (lf 417827) (lf 139100905906333) (lf 1062977070778040484) (lf 3293533)) (node (lf 101716168335525) (lf 181425459019852) (lf 8855504637150434525356) (lf 12215148598))))) (node (node (node (node (node (lf 1106053) (lf 15301640227) (lf 1106053) (lf 1106053)) (lf 101716705222821) (lf 1695939) (lf 62129856897103)) (node (node (lf 756688309476966532) (lf 15772467302) (lf 756688309476966532) (lf 756688309476966532)) (lf 3288719377) (lf 1080987069898670284) (lf 17114783927)) (node (lf 1677910023) (lf 105015642841255) (lf 139103322218653) (lf 141304224751857)) (node (lf 1859747) (lf 4228341815) (lf 56631493189671) (lf 3178861))) (node (node (node (lf 4630814725) (lf 123156577386536) (lf 4630814725) (lf 4630814725)) (lf 1417379) (lf 14832738501) (lf 140203773452463)) (node (lf 114909770817679) (lf 132503030833321) (lf 1613973) (lf 16980598971)) (node (lf 1253401) (lf 136901614280857) (lf 8523604059) (lf 3326211)) (node (lf 125906229469349) (lf 105015844192430) (lf 9076870068535266164902) (lf 100065222246416))) (node (node (node (lf 4764917767) (lf 138550545711156) (lf 4764917767) (lf 4764917767)) (lf 7315365933) (lf 14027448519) (lf 141303419363505)) (node (lf 7748434236364146507923) (lf 12550856883) (lf 6376104027) (lf 141304224522429)) (node (lf 119859250954395) (lf 16845889723) (lf 15101321377) (lf 3195179)) (node (lf 56628540137479) (lf 1459221259950268420) (lf 1117024664621465768) (lf 123155503644696))) (node (node (node (lf 2751537159) (lf 16644595832) (lf 2751537159) (lf 2751537159)) (lf 7449468967) (lf 6510223437) (lf 67076786634802)) (node (lf 12147925139) (lf 103915996881045) (lf 53332555702301) (lf 141304358953199)) (node (lf 6375858199) (lf 33538661785629) (lf 59380406698052) (lf 3195211)) (node (lf 8486322024707295297670) (lf 126457193447558) (lf 13429788193594314162220) (lf 126454307012636)))) (node (node (node (node (lf 1204359) (lf 1925155) (lf 1204359) (lf 1204359)) (lf 128105521160329) (lf 1925339) (lf 69826438291535)) (node (node (lf 95118293082253) (lf 139653412798566) (lf 95118293082253) (lf 95118293082253)) (lf 62125695672361) (lf 1080987069898653840) (lf 17249018089)) (node (lf 1677910023) (lf 9076653869361651925142) (lf 139103053652125) (lf 1157564759124410608)) (node (lf 29139809902597) (lf 516151) (lf 56631426072614) (lf 3244399))) (node (node (node (lf 11074084997) (lf 131952670539816) (lf 11074084997) (lf 11074084997)) (lf 1532079) (lf 15906480269) (lf 9372026984762365821102)) (node (lf 7674638256168252850316) (lf 1080961229026328744) (lf 6375923735) (lf 9372081034554964132026)) (node (lf 1677901832) (lf 1116994424628740248) (lf 1040479) (lf 3277077)) (node (lf 125905692565637) (lf 4161241136) (lf 128108608659625) (lf 15771762704))) (node (node (node (lf 11208302727) (lf 125356540198966) (lf 11208302727) (lf 11208302727)) (lf 12684992677) (lf 14966972615) (lf 9445818464107210014928)) (node (lf 29139004465171) (lf 1482805) (lf 6376087635) (lf 1153060609606779068)) (node (lf 51131384569877) (lf 1548349) (lf 17248821457) (lf 3326251)) (node (lf 100617059377319) (lf 1026932878448541828) (lf 1925347) (lf 131951596797976))) (node (node (node (lf 1677860873) (lf 126458870415456) (lf 1677860873) (lf 1677860873)) (lf 11879702671) (lf 7584096337) (lf 2023603)) (node (lf 99516071190661) (lf 846776247694688404) (lf 12839366271999406604316) (lf 9445881521099734106334)) (node (lf 123705863938201) (lf 95509714816837451367415836) (lf 59380406452260) (lf 3342667)) (node (lf 26940786663433) (lf 5436383241) (lf 132507057823917) (lf 138548935098396)))) (node (node (node (node (lf 1597587) (lf 16644333688) (lf 1597587) (lf 1597587)) (lf 8560118005452542083208) (lf 6241787981) (lf 13503584176538181550126)) (node (node (lf 96216999387271) (lf 17047576702) (lf 96216999387271) (lf 96216999387271)) (lf 7583703081) (lf 1794259) (lf 8523849851)) (node (lf 188423) (lf 101717107974313) (lf 69825498701915) (lf 1157563659344281824)) (node (lf 55528894275589) (lf 1040447) (lf 131407277777063) (lf 3252619))) (node (node (node (lf 11074183301) (lf 100067638165556) (lf 11074183301) (lf 11074183301)) (lf 1053944579064430754) (lf 6376005711) (lf 62129856716849)) (node (lf 1543675923) (lf 3959857203) (lf 6308806678) (lf 68726792364093)) (node (lf 10268893321) (lf 4228358203) (lf 139652943790286) (lf 3227941)) (node (lf 8412526040113556504708) (lf 491568) (lf 136905372803301) (lf 139647641436176))) (node (node (node (lf 11208417415) (lf 136351656640566) (lf 11208417415) (lf 11208417415)) (lf 15906349229) (lf 16040714383) (lf 9445818464106941382832)) (node (lf 29139004465157) (lf 32988906012692) (lf 16846151899) (lf 69827243532351)) (node (lf 121508719730843) (lf 68723570860085) (lf 1859683) (lf 3227955)) (node (lf 127005875314855) (lf 843847) (lf 62129722662989) (lf 10469269532))) (node (node (node (lf 84122371432583) (lf 138553498501216) (lf 84122371432583) (lf 84122371432583)) (lf 16040452263) (lf 101553901350691461298487312) (lf 1859795)) (node (lf 10537312389) (lf 34638307581975) (lf 139103322218715) (lf 9445881518900173848766)) (node (lf 1335331) (lf 103915996946589) (lf 128108474179749) (lf 3195229)) (node (lf 26391030841352) (lf 5369266184) (lf 139104127590605) (lf 12080021539)))) (node (node (node (node (lf 2483101701) (lf 17046986878) (lf 2483101701) (lf 2483101701)) (lf 483373) (lf 7315628109) (lf 140203907735759)) (node (node (lf 113261375774854) (lf 138555109113976) (lf 113261375774854) (lf 113261375774854)) (lf 97318524493969) (lf 1728661) (lf 8523833403)) (node (lf 100615582834823) (lf 136901614297257) (lf 794719) (lf 3227907)) (node (lf 99517413531813) (lf 8523341879) (lf 9076870068535266394310) (lf 83572547584016))) (node (node (node (lf 2617319431) (lf 126455917625396) (lf 2617319431) (lf 2617319431)) (lf 3288702989) (lf 5302181903) (lf 62129789599792)) (node (lf 12013707411) (lf 92484965266054652776169490) (lf 2039961) (lf 68726725247036)) (node (lf 6107144219) (lf 12685107379) (lf 6510329948) (lf 3227943)) (node (lf 30239321546759) (lf 1859779) (lf 1117024664621465828) (lf 92369177608216))) (node (node (node (lf 1122313) (lf 15302418532) (lf 1122313) (lf 1122313)) (lf 4228259887) (lf 7583965263) (lf 1007667)) (node (lf 99516071190675) (lf 103915996995733) (lf 68725987057755) (lf 69827176415294)) (node (lf 8117414157133615939732) (lf 8389107765) (lf 8634112179769926238370) (lf 3227973)) (node (lf 127005875298439) (lf 5302181895) (lf 68726792429645) (lf 100066027552796))) (node (node (node (lf 92918464454789) (lf 131956697071716) (lf 92918464454789) (lf 92918464454789)) (lf 8781505959783715618958) (lf 132506252353741) (lf 17114800375)) (node (lf 1237015) (lf 34088551759894) (lf 16980386013) (lf 141304359002337)) (node (lf 811043) (lf 851282596235411612) (lf 1044961022799544484) (lf 3342685)) (node (lf 128104447402149) (lf 1695949) (lf 9298240007368015970476) (lf 1597475))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x12c2452c38f0761 0x14343f648a787ae 0xd3c1ae86d11153 0xc2c33783129157) (w 0x6ac1bb82f08617 0xb0418741ab81ea 0x3d40d282f08627 0x22be34b86de915b)) (q (w 0x197436f48b1873e 0x22d628f84b69167 0x12da45bc3d707e5 0x149445848b987ae) (w 0xe740dd82f89177 0x1ccc3a4819b0446 0x1c6438f871b0e42 0x19e42d048bd800a))) (q (q (w 0x181436e48bf8cde 0x69c0cf85fc9183 0x19ec250842905de 0x25404c80ac9187) (w 0x1a1c1d348c58822 0x1bba463c6ef0dea 0x522464c66d0ce6 0x232e0ae81630682)) (q (w 0xbea466c06f025d 0x234636f88cf8cbe 0xbea469c6650965 0x235e08c88d5856a) (w 0x1af246cc6a30d95 0x34c16b48db8d2e 0x22d246ec66506ba 0x1bec46c48df8216)))) (q (q (q (w 0x238e33486ca91c3 0x2362472c5590b15 0x20d441988290bd6 0x1e6c3b348e7905e) (w 0x23ae25e882691d3 0x20c2476c6a30d9d 0x1b3a477c323064e 0x23c637f86a306f2)) (q (w 0x12c4479c65d0db5 0x2084194884491eb 0x1a8c36648ef91de 0x69c43e823691ef) (w 0x1b7a47cc181033e 0x1bfc47648fb8722 0x23fe0cf823691fb 0xb62480c0f30fb9))) (q (q (w 0x174c3684903856a 0x3cc410490589ba 0x24260798844920f 0x2122485c5eb0da5) (w 0x3cc421490d81e6 0x1d343c0876c921f 0xbaa488c22307fa 0x24560738913858a)) (q (w 0x23d248bc0e70031 0x1b3a21fc43f0886 0x1ca43a74443869e 0x1a1c187474f8446) (w 0x246e45984b09233 0x15aa48ec1d50615 0xdec367491f8cc6 0x248e1c283b49243))))) (q (q (q (q (w 0x20da480c0ed1201 0x208a492c821063a 0x249649283230632 0x249e3ed831d0fbd) (w 0x62494c249046d 0x1502433c81710ce 0x1a8c490492b8a3a 0x1a242d3492d8a1a)) (q (w 0xdec175492f83ae 0x24ce0e7830a9263 0x1f2249ac3a3046d 0x19ec25449378baa) (w 0x1bec349493985de 0xc94349493b8cfe 0x6040c18216927b 0x25062e986d2927f))) (q (q (w 0xc424a1c69d0dbd 0xc424a2c66d0cf6 0x1d3411149478d0e 0x252627f88fc8e9b) (w 0x8624a5c6050dc1 0x141c490494d83b2 0x2546214864e929f 0x24c24a9c8b30965)) (q (w 0x47400c49318582 0x2556435885b023e 0x255e274836b0d79 0xb6a4acc2b505ad) (w 0x3ec48b495b8322 0x257614b83b4922f 0xa041db495f8722 0x1f0418d87c292c3)))) (q (q (q (w 0xc84193883692c7 0x1a5435e496392c6 0x259e1c883b492cb 0xb524b4c39105f1) (w 0x1ab433e496b8322 0x1af24b7c49712db 0x147425849718cbe 0x25d6237854092e7)) (q (w 0x23a43c649778a3a 0x25e630988e987fa 0xfc24bdc18903e5 0xd941db497d8782) (w 0x25a432f88fa92ff 0xed24c1c51d1303 0x261e1408985872e 0xa5c4c249898cae))) (q (q (w 0x26244c6c7cf1317 0x260c3e1831f0f7e 0xad417c49898372 0x78419287c1131f) (w 0xe1418182730f86 0x1a044c487d50dee 0x1bba4c4c1b90306 0x1a444c449918d46)) (q (w 0x264e038879e9313 0x1d244cac7970e3d 0x94c2ff4997800a 0x8da4ccc57b0afe) (w 0x1b1c254499b86f2 0x267617682f10cf6 0x6e40eb89830f85 0x26860c881f2933f)))))) (q (q (q (q (q (w 0x15fc2fc80370365 0x1f044d087c90af6 0x268e3df83bb122e 0x26962bd85d30c81) (w 0x1f024d3c4dd0951 0x1f240c48191133a 0x266a4d2c9a503e6 0x26a6175899b86e6)) (q (w 0x6e40c189a31349 0x1c4c2cd859900b6 0xa5c29c86310daa 0x11bc4cf897d0f7e) (w 0x111c22789890d26 0x16c2ce83bb07ca 0x267e2cc868107a2 0x14744d1c397115d))) (q (q (w 0x26564ca8768934b 0x26ae3dd81170009 0x1f4a4d6c02703e9 0x267c3e78707134a) (w 0x111c22789890d26 0x16c2ce83bb07ca 0x14f24cfc5990d02 0x1b9418749a589ca)) (q (w 0x1f0a4d7c2c90cfa 0x6c00c89af0232 0x1da4390871f1356 0x3fc25689a507fa) (w 0x125424984910faa 0x1f0c1c78300934b 0x26be33a86e5061e 0xe1418383010f85)))) (q (q (q (w 0x6e44d786f90cfa 0xbb2180c6650922 0xbcc092430791fe 0x26be1e6899891ff) (w 0x26624d8c5d50c81 0x26c43e489b392fa 0x1f0c0eb87bf052e 0xeec4d2830111fe)) (q (w 0x166402d818307a2 0x1f543e6859b0b3a 0xc063e7846f0fa6 0x26ca47fc2b505a9) (w 0x1f342cd859907a2 0xff22cdc7cf08de 0x145408a89ab132a 0xf0c1e284b1096a))) (q (q (w 0x15a24cac46f07e2 0x26543e149a58cb6 0x26ae16082ec932b 0x1efc4d8c2970c81) (w 0x1f242ea899503ae 0x1f3c23783010b36 0x1f5437d87010fa6 0x113c4c48693133e)) (q (w 0xf941ff8433088e 0x16c34083d10776 0x15f2180c59d0b32 0xd3c175459b8bee) (w 0xdd41be82369313 0x1c9e3948726932b 0x19f2394c2c5018d 0x38c489499f858e))))) (q (q (q (q (w 0x26ce16382369227 0x21524dac391131d 0x150a4dbc84f0baa 0x93432749b988de) (w 0x193c30089bb8cae 0x26fe3558236937b 0x7da4e0c35f076d 0xfd24e1c073052e)) (q (w 0xfd24e2c07308de 0xf444e249c780e6 0x272e08884b69393 0x272a4e6c2b505f9) (w 0x274642a89cf8a3a 0x4ba4e9c5dd0d75 0x275e03989d58216 0x275c41749d99042))) (q (q (w 0x27764eb883493b7 0x124efc2971381 0x180238fc7210e3e 0x1c863288657084a) (w 0x1e524f0c07307e5 0x3fc09549e38e9e 0x279e20e86b893cb 0x1f6a4f4c0c91311)) (q (w 0x26cc18749eb80e6 0xba24f6c18303b6 0xd1c33e49ef8582 0x60c11b89ed058e) (w 0x74c11b49f183b6 0x265e4cb822293e7 0x26aa4fac5d30d71 0x11c42a149f78636)))) (q (q (q (w 0xb2e165867c93f3 0x159a3a4c7490445 0x1da41fe49fb8cb6 0xddc1b882368ed3) (w 0x27fe2ea86be93fb 0x174433a8343060d 0x280623887b6860f 0x280e37d87011135)) (q (w 0x280c45187071139 0x281602f81309407 0xbaa503c2971341 0xbc0434a09806e) (w 0x283612782ea9417 0x27ba507c08d02c5 0x1bc3d14a118636 0xc6c1894a1380e6))) (q (q (w 0x285e2fc857c942b 0x25a450cc65f0dbd 0x1c6c38c80049437 0x1c6e062867c8e33) (w 0x12da50ec1110969 0x17444df4a1f81fe 0x2886086812e937f 0x3fc511c0c90255)) (q (w 0x289e1c782fe944b 0xf92514c6a30de1 0xe2c4f14a2b8776 0x1b6c36f82690c26) (w 0x28b606a813093c7 0xeb2517c06b0261 0x25d44174a31872e 0x28d628f89749467))))))) (q (q (q (q (q (q (w 0x26a251bc4dd0a7d 0x26a60c181e10582 0x12da51cc3d111bd 0x28e41804a3b8a3a) (w 0x12d433282fc8603 0x15fa51fc111147b 0x199425a4a41879a 0x2916039812e9487)) (q (w 0xe0a523c9610ca5 0x7d2524c2570686 0x16c5154a4b8322 0x293e04780ae949b) (w 0xb5a528c97105ad 0x27a529c0d306be 0x25c4529427584ea 0x295628e853c94a7))) (q (q (w 0x255a52bc0cd0255 0xacc18749578d2e 0x296e069813094b3 0x4c252ec297076d) (w 0xf4445a4a5f80e6 0x29861c283b0916b 0x147441a4a638df2 0x1264164867c94cb)) (q (w 0x29a614b87ea94cf 0x121a180c4bf0601 0x5b405480b10122 0x1f603e80aa94d7) (w 0xed2536c7070cad 0xe3c4c74a6f871e 0x29ce2ea86b894e3 0xd261a583490cf9)))) (q (q (q (w 0x1aea1a5c3970dbd 0xe0253ac5dd06d2 0xe8c37c4a778682 0x60c11786ab03c2) (w 0x29ee14a83b694f3 0x12c253ec119096d 0x113c1f24a7f8cba 0x2a06127838287cb)) (q (w 0xeec1f2c3e50ded 0x130626088789507 0x1a4c190832903c1 0x60c2608a8304e6) (w 0x28fc42644c180b6 0xf4425d8a838f8e 0xf92542c3010372 0xeec3408a850606))) (q (q (w 0x1a04349859d00b6 0x12ec43c43e58b32 0xc0426083e5150b 0xf9634085990b3a) (w 0x7da260c31b0d25 0x174c31e4a8780e6 0x2a2e1808a849513 0x1f1c38089c310e5)) (q (w 0x1c0c18081b9097e 0x2a0a4e1c3e51516 0x75c1e881b9097e 0x2a2c38189c3104e) (w 0xd2a1f2c30107ca 0x198c2b4434b8a5e 0x1942541c2d91387 0x482545c657084a))))) (q (q (q (q (w 0x12da546c0150022 0x162a547c3d70a5e 0x2a4e25a8a918cc2 0x1b6a54ac47307e9) (w 0x8a41d44a978c0a 0x15742d24a99844a 0x48254dc6810b5a 0x58a54ec009000e)) (q (w 0x189c11b4a9f811e 0x2a8e19e83829543 0x28261608a091421 0xba2552c5590b19) (w 0x2a9e11482c3036a 0x2aa602c805b0621 0x2442555c4510c5d 0x163a556c60f0c22))) (q (q (w 0xeec48b4aaf8cc2 0x2ac62ae85a0922f 0x22c2559c6050b19 0x199425c48b18a5e) (w 0x2ad607982ec8973 0x1aea55bc6970db5 0xf442d44ab98baa 0x2af61c288ae9577)) (q (w 0x2afe0dc80ff0621 0xbb4175833d1501 0x2b0607982ea9503 0x12d2561c1db0619) (w 0x13fc3694ac5955e 0x2b261e0856a958f 0x22ba565c5eb0d99 0x9b44944acd8a5e)))) (q (q (q (w 0x2b3e02885a49253 0xba2568c6710de1 0x19e41764ad38cf2 0x1c9e393800495ab) (w 0x1ae256bc6850b41 0x1c41fb4ad98d2e 0x2b760ef831095b7 0x215256fc3d70969)) (q (w 0xf5c2c84ae18232 0xea619e83a895c7 0xc34310861903c9 0x24d2572c6870de2) (w 0x8bc1c14935874a 0x2ba60c482ec95cf 0x1bc2575c1b105d9 0x2bbe1c28aed8c06))) (q (q (w 0x1bc4578c2770619 0x2bce34386a3074a 0xb0418982730621 0x2b0e3448ac295eb) (w 0xea61898af50751 0xc2a506ca0d05d9 0x181431e4af7870a 0xa5c14a87b095f3)) (q (w 0x2bf6239864095f7 0x58a57fc9350625 0x15642c74b018066 0xd2a582c3d71607) (w 0x9241574b078d2e 0xb041d482ea9613 0x2bfe3438afe8753 0x2c2e1608af31335)))))) (q (q (q (q (q (w 0x48a060c0c10cf9 0xc32091c125001e 0x18142c8412580ae 0x1a5c36e4b0d87ae) (w 0x21641b287de961f 0x1bcc31089be9623 0x19c42c04b138dee 0x19a437b4b158d96)) (q (w 0x9440da46f58dea 0x14c13a46f78066 0x9d60c086f680a7 0xb320f1c18303c5) (w 0x174435742cd830a 0x18b62e6862c8d5f 0xf3a2afc3bf0abd 0x60c0f043cf8772))) (q (q (w 0x79e0c181e683c3 0xf9a0f2c18303c9 0x173431743e78776 0x17f62e585fc8c5f) (w 0x18022ffc5cb0bfd 0x6040da46018b96 0x6ce0c081b2836b 0x28520dbc181036d)) (q (w 0x1a0c26046f78d06 0x28563618a488983 0x2aaa494c1811251 0x5ec0e44a498b9a) (w 0x7360bd81cc8393 0xafa0e5c17b0395 0x5e40cc42bf82fa 0x66e0bc819a8333)))) (q (q (q (w 0x25520cec1790339 0xc6c5044955903e 0x2a3e0858a8e9413 0x27b2513c119144d) (w 0x8cc55349ed8d12 0x230e2e588c2954f 0x27c221fc52b087d 0x4c46249f18d12)) (q (w 0x22f60bc88bc918b 0x12392c7250009 0x1c8c002471d8e3a 0x1c8e3a28222800b) (w 0x88a3a2c7470445 0x1d5c15f42238e96 0x1d1e3b283fc857f 0xff23a5c76707f9))) (q (q (w 0x1db41fe47578ed6 0xff63b783fc8ecb 0x156a3b3c7850ab5 0x1e74350455b8f06) (w 0x1c8e3cc87228d43 0x1cd23a3c7990e8d 0x1e6c3bb47358f36 0x1c763cd871c8ed7)) (q (w 0x1d2a3a2c79b0e89 0x1e5c39b474b8f36 0x1cfe3cb873e8e6f 0xafa3afc7970ebd) (w 0x1e4400242bf8f2e 0x88e3c88222800b 0x1cc23abc7910ead 0x1e043b047318f02))))) (q (q (q (q (w 0x1db63c087728ec3 0x1c923b7c7810ef9 0x1e043b247258f02 0x1cee3ad873a8ecb) (w 0x1d523a1c75b0e85 0x218c00c47558eb6 0x101e20380188eb7 0x621dec3bd0031)) (q (w 0x1ffc00c43b98772 0xeee1dd80188ee7 0x621dfc3bf0031 0x103400c44018802) (w 0x1dde4128018881b 0x623bec85f0031 0x21ac00c478190d2 0x1e1643280188f07))) (q (q (w 0x623c8c84b0031 0x1f1400c479790c2 0x1e6e42e80188f33 0x623cec8390031) (w 0x1f8400c47a98f52 0x5e00b84108033 0x10423e2c8010821 0x4c208400d801a)) (q (w 0x104640887c48027 0x157a3adc8110eb5 0x5dc3b9455f830e 0xefe0c383be8ee7) (w 0x156a3b3c17f0ecd 0x1fd43bb455b82fe 0x1df6404877c8eef 0x1e0a3c0c81b0f01)))) (q (q (q (w 0x20543c24783903e 0x1e463fe87908f0b 0x1e623cbc80d0f2d 0x20143cd47998f7a) (w 0x1e763fc879c8f37 0x623d0c7a10f51 0x27b418540198fb2 0x1f1600388c48f53)) (q (w 0x16023f0c1911505 0xe3c46b47ff8ba6 0x20960c8856e9003 0x20e60c8891f05a9) (w 0x212e1ae835f0fdd 0x217615c82b7132d 0x217e16d82d7031e 0x34009801710cd))) (q (q (w 0x47443348619126 0x270c16a4863823e 0xe3c08c82fa90cb 0x21ae34485a490d3) (w 0x11fc32748c583ae 0x95c36749ed8bda 0xac2555c5fd1507 0xe7c46b42b184da)) (q (w 0x28341c182ea962f 0x246258cc6750d56 0xe5c1d84b1b926a 0x2c7e1ae83b6963b) (w 0xa6c590c5d515f9 0x2c961ae8b1c9647 0x15ac120841d1221 0xf5c41f4b278ad2)))))))) (q (q (q (q (q (q (q (w 0x1bcc13d83a69653 0x1c7a595c6a31322 0x12cc25b849507b2 0x14b42948764965b) (w 0x2cc614d83b4965f 0xb04599c1a505d9 0xd7c1b287dc966b 0x25140ea83bc966f)) (q (w 0x2aae55586ca9673 0x85c18683a31251 0x18642d988bf0432 0x22fa59dc1d70d0e) (w 0x1dda59ec6190b66 0x229259fc11f023a 0x4743ce4b4186ca 0xd744524b43823e))) (q (q (w 0x2d1e0eb85a0968b 0x16e42ae8b498c32 0x14343674b4b8d0e 0x2d3e1e084a8969b) (w 0x2d4655c865f12d5 0x2a25a9c34f076d 0xba25aac26d04f2 0x2a9c1618b57806e)) (q (w 0x15a432d86b8954f 0x2d6e07c82f096b3 0x17f25aec46f07ed 0xba42168b5f84a6) (w 0x19a433786cd0d9e 0x6f40e1899696c3 0x2d9635186f296c7 0x6d25b3c6030c79)))) (q (q (q (w 0xba4175803704a6 0x2da636986cf0cea 0xbaa5b5c1b903e5 0x1c7a553c2c3154e) (w 0x145c4a14b6d8206 0x118c23683fc9287 0x2dc6068813096df 0x19025b9c1c11549)) (q (w 0x14fa482c543120a 0x144c3774b758a32 0x5e40f94b778c06 0x1e242f44b7982f6) (w 0xaf417d45e98eca 0x14fa081c10316f7 0x10b42fe4b7d8a2e 0x2e0633282fa96ff))) (q (q (w 0x1d625c1c6a70d9d 0x1cba1b7c36f0446 0x13845be4759800a 0x10a401c83ce96fb) (w 0x2e1e0e0858e970b 0x1c925c4c42d0d9d 0x18142c54b8b8196 0x15943204b8d8ab2)) (q (w 0x11bc1fb8b8f83f2 0x197c17c4b9180e6 0x2e560df82fc9727 0x225c00680130f05) (w 0x2e662b48884972f 0x5e40bf8569100d 0x4360868b6c9737 0x159a5b6c0c9134d))))) (q (q (q (q (w 0x1a5c55c4b9d8baa 0x10ac01a83ce973f 0x2e8607c81630952 0x1af25d1c2690769) (w 0x2e9e1ac8ba58d36 0x1b725c8c2971721 0x1b825d4c25f04c2 0x4c25d5c25f04c2)) (q (w 0xb041984bad8192 0x179a5d7c2f105de 0x9045d8c7470f0e 0x2ed60c481f49767) (w 0x97c12e8b931751 0x2ede012856e9727 0x179a3b8c7470ee1 0xafc3a445e78482))) (q (q (w 0x198c2c74bb98676 0x97c12e82fe9777 0x5ec0bc81f4977b 0x2f0611e86be977f) (w 0x1ae25e1c3551749 0x2f162ef841513f6 0x3725dfc073177d 0x11c2c740dd8eb2)) (q (w 0x98412e8aa48eb3 0x2f262ac8568978f 0x2f2e21d84410b15 0x195a3acc0450eb1) (w 0x15642b34bcd8c32 0x2f4603981f4979f 0x1da25dbc193176d 0x107c2b74bd388ba)))) (q (q (q (w 0x32c2794bd58836 0x1da43ab871f0ef6 0xbbc33a86ce97af 0x179c3a7878a97b3) (w 0xe2c34f86de8bcf 0x2f6e20f85668d3f 0xec25eec5590eb1 0x2f861c28bdf869e)) (q (w 0x10e436d4be38d9e 0x1aea5f2c5210a82 0xec25f3c5e1047a 0x15941fb4be98716) (w 0x27ee4fd86ba97d7 0x3725f6c45d07e9 0xe41dc4bef816e 0x2fce35b856e97e3))) (q (q (w 0x2fd61aa83890761 0x2f9a5fbc47107ed 0x28825f3c5e1134a 0x8c0fa4bf980c6) (w 0x5c009877c97f7 0x9045e04bfd801a 0x2ffe22e85409783 0x1bcc37c86190e2d)) (q (w 0x64c03481f89803 0x301603981f89807 0x7da603c0fb0f01 0x6240fc4c098372) (w 0x30361c286de9817 0x15ba5f8c18117e1 0x1e3c3094c0f8312 0x304e1c983b49823)))))) (q (q (q (q (q (w 0x264260ac5570ad5 0x17cc47b4c178c3e 0x8da60dc3791833 0x1bf44764c1d954e) (w 0x1d943c485e4983f 0x308e3ca86129843 0x1682612c1270985 0xd545f44c278c32)) (q (w 0xa0c145874c97d3 0x3e41bd8bae9853 0x18740ed85a09857 0x30be37e8c1a985b) (w 0xed2618c07307ed 0xe1c1d84c33871a 0x19c437c4c3586aa 0x30e61a983b0986f))) (q (q (w 0x307261dc69f1221 0x1a9c3684c1d9336 0x30fe1e283f2987b 0x2182620c5590ad5) (w 0x10f42c74c438a12 0x31160e0855916e6 0x8da623c6030db5 0x1a9c2d2859f04ee)) (q (w 0x1b4c36785f30ce2 0x27bc50481b49893 0x18742d34c4b8636 0x313e292853e989b) (w 0xf3a628c4e90a7d 0x19c42d04c53801a 0x16c438086190dde 0x1bbc338859e98ab)))) (q (q (q (w 0x16c462a86190602 0xd9435e4c558e02 0xa0c6194c5789d2 0x225c00b8b969867) (w 0x316637d88f6972f 0x1be262dc5130a81 0x11c42a04c5d88a2 0x1744377889698bf)) (q (w 0x6140c082e898c3 0x31862e68c6098c7 0x319607c80fb0031 0x224400b80130f09) (w 0x31a61b283b098cf 0xeda635c6990d71 0x39c6324c6d86c6 0x23461c888d098cb))) (q (q (w 0x29722afc5cf0abd 0x2d5c1754c6f869e 0x6240e081f296af 0x31ce13d862c98e3) (w 0x1aba5c4cb8918b1 0x187c4de44d589aa 0x31de048816298eb 0x31e62f8850911b1)) (q (w 0x31ee18d8b0b1895 0x31f607c89fd05d5 0x31ec36682531421 0xc6c37d86a31616) (w 0x9d433d82ee98f7 0x31fe225862e84eb 0x4ba5fbc06f17ed 0xa1c6094c8180ca))))) (q (q (q (q (w 0x320e5de83b49827 0x2f1c1da4c85871e 0xf0c2ef8566990f 0x322e39f81ca9913) (w 0x3236084838f05f5 0x1502647c429079d 0x324e22e8c918a46 0x150264ac3d507e1)) (q (w 0x8ec14e4c979796 0x326e02f82149933 0x32761c681c505f1 0x43464fc1c705f9) (w 0x32863a687490e4a 0x328e21c84350b15 0x1e3430a4c97992e 0x73c1d2830c994b))) (q (q (w 0x321e1c98c86994f 0x10a41e781ab0c01 0xa4614883b68357 0x2d22654c1cf0619) (w 0x197435e4b498b66 0x167c1f285a09957 0x1aea1f2c67f0daa 0x113c5154cad86be)) (q (w 0x522658c059195f 0x147c29f4cb38186 0x1b941a386ae996b 0x32e608d81ca996f) (w 0x25265dc5790951 0x32f605780b10056 0xc2a65fc3910761 0x175431e4cc181fe)))) (q (q (q (w 0x33163438a289987 0x12c2663c70b0d95 0x17ac3654cc98a26 0x2b763448adc9997) (w 0x27ea666c4dd11b5 0x13c5674ccf8baa 0x33461af8cce959f 0x162a4ffc35f13fd)) (q (w 0x252a1eac60707aa 0x6d2669c3970a4a 0x6d266ac0390aee 0x33661768cd7941a) (w 0x229a66dc4970951 0xc2c0dc8cdd955e 0x337e45c838501fe 0x15f2670c3d7115e))) (q (q (w 0x1a4a671c5ef035a 0x16c43494ce58d02 0x1682674c68119cf 0x1502180c59f0602) (w 0x15742be4ceb8a3e 0x33be2db869299db 0x15742bd4cf18e02 0x9ec5784cf38b5a)) (q (w 0x3ec073877695e3 0x33de0ef8a9a99eb 0xb0434181250ded 0x33ee3838cee99f3) (w 0x1a8c37d8b0b0d9d 0x33fe22a862c99fb 0xc02680c05703c9 0x340e34085ad0aba))))))) (q (q (q (q (q (q (w 0x341634085ad0d25 0x1c9a683c60b0db5 0xff45968105021e 0x10fc2224d098ed2) (w 0x111630583d3087f 0x238e2f588e319f5 0x2d92685c3d707e9 0x1bc54a4d0d8cfe)) (q (w 0x2dd626f8b749a1f 0xeda688c4e51371 0xbe25e0c3631782 0x19f2689c17b02fa) (w 0xd7c5a84d158aba 0xbac1628bf096a3 0x34c0954d1785e2 0x345e68b84a89a33))) (q (q (w 0x1c2c68dc4850aa9 0x1a1430c86ee9a3b 0x348629986f49a3f 0x6446204d238c3e) (w 0x349e12981b29a4b 0x1b42694c6250b51 0x1cdc0cd4d2b8a1a 0x253e351894e9a5b)) (q (w 0xb52686c6fb1a19 0xa541da4d2f86be 0x34ce21485fc9a63 0x85269ac6b30acd) (w 0x169269bc05f0556 0x17ac2be4d3983b2 0x34f62fd81b29a77 0x1bca69fc2e10af9)))) (q (q (q (w 0x31ce33f86ef18e6 0x19f26a0c0c905ad 0x82c1774d438566 0x14042aa420b85d6) (w 0x351e12c85fe9a8b 0xeba6a4c55d0afd 0x1aa426d4d4b8722 0xd8c4e94d4d8a62)) (q (w 0x353e14b897e93a7 0x354615a839105f5 0x11cc31f4d538222 0x95c2ff4d558536) (w 0x356614b863e9aaf 0x2ca4c1c1c11305 0x19426adc4830122 0x7a42e24d5d8c46))) (q (q (w 0x15fc693857a9abf 0x358e1ae83b09ac3 0x85a6b2c50111f9 0x248c37c4d6783ae) (w 0x35ae1c283ae9ad3 0x1b2a6b6c70b1215 0x35be35185eb0dfa 0x1a4a6b8c2670c29)) (q (w 0x1bfc46c4d738e0e 0xc426bbc4ff1aeb 0xa6c1db4d7983ae 0xe1414083ae9af7) (w 0x35fe2d88d729afb 0x36060d380df05d9 0x73260bc533182d 0x9440d94d838e7e))))) (q (q (q (q (w 0x1db63b687409b0b 0x26aa6c3c31705d5 0x15fa6c4c317034e 0xd7c1d84d8b894e) (w 0xffc23c8c749b1b 0x234c17e4c758e0a 0x1414048815c9b1f 0xe1c05b89968a0b)) (q (w 0x364617c8c9d05fa 0xba26c9c2710c5d 0x19426cac1a70586 0x1b4c4ca861d0542) (w 0x74c15082189b2f 0x366e344830c9b33 0xff26cec6850b3d 0x267a6cfc41f098e))) (q (q (w 0x1a142d34da18d12 0xe40d94da38c32 0x369e2bd824f1b4b 0x1b2c3388da98afa) (w 0x36ae38385eb1216 0x162c2c782670391 0x36be2ae88c49b5b 0x11a435c841b07e1)) (q (w 0x3e41764db18bb6 0x30f26d9c2c10636 0x1e6261ec237132a 0x1f340068013002e) (w 0x126407387289b6b 0x331649a8cc49b6f 0x4446dcc8d305f5 0x95c19e82369b77)))) (q (q (q (w 0x1faa6dec6cf0d96 0x319a6dfc0d30a1a 0xb32633c891001a 0x84216ec0bf05ba) (w 0xb5a015c0330056 0x3bc506485d90ba 0x370e2fd85809b83 0x66a6d7c5af1b5d)) (q (w 0x1c9439b811b172a 0x1afa6e2c74d0e92 0x371e1b482d5048a 0x46c17e80490969) (w 0x372e08882fc9b93 0x163a6e6c29716f1 0x5f46974dcf87ae 0x1a0c1d44dd182f2))) (q (q (w 0x37466e887f69ba7 0x1d2c453878d0c25 0xe5c45986e11286 0x33ac40e846708ba) (w 0x8844ba88130dfa 0xe5c4a942218a3e 0x2c3440949538a5e 0x5ec2da85bd1016)) (q (w 0x32407f8dd2961b 0x1fca6e9c131025e 0x5e40bd8b0d17a2 0x1cc18d8dd2961b) (w 0x14742594dd38daa 0xf3c21186529bab 0x1c4c6c482a10356 0x2c346e986930fe6)))))) (q (q (q (q (q (w 0x14fc26e84a90072 0x31f407c8db315e2 0x1a0c160880f02ee 0x147436a85390636) (w 0x6ac62887d68357 0x147440c8dd50922 0x35cc4ba88128357 0x147418d8683161a)) (q (w 0x3fc55e86f6961b 0x147458688190356 0x1dcc0778aea8357 0x2c36160811f023a) (w 0x1dcc2af83470181 0x67c0ea81d7046e 0x1a0c160880f02ee 0x374e14b8a308183))) (q (q (w 0x1a0c1608a610619 0x1c6a6eac34f0636 0x1dcc183871b8abe 0x375402b81cf03ae) (w 0x2efc3f98d89034a 0x27dc175868302ee 0x2896160831b144a 0x37565128be10ded)) (q (w 0x7fc6ebcbbf0fe5 0x3060d380c09bb3 0x20726edc2810769 0x1c3438088030356) (w 0x3764349895d1026 0xc4406087f3070a 0x37541758a0905d2 0xc6c3418af50582)))) (q (q (q (w 0x1eea060ca250dee 0x373a060c0c1097e 0x202a0d5c17f02f6 0x12a2512c8131566) (w 0x15dc559c34f199a 0xb040798ab505d6 0x1a5c33384910632 0xbaa666c17d02fe)) (q (w 0xf04559c0f31566 0x124466688070ad6 0x5e40be83190cce 0x333634b82c102fe) (w 0x1fcc2d785b91449 0x28960bf817b177e 0x202a6e7c0fb1665 0x37662d98dd58356))) (q (q (w 0x2e6c2ea87f31026 0x1eec5128807177e 0x24d41864ccd999a 0x5dc1768a0d03fe) (w 0xc5c34382c1101e 0x27964f2831083ff 0x39c3dd877303aa 0x37760ff80c901e6)) (q (w 0x207434382c1062e 0x1a1c4f24ddf999a 0x24641c28c6893cb 0x1eec3eb89e500ae) (w 0xb0406480f301f2 0x2bfc49a812493cb 0x203c0bb89e5141a 0x19f2092c6870582))))) (q (q (q (q (w 0x12a42b884dd12ca 0x28341a78cd5036a 0x39c24c82eb05da 0x1a1c16081250ee6) (w 0x4966ef8ccd103a 0xc642b8cbbf0f75 0x377c3f9812512cb 0x1c146288802824b)) (q (w 0x1f5c53c8ae50a26 0x76c63e8237137e 0x17242e2830d0b2e 0x5dc5068aeb126a) (w 0x1a1c06082c1101e 0x49407d81ff000e 0x1fcc4b28ccd103a 0x207409280fb03fe))) (q (q (w 0x25dc4094125999a 0x373c3438ddc92cb 0x20724f2c2c1062e 0x25966ec89e512ca) (w 0x1dcc0ea811f0621 0x1a1c0ff80df01de 0x2c720ffc3170582 0x29e617589e5869e)) (q (w 0xc64572c2c101e6 0x2b2c60e4ccd8f76 0x1bf45858af31836 0x1a8c160880f02ee) (w 0x6b40ef85c09837 0x1dcc08f8aff0622 0x2d5c17582e901be 0x304160880f02ee)))) (q (q (q (w 0x206418c8c1b0d0e 0x76c2e04c1d824a 0x2bfc49a8b0d061a 0x306c60e83791336) (w 0xc64666881d0d0e 0xb0440781770f76 0x259409288190182 0x17044b28dd68b83)) (q (w 0x259625e87ba8b83 0x2efe2e08803177e 0xba440e86ff1615 0x203c0bb81a7144a) (w 0x200c09288190582 0xec2092c3170b82 0x3fc1c2812b13d2 0x1a240eb8311061a))) (q (q (w 0x376418b82c10b7e 0x3045df87f3024a 0xc5c0778b348183 0x30407987ba824b) (w 0x1eec0ff881d14f2 0x2efc3f983170182 0x4743b940c18582 0x1a246ea41ff823e)) (q (w 0x7fc0778b328b83 0x2ad20ffc3170582 0xea24f4c3170582 0x5dc4f4819f15fe) (w 0xc5c2e081ff101e 0x37c077877293d3 0x7fc18881d513d2 0x7fe18b82c10b82))))))))) (q (q (q (q (q (q (q (q (w 0x39c4f4cdcf0ee5 0xc5c160831103aa 0x6940168216944b 0x24d44a9881c805b) (w 0x1dcc0268217033e 0x203c0bb8309005a 0x2f407f83170182 0xc3402b89e8805b)) (q (w 0xb0451280bd005a 0x42c4a9402d862e 0xb4343881d0ee7 0x12a2016c1ff0f76) (w 0x1c6c090480f9592 0x2464186805703ae 0xd3c18383b1070a 0x362418b82c102ee))) (q (q (w 0x1dcc40e8687005a 0xb0417581ff0f76 0x1a1c653802d062e 0xc5c1608773103a) (w 0x373a016c1ff0f76 0x12ca02bc3170582 0x7fe37c81778a26 0x199a183c1db1561)) (q (w 0x174c2b4471b8922 0x3cc4c483b093d3 0xc641608313070a 0x33ac40143138b82) (w 0x1944329870508b6 0x20740d5880b0c32 0xa0414b89531026 0x2c3440385690ba6)))) (q (q (q (w 0x5e418c831301fe 0x1fcc5bc80c102fe 0x23cc25940c1805a 0x1fcc06085708357) (w 0x13fc365402d805a 0xc4e33d82ec8183 0x5ee0be817b1b95 0x28a22b8c1ad142d)) (q (w 0x344a2e0c6190d0a 0xb601687fb071e 0x174c405c34f0da1 0x150c32083b709ba) (w 0xfc223ac29b08ea 0x1c1e748f3883a 0x2ac628986f4944b 0x1c043494ac98c06))) (q (q (w 0x1a4a599c5bd161b 0x1b6a5bcc67f0e06 0x150a5dfc6970a3a 0x13a44804c1b89d2) (w 0x31360e98c4c983b 0x28aa653c8e90c29 0x4f2666c5a108a2 0x374266ac11f00f6)) (q (w 0x180c31d4d13805a 0x375e66688c49ba3 0xf926ecc1111b1d 0xb1c1864ddd8c32) (w 0x25061a789409bbf 0x378621782590bf9 0x378e367850d0fad 0x14746f2c3d71395))))) (q (q (q (q (w 0xd3c1ae8de29bcf 0x37a62518cf29bc7 0xb526f5c6730951 0x378c3fb4ded869e) (w 0x15b44034de3805a 0x1b4c48583c10ba6 0x1f5c339850d0952 0x5fc0bc835d1bc6)) (q (w 0x20641a7802d0fee 0x20720bfc0c91a26 0x20646f186a312ee 0xb640bf88131a26) (w 0x1fdc0bc817d05aa 0x12f4401417f805a 0x20620bfc7bb02fe 0x25944018d130442))) (q (q (w 0x105c279417f82fe 0x15b63b9817e8443 0x2f9421a865d12e5 0xc1e34483068f77) (w 0x5f427f8ded11f9 0x1fdc689881902f2 0x201e2b6881d005a 0x15024b2ca391b5d)) (q (w 0x25946ea4de388b6 0x5ec3f987fb1736 0x1b3c37e88131b9a 0x1f5c695850d0ba6) (w 0xb6416a80d3069e 0x207435188071006 0x5e40be817f0ada 0xb43fb8d131032)))) (q (q (q (w 0x5e63808ce6805b 0x19620bdc5b11bb9 0x19420bec5f108fe 0x10bc6a3417f8502) (w 0x1f5e18d8cf88adb 0x5e22e0c6fd0b81 0xc5c59a41798d0a 0x1fde3428c548fe7)) (q (w 0x2d22180c6810601 0x1a0468a47fb8d0a 0x201e38388e29007 0x1412409c5b31b31) (w 0xc8c6c0450582e2 0x20762d98c4c9033 0x2c62471c31d19a9 0x1a8c5c449658d46))) (q (q (w 0x2cd62058c749633 0x2f9a5a4c31b19f9 0xa4c6364b898476 0x111629584449737) (w 0x365a5f3c6851801 0x1c0454c018b66 0xffc24640898112 0x19ac2d3408b891e)) (q (w 0x19fc678448d8b46 0x168e1628818891f 0x36aa2d3c6fb1631 0x105c5e248198b6e) (w 0x111622f84449633 0x2e2a5e2c1911205 0x32ea5c5c02d01a2 0x1b3c3698bd90ce6)))))) (q (q (q (q (q (w 0x313607c837b0a1a 0x1b4c3398b850951 0x3e41bd892117b2 0x1cc4c949218a1a) (w 0x1b4c6f081629327 0x2dc3ac899698ab 0xb6416a825f066e 0xad44c782fd03e6)) (q (w 0xb524cbc02d0382 0xad44cb81f3047a 0x7416c49978382 0x7040fa82b5132e) (w 0x199a4cbc1910ab2 0x65c16c47678ece 0x335637f899098eb 0x1a4a673c7051a35))) (q (q (w 0x1962678c683063e 0x1b4a67cc5f30552 0x7045824cfd8852 0x2da425282ea9a27) (w 0x125408284b49a2b 0x33c26a3c3d71a37 0x16ec1094d818b7a 0x36661eb858a9b2f)) (q (w 0x12445a74dab8ab2 0x4b26e6c4b107e2 0x21f45fe4dd58222 0x3776343867c97fb) (w 0xde43694de18d46 0x140c5fe4def8be6 0x36f45894df189ee 0x14c44c8862104ae)))) (q (q (q (w 0x23f436585f117fa 0x202443e8c171be2 0xfc0e44df18d46 0x37d608284b29be7) (w 0x37de03d81d5042d 0x19841e185d70acd 0x45415e82fc9bf3 0x37ee11d819c857b)) (q (w 0x335e0798cd71569 0x27e26fec3d707e1 0xf3c2544dff89d2 0x380e28f88b89c03) (w 0x38162ea84e90d7d 0x1232703c8b91119 0x1b8c33e4e098c4e 0x137465a46e38dce))) (q (q (w 0x46429788d08dcf 0x383608e879a9c17 0x383e2ea89a51571 0x2a82708c5d50add) (w 0x2a8634285a90b9a 0x1b42709c6fb1321 0x99c31f4e158a0e 0x19746834e1784ba)) (q (w 0x361e1608d869a0f 0x15a420e85d91221 0xbfa70cc02d0ad6 0x1b6a1cfc39f0232) (w 0x6aa70dc69d0a4e 0x12ca70ec10b0a5e 0x1b7270fc10b0a52 0x14ac4884e21919e))))) (q (q (q (q (w 0x32711c02d0a4e 0x12a2712c48108f6 0x105c29f4e278cee 0xb44f14e298a82) (w 0x2ab60168aac93c7 0x2d8a42fc02d10bd 0xb45934b63805a 0x1c660168718964f)) (q (w 0x1c72002c02d0009 0xb4393471d805a 0x1c7e016871e8e4f 0x1d32392c02d0e49) (w 0xb43a7474d805a 0x1d2601687488e9f 0x1d12391c02d0e45 0xb41114745805a))) (q (q (w 0x2cb60168b2c8447 0x244261dc02d1875 0xb45dc4911805a 0x30a60168c289773) (w 0x2f5a1b7c02d06dd 0xb406e4bd7805a 0x2fbe0168bee81bb 0x4322f3c02d0bcd)) (q (w 0xb4650410d805a 0x34260168d089943 0x21726c8c02d1b21 0xb46e2485d805a) (w 0x371622e8910805b 0x1f3a715c68110a1 0x1c1c6c04e2d897e 0x1c943a081ca9c5f)))) (q (q (q (w 0x1d5e3ab877a9c63 0x1c943a6477b8442 0x1c943a081c89c67 0x38de05b87591c6b) (w 0x12ca71cc71f0f1d 0x22fc1884e3b822e 0x75c2d785a09c7b 0x9243294e3f8aba)) (q (w 0x1c9439c4e4184a6 0x216a722c19b1c87 0x391e67886930cfe 0x39263a4873f0391) (w 0x18fa709c67f1c25 0x1a044474e4b88de 0x4c3cd4e4d8cfe 0x393e4388017001a))) (q (q (w 0x30a2728c72707f9 0x394e1d883b7070e 0x395622e83d307e1 0x84a213c42719f9) (w 0x1b2a67ec219005e 0x95c0b14e578cea 0x60c4f94e5984b2 0x2bd272dc48d13e7)) (q (w 0x1dd42774e5d8632 0x8c7224e5f8e8e 0x160a730c2d505ae 0x10dc31d4e63835e) (w 0x12c2732c60b0db6 0xdfa733c52b07a6 0xb52734c225045e 0xc5c4f74e6b832a))))))) (q (q (q (q (q (q (w 0x146c28a87689cdb 0x39c613086129cdf 0xc3c4d9c1cf1365 0x39ce18f86830616) (w 0x26ce18589b31635 0x39d6077831915d5 0x35e273bc9350df1 0xc5c6e74d798d12)) (q (w 0x39ee07d84a89cf3 0xbea73ec6971181 0x12ca73fc2b50222 0x6440fc4e818216) (w 0x16a2742c0731d07 0x17443664e8783ae 0x1a2471f4e898b96 0x3a360288a2a9d17))) (q (q (w 0x16825a3c689168d 0x127c33e4e8f8b56 0x168402d859e893f 0x3a4e2e785cd1d23) (w 0x16a274ac0731ba9 0x17340ef8e979552 0x14d46304e998b9e 0x225274dc40f0816)) (q (w 0x47c3ad4e9d9d12 0x7040fb4e9f823a 0x172c2e3857c9d43 0x13fc46c4ea38b9e) (w 0x3a9e2ee89109d4b 0x3aa608881c11399 0x3062e885cb0181 0x3aae44b867f0de1)))) (q (q (q (w 0xc3a756c1c11bb1 0x21c2680c30d1a02 0x14d437c4eaf8976 0x3ace34286f09d63) (w 0x123275ace0b10a5 0x14746ec4eb787a2 0x3ae62e6848d0372 0x6e4344839f10a5)) (q (w 0x367a1cfc48d0b3e 0xf4450f4ebb8e4e 0x1a242d48ebd862a 0x225469587e89d7f) (w 0x3b0e0c888409d83 0x3b1617e86651439 0x3b1e2e585d10d95 0x8ac2be8da50af5))) (q (q (w 0x15f26d2c5cf0b96 0x125433341fb83f6 0x3b2e1e685809d93 0x19f2766c1150965) (w 0x3b3e2e785d10922 0xe7a768c6891d69 0x193c38288970b9e 0xabc2e685cb090a)) (q (w 0xe7e118822b055a 0x28aa768ced1112d 0x3b44749ce930816 0x12143278705073e) (w 0xab415785cb0b9a 0x29f21cfc2310456 0x1a2444b88530a3a 0x21c41e88e930d0a))))) (q (q (q (q (w 0x4644684a7d873e 0x214c768c51d1d27 0x167c6ce8689112e 0xe7c43885cf0b9a) (w 0x147408888d0873f 0x36966d2887c9da7 0x2ad21cfca7d073d 0x210453ec2c10632)) (q (w 0x3b560f981890322 0x335a76bc9d71059 0x3a7266bc2c10632 0x318274ec34f06be) (w 0x199425885130a5e 0x335c4208e9d05aa 0x1c66b8ec30f9a 0x20b420583d11456))) (q (q (w 0x3b52630c7cd10fa 0x1f3463085a90372 0x173c2e686891dae 0x21f4326882d0502) (w 0x8ac157839f0b56 0xe9c7594c618462 0x318411a85cd0ba2 0x8ac157839f0c9a)) (q (w 0x259c44b439f8462 0xa046308853073e 0x31861c28dda873f 0x17342e886850df2) (w 0x259e4b388529d87 0x21c4761851d112d 0xe7c2d9889112ea 0x23e42be4ec390e2)))) (q (q (q (w 0x172c11a823110fa 0x17345a348f98b9e 0x225c4b38b478b9e 0x259e1cf82811d86) (w 0x17444b386851ad1 0x28724b3c2810b9a 0x1fa25c0c1111702 0xd7c1ae88951c2a)) (q (w 0x1be2761c3af069e 0xe141c888970d0a 0x3b0276ac5cd0ba2 0x172c2e8835f06ba) (w 0x3b546ed4ec1869e 0xe1476188409dab 0x16474c830b0582 0x2d1c2d4820d1456))) (q (q (w 0x3b54429868903ae 0x102c2e685d112ce 0xe7c14085cf0b96 0xebc3758e9c92cf) (w 0xe1442086df112e 0xa046bc830b0582 0x3a664b38513073e 0x197474c886910a5)) (q (w 0xe7c10684b10cca 0x259c65883d10a26 0xe4448d4e9980b6 0x16844298685112e) (w 0x173402d8e99168e 0x259c289839f0b9e 0x90c3a2491b87a2 0x1a740e58e190e7a)))))) (q (q (q (q (q (w 0x114305860d0cb6 0x352c34f86e111f6 0xa041c88a1b11a2 0x259c28981e90b0a) (w 0x16cc44885af10fa 0x260444b4e99873e 0x102c48d8a2a9303 0x17343448e869237)) (q (w 0x3a6444b4e878b9e 0x1734115848d1542 0x214c2e782351022 0x260211ac39f1d0e) (w 0x8d40dc82031b3a 0x173c2e68e8710a6 0x246c4b38513073e 0xd3c1918ac0846b))) (q (q (w 0xbac10382ee873f 0x1f34088812b0192 0x214a1cfc34f073e 0x259e343891b871e) (w 0xa041da8987112e 0x3a6676089609303 0xeda74ec38d1221 0x44c3934ec39d82)) (q (w 0x10e40ff8e3b07fa 0x197434c80270836 0x2f2435f86410c7a 0x22542ea8b9d1572) (w 0x14d438286ff1122 0x174437886f90a26 0xa04207840b0b9a 0x8d444385591302)))) (q (q (q (w 0xc326b5c2811ad6 0x214c18b8ed58582 0x35ac44b8d7d1a96 0x3a6442089810502) (w 0xb0424f8d869ad7 0x21a26bec5cf0ba2 0x214c1cf8ed78566 0x26046b5834f1afa)) (q (w 0xe7e74c884111f2 0x23e612182470ad1 0x214a4c0c28114dd 0xd7c1d74d6b94de) (w 0x3a6613489109afb 0x1d3a449c4bb1125 0x229a76cc35106b6 0x69410b4edb9166))) (q (q (w 0xae45b14edd8102 0x2eec4b44edf856e 0x3fc18a4bbb8382 0x102c29a4ee1870a) (w 0x14e463086f9081e 0x225c34385cd0ba2 0x1c143274ee3930e 0x3b962e585cd090a)) (q (w 0x35aa66ec3d719b9 0x21c46b5c2811dc6 0xabc4c388971dca 0x8c4115839f055a) (w 0xf8408d8ac4855b 0x318429a86f4873f 0x14e4207840b0b9a 0xb0476188409dc7))))) (q (q (q (q (w 0xe141408687061a 0x8c4157820d1bb6 0xab4771864d0456 0x323248dcddb1236) (w 0x362417688530566 0x3e44bf87e8991b 0xa0425e87cd191a 0x2102761c6ff112a)) (q (w 0x16fc7618ee39382 0xabc44a8209041a 0x8ac381864d0dfe 0xab411a82810462) (w 0x1602326c91b10e2 0x3b0e2e785cb094e 0xa047618c8d1dc5 0xa045a98e88991b))) (q (q (w 0x3a2464688949d13 0x82410684bd0f9a 0x246c438864d055a 0xe144b386f0991b) (w 0x22e24b3c5cd0ba2 0x275c3e64e898232 0x21c4646882d097a 0x8d42e24c8d9236)) (q (w 0x2d6c3f44ec38d16 0xd3c76083651082 0x172c7528895075e 0x82410689670502) (w 0x21c432682ad1d86 0x21c44498c8d1236 0x261c44b42099236 0xe1466042098412)))) (q (q (q (w 0x172c10181fa855b 0x1bba0fdc2090b9e 0x78c38282038d0e 0x12c428981fb055e) (w 0x2c142c7887d0cc2 0x8c42e685d10456 0x221c1eb82090372 0x78e6b58871046a)) (q (w 0xf5c2c7865b0695 0x78c44b82090372 0x1e520f1c235110e 0x82630a81fb8e9e) (w 0xb52115c2b31b95 0x182448842318312 0x193616983b6846b 0x2244449c2971809))) (q (q (w 0x172c2e681e30ca2 0x1f3426088410322 0x369418f882d0642 0x2f2248dc4c1063e) (w 0xe4475549878322 0x2d6e2e685d1070a 0xca43e688531cfe 0x323648d83251082)) (q (w 0x2d6c646895d1059 0x1944448891b10a6 0x246e2e585cd03c6 0x2a4a5adc6970d75) (w 0x32361eb86050222 0x1a4c443867f112e 0x78c328889119ca 0x1f3448d85cb0b9a)))))))) (q (q (q (q (q (q (q (w 0x1a0c3494cc1897e 0x246e48d8cc110a6 0x2242660c3910dc1 0x1bec44b870712ee) (w 0x35ae48d870910e2 0x271a6d2c2931221 0x21c2755c46f07ae 0x1c044488703146a)) (q (w 0x1c943a047039236 0x14746f14ec39b5a 0x21c43898ee38ca6 0x78c2e585cd0976) (w 0x1c0c44b8d6b1236 0x246e0c482da8e07 0x36626b5c3d71719 0x225a772c8a70cc2))) (q (q (w 0x25d44484ee79ad6 0x16f42e88c730a26 0x3abc20587030b6a 0x21f42de88911dce) (w 0x1c0c2da88870b76 0x3b9e381882d0d1e 0x1bba774c665114d 0x17342e8867f0a6a)) (q (w 0x3bae29c840f0816 0x3bac776c92b112d 0x172c2e6865508b6 0x3bae757889103c6) (w 0x3bbe0c983c50ad5 0x1c0e381868f1dd5 0x1c0a775c53518e5 0x144c6b44ef192ea)))) (q (q (q (w 0xa5c2e685d11de2 0x3bb433f87031dce 0x2442381c70308de 0xed2773c5d90bae) (w 0x1c0c7574eed92ce 0x3abe14b83ae8e07 0x116c3d7806f1a15 0x3bce1c28e7e9de3)) (q (w 0xb5a01bc0370365 0x14746704ef5869e 0x3bde159823099c3 0xbe277cc2b705a9) (w 0x3fc2594efb8576 0x148430786da9dfb 0x3c0629c84c29dff 0x945f74f038e06))) (q (q (w 0x1c9c3b183c69e0b 0x17342a786529e0f 0x2c722a7c1e30b96 0x2e247194f0986be) (w 0x2c3c1da81030c22 0x36b2785cbe90722 0x19438e8f0b0e7a 0xf5c6a383f500d6)) (q (w 0x36b2786c55903d2 0xfb478584770eda 0x3224035806f00ca 0x38da3b6c5591946) (w 0x4441f98611078a 0x4c41eb8b051b56 0x21f42ac876d025e 0x124c29384b08edb))))) (q (q (q (q (w 0x1db47864f0b87ae 0x16cc2dc888710fa 0x1c1444b81e90a9e 0x38ca2a7c89110e2) (w 0x1241ca8023016e 0x2fa4097813106c6 0xedc54383b503f2 0x12144e387af052a)) (q (w 0x1e1a3b6c07308b6 0x17945d48f0d8e46 0x1aec1db841f0482 0x3c3e5f4869711b6) (w 0x94587858907e5 0x7d40fc8b630756 0xd8c4208baf0312 0x324787834f06be))) (q (q (w 0x2fa40978131016e 0x1f3441680730e06 0x1c0c2c285c50ac2 0x225c416876d0ca6) (w 0x22440f187cd10e2 0x30a2787c5cb0b9a 0x28b41db80450e4a 0x4bc05b835f1496)) (q (w 0xeda788c0730262 0x37439283651852 0xfdc02383c51e27 0x3c5605b8073138e) (w 0x3c5e0c6828b03f1 0x3c6621a84af13c5 0x27841e2810f1e25 0x2dc7888f151e32)))) (q (q (q (w 0x1a5c5f4812f0262 0x221c2d5887d1e2e 0x22440f1876d0ca6 0x3c4603985cb0b9a) (w 0x3c4223bc77108ed 0x225c2a7882d1e1e 0x224478188710e0a 0xf84581454f8f9a)) (q (w 0xa5477647718386 0x12143b687af112e 0x78c2e585cd0caa 0x139421d87688edb) (w 0x21c42a1854109be 0x2dc012871f0eda 0xfdc0978131008e 0x195422d89c700e6))) (q (q (w 0x11e0f185cb0b9a 0x221c3b6c4851de1 0x1954023882d0b66 0x172c2e681e30ca2) (w 0x1f342a784c31122 0x279436840478e06 0x1744292853f09ba 0x21c437e88970b96)) (q (w 0x224402388950e16 0xb4c0a6836e8a9f 0x29419b8243072a 0xedc1da813103f2) (w 0x3a9444b40a5852a 0x12143d78993014a 0x116c4168047112a 0x172c2e6854f0caa)))))) (q (q (q (q (q (w 0x2963e6889103c6 0x21c42a184dd1d8d 0x153c32a845b014a 0x22440f185cb0b9a) (w 0x15aa052c047112a 0x2dc38f83c50046 0x1564097813117ba 0xf0c5ed8542829b)) (q (w 0x1324453433788ce 0x434095436f8a7e 0x1941f68bd71b5a 0x1da43a0814d00d6) (w 0x150429f836f0eca 0x156464b83370a3a 0x21f42dc8ee2821b 0x5360f185cb0b9a))) (q (q (w 0x1ac032871d0ea5 0x8f41fa8337853a 0xec408183d11726 0xe4475c80a1076a) (w 0x194c429845b0912 0x43444385b3168e 0x102c20285cd029a 0x225c0f481e30b96)) (q (w 0x225438588710dfa 0x137436540a19122 0x221c3b688710a86 0x194432a85b308b6) (w 0x11c44a80a50142 0x172c2e685d11122 0x12c2023c7cd03c6 0x3852050c4351a0e)))) (q (q (q (w 0x2962e585d106f6 0x436023898b1059 0x53655281eb1791 0x4c41b7c0690e49) (w 0x24441ac8e5e880b 0x1fa405288408a9f 0x1d240df871e814b 0x225c2e58d768edb)) (q (w 0x1c7a5a3c10d0f5f 0x18c3a481ff092a 0x27545fa810b00d2 0xe142e685d10726) (w 0x214c75688869727 0x2e4e5c986870d0a 0x225c3e6882d076a 0x2d1c44a85dd021a))) (q (q (w 0x31c47514bdb808e 0x1a1c3428853110e 0x144c6b4882d0e06 0x18c42e685d117b6) (w 0x43444b85d510fa 0xa5c0238b47112a 0x2e4a5edc047105a 0x1f34086889718da)) (q (w 0x21c45a38895105a 0x11c4168297076a 0x197c4e987489727 0x18c15e82fd0e3e) (w 0x3a8408881c100d2 0x1a144298887070e 0xe1413486f90d0e 0x43444b85cd0ba2))))) (q (q (q (q (w 0x1f3431e8b930a26 0x2d1c44a8bdb105a 0x1ae25a3c04710e2 0xed25c9c699098e) (w 0x20b40238297168e 0x150426f8b6e968f 0x25d45a34bdb8a7e 0x43c3934c71808e)) (q (w 0x9143a64c97820a 0x2dbc2c6864104d2 0x1c9439386630576 0x18c0f982bd05fa) (w 0x44475081c100d2 0x1a1442988870a2a 0x17441c286f90d0e 0x1f3408688970b9a))) (q (q (w 0x144c0238b47105a 0x1aea086c3b518e2 0x4325a3c69b06ae 0x436023882d052e) (w 0x12c444383d11d0d 0x1a742498a9718e3 0x21f2683c10d008e 0x221c2eb86891c7e)) (q (w 0x91c302860b1222 0x11c2e686410c7e 0xd840524d69821a 0x11a448840a586b6) (w 0xedc6b480a1014a 0xe5443880471a0e 0x2861c888530716 0x225c052c6ff12cd)))) (q (q (q (w 0x31c2050c8710142 0x1b8445988530c0a 0x1f3408680471b76 0x259c6bb889692cf) (w 0x225443885cb0142 0x43c724858c8143 0x181454b81ab0cb6 0x11146fc891092cf)) (q (w 0x38fc1e8887d0962 0x259c44386891d0e 0x11c2e6838b1a0e 0xbcc3e6810d03d2) (w 0x29444b839110a6 0x22cc4b38c70814b 0x214c0f480470d3e 0x1ebc3e6810d1b76))) (q (q (w 0x11c1498289014a 0x28643880a1112a 0x10424a801d01b9 0x12cc095835f06ca) (w 0x275408583b7096e 0x1c7a052c7cd0142 0x4ac0208495003a 0x42c3a484b70966)) (q (w 0x2843e689d517ea 0x29402382890526 0x29602c8a2a8143 0xeba3d7cd4305f5) (w 0x2824b3c3630526 0x1bc2050c04712ea 0x1a1c74d4c718e2e 0x1bfc1014d07912e))))))) (q (q (q (q (q (q (w 0x18ea101c5cd0ba2 0xa4c7118417083e 0x1b641ca838b076e 0x1c7a6a1c0a1008e) (w 0x14bc44b4d6987b2 0x225405085130406 0x32fc44b420390e2 0x30436886ff069e)) (q (w 0x1744101885309fe 0x30643888950b96 0x2442101c2890e99 0xfc76245cb8512) (w 0x30270ac1110082 0x13744dc40c19e06 0x3a6e0c48e0e9d0f 0x3624176834f10fa))) (q (q (w 0x43418b82c11b0e 0x1cf2023c0470182 0x2984185487d8e8a 0x1d6c07f836503aa) (w 0x3e4073812b0fd2 0xb040238e790192 0x30408687cd062e 0x40c1b280dc808f)) (q (w 0x7470a838f0762 0x214c088812b025e 0x210406087cd008e 0x1ae420b863a808f) (w 0x350c46d475b8bb6 0x1a1c37c47e98182 0xec41c287e9112e 0x144c2e685d106be)))) (q (q (q (w 0x28602380c10142 0xd7c118c2310421 0x4bc0dc805f065e 0x214c15a811105fa) (w 0x78c02382cf0142 0x1c0c060810d0f9a 0x10dc21d83f0808f 0x30643e81ca8143)) (q (w 0x4361ca838b0e99 0x78e43884bd008d 0xb040238e791d3d 0x1c0e0dc82fe865f) (w 0xa2c1418e291b89 0xe5c4c28ceb1286 0x78c3e6c51d0d3e 0x3b6a3f4c82d112e))) (q (q (w 0x350e28e8871872e 0xcbc6bc888703c6 0x1fa419188970582 0xcbe44b8eb5008e) (w 0x24423f4c65b0b19 0x2eac71488878872 0x33ac370894306b6 0x1a7c1cb8b1d130a)) (q (w 0x21040f188970a3a 0xe14758432f865e 0x103c20585cd0ba2 0x78c29c832f0d0e) (w 0x2fd426f89108817 0xa0c44886fd112a 0x14fc71482970516 0x12c46758435076a))))) (q (q (q (q (w 0x147c34382c11d9e 0x78c29c86d51a0e 0x225437e8890881f 0xec41da835f052e) (w 0x341c416840f1082 0x78c29c832f0daa 0x126459c440f8816 0x17440928e9f0cfa)) (q (w 0xcbc34385cf1022 0x103c1608047063a 0x102c76083b0808f 0x21a2023c0471082) (w 0xcbe28f811911a6 0x11e023885303c6 0x1d220f1c11b0e3d 0x1cb406c440b870e))) (q (q (w 0x71c1cf440f8e32 0x98c134858c873f 0x263c0f582d48b9b 0x119448845cf875e) (w 0x1d940c6874c8ba3 0x18c087812c9023 0x21061b0810c905b 0x1c9a429c10b0255)) (q (w 0xf8425a48918236 0x223a44acc970e4e 0x21bc3f3888d129e 0xff4293869e912f) (w 0x2ce62658666929f 0x1aea683c43d156d 0x1a244474e798bc2 0x7e412e81cc9d3f)))) (q (q (q (w 0x1240fa4ea383ea 0x3ab634d86ba9d4b 0x289a758c21d0399 0xa6c3204eb58382) (w 0x1a24343888e9d73 0xd7416d4ec18622 0xd6c0ca82da9d8f 0x3b8e0ef8ebe9d9f)) (q (w 0x2a9273cc3631cf1 0x60c57f4eed83d6 0x11c18c82c11d82 0x77c06f879a9de3) (w 0x3bc47608dc1141a 0x21bc43c83190582 0x3c0e2988db49de3 0x24c607583191261))) (q (q (w 0x7ca787c319128d 0xd547564f11833a 0x3c566c187489e27 0x24c63f8893110b5) (w 0x19a434a8c0d061d 0x2f642e98c0e9e33 0x745fd4c0f8da6 0x7401181f897f7)) (q (w 0x1f4c18c88589e37 0x3c3e1608f0e9e3b 0x3a8a78fc9310fa9 0xd6c16d4f218e7a) (w 0x9040fc4f238316 0x3c9e30686e09e4b 0x64415a818b1179 0x18642ae8d9c917b)))))) (q (q (q (q (q (w 0x1d942ad4f298b56 0xc522adc3d307ae 0xa143a44f2b8d0e 0xd5c77c428f851e) (w 0xe241c987489df3 0x98c132816a9e5b 0x996364858082d7 0x21ca797c3eb03f1)) (q (w 0x30a2798c6ff0dfa 0x246c58a4f33856e 0x246e2f5890b069e 0x7d2752c0411d49) (w 0x3a9425a8045007a 0x36160198d849d4b 0x3cd60c281830619 0xb6a405c80b05ad))) (q (q (w 0x12d21b3c18b06ce 0x1b5c3b34f37822a 0x1b5e17e82fb0382 0x3a3a3b3c6191d65) (w 0x3a3e342855d0c32 0x3ce61ec806707e5 0x1e0279dc11f0f35 0x19c42bd4f3d823e)) (q (w 0x1a143138cd49e7f 0x3d0e2d5857a9e83 0x210a5bdc11516f5 0x20f4424883f1d1e) (w 0x3d1e2fc81b29e8b 0x3d0a7a4c14f0761 0x11c11b4f438aba 0x1f1602387c4846f)))) (q (q (q (w 0x1ea24d7c047135d 0x11c4f847a9808e 0x1c86023872093e3 0x27f24cac0471329) (w 0x11c4cc49fd808e 0x26f602389bc9333 0x24a24d4c0471351 0x11c49a4929808e)) (q (w 0x266e023899a926b 0x2bfa585c0471615 0x11c58d4aff808e 0x2cee0238b3a9637) (w 0x4a006c0470019 0x11c00b4013808e 0x31260238c48802f 0x31f2629c04718a5))) (q (q (w 0x11c63d4c7d808e 0x2d260238b4898f7 0x33126dec0471b79 0x11c6004cc5808e) (w 0x30f60238c3c9803 0x39ca712c0471c49 0x11c73b4e73808e 0x396e0238e5a9cef)) (q (w 0x26ca4f9c04713e5 0x47479d4047808e 0x2054747880c9367 0x3d2e0c18809103e) (w 0xbaa7a6c00d0f39 0x21341608f4f8632 0x3d4e1c6874c9ea3 0x24427aac6191b39))))) (q (q (q (q (w 0x39642fe43998732 0x307c7abc6d1085e 0x5c3c84f5982c6 0x347442a4f5b801a) (w 0x3d5c0b14f5d8f4e 0xdec3518f589eaf 0x5c00987969eb3 0x180c32b4f5f801a)) (q (w 0x3d8e2d98da29ec3 0x37227b2c3d10969 0x4c7a64f67856a 0x17bc2be4f4d802e) (w 0xfd27b4c5b90346 0x5c3bb4f6b807a 0x2c2c6c34f6d801a 0x19bc1618b2a9edf))) (q (q (w 0x36b27b7cf6f05d6 0xd7c35f4f718eb2 0x3dd632f82d49ee7 0x26f27bbc41507f9) (w 0x16bc6a44f798c32 0x398411d83ae9a93 0xd6c3a64f7b85aa 0xd943ed4f7d86a2)) (q (w 0x3e067ba86bc9eff 0x18946de85031b69 0x1a1466a8b650c4e 0x3e0e310899a8a07) (w 0x1bfc35187bd0a05 0x3e161ec84b48a07 0x3e1e0c2818105d9 0x1b4404780910bf9)))) (q (q (q (w 0x180c37a4f8982c6 0x3e3608d8f849f17 0x35227c7c3550761 0x26cc57f4f91834e) (w 0x3e4e402819f034a 0xc42654c9351951 0x23b27cac183151a 0x4ba7cbc6ff132a)) (q (w 0x47c48e406180c2 0xa841538236923b 0x3e6e0858d189f33 0x3e127cecd4d002d) (w 0x69c7364f85822e 0x3e7e6d7888e9cdb 0xf7c0b4813f07f9 0x115429a40438086))) (q (q (w 0x11a09fcb651452 0x4c00c4047926a 0x1b4a0b4c00d002e 0x362443643df849e) (w 0x189c5144fa19076 0x3e964cd86ce9f47 0x6140c189470ff9 0x38c07a8798928f)) (q (w 0xde41744fa78f72 0x20141608aff1f26 0x1c1444d4fa98646 0x2f479d4fab8dfe) (w 0x3e4c7d4812505da 0x216279dc3230582 0xd6c7354f3d9e7a 0x21cc7988cca9cd7)))))))))) (q (q (q (q (q (q (w 0xb246bc4f938d46 0x186415386509f53 0x4c7b64fad8b66 0x3d6e0098f5a9edb) (w 0xed27d7c2c11af1 0x3ece1c68fb18512 0x3ed66bc86791189 0x2dec7dbc2630395)) (q (w 0x75c6cd4fb9857a 0x3ef602f82109f77 0x1b7272ec6891cb9 0x3e844264fbf8c1a) (w 0x36bc5248e3e9f43 0x91416a4e3f8d12 0x1b7431a83ae9f83 0xd7c35d8a75021a))) (q (q (w 0x39c41d74fc38d2e 0x11e42aa4fc58dba 0xeba7e4c70b1f8f 0x183431e4fcb9752) (w 0x6146bc880c9f9b 0x3ed62d98fb49f9f 0x332c2dc85eb1e7d 0x3f4612982369e7f)) (q (w 0xfc27e9c73f0ed1 0x27dc40b4417882e 0x16927eac1810ff2 0x3f662da8fd7999a) (w 0x36f27edca490b41 0x43c3924fdd874a 0x2bfe4318afe9fbf 0x23b27f0c19f1269)))) (q (q (q (w 0x3a3410c48ed8df6 0x114411b82a71fc7 0x22fc462827b1492 0xb1c33c830b0b6a) (w 0x33927f2c6830622 0x68c50b4fe78b6a 0x3fae30e85a09fd3 0x332a7f6c1110255)) (q (w 0x16e42be4fef8e16 0x17e411b4ff18bd6 0x3fd650b82369fe7 0x3fd27fbc4030a6d) (w 0x9ac4cd8d9515a6 0xf926cac2170436 0x17fa7fac5b50c4e 0xbc27fcc57d0852))) (q (q (w 0x2caa075c0eb13fa 0xbb433782f106e6 0x69c49f8d949ff7 0x74c14f8212927f) (w 0x3ff65d48fcc9b2b 0x3ffe33f86fb1279 0xbc4161819f046d 0x400e4fe900185d6)) (q (w 0x18240e2c1c50b19 0x3a9e2ed8ea6a00b 0x38e3c880e30fbd 0xefa803c65b1c31) (w 0x24fc7f8808100f6 0x40260d385a30b72 0x3356312868519a9 0x402e298853310c1))))) (q (q (q (q (w 0x2cca806c55d1fe1 0x3e647f14b338cfe 0x3ed416388bf08a2 0x3f2a7dac1d71af2) (w 0x1ec3c24fcb872a 0x403e1448fcc9fc7 0x38ca5b3cb670b41 0x180c24650118526)) (q (w 0x40560eb8fe4a027 0x394280bc6251455 0x75c7ec501987b2 0x4076335857ea037) (w 0x35e418586e9117d 0x2aa41dd501f83ae 0x407e2da901ea043 0x359a74ec3871d39))) (q (q (w 0xf5c54950238b5e 0x15b40b150258c0a 0x3c3678685e4a04f 0x3cb2814c51d114d) (w 0x1c7c7964d2d9a5a 0x406e341901aa057 0xc42816c5bb19e1 0x5e442d502f823a)) (q (w 0x60c109503190a2 0x1a047ec50338302 0xf841ee8e509fb3 0x404e1e89012a06b) (w 0x40de152829f046d 0x3e5a7a9c3871ea5 0xe5c4a54f978a0e 0x40ee00f82daa073)))) (q (q (q (w 0x312280ac31f2029 0x2a4a624c81d132a 0x1b3a81ec10f07c2 0x13dc6de503f932a) (w 0x1a8c5b285031e82 0x3fc440a44f78f7a 0x63c45e45038302 0x8dc3148db4917b)) (q (w 0x113c22385549fe3 0x410e0c88568a083 0x1a8c378845516c9 0xd161a2867ca08b) (w 0x3a8c0fc873f051d 0x41261a782daa08f 0x1f8242fc36710bd 0x2f5a4a0c2db1282))) (q (q (w 0x17cc49a504b88c6 0x413e12781b2a09b 0x401a268c4d110c1 0x1b8436f860d0c16) (w 0x3d1c2bf460b8d3e 0x75c10c460d8af6 0x401e31385a09e8f 0xc1a806c1a72019)) (q (w 0x3f6c2d2505184e2 0x414e2fe86d09fb7 0x401a7d6c5f31f59 0x401e342823713e6) (w 0x1b4c82ac5f3046d 0x1b3c33886a7185a 0x17cc1258650a0af 0x30f43388c2ca0b3)))))) (q (q (q (q (q (w 0x38f261ec6890da2 0x9ac3284e3d8d12 0x41763108cc4a0b7 0x193a82fc99506fa) (w 0x9dc82d50618c46 0x187c26886f2a0b7 0x17cc2f88cc5126a 0x1a8c40b88f70d9e)) (q (w 0x3312268c6870dfa 0x6e480946438c86 0x190e2f98642a0c7 0x3312676c5ab19d9) (w 0x18b451450658c4e 0x2ac13782ae8c5b 0x1a9c7f9426f8166 0x17dc28786ca9fe7))) (q (q (w 0x419e20c85e88a1f 0x2442834c063025d 0x1094555506b856e 0x1b3c7f986d2a0db) (w 0x41143164ff3932a 0x41be19e837e8c5b 0x208a781d0451e05 0x41b436550719002)) (q (w 0x17e41ef8a16a0db 0x285e127858087bf 0x3df2839c46907e1 0x141c7f950758512) (w 0x3fce31383068a0f 0x360e1c98d831e59 0x181c11a5077871e 0xd6c01f8d82846b)))) (q (q (q (w 0xedc1da8a0703f2 0xb526c1c191052e 0x3a450750798316 0x283e03381f681d3) (w 0x247273ac2c11ce9 0xc5c7d7491d863a 0x37de18e8df69f5f 0x5f260bc6ff182d)) (q (w 0xc8c76e417d8e16 0x140e0c385029dbb 0x179a616c6891859 0x124c70f45e78482) (w 0x39de3438e769c3f 0x407a7cac1851f29 0x3e1c801501f863e 0x40261919008a007))) (q (q (w 0x417a800cc632001 0x1924321505f8dfa 0x192637e8df08c87 0x3ee26f8c6751e31) (w 0x16cc7da4f198006 0x13de34284f69f6b 0x31227b7c3231edd 0xdec4894c498b66)) (q (w 0x345c0038c8e9f73 0x1b4433d84a90af2 0xbc428682eb0cea 0x248268bc37b01f2) (w 0x1bfc27b4921989a 0x31363408d7e89ef 0x35fe44e881518f5 0xe142898dbb0f7d))))) (q (q (q (q (w 0x5e42e08d1f064e 0x3e52193c6fb0d46 0xbcc7ea89470266 0x24d42fc8c588267) (w 0x34040998c7b1616 0xc6c16786fb15e6 0x2b2a099c2c10d06 0x3942680c5eb1a7e)) (q (w 0x18fa7cac46900da 0x390c0cc4fd5a0ce 0x1b4c3539054a0cf 0x4c282ac9950d9e) (w 0x14bc81c507b80de 0x19a433a8314a0fb 0x29622880a4a0ff 0x42067458daf1f6a))) (q (q (w 0x20c2841c059008d 0x3e541f9508594be 0x3e0c6624f9587e2 0x30bc37e881709a2) (w 0x23c4832899a9f07 0x2a9c7e8508791fa 0x2bcc58582e911ee 0x7ec30b4af38632)) (q (w 0x2bce1608af283f7 0x2bfa553c373154d 0xc641608e75141a 0x16b42604aff902e) (w 0xf927e8c6fb0266 0xf962ae85ad0c4a 0x42266de826d0cad 0x4ba845c33d074d)))) (q (q (w 0xa243a7508d9c2a 0x266c800508f8526 0x17cc82c86cca123 0x1bf42e08619126a) (w 0x33e43d650598d46 0x424e3348fea99f3 0x369e2ae8da719d9 0x1bf42e08fad1269)) (w 0x1f5b 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,220453289377796),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,702641815212294172),(21,6789194545579405975685),(22,2028384578034299047804910132412420),(27,810742502202318997),(33,123313901930890639505014791),(35,77075810226505036154028182),(41,13825794191),(43,100617462030469),(48,13745371881479),(62,62870046267194771252543621),(68,92369178460297),(69,131956429430928),(80,6375989316),(82,16040648855),(96,30829748429675369062522886),(110,1918587496001439842308),(113,55012803184930330922893340),(116,66497856775238581711151237),(117,55617266207344130883035289),(129,34088551653395),(134,222109872152620),(145,12215058583),(146,824258248953766021),(153,631425893781149042732967460984),(159,77380661434359819741642942),(166,4058770141607484596265),(180,981897982155915292),(181,51680200941594),(187,14965948438),(188,1148554810352263352),(189,1148554810352263394),(190,9335137996365679403184),(191,9445818464107210014769),(204,10773132750418941878276),(205,10773348923201055662084),(206,10773348927599370608644),(213,69826371108886),(217,810742502202318980),(218,1026915284316102788),(219,1026919682631049348),(226,495452590436704303),(228,10846928735012546469894),(229,10847144907794660253702),(230,10847144912193109417990),(240,819750800968704134),(241,1787959290179502084),(242,1035923583082487942),(243,1035927981531652230),(253,38085258954455229361668140),(255,77078245480485827631530006),(257,1819516375757365292),(260,38085295888475773427105836),(261,8597029514596345782420),(272,12839492372788973019164),(273,220455974060076),(277,98409981984793),(280,455615133428830154069354389554),(282,34156250045217882449068076),(283,102266259734690),(306,76473007717346079250292900),(311,594274089346039146732810502280),(314,68916557090809215412502669),(327,1783487578738401321),(328,4026900497),(342,828762947890700311),(344,1080968925809049744),(350,3691298835),(351,14646976032994075500562),(357,9224480046622017282195),(358,837769598330101906),(366,837771247731761301),(384,9187550532977523703905),(387,8781695141208258961583),(389,855785096552431766),(393,950360688592978068),(403,5172640921855579002610873163767848),(407,794679),(411,2271751207637107473953484406128649),(418,9224480046622017315003),(420,1108009767241474203),(421,1040506),(435,238715522013962260),(439,14942047361034562379782),(460,27203708975712865108738092),(463,6912663559),(468,76775866172376166591283348),(476,887298196832829572),(477,896305396087570564),(478,950348591616016516),(479,124804368744580),(487,125358017388676),(490,62129319985231),(495,77380587552798587014054061),(498,1148554809681158351),(499,15436669062),(510,224306412503116),(512,923326993851793540),(514,14942047361034696671238),(515,932334193106534532),(517,1783460090746355756),(518,986377388634980484),(519,1033125766064871882756),(520,119860593524899),(523,51132458647620),(531,1153060606586691772),(543,4685968442363652726854),(545,1153060609606778941),(546,8523751503),(570,1139548152262303761),(571,33853465129440271045066768),(582,1071984270166769830),(583,1148554810352246968),(591,1126035161940902037),(604,51681744543766),(608,1153058409375260853),(616,77078356169959118277632120),(618,1144052860663341242),(635,77078356093389130800758808),(641,1139536611148849264),(642,8301958157414907936913),(643,77380587539285585618550941),(647,9445872513899338244253),(679,2535538913054847667302139544584236),(685,450414394603044935),(687,15436906723),(694,138554573168781),(696,9335097462319832539309),(717,9335097462319832735908),(721,1031423831812808851),(723,1148557009912176828),(736,1148557009375518910),(741,34155475169369098174210092),(742,56631426015279),(743,2287666511357753573417),(744,240187571441019947888413081617),(755,37480832969660160073408558),(756,37480722248671019093557292),(766,1080994217999302828),(767,1135039063399170220),(768,1135037413527748780),(773,38387564191840380106817572),(774,626467786025566774630070681732),(790,633902378470275652120437309614),(791,1144046262788145326),(801,77078356138431724882682018),(804,77078356160951921707589732),(806,29140279664661),(847,8523595835),(848,14757962780698666025018),(855,1144052860663316666),(875,8275537585286510760625446454632470),(881,9482775003198496850098),(883,1810529),(890,1153061708313116862),(891,1121500773102297238),(897,91813382119446),(908,213856219611140),(909,116006664814642),(910,216055242866692),(911,218254266122244),(912,633901471333153050184327233708),(913,213858904293420),(914,222652312633348),(915,224851335888900),(916,7748447747163028619411),(920,3318037),(922,3219749),(923,3252517),(925,3350821),(927,3252519),(929,3350823),(930,216057927548972),(931,213861052039244),(932,217707194990636),(933,216060075294796),(934,222105241501740),(935,224854020571180),(938,3350833),(939,191870819483724),(940,56631425687559),(941,563017031214809165),(943,3252549),(944,3318085),(946,222657145061452),(947,9445881521099398504638),(948,217709342736460),(949,3219805),(950,143617668984422448746939432964),(951,3318109),(952,56631627161607),(953,1040409),(955,756685010740740136),(957,37480131907819716311875612),(958,1026900988382969956),(960,1134987379439861884),(961,1143994578694602878),(962,1080944183911415920),(968,819735405523927094),(971,1035908187637710950),(972,684627416702812184),(973,1008886589873487968),(974,810728206269186100),(976,657604719426961424),(980,8523251547150365327510),(983,75566940541927557186379798),(989,69825498587215),(994,4422080338314117699579800034803847),(998,8523620393),(1003,1121500773102297223),(1008,486444288650321940),(1012,67627347927078),(1017,824258248953725061),(1019,9408961006405741690977),(1021,9408924972110828724393),(1023,1031448572636463213),(1024,450613),(1025,9224493560170953719986),(1027,9335174030110769250488),(1029,76473782525632611971645460),(1031,8117513229724589768740),(1032,250091091644622525645348741157),(1033,8892371076208741654664),(1036,76473745654667421699965096),(1038,9076883578782177681577),(1042,486444289657053225),(1046,22541666254855),(1052,454900949786730537),(1056,1819524072674402333),(1061,138548934582325),(1065,204820),(1070,18135842856281024290144260),(1071,18135842856279375626797062),(1072,1117012568181407864),(1073,9150409303414520447096),(1074,486444289120182308),(1075,1116972980930379896),(1076,450610),(1077,8560329705973257527462),(1080,8523669598),(1086,162181857787948),(1091,33551012273072582468943916),(1096,1842002485707948036),(1097,62125158727705),(1098,15089900568137686990852),(1099,633894820027031418338370387996),(1106,491575),(1107,6912983122),(1108,1139547059998621724),(1109,76473782579684608089497653),(1110,6936804533563372576901),(1111,69827377741886),(1112,8523849783),(1113,69825297276990),(1114,13355458582),(1115,6912770056),(1116,6912983062),(1117,69827377766455),(1118,314454301432251563378183651334),(1119,1071984270166614182),(1120,572024230469492798),(1121,72544293883936524698296489),(1122,8560329705973257527465),(1123,77380661420844622678540462),(1124,1153061708313116883),(1125,66498963579883003948712076),(1126,1677901841),(1127,67624126308374),(1128,69825297047574),(1129,6308651030),(1130,34088551882774),(1131,4161200181),(1132,1153061709319864540),(1133,69827377725500),(1134,45633289560089),(1135,6510133273),(1136,1148557009912430812),(1137,6752269527285920596103),(1138,60480052568134),(1139,633891797232867035849656401960),(1140,201766424133708),(1141,92369245175848),(1142,1148557009912299708),(1143,833250051756556328),(1144,9408979012007419617453),(1145,59928753053766),(1146,69826371108934),(1147,1153061709319864508),(1148,55531914371117),(1149,69827176415287),(1150,1148557008301686972),(1151,32989040255012),(1152,84122639171612),(1153,30240126828564),(1154,76473782309401008938811440),(1155,756688860037414952),(1156,1116976830227611700),(1157,9445872508951536042172),(1158,1143998427991883828),(1159,1080948033208582196),(1160,3320765255823988736044),(1161,846777897163399315),(1162,103366442524819),(1163,896315842521899142),(1164,9408695262688423854230),(1165,633901773564567414845756317716),(1166,855784545856987271),(1167,55529901023268),(1168,140754468380829),(1169,1564720),(1170,833250047327371304),(1171,6825997952930667626524),(1172,105015844151461),(1173,8523620432),(1174,1153061709319413917),(1175,8781695141206178586793),(1176,76776124413265903276703772),(1177,7010591510958125162646),(1178,1148522920622260386),(1179,8412399913481976782872),(1180,8117450201325408387220),(1181,1148557009912398008),(1182,9445854497302006636713),(1183,76473118411300978417803400),(1184,633901772789227611178028793876),(1185,69825498669118),(1186,950360688727212182),(1187,1148519070989205558),(1188,140204712927420),(1189,572019281996005438),(1190,70126220762169645747732615),(1191,1837538472190640187),(1192,77380144857964063808397509),(1193,1040406),(1194,9371635123209427206198),(1195,572025878662783005),(1196,32989040254996),(1197,454896551270359060),(1198,7583809577),(1199,69826572116009),(1200,1450044),(1201,1121498015665127448),(1202,9408969982265559056532),(1203,68727060545581),(1204,69822679760934),(1205,454896551270432809),(1206,9076816018191502762162),(1207,1108009767845454002),(1208,68725651243059),(1209,69825498595398),(1210,7584096350),(1211,8523751521),(1212,33854018585810625662386222),(1213,90712930852902),(1214,13221101638),(1215,8389001245),(1216,1450039),(1217,572013784034893865),(1218,1040432),(1219,486445391383273513),(1220,828761849185075261),(1221,8523751465),(1222,1080947481975791640),(1223,34088551882790),(1224,9445881522749001547998),(1225,83572547723273),(1226,1139514621251829917),(1227,463926290647785513),(1228,76171182117838041390874820),(1229,1139514621721690274),(1230,77682818845547915690410132),(1231,9224480046622017282231),(1232,454892702644117542),(1233,8523849822),(1234,67627213692964),(1235,115461875466333),(1236,626453277144609765429198618758),(1237,828762948898160788),(1238,310770916827136005),(1239,76171182117838041390874757),(1240,62129655382057),(1241,8264965587876461969504),(1242,69822679785510),(1243,8855464076159572877366),(1244,7584096348),(1245,9445818464106941382829),(1246,633901471333153050184327495884),(1247,1148555905367113890),(1248,8389042224),(1249,59380406312996),(1250,508960088904769561),(1251,43985163067417),(1252,896278454763593753),(1253,51681744576537),(1254,30240126844950),(1255,572010483688071193),(1256,72542264363739312596500505),(1257,68727664943149),(1258,204808),(1259,335897),(1260,98967321215001),(1261,131952670539801),(1262,139649252048921),(1263,68727060471849),(1264,38487470710809),(1265,38387896282777701094899756),(1266,1548415),(1267,563017029805252677),(1268,130298906689572),(1269,756690501184462857),(1270,77380144857964065217847501),(1271,846777897297813668),(1272,571996610207115187458072174742),(1273,1040433780048076967),(1274,130300517498972),(1275,1121496924677243028),(1276,6510313489),(1277,563009333827764284),(1278,851279847053607069),(1279,563012082607030325),(1280,1143993478645817425),(1281,1157562001888608368),(1282,9194119188),(1283,508962286787174438),(1284,1121499673590669445),(1285,756695457309204614),(1286,828761849185280148),(1287,26391030841351),(1288,1121499673590669476),(1289,92368640614409),(1290,138004615635100),(1291,8707894651363545030829),(1292,69825297104947),(1293,572008833883758630),(1294,45084674809881),(1295,10134208582),(1296,30238247550983),(1297,9999425558),(1298,125358017388679),(1299,450598),(1300,9445881522749001547966),(1301,13826056326),(1302,29138735923205),(1303,1677885445),(1304,8523317296),(1305,1080956276055982120),(1306,925793),(1307,14831853662),(1308,13355458585),(1309,69825498497046),(1310,38486598270998),(1311,38486598271001),(1312,1044961022799282309),(1313,4698038294),(1314,2751668246),(1315,8892402629997261094972),(1316,1144046262788087982),(1317,454892702174330888),(1318,13826056359),(1319,62870636653085369849487502),(1320,563000534983155732),(1321,4612100382582011830297),(1322,69825498677328),(1323,29138736037907),(1324,9076653869361651695667),(1325,29139004497928),(1326,7583793193),(1327,2751668244),(1328,1564732),(1329,9408965512754617892924),(1330,1144006670839177256),(1331,1126035161940942995),(1332,1080949675764555804),(1333,4868332964280174423327107244474504),(1334,76473745654672370307825840),(1335,450608),(1336,3691421734),(1337,563017031214735452),(1338,563017031214342189),(1339,1135011022027194523),(1340,828761849185075327),(1341,4026867729),(1342,100617461989529),(1343,8255160390),(1344,76169374120719644240347284),(1345,9445872513899875238061),(1346,139654687866976),(1347,26391030841369),(1348,130299712094256),(1349,9445818464106941358256),(1350,10939990167),(1351,8523669529),(1352,60480052420678),(1353,60480052314134),(1354,62127104729096),(1355,572024230469492830),(1356,17047216301),(1357,1121523316177813670),(1358,10201784453),(1359,66497856833787026402869393),(1360,631419243840446821342454792354),(1361,1135012122142802076),(1362,60480052568102),(1363,9335079424828760301736),(1364,9076694401758298259591),(1365,77380587633869427754893516),(1366,38387490413869084560539692),(1367,56630419439654),(1368,1153061708312854623),(1369,519994060654237900811665399933),(1370,828761849185206425),(1371,69827377872990),(1372,563017031214735420),(1373,9076870067985174544455),(1374,105011884302430),(1375,9076626847213795205143),(1376,846777897163571353),(1377,8523251547150365376687),(1378,56629546762262),(1379,1153060608667295932),(1380,1153061705090981983),(1381,9445872513900143747260),(1382,8523849790),(1383,9076843046387410083975),(1384,9445881518900173889726),(1385,1022420481855627428),(1386,1022418282630906004),(1387,9408911461862038323366),(1388,69827377856604),(1389,43985028849681),(1390,8523224525002509566087),(1391,6912884758),(1392,131953610063895),(1393,7382818854),(1394,828762948898070655),(1395,1135011021691650204),(1396,828761849185075237),(1397,8449437547608159715461),(1398,9445881521099733713007),(1399,9445881521099733065791),(1400,9076874545743393079471),(1401,5192928284427833802651850625007769),(1402,9076626847213997645974),(1403,828762947891413055),(1404,572019282331623472),(1405,131951059410985),(1406,62129655119889),(1407,631424381885793091214239760504),(1408,66497856797758229383905413),(1409,56631627399206),(1410,6913040422),(1411,1040509),(1412,1080961229026295973),(1413,633902378470018916152197423266),(1414,9408961009155191931064),(1415,69827377872958),(1416,1135007172124975158),(1417,633902378211998707192077582498),(1418,77380587570812985120686244),(1419,8523276341),(1420,68726255394893),(1421,77075810226508334890238102),(1422,1040444),(1423,3557163037),(1424,563012082606669841),(1425,68727060865041),(1426,8523259933),(1427,250093509938992619872183500836),(1428,126455917371444),(1429,77380661434359819607163062),(1430,218259366526980),(1431,27179868236),(1432,7583809553),(1433,1148554810351878313),(1434,77078319244940828349309135),(1435,98966516506685),(1436,441403896880578610),(1437,77077913371508819166044296),(1438,9408924972107674493094),(1439,6752265019837868179496),(1440,8389058589),(1441,6752319063033396625460),(1442,3691421725),(1443,68726724976693),(1444,77078356174451172697350306),(1445,9408924972111030050985),(1446,1153060609606516893),(1447,120960373129285),(1448,563012082606710825),(1449,1548336),(1450,7047444454062500708488),(1451,846777897163571333),(1452,563009333827960868),(1453,69827377856572),(1454,62128917086216),(1455,1080994217999302821),(1456,633901773785977887723682726069),(1457,31131979875570177766735876),(1458,9445881522749001416894),(1459,609136625549358410579149946928),(1460,633901773084911518939671339176),(1461,91812442480676),(1462,115461875015701),(1463,1837530776884428881),(1464,15944596389893),(1465,495452590638030889),(1466,8389402715),(1467,9445881521099733065823),(1468,1148554809748234424),(1469,4161200147),(1470,69825498669085),(1471,1080994217999442092),(1472,38487068172313),(1473,1153060607593251003),(1474,130307430326437),(1475,463924642386993193),(1476,68726255132717),(1477,1823973793681547270),(1478,572019281996062790),(1479,34155881006742070077235208),(1480,508962289739964441),(1481,68726725271643),(1482,247725470047715335),(1483,1144034165945630846),(1484,9371972879435973804068),(1485,8389533741),(1486,563012082607079492),(1487,572025879736918076),(1488,68916889231285583149793437),(1489,7449477167),(1490,68725651243067),(1491,68725651234845),(1492,69827176046639),(1493,69825296998447),(1494,9999425544),(1495,74960337607122626161082516),(1496,37480832969667857997201452),(1497,37480832969667857997201457),(1498,90712461066248),(1499,486444287844851717),(1500,19042574141505591390339090),(1501,572013782222954537),(1502,30239858483222),(1503,69827377872993),(1504,8389361709),(1505,8389361723),(1506,454893802491289620),(1507,56631627227183),(1508,59380540940324),(1509,56631426277455),(1510,77380661380308928101482672),(1511,59380540940356),(1512,22542538801177),(1513,1783478784793124940),(1514,55531578957860),(1515,2515249074903823188992562502352900),(1516,77380587498732848476881044),(1517,1837537375027994718),(1518,56631627014151),(1519,1548350),(1520,1564861),(1521,1153060609606779071),(1522,69827176439887),(1523,631425591586668718407550746814),(1524,8523849787),(1525,490947890089598984),(1526,53331616120840),(1527,1918587497101152796676),(1528,108312969494662),(1529,4612140933121606918180),(1530,1024059),(1531,53330877554705),(1532,30239321432071),(1533,22542538678277),(1534,1026940575633997924),(1535,6510329935),(1536,5192923329041194566386265514852509),(1537,454889953395154949),(1538,26391030824985),(1539,9297974246605583335548),(1540,91812442480648),(1541,90712930852872),(1542,105011884277854),(1543,633901772789619494721535385668),(1544,14610325770565971460142),(1545,385041),(1546,124801348304932),(1547,9408979023553701355727),(1548,9445881522748665594029),(1549,68725986951197),(1550,5645374791625588056116),(1551,1148557009375428796),(1552,33853944789827131569438764),(1553,15053047628335000698926),(1554,16644833305),(1555,77078097884011944036024486),(1556,222105241526313),(1557,76473708490929757775700120),(1558,8892375605650314944687),(1559,1148557009375109293),(1560,43985028849689),(1561,3691372585),(1562,8389091383),(1563,9408947493957323702462),(1564,4161232925),(1565,38386863166017186210103340),(1566,344405803104585886079212463322358718152861),(1567,55530034888709),(1568,56631627382820),(1569,9335169515515287289976),(1570,463926292258414633),(1571,131400163344478),(1572,42540427923886377437964624076519784605),(1573,75264044833085625088704680),(1574,1139547611097522360),(1575,8523620444),(1576,68725987065885),(1577,1026940575633998021),(1578,5192923328738667914020240177209492),(1579,68727664812061),(1580,1148557009912430780),(1581,14966071376),(1582,77078245480477032680317118),(1583,6510329873),(1584,1564849),(1585,103366442524835),(1586,99515802632220),(1587,1080983771162443888),(1588,8389115933),(1589,68726725247067),(1590,8389001261),(1591,12684501033),(1592,5172638446277990208757447295500478),(1593,633902378359608698477062373582),(1594,454892702778163205),(1595,66498484090639526938181777),(1596,1153061709319905485),(1597,631425893781140035533712720034),(1598,6789217068525882196125),(1599,1144046262788169902),(1600,1677901831),(1601,34088551833622),(1602,3691372566),(1603,6913040431),(1604,68726255534157),(1605,14647174186978827886598),(1606,572019281995685913),(1607,130307430326404),(1608,6510215247),(1609,794703),(1610,56630218186820),(1611,224851805790212),(1612,91882494582086001410482192),(1613,8560081976655523119113),(1614,56628540227631),(1615,463901001544548359),(1616,2089231806845254059076751080964100),(1617,56631426162767),(1618,14462814868921438027822),(1619,38085295888482371839295534),(1620,5172623571047844377542671662915746),(1621,68725651431484),(1622,68727664902197),(1623,14966907014),(1624,14966907031),(1625,119859250946199),(1626,794716),(1627,1157563659545428159),(1628,88859811125189552046923799),(1629,8744788136213368578196),(1630,515044718053547161499015979150),(1631,8523317303),(1632,69826371108919),(1633,563012083211083824),(1634,77380661434355418943291554),(1635,9335178533710866424028),(1636,14965948486),(1637,9445872513900143747292),(1638,74357498236005667568926854),(1639,563012082606833724),(1640,563012082606833717),(1641,69826572509281),(1642,9408979015306290381007),(1643,8412539555860442194052),(1644,68915560935102388437680260),(1645,120960977502356),(1646,6912983078),(1647,6789226034488081432639),(1648,6789226047684301611105),(1649,8892375604550803300525),(1650,1153058409375654072),(1651,77077913344508114605703313),(1652,1153058409979633848),(1653,794704),(1654,1085497268072390820),(1655,9445854497302611009720),(1656,1153058409375260841),(1657,1121526065091354820),(1658,815243901531111464),(1659,9187519006128649724039),(1660,5192923329041046978916280154488848),(1661,9335174032860353700024),(1662,8560118009301034123397),(1663,1080995317645303982),(1664,5192923331761462132468469508546741),(1665,1121527164602982497),(1666,1153058409308528824),(1667,572025878461669447),(1668,3468393252709913010180),(1669,6912868360),(1670,1148557009912316094),(1671,62127104794641),(1672,68727060832333),(1673,56631627276329),(1674,633901773084767401552370876584),(1675,139100570427549),(1676,29139004497942),(1677,4697825299),(1678,76473450434700800018350225),(1679,9445881521099398504670),(1680,9445881514501254799550),(1681,9445881516150522241214),(1682,463926291520200745),(1683,1067452079008948356),(1684,77078097838972647616594086),(1685,1139548160517439645),(1686,3689632565710375133188),(1687,68723033915428),(1688,4161085457),(1689,1080994217999245484),(1690,4612240016713468903485),(1691,72846340682231216505757705),(1692,74357498236005667501842567),(1693,9335137996365948010660),(1694,71637304344289428509073540),(1695,71335183677961894706487477),(1696,81917643235378),(1697,8523669601),(1698,9445746397715199426717),(1699,6912417811),(1700,1040457421158686884),(1701,69823015346224),(1702,9408852908469007302810),(1703,68727060373533),(1704,69822679785494),(1705,69822679785497),(1706,7584202769),(1707,1135039063399170237),(1708,62129789599785),(1709,72845344589573134576918664),(1710,77380144848956864486310063),(1711,1117020816129425449),(1712,70126147164355531113824388),(1713,4161183773),(1714,1148557008301424797),(1715,70126220762173494038659208),(1716,218257822990340),(1717,69826572509285),(1718,9335137994716412084412),(1719,1148557009375502556),(1720,13503584177088541343783),(1721,9335174032860353724600),(1722,1148557009039925468),(1723,140204713017569),(1724,8523224525002509721750),(1725,7583793169),(1726,68723637919792),(1727,5132066196407398453069165263569008),(1728,1153058409979240617),(1729,4169423583349311971369),(1730,98967322140813),(1731,846777347407683732),(1732,1031424932129874068),(1733,1044961022799282325),(1734,8389115957),(1735,51680737804310),(1736,255032272667680624427061526532),(1737,1144046262788145329),(1738,70126220762169095992148113),(1739,75264081708555524902273188),(1740,7382818914),(1741,8523251547150365376678),(1742,9408911461862038323398),(1743,1837528577726980174),(1744,9224412492627606724791),(1745,9408924972660920205478),(1746,34155475169369098174210094),(1747,596758434119240263244606505128),(1748,71335183677961894706446504),(1749,7382818917),(1750,88859848212345678522023942),(1751,1040457421293019305),(1752,563017031214538822),(1753,1121496924677243037),(1754,981897982155882520),(1755,99516138307731),(1756,51681207705622),(1757,51681207705625),(1758,77380587633858430155210914),(1759,76473413523137769741950997),(1760,6789217068525815013509),(1761,8449626711987856973988),(1762,29319771904421380357472300),(1763,563000534513369133),(1764,45083668135943),(1765,30239925518361),(1766,990873288190853190),(1767,828761849185247365),(1768,131399223705680),(1769,69826572156969),(1770,30238247649288),(1771,609136625549358419928757354630),(1772,51680737804313),(1773,1450046),(1774,9408965501757622247602),(1775,9076653871010986516646),(1776,9408979012556504359090),(1777,14026547294),(1778,56631157514265),(1779,572013784034893849),(1780,1121526065091354845),(1781,138003474841748),(1782,103907406004260),(1783,9445872508950931742893),(1784,9261094287949012394078),(1785,10846928735012546469897),(1786,51682549637139),(1787,8560113501852780404871),(1788,62129185644621),(1789,10773348927599706152964),(1790,6912868420),(1791,68725986533393),(1792,8412706204991989383300),(1793,6913007638),(1794,4612194980717128024093),(1795,1135033558256828438),(1796,9408884439712303276198),(1797,1040439),(1798,67706598095883976588689504),(1799,563012082606768164),(1800,563012082606833700),(1801,1148557009912447198),(1802,30238247559175),(1803,62127776063527),(1804,279804977871408416812245041188),(1805,8523726939),(1806,8523726873),(1807,745497),(1808,572017629976780822),(1809,4685900878472160854060),(1810,1013429776952729733),(1811,124809335308436),(1812,6510329933),(1813,1121532109115932726),(1814,136905304703000),(1815,1139547611097129129),(1816,30829305680793252013326340),(1817,2140029502323630850052),(1818,16322195845417701916852228),(1819,2089330841746017833618149363326980),(1820,201761591705604),(1821,6308904967),(1822,71939646596753318401589398),(1823,76775645023141753464930473),(1824,8892402627796626940069),(1825,161079661477892),(1826,30224768984008543076139012),(1827,77380439978821254500040758),(1828,17531416839961858464342022),(1829,62129789739056),(1830,136905774579814),(1831,1008926177124515936),(1832,3320765255821304053764),(1833,222105375793193),(1834,6510207044),(1835,1153060608667254963),(1836,8744747577974843482260),(1837,71939646596761015184359593),(1838,8523220020303169265814),(1839,3542193746400837730332),(1840,247606143699950350403966746630),(1841,8707908163811694452869),(1842,572024230469533775),(1843,8523497551),(1844,103915929854108),(1845,55528894382125),(1846,1031427681043259561),(1847,217709812637772),(1848,13503521126143398363185),(1849,75262642858011976906588310),(1850,1031424932129742981),(1851,77078245444448234050519202),(1852,68727664844845),(1853,990907379897245829),(1854,572025879736934462),(1855,34088551882777),(1856,6308904985),(1857,454892702644117512),(1858,454892702644117529),(1859,14831984737),(1860,6912983095),(1861,1071983720276615337),(1862,13826056329),(1863,1148550411634647206),(1864,9076870068535266394247),(1865,8523595831),(1866,30239321432084),(1867,4990062091780815605130976052953223),(1868,33551012259561783922475052),(1869,743162665576996924),(1870,3320765255824324354092),(1871,1144050107320090726),(1872,463901001410486280),(1873,88859811120683203371794438),(1874,45082728497159),(1875,37783101318059662709833774),(1876,463901001746030617),(1877,508963389251592217),(1878,68726724984891),(1879,62126568210473),(1880,10847144912193042309126),(1881,9445881521099197178046),(1882,6912663593),(1883,1071984270166507591),(1884,62129655382033),(1885,32946733884750297332498436),(1886,74356280566225577107046494),(1887,589329282504707861550000816222),(1888,55617340012335922936791142),(1889,255045269358156281734655688708),(1890,315282213036040214),(1891,29139474292756),(1892,67076786372627),(1893,1062975421308764293),(1894,51682549882899),(1895,55528894341140),(1896,8523620407),(1897,69825498374169),(1898,9076653869361651949734),(1899,1466423),(1900,224854221955118),(1901,69825901346878),(1902,8560104494653659881605),(1903,31131795439656287464644612),(1904,9076622340864583655447),(1905,589329282504707861550000562270),(1906,7382818910),(1907,34156176249234388490338350),(1908,6912983091),(1909,5192928283521914457924095098699982),(1910,4058747622506346389541),(1911,55531914207237),(1912,554652452634508220337224466528),(1913,105007051874329),(1914,103907406004244),(1915,98417364140085),(1916,68723436593188),(1917,34088820334630),(1918,10134208594),(1919,572024229798355023),(1920,16644243553),(1921,42540468506038256227227899320390058008),(1922,2545884884747247853574),(1923,3689691126247949647876),(1924,8523849781),(1925,8523669595),(1926,33853944789819433645621292),(1927,9408663735840623763606),(1928,722987208006830026910370938884),(1929,8389492795),(1930,30829748465705265861550086),(1931,55528357437448),(1932,1324114369231257619),(1933,26391030702085),(1934,9297992278594801811480),(1935,76776124413251055037677592),(1936,118478493701241618152095750),(1937,29140078370836),(1938,490917101146767368),(1939,572019281391763503),(1940,1148550411634647238),(1941,9408695262138332397718),(1942,26575626284),(1943,319793509916024868),(1944,1157565308946219104),(1945,1819483389938769961),(1946,1107989974287311011),(1947,45084674809875),(1948,4563738631),(1949,631425892858600168764686409824),(1950,76167972019532010070442038),(1951,77380587593330983257538729),(1952,9408979015306290380975),(1953,1085497268072390852),(1954,54407786769205916978675764),(1955,70126220762173494508462216),(1956,51131451678741),(1957,734156016010969188),(1958,981897982156111924),(1959,6936800029964349153428),(1960,67706782689426603701436470),(1961,222105577119788),(1962,9408924972660920434886),(1963,5132068672287477190466749028606100),(1964,631425893006340754539971584148),(1965,981897982156128310),(1966,5132006769845051414129811208454160),(1967,1035947774888738918),(1968,9445818460806795624559),(1969,9408924972108949561510),(1970,13355335702),(1971,45083668160519),(1972,1085493419445690537),(1973,43985162919943),(1974,981897982156013608),(1975,42540468506031001307061979663152914580),(1976,88859848212345678522023959),(1977,68726725247029),(1978,67623992074276),(1979,1837518131426869317),(1980,5192928284126082183797983338430668),(1981,247606748421128088847904817158),(1982,222105442885678),(1983,756690507694317608),(1984,563000534983155748),(1985,77078356169959117942071416),(1986,671751),(1987,101167217795220),(1988,42041906563379013144303608042341171345),(1989,1153061707239112815),(1990,5503377415),(1991,8389115963),(1992,1040457421158785193),(1993,77078356084381381655658592),(1994,279801652587444636142385905670),(1995,9408979012004332454045),(1996,1085469776657326242),(1997,3557007385),(1998,631417430230410524706970222739),(1999,76775239046128054444212326),(2000,67706081564503874487107636),(2001,77380661434359820211175599),(2002,77380587633858429484122274),(2003,6678405983748827086872),(2004,8523224525001905586323),(2005,1157565307067269232),(2006,77078356138428422992240802),(2007,1040432131384615062),(2008,7583809583),(2009,7583752239),(2010,72846303856306409681731734),(2011,10847144917140509089798),(2012,1139511872942481555),(2013,8523251547150365376681),(2014,6789194545579406163977),(2015,572024230469156911),(2016,490925348289396781),(2017,1819524076835577909),(2018,906210496653181138926179958844),(2019,77380144799411771899764896),(2020,76473450434700800018735264),(2021,69827176136751),(2022,572019282331172911),(2023,6789226070776596316262),(2024,631425893781144539133340090488),(2025,162184005533772),(2026,2515298598551167508531403343396908),(2027,9076843046387410321542),(2028,9187519004477435986054),(2029,628947897750361596845895303334),(2030,633902378470293655521213210786),(2031,1823971594524049412),(2032,77076068480927015890100386),(2033,72541784865505680842326128),(2034,5152348603289343715875113227534486),(2035,1153058409308160169),(2036,9335097462319832473769),(2037,74357830281905344559308966),(2038,3691192340),(2039,9335178533710396661980),(2040,4848067889464883355353859535077400),(2041,9408884439714383716527),(2042,9408961000907847622825),(2043,139652943691981),(2044,623994323909329235073576566948),(2045,5192928284427612446227116366004372),(2046,572024230469533743),(2047,9408979025202364457129),(2048,6936804533563708219540),(2049,6789217066326523355284),(2050,508963389318815791),(2051,631419546256495266526410383522),(2052,9335137994713458876569),(2053,9408956494009484279928),(2054,9335137995816191828137),(2055,69826572550191),(2056,34154294447127496210038788),(2057,1044962118283944007),(2058,76775977064509790529798294),(2059,1148549312122773638),(2060,3320765255824860921860),(2061,9187519004478375534726),(2062,1112516666678870180),(2063,77682892871240829436764310),(2064,609126650177158998776142250116),(2065,69823915520293541906776200),(2066,69826572509206),(2067,623994324093756122520821670036),(2068,69825901371474),(2069,283750966988161028),(2070,1153058409173934249),(2071,74355727132375418844422291),(2072,75264524430416589580189750),(2073,1044936280432255139),(2074,3800434644936837709828),(2075,837766848812695697),(2076,69826572509278),(2077,270245116042616837),(2078,60480051945479),(2079,77380587633858429014261917),(2080,9445746396615621009568),(2081,486444291670319145),(2082,9445881522749001294014),(2083,279805278626961644643747430406),(2084,103907405889556),(2085,168798831305849955419877339571312467689476),(2086,77078356138431722064109730),(2087,851279296895164548),(2088,8560329707621518287023),(2089,626473226597592430477972045996),(2090,77380587593326032367927453),(2091,42540427923886377474907663915743109282),(2092,77078356138428975969394850),(2093,9445818463007429484711),(2094,633902378470253102782527930530),(2095,77078356138405333248000157),(2096,77380144848956864553672879),(2097,1044962114592628775),(2098,633902378470208066786254225570),(2099,15717659148632992979664900),(2100,22541666271239),(2101,27203708975707367282163756),(2102,77380587633869427754893521),(2103,860291444757594268),(2104,100066832850984),(2105,62127574925380),(2106,1819516375958724657),(2107,459401799561175046),(2108,270245118056177705),(2109,1677885457),(2110,8523751527),(2111,1130507972356915350),(2112,72846304058968943608799394),(2113,631409570884295840426261495943),(2114,1116985074617884692),(2115,5192928284427944672288918715408546),(2116,42540427933789898010556138600420335778),(2117,105016045519022),(2118,30238247665671),(2119,224857711657009),(2120,76471347307691621823561876),(2121,75868987556423631027691686)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2739457,get4 s2739457 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2739457 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3eb67d681870ff5 0x1b8284ac31d008d 0x19e43018315070a 0xf4407f85a5091a) (w 0x147434489730966 0x426618e8fb4a12f 0x496179812512a9 0x2e0e4cd8b83046d)) (q (w 0x61c40f861915ad 0x3a3472d4ad78306 0x426e117861d1026 0x4c00b800d077d) (w 0x427e33886cea13b 0x428633c82c7200d 0x428e0eb89351b36 0x20d2852c27b1c7d))) (q (q (w 0x412482b50a794be 0x425a824c6890a1a 0x42a6286905503b6 0x1a242868ef520ad) (w 0x4c446e89ea9deb 0x27ae1f6854091bb 0xd741d88ecf0219 0x1ac41487db0e4a)) (q (w 0x4c4082810f00e6 0x297c41050ab8256 0x42a685490ab215b 0x42b2855cf1713c5) (w 0x23748564ef59dea 0x429c85486651dea 0x1c1c84248dda0b2 0x297c41348dd91ba)))) (q (q (q (w 0x3bd425d90849deb 0x6444a048dd91ba 0x23742d890849283 0x3bd652f87f491bb) (w 0x3b1c3dc48dd91ba 0x1c1c0c887bd2092 0x1f043df87c90b62 0x313246ec8dd0fa2)) (q (w 0x237646e88570656 0xed216cc2b905b1 0xd441ad8c29021a 0x3b1c031836e9d8f) (w 0x64416c895b0262 0x3b1e082812a86df 0x3b3c16d819710b9 0x41261d883951d9f))) (q (q (w 0x20ba842c10f0965 0x237452f90a7946a 0x226425d8872a153 0x42be14b8e84a15b) (w 0x42c644084bb10d9 0x42be85890af2159 0x42c641884bb104d 0x2114859c4bb1075)) (q (w 0x237485490b1215e 0x42be01f81cca153 0x1d1439e8a0703f2 0xd441ad83b5072a) (w 0x281e14b819112b6 0x143450388ed0fa9 0x256c1a7835d0f72 0x1efc3e487cf0b0a))))) (q (q (q (q (w 0x237485487d10f82 0x17ac6f4881891bb 0x42a624b8da092b7 0x16ac2f58da71ad9) (w 0x42de07f8b2ca16b 0x3db285cca650a81 0x3db285dc4fb0a12 0xf7c2fb82372152)) (q (w 0xf9437d90bb0d96 0x11bc85c86a31fe6 0x16b4858895b105e 0x297c41887f51046) (w 0x18fa1efc8dd0aba 0x340c14b846f0c06 0x256c3e387cf2153 0xf7c3e887bf0976))) (q (q (w 0x187432b43df91ba 0x256e28e8df091bb 0x2a0e3518a8311b1 0xfb4684849312e5) (w 0x30a26f8c06b08ba 0x1f8443f50b186a2 0xe1452c50b99086 0x150252cc3b105ae)) (q (w 0x279436750bd8f76 0x33b40c887c8a17f 0x1b441a7824f05b6 0x10e461d50c18be6) (w 0xed44a186e10506 0x1c5486087a9070a 0x150471484dd217e 0x1f5428e895b0a7e)))) (q (q (q (w 0x256e79185390d16 0x24d42898a371505 0x430635185c11a3e 0xd3c5a6cb4d0f71) (w 0x1f3c14b83b7163e 0x1ef43df90c12187 0x1f843e450c58d46 0x34ac3d485d30bf2)) (q (w 0xed41a787b9070a 0x1f3c14b83b7163e 0x256c35190c50dfa 0x10f474c47a98f7e) (w 0x12dc0d584931166 0x147434f8e290966 0x7fc249891092b7 0x174c31e860304d2))) (q (q (w 0x2414695846d08c6 0xd3c1a887b9070a 0xa5c1db8b1f076a 0x1a8c86286fd0f9e) (w 0x1a243df895b0faa 0xccc79187a901fe 0x1ea634587bf0f82 0x1f0a4adc1db046d)) (q (w 0x1ea61ef88530f52 0x17cc2fc82972171 0xc441c289f1076a 0x19cc33a85d3061e) (w 0x1a2484f86cf0da6 0x1c2c37e88789d33 0xec483a83b4a173 0x3efa862c10d20eb)))))) (q (q (q (q (q (w 0x63c7514fbf872a 0x23407b8162a18f 0x43260c7872481ef 0x432e2fb83c90b01) (w 0x4336385898d0fa9 0x1a2c1998e990f7d 0x29641a788fd219a 0x1a243e087bf01fe)) (q (w 0x1ea43e384ff0f86 0xf7c345833310a6 0x296634a834a87bf 0x42d474cca5d0f9d) (w 0x13fc16d81910f92 0x1efc3e087a90f8e 0x254c3ea50cd90a6 0xf7c866834f11fa))) (q (q (w 0x214c3d487c709fe 0x1ea62da8cf087bf 0xc7c80f8fcf1fc9 0x23127e7c1d70b0a) (w 0x3f962da901b00b2 0x84c67e8253036d 0x310e27d8c42a037 0x375a866c26d046d)) (q (w 0x5a26ebc1d70d12 0x1434867c4fb0a12 0x4ac77083b0a1a3 0x4c41408c9a9dc3) (w 0xa4c0864c9b876e 0x15740d48a40a1a7 0x123445f8ebca1ab 0x22cc36d83850c06)))) (q (q (q (w 0x1a2428e90970cba 0xefc1dd88c49d7b 0x42968528e8aa12f 0x2966d780a51d15) (w 0x4154155848511b9 0x2a0c83250d78e16 0x436627f86ff1f2e 0x3b3a86dc3e30025)) (q (w 0x4147ef50dd9efa 0xed27efcc750256 0xe141a983610406 0x4ac07f83151dc2) (w 0xd4c1b0874c8407 0xec486983b6a1bf 0xf0c2348420a1a7 0xf1448f44218bae))) (q (q (w 0x1da248fc19718ea 0x12cc59684931bf2 0x438621183ce98eb 0x3df2871c0210ad5) (w 0x431686290d3043a 0xb5c76780430971 0xedc14982890e9e 0xcd420985f70f92)) (q (w 0xd3c3dc837f1b6a 0x1f3c28985330a62 0x35dc47e90d91506 0x1f547d686ff09ee) (w 0x1ef43e183df12a6 0x10e42984ff0f82 0x247c3018e8b0f91 0xe5c29787250dc2))))) (q (q (q (q (w 0x1f3c86281170226 0x214c3e083df0f86 0xb5c32f834a8973 0x1c2c2d99057069e) (w 0x1f0c34487bd0972 0x214c27f87c107be 0x24d416383148973 0x4364541837f20af)) (q (w 0x12e43ea86ff11fa 0x1ef427f804301fe 0xf7c3e181d70d12 0xadc16b404390a6) (w 0x431651a87c68973 0x14742d989750f9d 0x1f3a872c1d71d7a 0x43943ea8fad218a))) (q (q (w 0x1f0c1ef80430f8e 0x19e46cd404390a6 0xf4430183850b52 0x12cc25b81ab1166) (w 0x439629783df8d12 0x22cc3018abb0961 0x3adc5c050e78dc2 0x1c0c0888e210c06)) (q (w 0x418c0d547038222 0xeda6c7c9cf1b1e 0x3ade1ad82db0476 0x363e28e81111b1d) (w 0x10a831c38f1cfd 0x10e42987c11002 0x46c17e8049096d 0xd3c1ae8b4ca1d3)))) (q (q (q (w 0x40fe286903e969b 0x111c2458e25079d 0x2f7c367448b8846 0x314c22585a89c4b) (w 0xdf4211848b13e6 0x1a942548c550aaa 0x41b41ba86710ce6 0x122e27f855518aa)) (q (w 0x168422880131455 0x12a44f983c90b4a 0x19a433986a70d4a 0x2312836c5af0aba) (w 0x311c75f4f659eca 0x303433886750d2a 0xffc7fb4c0d8d2a 0x113c2d44c479556))) (q (q (w 0x19c4352853708aa 0xdd44f98c470cd2 0x14de2a38c5506fa 0x3a2c1e8860311e9) (w 0x13fc83648f59b5e 0x85424b8cba988f 0x11441388acf0026 0x36bc7458e3f1bae)) (q (w 0x31562d7855d0d12 0x3472432c19110c9 0xa540fc4d1d82e2 0x1cc32681f89fef) (w 0x43ae14b8e828c9b 0x104400980170771 0x1932876c3cd0792 0x275c418464d852e))))))) (q (q (q (q (q (q (w 0x5c1de84a8a1df 0x1044009800d18a6 0x43c60ed905498a7 0x3af2879c9750fd5) (w 0x60c87850f583ae 0x43de2d990f4a1e3 0xfdc1fa83c32031 0x43e61e78deaa033)) (q (w 0x304287dc041096d 0x12dc0d58b2d087a 0x43f61e683b89823 0x3c8287fc1911d45) (w 0x1d741e34f218e3a 0x440e20a83f2a203 0x3202834c10f20d1 0x9a44595105821e))) (q (q (w 0x304660881ab0966 0x3f3e2da8fcf19e1 0x111c1e780071455 0x17c42f58a6d1c4e) (w 0x31240e982a11fd6 0x18742d886811802 0xcac383850d20aa 0x12ec4bb883a9803)) (q (w 0x441e1e089e09893 0xec4884c38b1851 0x194719510b876e 0x4bc19a82930512) (w 0x95c1a7837f076e 0x35dc27f86ff0d9e 0x44363f887e30d46 0x2aac00a842f1195)))) (q (q (q (w 0x1a8c6bb90d90a62 0x1434344848b0a6e 0x359229bc5af0917 0x151c3db8b6517c2) (w 0x1a2429b854782e2 0x4486c8c548a6f 0x311c2878dd70d96 0x75c286855d1fd2)) (q (w 0x143c2a3848a8a1f 0x122e344806f0a6e 0x122c3fa90d91069 0x122e261812f00e6) (w 0x3dc7c4809121f1 0x3cb2287c50d02c6 0xedc29bc3b10526 0x5c4287834f0a8f))) (q (q (w 0x8547be8ef68a1f 0x11446c9825b062a 0x3a2c71f90a5014a 0x75c28785af1b5e) (w 0x20d43db87250e3e 0x17c039806f00ca 0x130c34486ff025e 0x1dcc064910d0916)) (q (w 0x10c06680d501a6 0x189c5308eb2814b 0x35947cb86ff069e 0x1f7c42d884d0d46) (w 0x34c3b980a50ffa 0x436442a40a58086 0x205444e87eb10e6 0x122c08580a48917))))) (q (q (q (q (w 0x29602180d30ee6 0x4bc03980651c61 0x35473f82fd071a 0x122e15a8111019a) (w 0x122a287c38511ad 0x29605280430b0a 0x40fa245c2691511 0x1a8c2868a8320ca)) (q (w 0x17c429881689513 0x1a146bb8d1f182e 0x42e43f887e30d46 0x1edc2d990d697c3) (w 0x207c039806f106a 0x2f8428689d5188f 0x1dcc02180d3014a 0x17c42988c5298ab))) (q (q (w 0x359668f8c171ade 0x315435186851aee 0x2f8428690b90192 0x1dcc02180d3014a) (w 0x364e831884c98ab 0x315440288791512 0x42e402180d317c2 0x366a052c773014a)) (q (w 0x3c040524be18372 0x315631290ec814b 0x150471480412095 0x237c70f8cb5025e) (w 0x2f5a71fc10b0a3e 0x15047148041086a 0x237c70f8cb5025e 0x313277bc51f0216)))) (q (q (q (w 0x3bdc43c4c019802 0x12ec06a87730d62 0x205277bc043014a 0x3e2654487f50c9a) (w 0x2a263f188051511 0x34c7c489d70fb5 0x16c456b90589f13 0x3e2637d87a91f12)) (q (w 0x17027cbc51f21e5 0x1f7c7cb904b8a1e 0x100c29a50598fc6 0x447ec506587fe) (w 0x189c195903f13e6 0x15742d68d0319ca 0x143436783751506 0x300286bc6a30df6))) (q (q (w 0x435c55585b115ae 0xdd45958d9320ca 0x3e2482c850d0d9e 0x12ec77b86a30df6) (w 0x10c06987730192 0x2e2a052c0a50d02 0x1d343ee851321f6 0xe4c14990d90de6)) (q (w 0x275441b83850712 0x1a8c45283b1076e 0xd3c37f810b0d0a 0x3bde3fc84ff11fa) (w 0x1bfc77b8d651085 0x10c0648d7709fe 0x1dcc42486850d46 0x48418a4d65814a)))))) (q (q (q (q (q (w 0x359451a883a9def 0x38927c4c0a51086 0x17041c286fd0d46 0x1dcc05288491f12) (w 0x2946b2883b0dce 0xd401880aa814b 0x8142cf4035879e 0x81633486710b52)) (q (w 0x411c3e48daf0f7d 0x103c011801d0c16 0x2dc08b84b107a2 0xe5c4a9865d0d3a) (w 0x1a7c2c2834b164a 0x1f0458b87c30a5e 0x1c7c08b8b2c8c17 0x1f3c30580429acb))) (q (q (w 0x8c16a460b814a 0x45c5a68e25881e 0x254c50c8695016e 0x1f0459283970696) (w 0x1f1c305870b0a5e 0x3e2605287d50086 0x1f52766c4951d99 0x2f4a305c0a50c16)) (q (w 0x2f4e714854116fa 0x3e22823c66505a9 0x404c4b94f899e02 0x25a445986e10372) (w 0x2c7a809c3910a3a 0x43c475e5059852e 0x2c943dc4ebd8a1a 0x12ec3e387c11d7a)))) (q (q (q (w 0x2942d887070faa 0x404a75ecf890c16 0x16c475e87c3056a 0x12ec3e387c10c16) (w 0x182e05287d51f12 0x24d43df81d71e55 0x12cc3e18d8301fe 0x1f2433d8491114a)) (q (w 0x10a42fb87cf0952 0x14c41a78db50be2 0x23f454185130a66 0x35dc27f86ff09ee) (w 0x1f0402180c90b0a 0x10e30580a50f7a 0x2943e780a5218a 0x13dc37e90c089ef))) (q (q (w 0x10c3e3860b0f7a 0x20043e14043814a 0x2943e0804309ef 0x3af68328b2a8087) (w 0x35e407f895312a9 0xc7417982d70566 0x217c32f8fbe9f13 0xec7c4882705ae)) (q (w 0x21e4439879b06ba 0x3c407684bd0fc6 0x217e02180c901c2 0x1e8e14b829b0f45) (w 0x3e2618e811d1f51 0x5b41c28b310f55 0x254a471c8e3123a 0x2a646994fa981fe))))) (q (q (q (q (w 0x251472b90a50952 0x75c18e8d790616 0x262c4134e578a1a 0x3ea443987e31cae) (w 0x21e438a8b2510f2 0x217e42f8043097a 0xf8c2d4845700b9 0x384078879a9caf)) (q (w 0x404e25e883a9f7f 0xac242fc04310be 0x1a5440542b19532 0x10a405c6df1432) (w 0x98c3a750a5897a 0xaf45bd8ecd0dae 0x2f1445e8495022a 0x240c4ac8243056a))) (q (q (w 0x1b5e08d8b948487 0x2132121c2b50486 0x20ec43c88bd962e 0x1f6a42fc85f214a) (w 0x270c4b54903964a 0x21b42e98864972b 0x2d3a86bcccb0d96 0x250441c8b4f8192)) (q (w 0x17ac821886ca1b3 0xd3c71250438ba6 0x196c82186d11016 0x286408981170d2a) (w 0x14bc59289530696 0x42644138127072e 0x202e02188051f52 0x202c2868b250fc5)))) (q (q (q (w 0x308e3a78c229017 0x429443c880b1179 0x429441d480b90be 0x202e02184bf1016) (w 0x1b3a42fc2b512d5 0x22a61a7835d1152 0x22f66b7896b1101 0x237a712c1b505dd)) (q (w 0x410e4458fa987ae 0x1952879c0d31fd9 0x310c30f89910892 0x24d46de85f30496) (w 0x134434388170d46 0x337287dc3a521f3 0x32bc2d44ab19562 0x32be0088183030e))) (q (q (w 0x369e2f585ab1b4d 0x4436336867b0619 0x1952887c6610961 0x215a888c7b708fa) (w 0x2d3c4124e899d12 0xb5c0118e36969f 0x1994330811905aa 0xf5c66e88a7096e)) (q (w 0x1244330880ea227 0xdfc19f8de0901f 0x125c6b78a830abe 0x3ba445e511589f6) (w 0x39a487c813f09f6 0x20c4744868720be 0x22a440b82cf0a72 0x22f6445851f0d46)))))))) (q (q (q (q (q (q (q (w 0x215a0a2c1450699 0x21147c1834d865e 0x3ba603787b29d13 0x19f23e2c0510f89) (w 0x61c2088f83892e 0xef41a250f9830a 0x5c00680131656 0x4fc35190f90a6a)) (q (w 0x445e64784a8868b 0xb341bf800901ca 0x2a0c46c867d067e 0x157c1a284fb092e) (w 0x1a8c1958c4d091e 0x4fa072cc790cfe 0x36d21a2c5c1222a 0x36f427d90cf1f36))) (q (q (w 0x39482f8e69068a 0x31e487c84bf0a72 0x19f2072c6a30cfe 0x2a0c2af837f067e) (w 0x4fc27d84971ade 0x422c19fc6a30b82 0x2464743459cd2 0xb7616e82cd0952)) (q (w 0x3a340ad81590151 0x19f42af8e5b1802 0x9e4244849705ba 0x2cac51486570a6a) (w 0x35bc46c86210542 0x143482a837d06ea 0x16f46c08b33068a 0x43e425f853901ca)))) (q (q (q (w 0x396351867f18f2 0xe1449a8e7f0f21 0x5c00680131b6a 0x1b3c2f984fb027e) (w 0x14e487c80e518b2 0x12fc63c867f0d46 0x17cc125865481cb 0xb764eb882282b7)) (q (w 0x195c2de832f0f86 0x1e5a136c3a704da 0x1fd46578809130e 0x417c00a800b0022) (w 0x23642e9826d1b02 0x56c1bf850d1ade 0x19fc82284bf067a 0x39430f8e130892))) (q (q (w 0x9b61ae87de81cb 0x1884367903f067d 0x1a8c09f8a2909f6 0x56e224815a867f) (w 0x19f425480bf0599 0xc340dc8b04817f 0xd163418e2a859b 0x1b3a224c9d70fa9)) (q (w 0xc5483f82b31bda 0x22146f387c88913 0x128c2bd4987909e 0x2cce2f588071657) (w 0x332c79f86a521d9 0x43b43528cca9803 0x340c679861b0946 0x199456f4de78bd6))))) (q (q (q (q (w 0x38ae0e082fd1bdb 0x78425280071c49 0x3896139899b1706 0x307c64782e31c4d) (w 0x28ac27d800711b2 0x38946d1844f1b6a 0x5ec2e08de70cf2 0x1f2c3fb81790b62)) (q (w 0x31e417981191172 0x12fc28f87bd185e 0x1f0c7e88c7a9c4b 0x1a2c25f87bd1c4a) (w 0x3792712c4bf0faa 0x20aa72dce250a3e 0xc9e0888a45064e 0x2b2c17084a30b05))) (q (q (w 0x1a8c6b785eb0b6e 0x61c0bd880c8947 0x128e251848e9cd3 0xc9e7128e5b064d) (w 0x1a2c2c2813305b9 0x39a463d82dc8267 0x389425183270266 0xc9e8328aaa8267)) (q (w 0xbc433a8b5f0d99 0x436433990d68947 0x12a41e0882496bf 0x1b4c72dc6730ba6) (w 0x2d7c1a78e698d9e 0x331a5afc9410192 0x25ac339866313d2 0x27a60c884ff21b2)))) (q (q (q (w 0xd3c5638e5b0d9d 0x13fc4a080c913d2 0x246a72dc80913d3 0x12a248dc4a90192) (w 0xcfa01bc581006e 0x201479fc687126a 0x3f4447f884c9fa3 0x422e41d81911506)) (q (w 0x1a1c662815b1321 0x417c838415b8c3e 0x20d46a6834106fe 0x1f22867c49709fe) (w 0x213c43d84bd1d52 0x221432486870d0a 0x347a324d0cf13d2 0x17cc32450cf8a62))) (q (q (w 0x2ff44f48f6c8c93 0x1bd42e29088a1af 0x305c299861f0d0a 0x20d2844c47909fe) (w 0x422486cc88513d2 0x1b0c2f8864921ae 0x13fc46c90d88c93 0x192472d87f4a1af)) (q (w 0x12f43ea4649a1ae 0xf041f980731cb7 0x20d444783d71236 0x19cc85a8d6f1092) (w 0x21a285ac4ff1996 0x12a41e085670cc6 0x4646dc50d781e6 0x170468f8513070a)))))) (q (q (q (q (q (w 0x21343518d1310de 0x266c31090d9998a 0x436288acc2f100a 0x21b44028c2f0c3e) (w 0x307c27d8e4f104e 0x144c6dd4c2f98f2 0x44546174dbb870a 0x1efa617c86d104e)) (q (w 0x39c88b50d9897a 0x125c6a681430012 0x35dc8448db5222b 0x1ef455386a318f2) (w 0x248425e83310faa 0x2e0a88bc2f309fe 0x1ef43e1905da0ba 0x13fc6f784bd0faa))) (q (q (w 0x422488a8f6ca233 0x20d43518c791aee 0x445627f89210fea 0x14c42548b851ff5) (w 0x3e1c8448c53092e 0x35dc63c86a309fe 0x49c1988a23170b 0x2a9c5229114a113)) (q (w 0x49c17981110662 0x2e161988b84a22b 0x1a1c60b90f920b9 0x31e435184ff1bde) (w 0x41740859088a0bb 0x446e0648852a113 0x223a844d08913b9 0x188c32785ab116e)))) (q (q (q (w 0x12a41e090ed08f2 0x2e0c0398bad0ce6 0x1ac4473881f0faa 0x35bc2b08def0c62) (w 0x332c25e86a50bd6 0x3e6c3f148b789fe 0x12dc55f8b04975b 0x180c6d54abf87ae)) (q (w 0x447e400884ca23b 0x4486541883b1fa2 0x435c6dc85131191 0x2e0c31088d90ba6) (w 0x4641c78a83100a 0x21b48908f3b109a 0x3f440ad8c18a1af 0x21e441d911f100a))) (q (q (w 0xaec59383ac9fa3 0x21a41a781890cc6 0x144c2948f6f1ff6 0xc8c848825b1b72) (w 0x3cec426838f0232 0x393c2198fd101e6 0x21b440290d709f6 0x393a1d6c87918f2)) (q (w 0x8da7b7c4fb0a12 0x1a9c7f48f991aba 0x35762dc85eb0ce2 0x1f027e8cdab0f95) (w 0x435e4008ffb897a 0x24d46da853116c9 0x1f0c63c8a830d0e 0x435c25e84ff0faa))))) (q (q (q (q (w 0x188477986f4a1af 0x14c46a68341046e 0x38543924ef3892e 0x2752890c0cd01aa) (w 0x54c7ae912380de 0x35341a0837f20be 0x23f431884970a62 0x3f20a9c4ff1506)) (q (w 0x34629801720be 0x31e447e81531eb6 0x223a0a9c12709fe 0x1fc425b8c4707ae) (w 0x144c7cd810b13aa 0x347489187b6988f 0x311c26d834106fe 0x125c66386cf0be6))) (q (q (w 0xdfe42484ff0d4a 0x16cc3018dab111d 0x3e640bec17d0caa 0x17c423f8cc70d4e) (w 0x54c442837f172e 0x38020a9d0d709fe 0x35340a1800901ce 0x214c3cc4143892e)) (q (w 0x136e07980c906ff 0x346298013002e 0x8bc4908c790286 0x50e27f8def1706) (w 0x198c2ac8e3105f9 0x385425483c10ace 0x4bc06480d10196 0x4c2629c1110256)))) (q (q (q (w 0x12a406482e71f7a 0x15c18b81cf079e 0x1b3c2e98c5310b6 0x100c3528497198e) (w 0xa8412d84ff03d2 0x353644289210fe2 0x2e5c2f8847f02f9 0x221425e87d51a9a)) (q (w 0x37bc5c182a10286 0x143c3e1414389fe 0x187c0ad85330dea 0x1f043ea87bd11fa) (w 0x143e1eb8b8082fb 0x5641f38a250951 0x36f413c906f08b2 0x19b434286f51f92))) (q (q (w 0x305c30f8a830a66 0xffc27f86a311fa 0x44843a6415988f2 0x4ac097838d070e) (w 0xad40888e7f1cd6 0x1bc68e87b6944b 0x311c7cd89d50fe2 0x56627f81591092)) (q (w 0x1a8c30f8533118d 0x231e1168233103e 0x13fc25e817d02b2 0x11643e283e682b3) (w 0x1bd47e4817304f2 0x11e420483ff0a66 0x5ce6f78b830c46 0x325c44a84cf1659))))))) (q (q (q (q (q (q (w 0x1e343ca878f0e96 0x23941e283c30c2a 0x15641eb85671a8e 0x5cc44287d5111e) (w 0x195432b85d30b66 0x2e0c12d82a10c46 0x37bc23c84330c62 0x56449084bd118e)) (q (w 0x3574600415989fe 0x5f65648a9282e7 0x28fa1f3c1c1147d 0x16a222cc1c107ae) (w 0x77631481dd07c6 0x351c1ea84931ca1 0x180c54944cf95be 0x12440bb8b648f8b))) (q (q (w 0xe1406484a90cda 0x231e0888e7f12b2 0xf5c2898f411111 0x314c2488a1d0966) (w 0x174c27f887f0fd6 0x266c12d81111aee 0x2e5e18b8b0a9593 0x300654983851f15)) (q (w 0x401a60bc1111702 0xd3c8454c478b5e 0x20145a486a30d9e 0x20ea629cd81104e) (w 0x41947094d1d9002 0x3a0c41d8b830c4e 0x1cc0888e2b10de 0x21b440284bf0f8e)))) (q (q (q (w 0x21cc41382971506 0x1f1c742883a9a9b 0x353442684bf1692 0x21b44028827052e) (w 0x4440974b4990e6 0x20ec63d884d1a9b 0x2014413807314b6 0x12742af87ae9abb)) (q (w 0x43cc41d83251fce 0xe146ae86a30222 0x14343f1867f208a 0x19c469f47af9ede) (w 0x332c403890b1032 0x7e2403c5b70bd6 0xef240ccafb1326 0x23e45d84afb8822))) (q (q (w 0x34944b58bc90786 0x4b247cc5590322 0x14cc66a4bb18192 0x5de0bb86f299ab) (w 0x46469fcded10d1 0x360606a891e9abb 0x12da6f6cdef1705 0xaac10c4e018a26)) (q (w 0x4447008c169c57 0x30be617883a982f 0x180c22d89bb1989 0x209c4118dab19d6) (w 0x6f45e586149c03 0x2c146d588a70f1a 0x199405c80250e3a 0x23dc1a7896b05b6))))) (q (q (q (q (w 0x1dc46928bc90ba6 0x39462ac86d50322 0x18c472887f51c01 0x24d422d8cf89ca3) (w 0xcfc28f8ceb18be 0x213c343880910da 0x161440085c51ca2 0x1f9a67cc2cf0d16)) (q (w 0xd3c1ae86cf0a1a 0x23da728c82b12d6 0x125c2e98f5f02b6 0xacc3318de10ad2) (w 0x203472888510322 0x31e4351855f1056 0x209c86088229ca3 0x347c30c8685195e))) (q (q (w 0x33141364e838d46 0x23dc36785f30a1a 0x1c92136c6a3069e 0xae40128c291d4a) (w 0x20e416d8665056e 0x3a0c2f9c19112d6 0x32bc1c2826d075e 0x1a1468f85c10c32)) (q (w 0x33e440086a31ca2 0x21ec860884e84db 0x2004136886d1012 0x3d84552426d99f2) (w 0x2f241db81eb0502 0x236436785d3069e 0x33ac29f845b09ba 0x38040f5c6a30a3e)))) (q (q (q (w 0x32bc0f587f4995f 0x30bc19785850b8a 0x2e0a0f5c26d0d16 0x203441f86570c42) (w 0xe1414085c10b8a 0x1b3c1a783b1076e 0x14fc22d84dd1506 0x1a8c345851f19d6)) (q (w 0x7ae1368c2f03d6 0x213c41e8af30985 0x30bc19781eb1012 0x22ca0f5c68b04da) (w 0x337445c88a705ee 0x265c413883514ca 0x2bce405886e84db 0x1994249860f11f1))) (q (q (w 0x39a247cc8a71b56 0xd3c1ae87f10a1a 0x20d45e2896b0192 0x99c6114bc5856a) (w 0x22cc3708973087a 0x14741c889b50d3e 0xad41368e6b178a 0x193c22d8cea84db)) (q (w 0x36ac5e486030ba6 0x2c7a327c8350322 0x193a4dac35d0be6 0x1a2c2c285c51a86) (w 0xfa460a85a88c9f 0x147c2588ceb07a2 0x43c440790550c3a 0x1a243f880ed0a1a)))))) (q (q (q (q (q (w 0x216c0c889b50c16 0xb3c41a881f111e 0x3034221460b8c9e 0x240c28690f1163a) (w 0x1f3441588230a3a 0x18c4136864f0c16 0x17cc1d7426d83d6 0x23e46d5835d0db2)) (q (w 0x202c286886f0fc6 0x9b44138b5f10f2 0xb3c0f586310d62 0x20a43e6888484db) (w 0x9b60f5826d10da 0x64c1e2806d0051 0x229c1338c8a8053 0x22cc3708a1b17a6))) (q (q (w 0x1f6c46883910236 0x437a221c83514ca 0x37bc5c18e5304b6 0x117426e84e10eca) (w 0x182e2a0853f1c52 0x150a327d0df1ca5 0xed247cc46709ce 0x30cc32749038506)) (q (w 0xed442083b68c9f 0x21065be87651852 0x124c34e88a713c5 0x20843e6884896bf) (w 0xfa43308972981b 0x179c11d856f0ad2 0x96c48890df076e 0x13743b28def1706)))) (q (q (q (w 0x23e42a0853f08ba 0x29943ed869f16fa 0x18c435887f5106a 0xedc1c48c28982b) (w 0x2e0c12d90df0762 0x137427087651bde 0x207c2a0853f08ba 0x30543f8851f11f2)) (q (w 0x248460a87cd1242 0x1f360f5826d181a 0x21062a087bb1081 0x1c743a2806d1e2d) (w 0x399c13386130f1a 0x46c45986e11436 0x344c46883911d9a 0x3cc7a748b38d3e))) (q (q (w 0x1dcc58e87c7069e 0x1c47fb4a1b8582 0x305650d884c981b 0x30e2459c8271166) (w 0x14bc4594c238716 0x18c43e6883b10f2 0xeda3e6c26d03d6 0x30a412d88b3a1be)) (q (w 0x117426e87651bda 0x38a42a0853f16fa 0x248428e87e50d3e 0x2024414883d110a) (w 0x7ac13687cd10da 0xd3c2e98b9483d7 0x1a8c0c886cf11b2 0x1b2c0648dea84db))))) (q (q (q (q (w 0x3cfc41b47cd9282 0x3b1c20248d98ff2 0x30a445944059716 0x101683484049167) (w 0x2c9a459c69f1166 0xec41c586d91dda 0x2c0a593c559076e 0x4c45e484af03da)) (q (w 0x1b4c5c585d30256 0x1dc4593834f21be 0x2c9e45985270a56 0x41fa5cac3951205) (w 0xe1441180ff0372 0x1b7c47d88b919ba 0x1a544738a651056 0x229c0f69046985f))) (q (q (w 0xf5c1f9851f19ba 0xa0432a4c33911e 0x180c2a083b708b6 0x30cc61cc51d0db6) (w 0x369c48d83c1185e 0x158431886b1059e 0x1a5433985eb1ade 0x30be485834f1996)) (q (w 0x2c5658a82e70951 0xedc14082952221 0x37b458a90ed0c46 0x1ac44738849103e) (w 0x35bc2f585610c62 0xd3c66586a50ce6 0xd3c6178c391216 0x17ac665890b0d2a)))) (q (q (q (w 0x2292473c1eb0dce 0x56c426890b869e 0x3e4c47b8f6f100a 0x239c0f585eb0c62) (w 0x30ce1518236985f 0x239c61789e510f1 0x30e452c8aca9873 0x7ac4738c2f10f2)) (q (w 0x239e5a7894083d7 0xa5c43f85f31085 0x1a8c37386ce9283 0x30be5328974969f) (w 0x18f25a7cb4f1139 0x30e62f4891104d2 0x992645cecd081d 0x348768017077e))) (q (q (w 0x99628484fb0026 0x38fa657c24b055d 0x229a67cc85301a2 0x318c3fc4d438cba) (w 0x43a486482d498c7 0x38067a98ecd056a 0x131471fc3891b89 0x380442a8687027e)) (q (w 0xec42a08e29070a 0x4fe1db82830516 0x150471484e11c7d 0xedc1d8828b0a7e) (w 0x24844cd87eb04b6 0x20541a7813f1086 0x227428f81eb105e 0x2d7c3b2413f83d6))))))))) (q (q (q (q (q (q (q (q (w 0x1504714810d0f76 0x14741db828b0762 0x7ac09f882f069e 0x2964367413f946a) (w 0x2d3c28e853f09ba 0x4fe51a81eb027e 0x21ca5a7c0f30951 0x4fc0f5882718de)) (q (w 0x35c0e1872696bf 0x62c1b381f3019e 0x18fc20c83fd0bd2 0xd9e3028af91c36) (w 0x209a700ca5d104d 0x1f8c0f5887320b2 0x21e435186cf0a1a 0xcc271fc13f16be))) (q (q (w 0x1a1c5b082ef01e6 0xed41c290450cde 0x1a2c2fe8253052e 0x10b40f58873104e) (w 0x1a8c3678f6f11ee 0x10b609f883b16be 0x7cc39b801f0339 0x18240e08ea10e92)) (q (w 0x21bc4918eb2803f 0x22941b08353003e 0x18f43018cc5109a 0x17e414b86a3100a) (w 0x209c71f842d0ac2 0x23dc2e981eb10e6 0x1a8c367850d0fc6 0x7e09f8b5f10f2)))) (q (q (q (w 0xae40128b6315e5 0x20e416d85d9056e 0x2684167886512d6 0x4fc405442d8322) (w 0x239a2ecc01f0daa 0x1b4c36785d30ce6 0x10b41ae87e30a1a 0xa5c00f86d516be)) (q (w 0x7ac09f882710e6 0x3cc20a8c0e885b 0xbcc47d83311c46 0x22ca304c6cf0d2a) (w 0xc643e383b50db2 0x26c431e8609109a 0x174c1b08353201e 0x1a2c3698e0116d2))) (q (q (w 0x21cc14b801f16be 0x24843f181eb104e 0x4fc436842d1076 0x209c4af88728c13) (w 0xc6445987c690cb 0x94c1da89ef0db2 0x174c2fe900f0c7a 0x1b32473c873052e)) (q (w 0x219442688e714b2 0x24843f186090a12 0x2d7c436842d1076 0x4fc41381eb003e) (w 0x174c57c8af2885b 0x21cc14b801f0daa 0x7ac09f82cf104e 0x17641b3886e8c13))))) (q (q (q (q (w 0x18243698f6f0866 0x7c5af86b1059e 0x209c0f58873052e 0xd9e2168561027e) (w 0x437a216c0f31ea1 0x1f1c5ca83b7080a 0x20ec14b895f085a 0x21cc00f8b5f06ce)) (q (w 0x7e09f882703d6 0x248436986091075 0x4fc00f87e30a1a 0xa4c7a9401f96be) (w 0x429a09fc3b70762 0x14e400f88350dfa 0x6544e18e6a83d7 0xec412f85e7021a))) (q (q (w 0x110a1b3c35d163e 0xb0453c44058daa 0x208c4108907124a 0x1eec3b2840506ce) (w 0x1a7c71485410c62 0x1b5428e8b7d0e2a 0x7c34586b103d6 0x7ae0a588290a72)) (q (w 0x1eec6f88b711a11 0x29945be8e290a82 0x1b421b3c6fd106a 0x10161a790df0916) (w 0x2412221c3b7076a 0x110c1a7876508da 0x33e44174443876e 0x1ac40f587bf06ce)))) (q (q (q (w 0xd2a0f5c539003e 0x1eec1b3c77b0d3a 0x38a42ecc53f0a82 0x1bf453288350d62) (w 0x429c0f58539003e 0x143407c8f5883d7 0x2cb40898d648c13 0x239e66b801b10cb)) (q (w 0x9d65d0827502c5 0x2f54279c75709e5 0x26862868f5691f7 0x22424e1c069192d) (w 0x234c87448919d9a 0x224676687271122 0x4ac097806317ad 0x1a45b84a79992e))) (q (q (w 0x2d7e0348a2c95e7 0x2d8630383dd11c9 0x2c125b8c4f30a7d 0xa25ebcdab1ae2) (w 0x394c448814f02a2 0x42dc1d440298a7e 0x335c18c86890036 0x26d4424802910b6)) (q (w 0xff43c68bd7111e 0x38a43a587650ed2 0x243422e853f09c2 0x21020a7c541136a) (w 0x210671481518d3e 0x14e400f86fd029d 0x21520a7c1eb1082 0x26d4421802911ce)))))) (q (q (q (q (q (w 0x13841fe87690eca 0x53c22e8e290a7e 0x2442014c54103d6 0xed435186d10916) (w 0x1c541a7836106a6 0x18c452e829708c6 0x150426e84e10052 0x7c3458e290a7e)) (q (w 0x2dc2014c1eb0a72 0x122e014814f8d62 0x7e41a8816b0bcd 0x64441288391496) (w 0x32d478f84cd1092 0x1ac41f483ed065e 0x1bf46758631024e 0x42aa0b5c4930962))) (q (q (w 0x1a742a088a707da 0x122c24984b102d6 0xa40f58539003e 0x5ae6498e290c62) (w 0x25040c88f2f1071 0x2684304834f1086 0x122e35187eb01da 0x122c0b68c5f0f61)) (q (w 0x1ac43bd84930962 0x122e65a87eb0a82 0x122a266c0c90fc1 0x1a2c38a854108de) (w 0xa40b58539003e 0x147c5ff8e2903d6 0x5ae2eb89b08053 0x2bcc22e8a7907f9)))) (q (q (q (w 0x14fc2a087d509c2 0x2912245c8411c52 0x122a304c3fd192e 0x7c35886fd0a3e) (w 0x122e01481eb0a72 0x1f3c579845d0c11 0x1d94202469d9c52 0xa5c2318a5d076a)) (q (w 0x150426e84e10d3a 0x1a8c28f8e290a7e 0x7c345848b0e2a 0x101601481eb0a72) (w 0xd2c3ea414f829e 0xa429c801f0dfa 0x387c0a7853f0996 0x237c3ea414f829e))) (q (q (w 0xa42a087bb086a 0x53c29c801f0dfa 0x2ecc5db414f9c52 0x18240348c030262) (w 0x64461588488917 0x10542b746098312 0x23ec34ec5430832 0x1f543f8848b0c12)) (q (w 0x53c28e851b0a2a 0x1a2c35886310dfa 0xa40f58539003e 0x387c5b8414f880a) (w 0xa435887cf0c13 0x1eee4ba814f080a 0x1f3c2a0843511bd 0x1f8423185408fc3))))) (q (q (q (q (w 0x5ae236816a8fc3 0xa43f08e290f75 0x122c3e747bb829e 0x122c27989b88917) (w 0x7ac0a7851b0052 0x1ac43dd8515080a 0x64461588428917 0x2f5434e47bb8312)) (q (w 0x122c0b587eb0f76 0x1a2c0148405029e 0x14740a8402983d6 0x1bf444281eb029f) (w 0x5460148539003e 0x221428e86b10bb1 0x54429c801f0dfa 0xa2c1db41518052))) (q (q (w 0x38a40a8416b86c2 0x7c37e88850a3a 0x110a0a8c0290a72 0x30e2202c4dd09c2) (w 0x118c202853f0a2a 0xd3c1b08353120a 0x1a8c3588a5d076a 0x14e400f868b0e2a)) (q (w 0x7ac014887f052e 0x5b44d0440582a2 0x1ac4304444381da 0x118c22187c90a3e) (w 0xa5c52e834f120a 0x1a8c43f84750f5a 0x1c540f584050fca 0x54429c801f0d16)))) (q (q (q (w 0x11b467541eb8052 0xa40a8887f03d6 0x160c2ae85c68053 0xf042e981890b02) (w 0x1c456d864103f2 0x1c643ae41518532 0x162c0de861483d7 0x229c1eb8cdd0cc2)) (q (w 0x243c18c89aa880b 0x3a8c0c4818f1086 0x2194000806d080a 0x1d943b487410f26) (w 0x1b546b78855105e 0x39c4370446d8a3e 0x20d44388397130a 0x3a8c0c48cec88eb))) (q (q (w 0x53c202806d111e 0x1e4c432800108ea 0x17ac3b287690e82 0x138422e846d0e2a) (w 0x32d4675897509ba 0x14e4345851f065e 0x3dc425b400191f2 0x53e45383d70cc2)) (q (w 0x7a202cf3305a9 0x601485390002 0x1454236c4e10a7d 0x2640ef805c88eb) (w 0x2443c28c6700ee 0x2b8453388cb011a 0x1a1407f816d01da 0x12cc1e888890aba))))))) (q (q (q (q (q (q (w 0x131424984b1114e 0x11c422e877b0f62 0x1ac429f85411c52 0x1bf43f5850d0d46) (w 0xa429c801f0a3e 0x23c61e448b8002 0x3b40b685ab02c6 0x207c3db888f1b4e)) (q (w 0xd2c42d8f1f0fe2 0x229c2f58127065e 0x11743bd84930996 0x401486b108e2) (w 0x14e400f868b0e2a 0x150429f84dd1c52 0x147c4ba851f0916 0xa63b988348003))) (q (q (w 0x14e4245c68b0985 0xef2000c0010b8f 0x35c48f45d98026 0x1a761d086e08c13) (w 0x21423d6c3232121 0x1eee2e0833f0d0e 0x1f8630488650ed1 0x20343dd4825910a)) (q (w 0xe1488988250b82 0xd7458f83b104be 0x40f4853908ea 0x150422e8e29059e) (w 0x1cf43b582209083 0x886453814f0926 0x14e43518be30f75 0x20c40990548ed7)))) (q (q (q (w 0x1edc44787f1063a 0x1dae000876b10b6 0x207c3fe87fb1019 0x2104110876b030e) (w 0xcbc00081e90d62 0x13742a08471059e 0x11d4412476b8a7e 0x1eee2a0845d1c52)) (q (w 0x88444785b31e8d 0xc7415580830f76 0x1dac37e885b0f6e 0xcbc00081e90d62) (w 0x1dae2a084710a7e 0x21423ddc14f111d 0x1da42e0873f029e 0x3e1c58583b1070a))) (q (q (w 0x1b3c46c834f01e6 0x209649286a31506 0x49439f8faf0f75 0x209442d88490ed2) (w 0x24b43ef47bb83d2 0x2a0c4a388d9008e 0x20944988848904b 0x124c27084b301fe)) (q (w 0x7a449285390f76 0x298449947bb89ba 0x361c0929091069e 0x216c40f8849121a) (w 0x38a422e87bb0dfa 0x7a44928ceb196a 0x49619780010ed6 0x124c39f8eff0ed1))))) (q (q (q (q (w 0x1dae453814f0cba 0x2c744c28bab21bd 0x42f45be87650f77 0x14fc71483671c52) (w 0x1ac409290bd0a82 0x210c48787ac824b 0x3ecc86f4367902a 0x1f823d6c765027e)) (q (w 0x3bf409e47e188ea 0x13cc076816d0926 0xe946cd48258fd6 0x1eec16081cf113a) (w 0xc743f0884306ce 0x25d471484750eca 0x53c444854108ba 0x209423a87690e7e))) (q (q (w 0x21543d8831d0106 0x25d422e847110fe 0x49400081e90d62 0xcbc29f85411c52) (w 0xd9e1e98c74824b 0xec416d825f1931 0x1eee1ae8b1f01ae 0x249441b9081107d)) (q (w 0x1eec43247e183d2 0x1d0c3aa814f0fc2 0x11c427083fd0ed2 0x150429f8e2908ba) (w 0x18c4281900903d2 0x1d5619781250002 0x375c7f490831139 0x15742d788f51b5e)))) (q (q (q (w 0xff43a1814f1112 0x138442a8503063a 0x14fc714897508ba 0x43aa81e90a82) (w 0x223a3aac32f024a 0x291a3ddc85b2132 0x386c4f1860306b6 0x132c25980ff0f76)) (q (w 0x1f846b784f30926 0x116c22e822109ba 0x1ac42a0853f1c52 0x40242f585b903d2) (w 0x49400086310a06 0x2092092c755065e 0x21543d8831d0106 0x38a44ba845d08e2))) (q (q (w 0x216a110c5410a7e 0x49411044cb9f3e 0x4358832f0eaa 0x49608a81e28003) (w 0x78e3a582671949 0x4fa110cdab160a 0x841e3413fa1be 0x1d123aac3f507e2)) (q (w 0x147c00047bb870e 0x1d543af8e6e8003 0xf441eb84ca8fc3 0x209624a8f368997) (w 0x21061eb839f081e 0x1d439588250e39 0xe7c1f883f50042 0xf5c60b407587ae)))))) (q (q (q (q (q (w 0x35406687268e57 0x600085c6904b 0xc5c1bc8ca91335 0x162a448c6870582) (w 0x37246cc6610956 0x65c87148e7892a 0xf0449c48f5945a 0x174c5e485670312)) (q (w 0x1f2a47dc5590da2 0x108c2bd49058086 0x24fa211c487084a 0x1f3c19185a31fc6) (w 0xb0c461867c884b 0x1a8c342900706e6 0x37b415088dc890f 0x994127906e9187))) (q (q (w 0x23dc286833f02b6 0x17ac34386fd1ade 0x3912132c6310a06 0x3adc16d82b9021e) (w 0xd7406982d70256 0x237481d813091bb 0x20ea46ec35d01a6 0x209c426886d132e)) (q (w 0x2f14442490f90de 0x20fc689883c923f 0x1f22496c821106e 0x24c638587bf13d2) (w 0x44460b8d51123d 0x247e415882307ae 0x27a443d8ea9109d 0x24b425e8931123e)))) (q (q (q (w 0x243e000890f0e16 0x21341eb8bbb2171 0x4437801f104e 0x1f2c68987c8923f) (w 0x2e02496c7bf0f86 0x20ac41183d70722 0x1f7c593884e9267 0x42244998cbf10a2)) (q (w 0xcc45b4892d069e 0x248427f868b097a 0x96c487891f0e16 0x247c27f870b1bda) (w 0x24c43e0490f921e 0x1ff4689880c9263 0x243e48787f51012 0x2b1c499c34f197d))) (q (q (w 0x1f0a49cc5eb0e16 0xf5c25e891b220e 0x24e44118851106e 0x331c339870b216a) (w 0x247c27f890f0bd6 0x24e61eb89e09237 0x32fc41188510f86 0x22dc25e8b150782)) (q (w 0x331c1a786731236 0x247c27f870b158e 0x350a487c90f0bd6 0x42e41a5c34b0a5e) (w 0x247e000801f1237 0xec41db8b8b2211 0x247c43749418262 0x2c74324491f8002))))) (q (q (q (q (w 0x2084385868b069e 0x192447e80288c93 0x247c25e84ff0f7e 0x247c25e893113ae) (w 0xde50b80368c93 0x19247f78a592169 0x192648f870b09fe 0x20ac498c34b1069)) (q (w 0x243c324870b20ba 0xd2c88c4947923e 0x12f438582f30f96 0x243e48f890f0c92) (w 0x328c5b18727129d 0x1dc45828f17078a 0x7aa4a7c4150ab2 0x2bcc09783c7021e))) (q (q (w 0x271c20a894f0fca 0xf5c0398d471272 0x40647bb89e083d7 0x14ac29384af192e) (w 0x297c459812f016e 0x37b40398af304b6 0x7ac406887b0fce 0x1a2c4a3890f2112)) (q (w 0x1924385892109fe 0x296445b41eb923e 0x13fc32481eb1fde 0x229a0f5c91f0e16) (w 0x11a411a84930a52 0x1b442e989b10c7a 0xedc1a7835106b6 0x21bc43986a3052e)))) (q (q (q (w 0x2c7c3f146498002 0xa5c32488b38a1a 0x209c41d800110e6 0x1a2c000801f0e2a) (w 0x2d4c216464983d6 0xa5c00087c71d6a 0x209c4398649184a 0x1a2c0f5800110de)) (q (w 0x2a0c66290708c93 0x35ac6d588350c06 0x1fd4410882f1052 0x22de32481eb09fe) (w 0x1f046b5826d0fa9 0x13fc25e87c90f9e 0x19240f588b713ae 0x1efc60b882284db))) (q (q (w 0x180c47884bd198a 0xf5c6b58dab106a 0x13fc3fa882f1052 0x1f544788cc4916f) (w 0x24b47e88d6b0c06 0x275c3e487cf0f7a 0x7ac13688b7097a 0x2272136c64909fe)) (q (w 0x1f1466248b78696 0x2a0c60b88230216 0x1f3a478c7f509fe 0x2d4c47e490f897a) (w 0x13fc25e87d5123f 0x91c1db4947852e 0x356470d84190bd2 0x251c302844515f2)))))))) (q (q (q (q (q (q (w 0x1ac486c890f052e 0x23c4498490f8ac2 0x325c3b148f187ae 0x24c6579812f078e) (w 0x9b448789d711e1 0x20d2136c64903d6 0x23c64178829171a 0xf5c47884bd0891)) (q (w 0x7ac324826d0dfe 0x91460287c8921f 0x386c20c85e9097a 0x35ac2228af91ab2) (w 0x22dc14b890f0c0a 0x7ac35883d711e2 0x17a6324826d0dfe 0x2be431f84190e95))) (q (q (w 0x39240e482930e7a 0x23041c583950722 0x164470d865b008a 0x11143028d991526) (w 0x22de1eb882f106a 0x11a40e180271e0d 0x24e44e38a8703f2 0x396c1eb8d4700e6)) (q (w 0xd2c2b0889d052e 0x9b42f486ff116e 0x223a136c64903d6 0x17a614b84ff123e) (w 0x1f2a45bc4bd0c91 0x22242f488b70ee6 0x7ac324826d1056 0xa5c27f891e83d7)))) (q (q (q (w 0x17a65c590de84db 0x305a324c90d0fa9 0xd2c1d648b79652 0x382c85c43ad8002) (w 0x448d83ac9183 0x419446484a8875b 0x1a8c3658aab191e 0x22941a788f68d97)) (q (w 0x89436585090bfa 0x3cc1918edd2122 0x180c0dc88011076 0x1a2c2df8dab160a) (w 0x7ac3e383ad100a 0x3882365c00110da 0xe4437088c9895e 0x1b2c43c8605171a))) (q (q (w 0x7ac3e383ad10e6 0x1c72365c00110da 0x12545ee873d0c12 0x229c45c814f0fc6) (w 0x1bbc1128513207e 0x20146d58603198a 0x442686870d46 0x21340f48f3b1076)) (q (w 0x41f443c46098002 0x21cc365860911e3 0x21b40f587c7075a 0x144c45c46098002) (w 0xc2c37c80ff0d97 0x93480d48f78d0e 0x1f8c28689950da2 0xe1449a83a51ac6))))) (q (q (q (q (w 0x2c1430181b911ee 0x7ac34585bf1b56 0x20ec351886d100a 0x213418e8f3b0002) (w 0x1a2c30487151aba 0x7ac00087c7075a 0x1c940928c9e875b 0x18261c38f530e92)) (q (w 0x18145c688c91295 0x232625e83ac8e2b 0x23de385815921ad 0x50e38581590285) (w 0x1ef440087c11c16 0x8ec0139066921b 0xd3c5e48bcf075e 0x13fc6bb88fd0ba6))) (q (q (w 0x243c38a87d4921f 0x1f3c400838f16f6 0xe7c46487c9121a 0x1c561d681eb03d2) (w 0x1e6247bc14311ed 0x1a1c87c490d81f6 0x1ff440f86a318f2 0x1c2c0ac88f7121f)) (q (w 0x1c541d681eb0696 0x33143018fd091ef 0x1f0c3ea86ff1506 0x13fc46487c90f7a) (w 0x1f3a38ac715075a 0x23dc38a84bd20fa 0x49c24543ad875a 0x351c6c08ca08e2b)))) (q (q (q (w 0x23261d682b51cd6 0x207a45bc8b71091 0x232445b81430e56 0x7ac38a870b070e) (w 0x22de1d685590b9a 0x207c464ca8d1e55 0x23de0c281830ffa 0x1c2c0ac82cf02a5)) (q (w 0x54e0a181529237 0x49c1c288b711ee 0xeb438a870b02b2 0x143c1d648b783d6) (w 0x243c0a948b7916e 0x1c543858159116e 0x246a0a9c1eb075a 0x2a0c41e8bfd1de6))) (q (q (w 0x22140a18c7911fa 0x13fc0ac81531012 0x7ac1d687150e16 0x5660358c3e82a7) (w 0x54e1d6877302a5 0x2a9447283e11c69 0x243e24a8df4916f 0x247e15c80cd1fbd)) (q (w 0x1d0448f88f5116d 0x2a9447283e10392 0x3f4a45bc5590b9a 0x229c0a784931bf2) (w 0x22dc30186f90a26 0x2d84512884d0d0e 0x247e1c288790d46 0x4fe0958b8b027d)))))) (q (q (q (w 0x14341bd80f911f5 0x4441cf813e91f7 0xc340ea879a9297 0xc5c160805714ce) (w 0x1f8c4a5884d0d0e 0x173448f883b11f6 0x1a8c2ac81e9070a 0x1f8a02bc00110f2)) (q (w 0x39fc4a5883b11f6 0x23ee0008559200a 0x247e1eb8d471d85 0x156447a855903d2) (w 0x253e01f89d491eb 0x23ec47a83e11606 0x443988790d46 0x224488d82ea91eb))) (q (q (w 0x23d441d83170582 0x1a8c02b88fb109a 0x4402887310f2 0x1a1c7988aec80af) (w 0xe1442a889d116e 0x1a8438d84a8916f 0xb445e782230782 0x32470c8ee7032a)) (w 0x15644298e1f0712 0x173427f86b116c2 0x157c0a980570ab2 0x111c3ad03d6))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,16979533921),(2,220453289377796),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,702641815212294172),(15,1153060607861522553),(20,139649251344409),(21,6789194545579405975685),(22,2028384578034299047804910132412420),(26,68916446482411162749247630),(27,4787215711312213245700122248380584),(33,139103724535960),(35,77075810226505036154028182),(41,13825794191),(43,42041703704619444719941966104105885721),(48,13745371881479),(58,3800389597393611587600),(62,62870046267194771252543621),(68,92369178460297),(69,131956429430928),(80,6375989316),(82,1139537711398584345),(95,5071211535724672334564730135298228),(96,30829748429675369062522886),(110,1918587496001439842308),(113,55012803184930330922893340),(114,5192928284428608827116123664949301),(116,66497856775238581711151237),(117,55617266207344130883035289),(123,8117414157133615865989),(129,34088551653395),(134,222109872152620),(145,12215058583),(146,218256749289476),(153,5192928284428608827111724813369441),(159,34154183753142909691674630),(161,626470506071762907551591841918),(162,619035913110468662295442718866),(166,4058770141607484596265),(167,1324114921604431912),(168,614090803484090946724596883473),(169,9335137995266368413799),(172,55530035027973),(173,633902378470253115977607078050),(180,981897982155915292),(181,3020234781),(185,633901773933556344464889684130),(187,77380661420849018576715798),(188,1148554810352263352),(189,1148554810352263394),(190,77380661150554419477659670),(191,9445818464107210014769),(204,10773132750418941878276),(205,10773348923201055662084),(206,10773348927599370608644),(213,69826371108886),(217,810742502202318980),(218,1026915284316102788),(219,1026919682631049348),(226,495452590436704303),(228,10846928735012546469894),(229,10847144907794660253702),(230,10847144912193109417990),(238,9076838540037728886919),(240,819750800968704134),(241,38085295888482371839295527),(242,1035923583082487942),(243,1035927981531652230),(245,139103657328761),(253,38085258954455229361668140),(255,77078245480485827631530006),(257,8194702601689527294289127728685076),(258,9261337508720391168169),(260,38085295888475773427105836),(261,8597029514596345782420),(272,38085295852459622939607116),(273,42041500885445547906852701549397270581),(277,98409981984793),(280,455615133428830154069354389554),(282,34156250045217882449068076),(283,102266259734690),(289,4685734233740740468756),(306,631425893485996656494109950121),(310,1148557008300810281),(311,594274089346039146732810502280),(314,564567155771003225575670390932),(327,1783487578738401321),(328,4026900497),(342,828762947890700311),(344,1144046259566682256),(350,3691298835),(351,14646976032994075500562),(357,9224480046622017282195),(358,74355948497810652570378341),(364,29139474219027),(366,100066832859161),(384,9187550532977523703905),(387,8781695141208258961583),(389,855785096552431766),(393,950360688592978068),(403,633901773896658352168356274396),(407,794679),(411,2271751207637107473953484406128649),(415,5192928284428498146670923532894370),(418,136905774383158),(420,1108009767241474203),(421,1040487),(422,136351656640609),(435,4169419075902534500356),(439,4685927887424400334868),(447,684627416702812180),(460,27203708975712865108738092),(463,6912663559),(468,76775866172376166591283348),(470,9335088454563774914584),(476,887298196832829572),(477,896305396087570564),(478,950348591616016516),(479,124804368744580),(487,125358017388676),(490,62129319985231),(495,69822255308813959751778326),(498,1148554809681158351),(499,463909248217456665),(510,224306412503116),(512,923326993851793540),(514,14905239456675306741796),(515,932334193106534532),(517,1783460090746355756),(518,986377388634980484),(519,1033125766064871882756),(520,119860593524899),(523,51132458647620),(528,508962289404715020),(529,72544109497576526230200526),(530,5132043911068876561469307408482328),(531,1153060606586691772),(534,8264988121267895533622),(543,4685968442363652726854),(545,626473226597592412882631598225),(546,8523751503),(548,139648178307113),(556,56628540153881),(566,53332622925853),(570,6510305309),(571,33853465129440271045066768),(579,2843689418449625819368372681184896697096282274),(580,42540427923880029064611982449494630436),(581,15033630841),(582,1071984270166769830),(583,1148554810352246968),(591,1126035161940902037),(593,42540427909027166961358010368744906900),(604,32989308690452),(608,1153058409375260853),(613,9371977406676308910134),(614,671095724884533289),(615,279805582334255144592574824452),(616,77078356169959118277632120),(618,1144052860663341242),(621,815233455969321092),(633,4575211414528572620828),(635,100065759109144),(641,1139536611148849264),(642,8301958157414907936913),(643,77380587539285585618550941),(647,56629010030617),(667,217710886092849),(675,26576035900),(679,2535538913054847667302139544584236),(685,450414394603044935),(687,15436906723),(694,138554573168781),(696,9335097462319832539309),(717,9335097462319832735908),(721,1031423831812808851),(723,1148557009912176828),(736,1148557009375518910),(739,10201538657),(741,34155475169369098174210092),(742,56631426015279),(743,2287666511357753573417),(744,240187571441019947888413081617),(748,65894242622850079749456004),(755,37480832969660160073408558),(756,2250709958520020836358),(761,454896551270424617),(766,1080994217999302828),(767,1135039063399170220),(768,1135037413527748780),(772,255034690703814320419860791300),(773,42540427911488840611611919781567209501),(774,626467786025566774630070681732),(790,633902378470275652120437309614),(791,1144046262788145326),(801,77078356138431724882682018),(804,1143996227424518168),(806,508935897702670357),(807,222105040134173),(846,69826371108911),(847,8523595835),(855,1144052860663316666),(869,14966120470),(875,30239925542919),(881,9482775003198496850098),(883,1810529),(890,1153061708313116862),(891,1121500773102297238),(897,8560329651538304098329),(906,15033376793),(908,213856219611140),(910,216055242866692),(911,218254266122244),(912,633901471333153050184327233708),(913,213858904293420),(914,222652312633348),(915,224851335888900),(916,7748447747163028619411),(917,1153061699252051993),(920,3318037),(922,3219749),(923,3252517),(925,3350821),(927,3252519),(929,3350823),(930,216057927548972),(931,213861052039244),(932,217707194990636),(933,216060075294796),(934,222105241501740),(935,224854020571180),(938,1459221260218761286),(939,191870819483724),(940,56631425687559),(941,563017031214809165),(943,3252549),(944,3318085),(946,222657145061452),(947,9445881521099398504638),(948,217709342736460),(949,38387195238944506466713640),(950,143617668984422448746939432964),(951,3318109),(952,56631627161607),(953,1040409),(955,756685010740740136),(957,37480131907819716311875612),(958,1026900988382969956),(960,1134987379439861884),(961,1143994578694602878),(962,1080944183911415920),(968,819735405523927094),(971,1035908187637710950),(972,684627416702812184),(973,1008886589873487968),(974,810728206269186100),(976,657604719426961424),(977,92368641335345),(980,1153058409308151977),(982,4169369527510876217373),(983,42540468506039163032277587673695576089),(989,1769949291864244268),(994,131398552305686),(998,633901773380059428511499591721),(1003,1121500773102297223),(1008,3689785716137936912454),(1012,67627347927078),(1017,824258248953725061),(1019,9408961006405741690977),(1021,9408924972110828724393),(1023,1031448572636463213),(1024,450613),(1025,9224493560170953719986),(1027,77380587629366377950445736),(1029,1144053409076641888),(1031,990873288660639780),(1032,250091091644622525645348741157),(1033,8892371076208741654664),(1036,1080947483116642340),(1038,9076883578782177681577),(1042,1842001386330562566),(1046,22541666254855),(1052,454900949786730537),(1056,3800276992558446583812),(1061,138548934582325),(1065,204820),(1070,18135842856281024290144260),(1071,454896551404675113),(1072,1117012568181407864),(1073,9150409303414520447096),(1074,26642989060),(1075,1116972980930379896),(1076,450610),(1077,8560329705973257527462),(1080,8523669598),(1086,162181857787948),(1091,33551012273072582468943916),(1096,77078355904214853955690658),(1097,62125158727705),(1098,15089900568137686990852),(1099,633894820027031418338370387996),(1106,491575),(1107,6912983122),(1108,77380587633873818552344629),(1109,76473782579684608089497653),(1110,6936804533563372576901),(1111,69827377741886),(1112,8523849783),(1113,9335061429116041863216),(1114,13355458582),(1115,23112782560136728578907917517947044095921733566489),(1116,6912983062),(1117,69827377766455),(1118,348491518001470351609569558063192398897205),(1119,1071984270166614182),(1120,1157564208629153847),(1121,42540427911504256962016693910248956066),(1122,8560329705973257527465),(1123,5192928284427538713226938390323225),(1124,77076031587437219002212504),(1125,66498963579883003948712076),(1126,1677901841),(1127,67624126308374),(1128,69825297047574),(1129,6308651030),(1130,34088551882774),(1131,4161200181),(1132,60480052518995),(1133,69827377725500),(1134,450389102479777817),(1135,6510133273),(1136,1148557009912430812),(1137,4543712888355261469634140706840672),(1138,60480052568134),(1139,3062393718810980958212),(1140,201766424133708),(1141,92369245175848),(1142,1148557009912299708),(1143,833250051756556328),(1144,1144037458238562400),(1145,59928753053766),(1147,855773549599637558),(1148,6510190621),(1150,1148557008301686972),(1151,32989040255012),(1152,84122639171612),(1153,4161134633),(1154,1139509671972618264),(1155,756688860037414952),(1156,1116976830227611700),(1157,1548343),(1158,6678405983749633261592),(1159,6308438035),(1160,3320765255823988736044),(1161,846777897163399315),(1162,103366442524819),(1163,896315842521899142),(1164,9408695262688423854230),(1165,5132046385739881684615594133340213),(1166,855784545856987271),(1167,31133455660131520109133828),(1168,140754468380829),(1169,1564720),(1170,833250047327371304),(1171,6825997952930667626524),(1172,105015844151461),(1173,8523620432),(1174,8486529194688267878424),(1175,8781695141206178586793),(1176,30225949706235849442795528),(1177,12684615735),(1178,1148522920622260386),(1179,8412399913481976782872),(1180,56629412569113),(1181,1148557009912398008),(1182,9445854497302006636713),(1183,76473118411300978417803400),(1184,38385608566716850761695238),(1185,69825498669118),(1186,950360688727212182),(1187,9335065880490007666712),(1188,140204712927420),(1189,4169428061659634835481),(1190,70126220762169645747732615),(1191,2617450503),(1192,77380144857964063808397509),(1193,1040406),(1194,9371635123209427206198),(1195,572025878662783005),(1196,32989040254996),(1197,8523233532201361793186),(1198,7583809577),(1199,69826572116009),(1200,1450044),(1201,1121498015665127448),(1202,9408969982265559056532),(1203,68727060545581),(1204,69822679760934),(1205,454896551270432809),(1206,9076816018191502762162),(1207,1108009767845454002),(1208,68725651243059),(1209,69825498595398),(1210,7584096350),(1211,8523751521),(1212,33854018585810625662386222),(1213,90712930852902),(1214,13221101638),(1215,8389001245),(1216,1450039),(1217,572013784034893865),(1218,1040432),(1219,76775202080565266127552609),(1220,828761849185075261),(1221,8523751465),(1222,1080947481975791640),(1223,34088551882790),(1224,9445881522749001547998),(1225,83572547723273),(1228,76171182117838041390874820),(1229,1139514621721690274),(1230,77682818845547915690410132),(1231,9224480046622017282231),(1233,8523849822),(1234,67627213692964),(1235,115461875466333),(1236,626453277144609765429198618758),(1237,828762948898160788),(1238,310770916827136005),(1239,76171182117838041390874757),(1240,62129655382057),(1241,8264965587876461969504),(1243,8855464076159572877366),(1244,7584096348),(1245,9445818464106941382829),(1246,633901471333153050184327495884),(1247,1148555905367113890),(1248,8389042224),(1249,1841994789260812297),(1250,508960088904769561),(1252,896278454763593753),(1253,51681744576537),(1254,30240126844950),(1255,572010483688071193),(1256,72542264363739312596500505),(1257,68727664943149),(1258,204808),(1259,335897),(1260,98967321215001),(1261,131952670539801),(1262,139649252048921),(1263,68727060471849),(1264,38487470710809),(1265,38387896282777701094899756),(1266,1548415),(1267,563017029805252677),(1268,77380587593328776247156777),(1269,53332622761993),(1270,77380144857964065217847501),(1271,846777897297813668),(1272,571996610207115187458072174742),(1273,1040433780048076967),(1274,130300517498972),(1275,1121496924677243028),(1276,6510313489),(1277,563009333827764284),(1278,851279847053607069),(1279,563012082607030325),(1280,1143993478645817425),(1281,1157562001888608368),(1282,9194119188),(1283,314470925896481387388047007764),(1284,1121499673590669445),(1285,756695457309204614),(1286,828761849185280148),(1287,26391030841351),(1288,1121499673590669476),(1289,92368640614409),(1290,138004615635100),(1292,69825297104947),(1293,1008906933992677472),(1294,45084674809881),(1295,10134208582),(1296,30238247550983),(1297,9999425558),(1299,450598),(1300,9445881522749001547966),(1301,13826056326),(1302,29138735923205),(1303,1677885445),(1304,8523317296),(1305,1080956276055982120),(1306,925793),(1307,14831853662),(1308,13355458585),(1309,69825498497046),(1310,38486598270998),(1311,38486598271001),(1312,1044961022799282309),(1313,4698038294),(1314,2751668246),(1316,1144046262788087982),(1317,454892702174330888),(1318,13826056359),(1319,62870636653085369849487502),(1320,563000534983155732),(1321,4612100382582011830297),(1322,69825498677328),(1323,29138736037907),(1324,2056319),(1325,29139004497928),(1326,7583793193),(1327,2751668244),(1328,1564732),(1329,9408965512754617892924),(1330,1144006670839177256),(1331,1126035161940942995),(1332,1080949675764555804),(1333,4868332964280174423327107244474504),(1334,76473745654672370307825840),(1335,450608),(1336,3691421734),(1337,563017031214735452),(1338,563017031214342189),(1339,1135011022027194523),(1341,4026867729),(1342,100617461989529),(1343,8255160390),(1344,76169374120719644240347284),(1345,1153061709319733421),(1346,139654687866976),(1347,26391030841369),(1348,633902378470208089326778843164),(1349,9445818464106941358256),(1351,8523669529),(1352,60480052420678),(1353,60480052314134),(1354,62127104729096),(1355,572024230469492830),(1356,17047216301),(1357,1121523316177813670),(1358,10201784453),(1359,66497856833787026402869393),(1360,631419243840446821342454792354),(1361,1135012122142802076),(1362,60480052568102),(1363,9335079424828760301736),(1364,9076694401758298259591),(1365,77380587633869427754893516),(1366,38387490413869084560539692),(1367,56630419439654),(1368,9445881514498905137190),(1369,519994060654237900811665399933),(1370,828761849185206425),(1371,69827377872990),(1372,563017031214735420),(1373,9076870067985174544455),(1374,105011884302430),(1375,74355727132375414616137822),(1376,846777897163571353),(1377,8523251547150365376687),(1378,56629546762262),(1379,1153060608667295932),(1380,23295503715937839188689583183341136676226075000857),(1381,9445872513900143747260),(1382,8523849790),(1383,9076843046387410083975),(1384,9445881518900173889726),(1385,1022420481855627428),(1386,1022418282630906004),(1387,1085495069048594558),(1388,69827377856604),(1390,8523224525002509566087),(1391,6912884758),(1393,7382818854),(1394,828762948898070655),(1395,1135011021691650204),(1396,828761849185075237),(1397,8449437547608159715461),(1399,9445881521099733065791),(1400,9076874545743393079471),(1401,22541934731269),(1402,9076626847213997645974),(1403,828762947891413055),(1404,572019282331623472),(1405,65894242622850078675615876),(1406,62129655119889),(1407,631424381885793091214239760504),(1408,66497856797758229383905413),(1409,56631627399206),(1410,6913040422),(1411,1040509),(1412,1080961229026295973),(1413,633902378470018916152197423266),(1414,9408961009155191931064),(1415,69827377872958),(1416,1135007172124975158),(1417,633902378211998707192077582498),(1418,5192923327529778987905855465693365),(1419,8523276341),(1420,68726255394893),(1421,77075810226508334890238102),(1422,1040444),(1423,3557163037),(1424,563012082606669841),(1425,68727060865041),(1426,8523259933),(1428,126455917371444),(1429,1062977070778040541),(1430,218259366526980),(1431,27179868236),(1432,7583809553),(1433,76473745654669071571763384),(1434,77078319244940828349309135),(1435,98966516506685),(1436,441403896880578610),(1437,77077913371508819166044296),(1438,9408924972107674493094),(1439,6752265019837868179496),(1440,8389058589),(1441,6752319063033396625460),(1442,3691421725),(1443,68726724976693),(1444,348491518001472827187343044598370030387296),(1445,9408924972111030050985),(1446,77380587633821038034722840),(1447,990907379897245849),(1448,563012082606710825),(1449,1548336),(1450,7047444454062500708488),(1451,846777897163571333),(1452,563009333827960868),(1453,69827377856572),(1454,62128917086216),(1455,29139809804293),(1456,62129320009807),(1457,31131979875570177766735876),(1458,9445881522749001416894),(1459,609136625549358410579149946928),(1460,633901773084911518939671339176),(1461,91812442480676),(1462,115461875015701),(1463,1837530776884428881),(1465,495452590638030889),(1466,8389402715),(1467,9445881521099733065823),(1468,1148554809748234424),(1469,4161200147),(1470,69825498669085),(1471,1080994217999442092),(1472,38487068172313),(1473,77380587498728999716487330),(1474,2854842515468045120384990684972522058919641236),(1475,463924642386993193),(1476,68726255132717),(1477,1823973793681547270),(1479,34155881006742070077235208),(1480,508962289739964441),(1481,68726725271643),(1482,8523210793),(1483,633902378470018915602307293346),(1484,9371972879435973804068),(1485,8389533741),(1486,563012082607079492),(1487,572025879736918076),(1488,68916889231285583149793437),(1489,7449477167),(1490,68725651243067),(1491,68725651234845),(1492,69827176046639),(1493,69825296998447),(1494,1008892084880842777),(1495,74960337607122626161082516),(1496,81915294171144),(1497,37480832969667857997201457),(1498,90712461066248),(1500,19042574141505591390339090),(1502,30239858483222),(1503,69827377872993),(1504,8389361709),(1505,8389361723),(1507,56631627227183),(1508,59380540940324),(1509,56631426277455),(1510,77380661380308928101482672),(1511,59380540940356),(1512,22542538801177),(1513,1783495277937410077),(1516,77380587498732848476881044),(1517,1837537375027994718),(1518,56631627014151),(1519,1548350),(1520,8523251547150365376551),(1522,69827176439887),(1523,631425591586668718407550746814),(1524,8523849787),(1525,490947890089598984),(1526,53331616120840),(1527,1918587497101152796676),(1528,108312969494662),(1529,4612140933121606918180),(1530,1024059),(1531,53330877554705),(1532,30239321432071),(1533,22542538678277),(1534,1026940575633997924),(1536,77380661294669605875736598),(1537,454889953395154949),(1538,26391030824985),(1539,9297974246605583335548),(1540,91812442480648),(1541,90712930852872),(1542,2751758353),(1544,4685977453961893036036),(1545,385041),(1546,1008905830856917046),(1547,9445881440273816805401),(1548,9445881522748665594029),(1549,68725986951197),(1550,5645374791625588056116),(1551,1148557009375428796),(1552,33853944789827131569438764),(1553,8523309085),(1554,16644833305),(1555,77078097884011944036024486),(1556,222105241526313),(1557,76473708490929757775700120),(1558,8892375605650314944687),(1559,1144006671912935464),(1560,43985028849689),(1561,8892168410377017901201),(1562,8389091383),(1563,9408947493957323702462),(1565,38386863166017186210103340),(1568,56631627382820),(1569,1139547059999326328),(1570,463926292258414633),(1571,631419243951253386574278500514),(1572,1121495271785504820),(1573,75264044833085625088704680),(1574,1139547611097522360),(1575,8523620444),(1576,68725987065885),(1577,42540468506039163511892933046226952288),(1578,9408915964911775596741),(1579,68727664812061),(1580,1148557009912430780),(1581,14966071376),(1582,77078245480477032680317118),(1583,6510329873),(1584,1564849),(1585,103366442377268),(1586,99515802632220),(1588,8389115933),(1589,68726725247067),(1590,8389001261),(1591,12684501033),(1592,5172638446277990208757447295500478),(1593,633902378359608698477062373582),(1595,66498484090639526938181777),(1596,1153061709319905485),(1597,631425893781140035533712720034),(1598,6789217068525882196125),(1599,1144046262788169902),(1600,1677901831),(1601,34088551833622),(1602,3691372566),(1603,6913040431),(1604,68726255534157),(1605,28411786028905878771515396),(1606,572019281995685913),(1607,130307430326404),(1608,6510215247),(1609,794703),(1610,56630218186820),(1611,224851805790212),(1613,70123933284833108085121044),(1614,56628540227631),(1615,463901001544548359),(1617,56631426162767),(1618,14462814868921438027822),(1619,38085295888482371839295534),(1621,68725651431484),(1622,68727664902197),(1623,1080967826297438376),(1624,14966907031),(1625,119859250946199),(1626,794716),(1627,1157563659545428159),(1628,88859811125189552046923799),(1629,8744788136213368578196),(1630,515044718053547161499015979150),(1631,8523317303),(1632,69826371108919),(1633,563012083211083824),(1634,77380661434355418943291554),(1636,14965948486),(1637,9445872513900143747292),(1638,74357498236005667568926854),(1639,563012082606833724),(1640,563012082606833717),(1641,69826572509281),(1642,1148557008704381135),(1643,8412539555860442194052),(1644,68915560935102388437680260),(1645,120960977502356),(1646,6912983078),(1647,6789226034488081432639),(1648,6789226047684301611105),(1649,8892375604550803300525),(1650,1153058409375654072),(1651,77077913344508114605703313),(1652,1153058409979633848),(1653,794704),(1654,1085497268072390820),(1655,9445854497302611009720),(1656,1153058409375260841),(1657,1121526065091354820),(1658,815243901531111464),(1659,9187519006128649724039),(1661,9335174032860353700024),(1662,8560118009301034123397),(1663,1080995317645303982),(1664,5192923331761462132468469508546741),(1665,1121527164602982497),(1666,1153058409308528824),(1667,572025878461669447),(1668,3468393252709913010180),(1669,6912868360),(1670,1148557009912316094),(1671,62127104794641),(1672,68727060832333),(1673,56631627276329),(1674,633901773084767401552370876584),(1675,139100570427549),(1676,29139004497942),(1677,4697825299),(1678,123157382692919),(1679,9445881521099398504670),(1680,9445881514501254799550),(1681,9445881516150522241214),(1682,463926291520200745),(1683,1067452079008948356),(1684,77078097838972647616594086),(1685,1139548160517439645),(1686,3689632565710375133188),(1687,68723033915428),(1688,4161085457),(1689,1080994217999245484),(1690,4612240016713468903485),(1691,72846340682231216505757705),(1692,74357498236005667501842567),(1693,9335137996365948010660),(1694,71637304344289428509073540),(1695,6912663574),(1696,81917643235378),(1698,9445746397715199426717),(1699,6912417811),(1700,1040457421158686884),(1701,69823015346224),(1702,3691192328),(1703,68727060373533),(1705,69822679785497),(1706,7584202769),(1707,1135039063399170237),(1708,62129789599785),(1709,72845344589573134576918664),(1710,843831),(1711,1117020816129425449),(1712,70126147164355531113824388),(1713,4161183773),(1715,70126220762173494038659208),(1716,218257822990340),(1717,69826572509285),(1718,9335137994716412084412),(1719,1148557009375502556),(1720,13503584177088541343783),(1721,9335174032860353724600),(1722,1148557009039925468),(1723,140204713017569),(1724,8523224525002509721750),(1725,7583793169),(1726,68723637919792),(1727,5132066196407398453069165263569008),(1729,4169423583349311971369),(1730,98967322140813),(1731,846777347407683732),(1732,1031424932129874068),(1733,1044961022799282325),(1734,8389115957),(1735,8560329651540652908569),(1736,255032272667680624427061526532),(1737,1008906378532003865),(1738,70126220762169095992148113),(1739,75264081708555524902273188),(1740,7382818914),(1741,8523251547150365376678),(1742,9408911461862038323398),(1743,1837528577726980174),(1744,9224412492627606724791),(1745,9408924972660920205478),(1746,34155475169369098174210094),(1748,71335183677961894706446504),(1749,7382818917),(1750,88859848212345678522023942),(1751,1040457421293019305),(1752,563017031214538822),(1753,1121496924677243037),(1754,981897982155882520),(1755,99516138307731),(1756,51681207705622),(1757,122608364740633),(1758,77380587633858430155210914),(1759,76473413523137769741950997),(1760,6789217068525815013509),(1761,8449626711987856973988),(1762,29319771904421380357472300),(1763,563000534513369133),(1764,45083668135943),(1765,30239925518361),(1766,990873288190853190),(1767,828761849185247365),(1768,131399223705680),(1769,69826572156969),(1770,30238247649288),(1771,8560329705972250779782),(1772,51680737804313),(1773,1450046),(1774,9408965501757622247602),(1775,9076653871010986516646),(1776,9408979012556504359090),(1777,14026547294),(1778,56631157514265),(1779,77380587629366378084737121),(1780,1121526065091354845),(1781,138003474841748),(1782,77380587593326032837787810),(1783,9445872508950931742893),(1785,10846928735012546469897),(1787,8560113501852780404871),(1789,10773348927599706152964),(1790,6912868420),(1791,68725986533393),(1793,6913007638),(1794,4612194980717128024093),(1795,1135033558256828438),(1796,9408884439712303276198),(1797,1040439),(1798,67706598095883976588689504),(1799,563012082606768164),(1800,563012082606833700),(1801,1148557009912447198),(1802,30238247559175),(1803,62127776063527),(1804,279804977871408416812245041188),(1805,8523726939),(1806,8523726873),(1807,745497),(1808,572017629976780822),(1809,4685900878472160854060),(1810,5192923331459230447847689402720280),(1811,124809335308436),(1812,6510329933),(1813,72846340749786860317974664),(1814,136905304703000),(1815,1139547611097129129),(1816,30829305680793252013326340),(1817,2140029502323630850052),(1819,2089330841746017833618149363326980),(1820,201761591705604),(1821,6308904967),(1822,71939646596753318401589398),(1824,8892402627796626940069),(1825,161079661477892),(1827,77380439978821254500040758),(1828,17531416839961858464342022),(1829,62129789739056),(1830,136905774579814),(1831,1008926177124515936),(1834,6510207044),(1835,609136323133350497794323972231),(1836,8744747577974843482260),(1837,139653077254168),(1838,8523220020303169265814),(1839,3542193746400837730332),(1840,247606143699950350403966746630),(1841,8707908163811694452869),(1842,572024230469533775),(1845,55528894382125),(1846,1031427681043259561),(1847,217709812637772),(1849,75262642858011976906588310),(1850,1031424932129742981),(1851,77078245444448234050519202),(1852,68727664844845),(1853,990907379897245829),(1854,572025879736934462),(1855,34088551882777),(1856,6308904985),(1859,14831984737),(1860,77078356169959113713524788),(1861,1071983720276615337),(1862,13826056329),(1863,1148550411634647206),(1864,9076870068535266394247),(1865,8523595831),(1866,30239321432084),(1867,4990062091780815605130976052953223),(1868,1080947477479497752),(1869,743162665576996924),(1870,3320765255824324354092),(1871,1144050107320090726),(1873,88859811120683203371794438),(1874,45082728497159),(1875,37783101318059662709833774),(1877,508963389251592217),(1878,68726724984891),(1879,62126568210473),(1880,10847144912193042309126),(1881,9445881521099197178046),(1882,6912663593),(1883,3557138452),(1884,62129655382033),(1885,32946733884750297332498436),(1886,633902378470275643322666533046),(1887,589329282504707861550000816222),(1888,55617340012335922936791142),(1890,315282213036040214),(1892,67076786372627),(1893,1062975421308764293),(1894,6308683795),(1895,3726512548007116963846),(1896,8523620407),(1897,69825498374169),(1898,9076653869361651949734),(1899,1466423),(1900,224854221955118),(1901,69825901346878),(1903,31131795439656287464644612),(1904,74355690216362669104111636),(1905,589329282504707861550000562270),(1906,7382818910),(1908,1116971880478351369),(1909,5192928283521914457924095098699982),(1911,55531914207237),(1912,554652452634508220337224466528),(1914,92369915682836),(1915,609123930057148853117202350214),(1916,68723436593188),(1917,34088820334630),(1919,572024229798355023),(1920,16644243553),(1921,42540468506038256227227899320390058008),(1922,2545884884747247853574),(1924,8523849781),(1925,8523669595),(1926,33853944789819433645621292),(1927,9408663735840623763606),(1928,722987208006830026910370938884),(1929,8389492795),(1930,30829748465705265861550086),(1931,55528357437448),(1932,1324114369231257619),(1933,26391030702085),(1934,9297992278594801811480),(1936,252556090025577527100190015492),(1937,29140078370836),(1938,490917101146767368),(1939,572019281391763503),(1940,1148550411634647238),(1941,9408695262138332397718),(1942,26575626284),(1944,1157565308946219104),(1946,1107989974287311011),(1948,4563738631),(1950,76167972019532010070442038),(1952,9408979015306290380975),(1953,1085497268072390852),(1954,54407786769205916978675764),(1956,51131451678741),(1957,734156016010969188),(1958,981897982156111924),(1961,222105577119788),(1962,9408924972660920434886),(1967,1035947774888738918),(1969,9408924972108949561510),(1970,70126220951324678387548182),(1971,45083668160519),(1972,1085493419445690537),(1973,43985162919943),(1974,981897982156013608),(1976,88859848212345678522023959),(1977,68726725247029),(1978,67623992074276),(1980,5192928284126082183797983338430668),(1981,247606748421128088847904817158),(1982,222105442885678),(1983,756690507694317608),(1984,563000534983155748),(1985,1126035161941237938),(1986,671751),(1987,101167217795220),(1988,1040432130579177619),(1990,5503377415),(1991,8389115963),(1992,1040457421158785193),(1994,279801652587444636142385905670),(1995,131951865110556),(1996,1085469776657326242),(1997,3557007385),(1998,631417430230410524706970222739),(2000,67706081564503874487107636),(2001,77380661434359820211175599),(2002,77380587633858429484122274),(2003,6678405983748827086872),(2004,6913007641),(2005,1157565307067269232),(2006,9408979020804250853545),(2007,1040432131384615062),(2008,7583809583),(2009,7583752239),(2010,72846303856306409681731734),(2011,10847144917140509089798),(2012,1139511872942481555),(2013,8523251547150365376681),(2015,1008890439170834528),(2016,490925348289396781),(2017,1819524076835577909),(2018,906210496653181138926179958844),(2019,77380144799411771899764896),(2021,69827176136751),(2022,572019282331172911),(2023,1121523313090568342),(2025,162184005533772),(2026,2515298598551167508531403343396908),(2027,9076843046387410321542),(2028,9187519004477435986054),(2029,628947897750361596845895303334),(2030,633902378470293655521213210786),(2032,77076068480927015890100386),(2034,9187519004478375534743),(2035,1153058409308160169),(2036,9335097462319832473769),(2037,74357830281905344559308966),(2038,3691192340),(2039,9335178533710396661980),(2040,4848067889464883355353859535077400),(2041,9408884439714383716527),(2042,9408961000907847622825),(2044,623994323909329235073576566948),(2045,123707138146328),(2046,572024230469533743),(2047,9408979025202364457129),(2048,6936804533563708219540),(2049,6789217066326523355284),(2051,631419546256495266526410383522),(2053,9408956494009484279928),(2054,9335137995816191828137),(2055,69826572550191),(2056,34154294447127496210038788),(2057,98966314942516),(2058,76775977064509790529798294),(2059,1148549312122773638),(2060,30528697719533506731769860),(2062,1112516666678870180),(2063,77682892871240829436764310),(2064,609126650177158998776142250116),(2065,69823915520293541906776200),(2066,69826572509206),(2067,623994324093756122520821670036),(2068,69825901371474),(2069,283750966988161028),(2070,1153058409173934249),(2071,74355727132375418844422291),(2072,75264524430416589580189750),(2073,1044936280432255139),(2074,3800434644936837709828),(2075,837766848812695697),(2076,69826572509278),(2078,60480051945479),(2079,9445872513895646904477),(2080,9445746396615621009568),(2081,1117019159478935577),(2082,9445881522749001294014),(2083,45633759518756),(2084,4685927891273496297478),(2085,9408979020804249804853),(2086,77078356138431722064109730),(2087,851279296895164548),(2088,8560329707621518287023),(2089,626473226597592430477972045996),(2090,77380587593326032367927453),(2091,631423775873356776761120276630),(2092,62125964075037),(2093,9445818463007429484711),(2094,77380661434357071029395637),(2095,77078356138405333248000157),(2096,77380144848956864553672879),(2097,3691421721),(2098,15034212557),(2100,2751668231),(2101,27203708975707367282163756),(2102,626473528497010444405973524628),(2105,62127574925380),(2106,222108932620341),(2107,459401799561175046),(2108,270245118056177705),(2109,1677885457),(2110,8523751527),(2111,1130507972356915350),(2114,51682549637127),(2115,5192928284427944672288918715408546),(2116,42540427928838137484448189386079584281),(2118,30238247665671),(2119,224857711657009),(2120,76471347307691621823561876),(2121,75868987556423631027691686),(2122,77075773283475643096572054),(2123,574474000446768720772995268740),(2125,596757225156414545737377218729),(2126,124809201172684),(2127,1153060608063275196),(2128,631419546256301607894142754978),(2129,631419546256306113692793381026),(2130,139103724904628),(2131,131952670416936),(2132,9187519006122944765993),(2134,131949449314400),(2135,10847144912193109417993),(2136,1819487788119498793),(2137,136901278040116),(2140,1157564208629399648),(2141,1139532215585407016),(2143,1153060609606779007),(2145,633901773896658310375437312024),(2146,123155503783960),(2147,727939572700690847966047551493),(2149,1139536614974398628),(2150,860289795288826018),(2151,77380661420846272550281435),(2152,139103053660188),(2153,222109872562236),(2154,1044962122512277637),(2157,1040451374381850759),(2158,14905424104259827433478),(2159,222105442828317),(2160,125358352932996),(2162,8523224525001704071190),(2163,74357461319966531831709758),(2164,51680737902599),(2165,508962286787174408),(2166,125908712800453),(2167,136350717116441),(2170,8560329682331810914401),(2171,8892371075658582843489),(2172,1126035160598937763),(2173,633902378470284659866830561400),(2174,1031432627436011654),(2175,727939574434689301093657149446),(2176,1747451636101980164),(2177,44535388880904),(2178,204807),(2179,108306593292313),(2181,222109872128041),(2182,950363987329343654),(2183,6644547654),(2186,348491185593042022272599567450763954675737),(2187,348491185593042022272599567450763954675736),(2188,633901773564549379002072481816),(2189,1220633),(2190,16039862373),(2191,123157516910645),(2193,204817)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2739457 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x88c44e86a3116d 0x54c0f581e90002 0x210a111c38f075a 0xeda168c8551122) (w 0x1a8670f83891b4a 0xd3c20982d116c2 0x1a8c37f88fd1556 0x23dc2ac85cd09fe)) (q (w 0x3862168c127070a 0x387c1c480c915d2 0x2d8418b82c110a6 0xb4444e885b1092) (w 0x15642e6838f0446 0x54c0f5855f00ae 0x2f7c47e4223875a 0xb4c70c42d189fe))) (q (q (w 0xed41d88bc706a2 0x2d842ac88531c3e 0x157c02b82d1113a 0x88c1d6815303d6) (w 0xd3c88d8d868e37 0xb4442d88490762 0x15c111871b0a1e 0x54c1d6855f03d6)) (q (w 0x180c81a8a9280af 0x387c66280cd01aa 0x231c427810b10a6 0x35dc12b86ff1012) (w 0x13fc44288fd069e 0x213a111c00110da 0x2e5c3f2825b1296 0x88c41e89211706)))) (q (q (q (w 0x95c2fe84130852 0x13fc6bb86ff11fa 0x21b4404887f110a 0x54c0f5800100ae) (w 0x15e1d68773075a 0xb3c43c8265223d 0x13fc0b98fee82a7 0x54c0b9c6310a06)) (q (w 0x1f1437c4153a172 0x1cfc0a7851302ce 0xf5c1db82931e5a 0x11a45974223870a) (w 0x1cfc2e9814f0c82 0x3df43f18f2d1a56 0xd3c1d5835d06b6 0x213434383930446))) (q (q (w 0x1a8c00081e9071e 0x4f40748e0c8447 0xd3c3d5808302da 0x1f8c28683b11662) (w 0xc7448e8fbf1ac6 0x1f8c1be8d2a84cb 0x99449a85f91ac6 0x1a8c11188d7109a)) (q (w 0x20143e3887310f2 0x7ac02b800102a6 0x1a1c78186f282a7 0x1bfc2fb84bd0f86) (w 0x396c111c6a31aee 0x54c02b8385071e 0x88c49a87c284cb 0x12f42fc87bd11ae))))) (q (q (q (q (w 0x54c1328e5b1aee 0xbdc2c8415380ae 0x196c6cc42239526 0xdf630286dd04cb) (w 0x5ca0a9c34b02a5 0x242c7d041738e16 0x69c079832305e2 0x54c2b087c71076)) (q (w 0xeb600081eb00ae 0x242c47e4503897a 0x1c6e27f87d50a1f 0x1f3c38d839106f9) (w 0x224483e87d486fb 0x1f041be87c31cda 0x5cc28187bd0f9e 0x15c0f58153075a))) (q (q (w 0x54e3b9887880af 0x2e0454986d9096d 0x198448f437d8222 0x140e0888d3e875b) (w 0x2b7c032806b0759 0x28ba1d6c10b13aa 0x1cf43a0871d1716 0x22de28183ac8f8b)) (q (w 0x15e02b81eb03d2 0x1f2c00084bd10dd 0x13fc28748c780ae 0x143e000805710de) (w 0x42c3508435096d 0x104c1c9863b0a26 0x17f4168860316ca 0x331434389351112)))) (q (q (q (w 0x7ac28788511236 0x1bfc54188c7101a 0x23f41a78d770ba6 0x15c43784ff111e) (w 0x229442842d18002 0xd3c168883f172e 0x7ac44786ff11fa 0x443784ff101a)) (q (w 0xb46463877300ae 0x1ac06683892021 0x214c1d883b700ca 0x1f9c283825b13aa) (w 0x158440681e911ba 0x231c0f581731112 0x23f41a782d10dfe 0x402b886f09fe))) (q (q (w 0x143e846813e8a0f 0x214412d86a18222 0x20fc44b8b971336 0x223c37f88fd0a0e) (w 0x222427f880d0d62 0x443782d102e6 0x1dcc463805703d6 0x29342d04057918e)) (q (w 0xb4671381eb8b3e 0x3cc4283c29714dd 0x4413801f10f2 0x231e6c1886c912f) (w 0xb0418c8b5305d5 0x2134463883b01e6 0x15c2c287c7112e 0x7c43c8f31052e)))))) (q (q (q (q (q (w 0x2e2a44bc001104e 0x1f8c095864f17f2 0xbcc08883311a2e 0x29400088270d16) (w 0x6d2327c057024e 0x41dc18a8239153a 0x2ebc0c481f30372 0xed403180c9070a)) (q (w 0xb0409389d510a6 0x2945a9864f109a 0x3cc414b8897024e 0x161434588790d0a) (w 0x4413801f00ae 0x202a327ce0b014b 0x405288978daa 0x193c4268a1b00ae))) (q (q (w 0x20ea052c0a50002 0x8c2327c001168a 0xa043cd82b30102 0xe1458f891d1b36) (w 0xc740eb8f891ac6 0x2941ae864f109a 0x441d80570086 0x193e0008d1c8463)) (q (w 0x110c2e98afd0f55 0xd9c25b44439a56 0x45a9844286cf 0x12a424b88ca8887) (w 0x1eac5f8816d118f 0xa0414d82110056 0x238c3cd80810886 0x75c7c48fad1e62)))) (q (q (q (w 0x193c4268a89063a 0x8c43f1850d01da 0x405288790d46 0x15c44b80570086) (w 0xacc4c4402b8002 0x3cc1918869114a 0x8c438a87c68463 0x110e000802b014a)) (q (w 0x22441748fe11b35 0x213418b81d70582 0x201402b88790886 0x29601580a50002) (w 0x110e4b48cb905f5 0x40528e0b1829 0xe44381402b8056 0x193e8528056814b))) (q (q (w 0x12f401547038056 0x1a2c88a87d48e2b 0xd3c65f802b0e16 0xbcc5c2833116d2) (w 0x1c2c38a84ff0d16 0x446244bc7030056 0xac385868b2112 0x2504087812e9197)) (q (w 0x2da4039834f11af 0x1f0c19888230fbe 0x296485f48e38d16 0x232c01584ff0e16) (w 0x445a44bc703112e 0xac385868b2112 0xcc45b4834f197e 0x1c5427f868b05e6))))) (q (q (q (q (w 0x23d6381802b0e16 0x1a942f881dd1b69 0x279436786d3213e 0x1c2c3de87991bda) (w 0xd3c77041dd8d12 0x76c16086890192 0x16a486d83ba91f7 0x1b4c84f86a50be2)) (q (w 0x18740ed88fb0d9e 0x77477a86891bda 0x3ec47a88cb11c6 0x248444b80c901ce) (w 0x1c0c27f80570e16 0x1c6a0eec02b0e2a 0xac3df87cf12be 0x224a44bc71503ba))) (q (q (w 0xbc444e88350312 0x13fc452834f11fa 0xcc444b80a51197 0x1c54381805705e6) (w 0x1a2c0ee85c90056 0x1f3c4c58946912f 0x77401587150f7e 0x20d437f908691c7)) (q (w 0x238a47ac7f51046 0x1c0c44b88f513ae 0x225e02b802b09fe 0x23ee5c58a2f0e49) (w 0x225e4718773112d 0x238e3df89470f9d 0x26343df491b90a6 0xb040ef82029283)))) (q (q (q (w 0x41441188fb0d12 0x1f6c01d812b1fda 0x3e40648cf5105e 0x25044a3ca5f0407) (w 0x77444b80c91236 0xac38a870300ae 0x8cc1178dec83bb 0x16cc56b81428e2b)) (q (w 0xac381805703ba 0x3a3417082148287 0x187423c848d2136 0x225e6f688c31f32) (w 0x16cc36784bd0f7a 0x13fc6f7871513e6 0x1ef45c148c38e16 0x19a43388feb097a))) (q (q (w 0x1c544f985b31186 0x230e38584ff1bde 0x1c544f985b3112d 0x1ff244bc70b1bde) (w 0x252e00881871bae 0x1b3c84f86690b41 0x252c6f688970c3a 0x1c544f988c3014a)) (q (w 0x16cc3858def0286 0x1c0c01584ff00ae 0x22443e1414383ba 0x1ef43ea871b11fa) (w 0x1c0c01584bd09fe 0xe44221466983ba 0x1c5670586688887 0x75c7d780ff21c9))))))) (q (q (q (q (q (q (w 0x15c25e87c3062e 0x19a40ee87030056 0x248456446698e2a 0x205444e86ff11fa) (w 0x7a4381802b09fe 0x50e334814303ba 0x143e088850f0fe1 0x40c7d9813f01b9)) (q (w 0x214c1c78e1500d6 0xb3c0a1811113aa 0x184a09fc6690e06 0x352c3a287950526) (w 0x72c1a7873d0e86 0xacc15d82670416 0xbec710852b0092 0xe444688b8105fe))) (q (q (w 0x1614088813f014a 0x7740f4870300ae 0x1a2476a413f8cd2 0x1bfc7d14143862e) (w 0x266c0a1885b0d0a 0xde41b989f311ee 0x82e093834f14c2 0x82c47e8d8710b5)) (q (w 0x184e08288fa8417 0x15c09f87730415 0x774381802b09fe 0x75c0a1402b8cd2) (w 0x4ac30990de827f 0xa2447d874c8287 0xed4087810506c2 0x7760958c230762)))) (q (q (q (w 0xae334911b0055 0x3cc2105c6c51b51 0x7c02b880b20b2 0x184e00088271076) (w 0x5b407481df0775 0x180c3d585a10b3e 0x1b442e9863d15fa 0x82e402855d0416)) (q (w 0x1e6a334c0b7081d 0x5b407485131dc6 0x180c3d5867b0df2 0x18f457e89350952) (w 0x1b442e985f90ae6 0x15745338001100a 0x1a8c02b86850056 0x184c3f1820b16a6))) (q (q (w 0xa5c400884d14ce 0x10c41d801f1e62 0x1a14015855d104e 0x15c000880b0d46) (w 0x3b430987e28417 0x3cc414b88b30416 0x15c021883b1016 0x82e0008827003e)) (q (w 0x19d433d8cbb0da1 0x1b442bc82ee8c27 0x4460801e8af3 0x1c5628388728e07) (w 0x1c0e00088270e06 0x299c57a811f0779 0xc64360899b0cfa 0x10b473a86890582))))) (q (q (q (q (w 0x1c0c402855d109a 0x15c015801f0416 0x275c3e3401f8002 0x4413801f0417) (w 0x213418e90a2803f 0x10c41d880b1002 0x16bc7f48001100a 0x10b602b802b0aba)) (q (w 0x168c49f807b0f35 0x121c0a945a38646 0x3e442be85a30f8e 0x3fa4216900d034e) (w 0x201400f85af21aa 0x15c015855d0002 0x2ebc30982ea8003 0x54e65f88ca803f))) (q (q (w 0x16ac2f5905b2125 0x1efa216c55d1fde 0x1a2c179833102a6 0x54e000864f097a) (w 0x1c6c3e782971a95 0x235c5348d4a8b47 0x54c2d180731196 0x1a2c17983311a2e)) (q (w 0x54e000864f097a 0x54c309c70b0859 0xac02b834f1336 0x7c000864f09fe) (w 0x13fc34582f30662 0xac000864f097a 0x1efc3b988f4803f 0x1f3c4c588e282a7)))) (q (q (q (w 0x193c25e86c182a6 0xac00084ff085a 0x13fc0a989d700ae 0x266c00f8057097a) (w 0x3b2a216c0010c9e 0x1b0432747038362 0x54c4eb805709fe 0x12f427f842d0e16)) (q (w 0x7c02b80010c9e 0x13fc0a98056885b 0x1c74089895282a7 0x161412d90af0e7a) (w 0x174c2ba8b668d83 0x1b0411b86a70da2 0x7cc03680670372 0x1f0c14b868903f2))) (q (q (w 0x15c2ae87cf11c6 0x54c0c484ff1ada 0x275c327802b035a 0x7c2168baf02a6) (w 0x432784bd0d16 0x10b67f687be803f 0x10b47f686130b45 0x12f427f834f1336)) (q (w 0x7c06480570056 0x1efa216c0010c9e 0x25743e742038406 0x246c1c882031fda) (w 0x12f427f842d1ada 0x7c06480570056 0x3a5a101c0010c9e 0x1e6434481db15e2)))))) (q (q (q (q (q (w 0x266c0a98a5f0f86 0xac2ae82df05c6 0x3ec07380c900ae 0x250448d41538c9e) (w 0x80c0a98d6d0192 0xac27f84bd003e 0x54c6b689470002 0x13fc00f80c90406)) (q (w 0xac000864f097a 0x37ec1db401f80ae 0x23ec1a78ea30e72 0x43c08882ef0f8a) (w 0x2bcc09780c90196 0x30ac03987d914be 0x6140c087f50f7a 0x15842c2868b003e))) (q (q (w 0x432784bd059e 0x200fc0570056 0x9c410a41538c9e 0x27cc11b8acf117e) (w 0x9c670587d48407 0x9c4052850f1139 0x9c612d85af06f6 0x326c86991051715)) (q (w 0x1f0c3ef885510b6 0xdec4cd89f304e2 0x16bc7f4834f06e6 0xee2138c1a70aba) (w 0x19bc16282c30406 0x41b413885788407 0x121c25e84ff1b12 0x80c00081730afa)))) (q (q (q (w 0x3fa40a981a71f22 0x157400f85af21aa 0x19f216fc0570056 0x15f436182710d12) (w 0x3fa40d38f910406 0x388a101c55d0b5e 0x286417f84af20e6 0x1d1439e84430396)) (q (w 0x403c1d8836106a6 0x109432487b90722 0x3fb401d82cf03d2 0x3e441e085af0b0a) (w 0x50c64d42718192 0x215442d81dd072a 0x39b413887c30fbe 0xee401d81d90406))) (q (q (w 0x32407380f90942 0x43540b9848705be 0x15f42e98f911fd2 0x12f42d7855d034e) (w 0xac000801f02a6 0x335487c414380ae 0x29440f86a30d0a 0x16bc0a187bd1296)) (q (w 0x12f42ae81a72196 0xac000801f02a6 0x344c445400180ae 0x400fc8811062) (w 0x20bc81c88348057 0x15e413882b14ca 0x50e00088bd09a1 0xf042e98a370f99))))) (q (q (q (q (w 0x156428f856b1792 0x4418888b0322 0x174c4558a5c82a7 0x1a8c37e88991792) (w 0x2204418888b0322 0x25ca0b9c001108a 0x1fb428680ed101e 0x54c0b988a1164a)) (q (w 0x222c422819107ae 0x443a88811062 0x124c5d94153897e 0x5ce8148433076e) (w 0x20fc3e084591041 0x80e4eb87d083bb 0x9c642a8cd310b5 0x307a16fc9d90f81))) (q (q (w 0x1f1a1a9c0e50dce 0xd86437882708b2 0xcac49d85c306a6 0xae0a9802b05e6) (w 0x20ac3df8a651bc9 0x7045828986884b 0x354c3e5442d85e6 0xd84212842d111e)) (q (w 0xae0a9802b06c3 0xac00f86fb06c1 0x54c0ee81530002 0xcfc8268c58803f) (w 0x208c853867f01ca 0xae00088310fea 0xd4c000814310ad 0x275c35190c281cb)))) (q (q (q (w 0x7c0a980e50056 0x314c5a48aaa8057 0x1cc52d87e30a1a 0x209c43a884d0f8e) (w 0x4351802b10da 0x1d42015c01f02a6 0x119c3b540e58e46 0x20ac53288350a82)) (q (w 0x36d41ae81728287 0x143427d85090f72 0x174c1e083c30f9a 0x15640c88bc90ad6) (w 0x275c35887c90faa 0x1d0487f41738c62 0x354608810f0e4a 0x297c28e8073019a))) (q (q (w 0x5cc43d888f0f96 0x1f3a0a1c6310286 0x7763ea817399a6 0x4bc1c280ff0911) (w 0x147476d8dbf0372 0x297c3418191160a 0x444c887f113a 0x9c40ee89c500e6)) (q (w 0x19341b7433f87ae 0x21ec44787cb1112 0x50e0a18057067e 0x209a19fcd6b2159) (w 0x54c01581430416 0x1c1c0ee402b803e 0x130a0a1c7d10df6 0x271444c41dd8e0e)))))))) (q (q (q (q (q (q (q (w 0x3c5c086420b9062 0x33406a8edb0e4a 0x70c44e8a5f0a3a 0x271443f8073160a) (w 0x77410586fb00ae 0x54c00083d70286 0x193450341dd8056 0x1bec383888f1112)) (q (w 0x222c43d882b0f96 0x7c0a9800103ba 0xcfc43c401f8056 0x21b443a86fb0e0e) (w 0x4015801f10de 0x325c23683fc803f 0xb7a015c13101a2 0x220200fc153003e))) (q (q (w 0x12ec3e8415393d2 0x7c0eec001097a 0xcfe25d88308417 0x40a943538002) (w 0x7c1a984bb0e16 0x2204875889882a7 0xcfc25d80730002 0x7c10581530002)) (q (w 0x82e25d884482a7 0x7e000801f02a6 0x20c40a9c4bf0f7d 0xb3c0008e8886a7) (w 0xedc311817e86c3 0x19b473d8c430d92 0x2d5c1a78001157e 0x2ad45f882370582)))) (q (q (q (w 0x240038dc1154e 0x215c66b82c10632 0xd84450851d1306 0x205c44085c50fa2) (w 0x400f835310ea 0xb043418abe82ff 0x260c4b187c306df 0x1f1c3e48e250a3a)) (q (w 0x41a9817f097e 0x4ba0bfc01f059e 0x150422e84670056 0x20c43f680730a3e) (w 0x7c490800110ea 0x4cc41a402b82fe 0x208c18d836e884b 0x20a4212851d139e))) (q (q (w 0x5fc4eb83d7104e 0x215a015c01f0056 0x28d444c417f9a26 0x10b6000887506df) (w 0x7c26084bf1259 0x180c46c44438b86 0x12dc2898e1315be 0x208c243c11108db)) (q (w 0x2152244c3d700ae 0x12241f3884d138a 0x170c21684c10886 0xae1eb801f0056) (w 0x1b1c254866d157d 0xc6455a82eb0072 0x444080f319ae 0x215c10184438582))))) (q (q (q (q (w 0x20c4450851d1306 0x7c38386fd10ea 0x110a244c0010056 0x20c40bf82030a3e) (w 0xac00f88751102 0x50c3e3417f8002 0x14744e28d7e8287 0x110e1eb83e704e2)) (q (w 0x150455f846f10fd 0xc6c16086830886 0x9c61eb83e704e2 0x21b44398d6b10f1) (w 0x15c25f814304e2 0xac244817f0df6 0x1f2a015c01f0002 0x444584bf1a9a))) (q (q (w 0xea407f8c1080af 0x4c406480d10287 0xc6c63d888f0a3a 0x18c402b834510a2) (w 0x24843f3886f101a 0x222c25f87cb00e6 0x214202bc82b0002 0x15c2e184c11a9a)) (q (w 0x7c25f87cb00e6 0xac41580011116 0xc6c160898880af 0x297c4288a5d0192) (w 0x222425f87cb1da6 0x15c37d8707111e 0xac445886f1056 0x4ca00fc01f0002)))) (q (q (q (w 0x12f43e8402b8daa 0x275c000801f00af 0x80a099c0011062 0x4ca0bfc831097a) (w 0x215a00fc01f0976 0x42e090fb2096 0x6441ec8ea28267 0x1cfc823897307da)) (q (w 0x14740c8854117a6 0xd4254427186ba 0x2184454809b0ce6 0x5b432a85f1163a) (w 0x1dec3d984c50546 0x14fc22d845d08e2 0x415430e85411c52 0x9c43f6850d01da))) (q (q (w 0x147440b85850d62 0x220402188451da2 0x7c09988a10002 0xd60008831108a) (w 0x205c099c51d0c15 0x9c600089210fda 0x335c18c801b0285 0x30420a1c8a101e6)) (q (w 0x346085885301a2 0x215c34481430fa2 0xd84450851d04e2 0x1fb431888310b0a) (w 0x7c01a80011242 0xd4000836e806b 0x215a01ac00110ea 0x1dc72b41439d26)))))) (q (q (q (q (q (w 0x125c1de886103be 0xf3c2548e270932 0x3dc0b188630122 0x33ac23887b302da) (w 0x1a2440b8b1d069e 0x147429f84dd01da 0x9c600082cf0086 0x2df43b28405076d)) (q (w 0x119c13887ed06ba 0x22040c8892b08ba 0x20c400f81430002 0x80a0a1c51d0002) (w 0x317c3d9420382da 0xdec13a820304e3 0x4418850d01f2 0x437c1d842038a3a))) (q (q (w 0x2df43b2810d172a 0xd86495845d08ce 0x80c3f6837b82d6 0x80e00088a11062) (w 0xf662388b550f65 0x22840a182031089 0x21d401a842d0dfa 0x4cc4b140358002)) (q (w 0x1c1c099c7bd0f72 0x1f7a0a1ca45059e 0x4cc101c11106f6 0x13041678c4d0286) (w 0x4ce38385b10086 0x4cc1a98d8f1045 0x10c26089210002 0x1c1c00f85b1097e)))) (q (q (q (w 0x50e0398d4c8267 0xd4e41387c7109a 0x12fc02184c10266 0xd4383801f0b62) (w 0x10c26083528267 0x216a1a9c7070b62 0xac71284250286 0x10c260813306a6)) (q (w 0xd438385b1097e 0x2e3c5ae402b803e 0x2274099c46f052e 0x4cc4274353910a) (w 0xdee039814310aa 0xd4c099880918f5 0x4ce039837b1afe 0x4cc1bdca350f9d))) (q (q (w 0xdcc75e41338086 0x3a1c1f3caab0d9e 0x20bc41a8c7b0d46 0x10c34081330fea) (w 0xf9e35183e68267 0x7c01581330069 0xf9c3d7884c8267 0x20143e3887918f6)) (q (w 0xd434080430266 0xd425f802b003e 0xf9e25f80428267 0xf9c01a44059242) (w 0x14745194425803e 0xb045a98d14885b 0x80c0974443852e 0x29743e7820380e6))))) (q (q (q (q (w 0x128a244c4bf085a 0x2da468a8509094a 0x1fac06887ce8947 0x14742c2842d0886) (w 0x128c1a78489097e 0x1f3a068c01f080a 0x10b4101c20312ee 0x109425f80d10636)) (q (w 0xd401584050266 0x2d4c25140d1803e 0x1cc6a6884d0636 0x21cc14b80430f8e) (w 0xd406884bf104e 0x21ca068c02b003e 0xac41388791316 0x4ce01a80d10df6))) (q (q (w 0x39c67a8a450f31 0x76c4cd89a91412 0x1f5c79a830d01fe 0x1a0418d82c1061e) (w 0x80c1a944058086 0x20d41c8882286a7 0x10b63488d16884b 0x80c3ea807306a5)) (q (w 0x7c1c28405084a 0xa2c1b087ea8407 0x280a1a9c3b5052e 0x20ba1a9c35312ba) (w 0x10b41018353185e 0x1bec00f86b10086 0x3440158133097e 0xae25d801f806a)))) (q (q (q (w 0x5fa01ad0ef0fa1 0x7e00f80010056 0x65c3a2835105a9 0x39ac0e58e310e7a) (w 0x263c5bd82fb0236 0x5c42aa40d1856a 0xc7c80f8e468267 0x3ec575417f8b6a)) (q (w 0x94c32185fc8407 0x284462c85a70aea 0x1b82129c4c11616 0x1c1c6f34353872e) (w 0x10160dd876c86c3 0x109643b870d1135 0x110e6518437221d 0x169430d8aa91455))) (q (q (w 0x229442d44898b42 0x12be02d83148947 0x134667e80850431 0x15742d4818312b5) (w 0x4bc00e812a8a1f 0x71c1f08a3e8af3 0xf861458c6c838f 0x168e1b183551c45)) (q (w 0x17c65e08bc30e91 0x3a3a2fec84b108d 0x41e202dcf2900b6 0x2b54520460b86d2) (w 0xd041c146138362 0xff20abc1570c87 0x1042c7464989be 0x19365ee812f007e))))))) (q (q (q (q (q (q (w 0x4bc15d803f1c65 0x320c17d82ff0af2 0x2fbc09841038206 0x15ac1e283ef025e) (w 0x1962326c5590c9a 0x3247f6464f8e22 0x54623981508d83 0xd3c1b2890105d5)) (q (w 0x16b42bf46c3859e 0x1c4628f8c508dc3 0x1a6e34d86991d4d 0x1c6e5498b77096d) (w 0x359a090c0bd0241 0x425a3b5c31f0b6a 0x75c10b8df70102 0x5fa3b6cf89063a))) (q (q (w 0x194a3bdd0150daa 0x1b9c25447af8c02 0x242288d03079e 0x2f402c8a2b07fe) (w 0x16dc6b040c5818a 0x1f661c886dc8f9b 0x2ac2405c4bf102d 0x21ee1eb85910c06)) (q (w 0x33b2405c80b0f79 0x447eb48918bd6 0x1e4244bc1870306 0x1a14344881f1c16) (w 0x44005880d112e 0x2c1c40d48a9802a 0x240417748ab8002 0xd3c1af83650ff2)))) (q (q (q (w 0x298a459c181030a 0x440d86bd0d2a 0x4400a87830d0a 0x12c245ec80d0016) (w 0x105a460c493098e 0x2e242e544178836 0x16bc2d9877d102a 0x2c00a8c290fea)) (q (w 0x1d522e5c7650022 0xec231cc5d50c72 0x230e000881b1166 0x230c1c485cb076d) (w 0x113c45e88c1082e 0x1e0c34285a907a2 0x22cc40681870306 0x5400880011036))) (q (q (w 0x22a445584330016 0x207c65f87909157 0x28ac2d486850d12 0x440d88b31156) (w 0x2c40681870306 0x397a455c0150022 0x16bc40448bd883e 0x356431d87f50baa)) (q (w 0x232e35490f89187 0x174c2c090ed0792 0x16bc3bb82970c7a 0x604008800b002a) (w 0x1a642e548d1830e 0x175455c863d1d5a 0x11a422f88d10efa 0x186431288151186))))) (q (q (q (q (w 0x180c008800b002a 0x2c1c40f45938b26 0x440d88b30b26 0x164e40688a91156) (w 0x15f22e5c2971985 0x2012406c1870302 0x30ec28e88a9897a 0x36ac2f086110c1e)) (q (w 0x107c2e9880d0efa 0x1a5c46d86bb1182 0x440d88b307ae 0x22ae00580150022) (w 0x17c0f782150fe9 0xa04329845b07ea 0x1e141db81830302 0x22cc1eb85d30baa))) (q (q (w 0x206c6d58b050c06 0x2c00a80110002 0x6340928f709187 0x1d9448887690e82) (w 0x1a6456f84b10882 0x3ab42b483c50cba 0x99c4618bcf0d76 0x15646d58b051912)) (q (w 0x440d88b307ae 0x36640f1858e9187 0x1a6420b8ca30c62 0x1afc1f885ff0cb6) (w 0x174c1e083c90d76 0x230c404880d0afe 0x61c0c082271156 0x440d88b307ae)))) (q (q (q (w 0x1d5431b83b683c7 0x1d1c3c9875d0c2a 0x12c413384410eca 0x1a6420b8d990b1e) (w 0x1afc32d865d0d2e 0x440d83d70d76 0x1ddc0f783b68c6f 0x78c31987850b72)) (q (w 0x16041e083f307e2 0x60445986370ba6 0x164c1eb8809030e 0x1ef440580011036) (w 0x7be00a80110016 0x12c4454c53b1151 0x162c32d86610d7a 0x174c2c083c107e2))) (q (q (w 0x61c0c088b30c6e 0xf5c000881b1012 0x230429d84769157 0x1ddc35e84b100e2) (w 0x163c2dc865b0cc2 0x22ac31981ef0f0a 0xfc41f984190886 0x18dc2e985810782)) (q (w 0xf5c0c381811012 0x78c000881b1166 0x2c00a880b0b26 0x1af20f7c7bd0022) (w 0x440d88b31152 0x1a5c34c82208c6f 0x178461d82209013 0x1af435d86371182)))))) (q (q (q (q (q (w 0x22cc1eb84431012 0x2c1413385591912 0x18de000881b1b56 0x6040c283231569) (w 0x1c94756874c9013 0x23fc0678565032a 0x3b3c1f880211082 0xfc2e288090f3a)) (q (w 0x16fc318863707ea 0x78c2c2868b0ac2 0x2c1413388b307ae 0x1ef42c981ef1b56) (w 0x2c00a80011036 0x1c722b2c80b0022 0x38dc39e84b5092a 0x1e7476785651be6))) (q (q (w 0xfc4010803f1012 0x7a4318863707ea 0x2c142e285bf04ce 0x7bc2b085591b56) (w 0x206c1eb88b303c6 0x4400580150002 0x1ef42c985850d16 0x328c64a41e39016)) (q (w 0x15962fb858083df 0x164e35186fd1595 0x61c0c085eb0b01 0x16fe21d8910830f) (w 0xbba2e2c46f1835 0xe0a31bc7f918ca 0x202663182ed01f2 0x440c28c6505d9)))) (q (q (q (w 0x29743bb480b8302 0x22a66e885a89083 0x22ae20484031195 0x1ae2459c4df18d5) (w 0xe146c648c38ffe 0xd7c1b286369197 0x12ec4024637869e 0x89c40448d1946a)) (q (w 0x1fe41198181030a 0x235e1af8b9e9013 0x60400881850c6d 0x234400088668c6f) (w 0xe0c00880150016 0xbba113c2270466 0x6040c2822709b6 0x89e00880150016))) (q (q (w 0xd3c26dc8a50f21 0x6040c280f905de 0x89c008800b002a 0x238c18b884091c7) (w 0xbbc1a7814b1016 0x540c0818501f2 0x89e11380110016 0x440d835f09b5)) (q (w 0x136e00580150022 0x1a1c0c28a611ded 0x440d835f09b6 0x234443382270f3a) (w 0x49c00a81830016 0x4212113c01103c6 0x13bc39284930a4e 0x1dbc06a80d3019a))))) (q (q (q (q (w 0x89c3b9881e89b7 0x4104515422783c6 0x21061608de09017 0x18ba468c5b5212d) (w 0x9de2d2859f04ee 0x3dd23ffc7ff17f9 0x238e53a8369032a 0x13742748c650951)) (q (w 0x23de1608ddc91eb 0x12fc371822b0f31 0x9dc67287910372 0x3f6434085b50b3e) (w 0xeec1df863111a2 0x89c2038325077a 0x1b8e47a89b88457 0xef41dc8b791c9e))) (q (q (w 0x10342008407064a 0x133a48dc781044e 0xf141e18111038e 0x1df42ea85590ace) (w 0x8ac3cb891b0b76 0x71e3c084bf0f32 0x2a4a267c5bb1331 0xf5c0e387830c0a)) (q (w 0x1e64088822b0f2e 0x144c63941c7897e 0x1e0c45c86a30df6 0x71c25d8e4f19a6) (w 0x8ac3cb86310222 0x100420384bf0f32 0x1e020e3c227081a 0x1e0c6f086e38dc6)))) (q (q (q (w 0x8ac3cb83bf19a6 0xb0411383b9077a 0x393a0e3c1c70f22 0x101c0e3822b8976) (w 0x71e113840d0802 0x1ddc0398d4d0f21 0x246e25f8799038e 0x7c42085ad04ed)) (q (w 0x18c448d86e30d02 0xef40e383bb077e 0x101c25d8e4f0772 0x1b8e113840d0802) (w 0x11bc3718d0b0f2d 0x1e6403984bb1c9e 0x10342008407097e 0x71e0e38777044e))) (q (q (w 0x1b8e25f8dcb0f31 0x3f643c881b9056a 0x89c0e3879d11a2 0x12fc6da4841877e) (w 0x21043cb8adf0216 0x89c200840d080e 0x1c7c03290189083 0x124c24a851b1cde)) (q (w 0x19842b383c50786 0x159e23785d51172 0x159c256c4ad0a81 0x393c23784bf0f32) (w 0xefc267877d0976 0xee442087810c62 0x89c2068401080e 0x1e440dc86e2899f))))))))) (q (q (q (q (q (q (q (q (w 0x133c3cb88d11fb2 0x21043328227077e 0x144c25688b8899f 0x1e0c35186fb18e6) (w 0x2104318846f19a6 0x71c26783e70f2e 0x10341158227080e 0x8ae1138401080e)) (q (w 0x1df400f8b510f01 0x1e5c34082770b5a 0xefc318878319a6 0x1ddc0e3879d0776) (w 0x101c25d8e4f0456 0x9de113840d0802 0x1ddc0e384cd0f39 0x13745ac44ad8456))) (q (q (w 0xef41dc84ad0952 0x71c3ce8191044e 0x12b62ea822b0eee 0xf5c25f89c50f31) (w 0x2ff44cc85ad0f2e 0xefc31886b1095a 0x1ddc25d8e4f0772 0x103420384010456)) (q (w 0x16b477544ad844e 0x7c35186fb0c1a 0x12ec13b84ad0f02 0xefc31881c70456) (w 0x89c20684070772 0x294a115c4c3038f 0x1374280801906d6 0x2ae43ff8cac84ef)))) (q (q (q (w 0xb5c16d865f0312 0x9dc25480c906be 0x1e041de83b9077e 0x103420084070002) (w 0x1e640e38867044e 0xc5c185422b8456 0x3fc0dc83850f22 0x2b7c2c88e7d06fa)) (q (w 0xf5c3028a9711b2 0x219c00087810d2e 0x3ff44884277838e 0x13ac271835906da) (w 0x2ae426e84a918ca 0x3e443be8a730baa 0x1a5c22282770f2e 0x43c083bd0772))) (q (q (w 0x9de0e38867044e 0x1374254836518c9 0x1e041de8a731572 0x1df40e388670002) (w 0xd6611383b91f22 0x98c1e98fd30395 0x233c7c68a1d05fa 0x23dc64487910222)) (q (w 0x1a5432d865d0d32 0x3e443be83590cbe 0xef41dc83bf0f2e 0x219c11380010f02) (w 0x1ddc13b8783038e 0x1e64115879d116e 0x17220e5c79913ae 0x8ae2d4859f03ae))))) (q (q (q (q (w 0x9de2498b930961 0x137c1acc4bd1c9d 0x11bc28a853c86fb 0xdf425e8e4f095b) (w 0x100420380010f02 0x71c4338227081a 0x385c0f9437d8396 0xce43bb8ea7050a)) (q (w 0x156c3cb86670b5e 0x6243aa83d70956 0x39bc4cc85810ebe 0x2ff42e985db0a36) (w 0x29cc35e86b90a7a 0x1e041dc83bf0c62 0x103420084070002 0xdf40e38867044e))) (q (q (w 0x3b4254433988de 0xce426e84e902d2 0x43c083bd0772 0x89c2068401080e) (w 0xd640e581c710ce 0x89c2068401080e 0x26e41ac41698396 0x89c2068401080e)) (q (w 0xef44d383398396 0x1e746a082270772 0xce426e86b5169e 0x1e040e581690cbe) (w 0xef40e388670002 0x12d20b4c2270772 0x3c1409841c78cba 0x16ac6ab41cb825e)))) (q (q (q (w 0x6c43818baf0afe 0xce62ae8d89079a 0xd661708a150b01 0xdf66db84990691) (w 0x672255c6a91f05 0x1c9439987411d62 0x8c08881050e32 0x7e4098812f008a)) (q (w 0x133614b8073150e 0x1d3c753836d0d75 0x157480e85a486db 0x33438e44cf8b56) (w 0x159e22c885a8ab7 0x21e2306c97112d5 0x1f541eb84bb11be 0x1ad62de8e2a8ccf))) (q (q (w 0x1b8e0358065123d 0x123402680c50f05 0x8dc81b8af10432 0x16d425d8879064a) (w 0x21240eb82c10ef6 0x400238ec85b103e 0x1c74117833d1762 0x3fc1928c5f0f6e)) (q (w 0x207c424813f0ef6 0x12ec43c885b0a3e 0xaac4ba889c8e3b 0x17c03782190f6e) (w 0x216c0eb851f0e3a 0xc942da84bb10f2 0x288c848471d9092 0x1ad414f87130e83)))))) (q (q (q (q (q (w 0x12ec192881f0432 0x424438946b58222 0x1ffe03c894c8ef7 0x27cc1a081231b6d) (w 0x1e0c6a6805f0432 0x16d444e82ab0ffe 0x228419287b705e6 0x17c6a641238faa)) (q (w 0x18c43bd81d30d6a 0x69440f82e70246 0x3f9c3ea84bb033e 0x1edc45085b5064a) (w 0x1e40ec86b48247 0x1edc09189150f06 0xc947f387d5034a 0x44446688a10b6a))) (q (q (w 0x199c4478e4d0e3a 0x1f5442481a5033e 0x150a091c8a1097e 0x199e23382e789ca) (w 0x392a35ac9dd0fa9 0x48c35a471d852e 0x2a2091c8a1097e 0x15ea226c0b3089a)) (q (w 0x21062db877b8bda 0x216c45bc35f11fd 0x228425f86b491a3 0x236625f88a08d6b) (w 0x21e247bc51b096d 0x10c44784bb1c06 0x22843ea82cf0216 0x132c46f491b91b2)))) (q (q (q (w 0x8e47398a9d036e 0x1c7c6c683851e5a 0x4ac64080cd01aa 0x207c46882f30216) (w 0x228c3ea82cf0312 0x1ad4450891b150a 0x2212091c12311b2 0x132e451889d1c1e)) (q (w 0x223a35acc051069 0x822468c8851882 0x15642c788e504ce 0x36b43a18d9e8413) (w 0x91c12083b691b3 0x247e0328a209237 0x21aa496ccb510f1 0x38e430a493f8aba))) (q (q (w 0xa741c380e49283 0xedc1d8806f177a 0x22142ea85e1025e 0x1adc47f8849034e) (w 0x44400088a30312 0x69c5cc40e5906a 0x23fc35d88490cb6 0xfac09746b78312)) (q (w 0x203c2b78947896a 0x1fc40d380f9110a 0x1adc1af83651092 0x228c0c484dd01ca) (w 0x39641a81110002 0x3dcc44281a71091 0x375235bc18916b2 0xbfc02483eb01ba))))) (q (q (q (q (w 0xfae0888b8116f6 0x1c9439e8d471e31 0xe347a98745123e 0x3eda1f5c3c507d6) (w 0xbf47c6838d10fa 0x1614331866105f6 0x21f644288d10ad6 0x3a721f5c36507d5)) (q (w 0x12d434c88cf07a6 0x21f41f58cab0d7a 0x69c44285e10bbe 0x2f0c0888189059e) (w 0x50c41a80e50d6e 0x212409180011146 0x48c00088a3116e 0x3fc4a340e58312))) (q (q (w 0xf04254866d0752 0xc5c33286630ad6 0x361c1a786bd09ba 0x197c45188492236) (w 0xa721f5c1890002 0x1c943a9810f00c2 0xec412f874d0e8a 0xb6c06a8061876e)) (q (w 0xfac1af82b9056e 0x44518189106a 0xd7c2f98c0487d7 0x1ade5dc83b08be7) (w 0x1cc35b8105025d 0x17cc0728c050506 0x62409180011146 0xd9403981ca8d6f)))) (q (q (q (w 0x15ac75285f30d6e 0x6242ea85e107d6 0x216c09180011146 0xfae332866301ca) (w 0x1c9405cc0b910a5 0xed419d82630e9a 0x3a940fc81f300d2 0xec22f9c6650312)) (q (w 0x1e1c39183550676 0x48c00088a30bca 0x1064618433b87d6 0xa5c141833b083a) (w 0x234a19dc91b0be6 0x1d34392810f165e 0x246c1db83b104be 0xb6c7c080d5083e))) (q (q (w 0x21241af82b9056e 0x221419d8835034e 0x4451818907d6 0x2e415f433b8246) (w 0x20d42f982830e92 0x21243f880f91b0e 0xd3c1b1835506ca 0x197c19d86bb195a)) (q (w 0x216c09180011146 0x361c35a40b981ca 0xd3c1b287f101f2 0x34bc42480e510b6) (w 0x445181890172 0x24e215fc3b70246 0x7d44a781cd0396 0xa0c3a2873d00e6))))))) (q (q (q (q (q (q (w 0xd3c1aa8d87106a 0x3e40a580e510b6 0x62405c8d2f1092 0x90409180011146) (w 0x1b8c68541cd857e 0x221444785590c9a 0x216c41a81a7027e 0x2e4697884901ca)) (q (w 0x48c00088a30312 0xc5449c8e9e827f 0x6e44a780ff0396 0x4fc03981f5025e) (w 0x2e469788490582 0x48c00088a30312 0xec41c280e510b6 0x204a09fc1cd0296))) (q (q (w 0x132c4ea888f00be 0x221463e834f1792 0x27740d383171b0e 0xb0440f80f9027e) (w 0x62405c8d2f1092 0x216c09180011146 0x2e2403040e581ca 0x69c44284cb0c62)) (q (w 0x4fe451818903d2 0x20d40318b8b1851 0x214c2bc80cb027e 0xd9408589d517ea) (w 0x190c6db413f9146 0x39409f87f08397 0x2e46978849057e 0x48c00088a30312)))) (q (q (q (w 0x2cbc1ee84b08173 0x107c271874d1222 0x1aec35e888f0482 0xacc32f86651f76) (w 0x25540e5878281cb 0xb040cf81a51582 0x2fd40728d2f1092 0x62442d831d123a)) (q (w 0xe140a580b90faa 0xd941db83b104be 0x39609180011146 0x228c1b282f30945) (w 0x39607281230002 0x31445e184371221 0x13a42a188f908ea 0x72e25e8878827f))) (q (q (w 0xedc141828b027e 0x228c1b280e5106a 0x48c00080b90faa 0x1374280892c81cb) (w 0xec457b84a2827f 0x5741a780c30276 0x5b4076813f02c6 0x6e401780770f06)) (q (w 0x20d402f818903ea 0x554063413f8106 0xb1409d81371226 0x1e0c24c813f1b0a) (w 0xbc076808300ee 0x5562388cea827f 0x1edc0e6c4bd10f2 0x7343ea413f827e))))) (q (q (q (q (w 0x147c71d41cd8172 0x199415c82db081e 0xd7c25e88791a5e 0x62400d81a51092) (w 0x1f5409180011146 0x4f215fc0e50172 0xcee42d8955063a 0x12f41f5c32f10f1)) (q (w 0x1edc0b682bf0676 0x1fc409f80ed039a 0x73605c87d501ca 0x21e418c832f10b5) (w 0xcbc4aa42bf9b0a 0xcec15f813c8677 0xe0215fc0ed10f2 0x58c1a0824f05c2))) (q (q (w 0xcec09e82bf02ba 0x21e437380ed10f2 0x137c2e842bf897a 0x33ac7148c1306c6) (w 0x1edc53d8bf5196a 0x5bc0b688790a3e 0x32d426e88c682df 0x72c01980390012)) (q (w 0x73441a816f057e 0x3943f880ed027e 0x405c87d51146 0x29dc0b140b98246) (w 0x10541e340e582ba 0x4fe2ae86e08247 0x2f320aec65b1a69 0x9f404f416f8e0a)))) (q (q (q (w 0x736594871a8397 0x73213ec3e7107d 0x1f04088883f0cfe 0x1bec35183e7097e) (w 0x32d441d41cd908e 0x22e215fc4dd09fe 0xe06289833b8216 0xafc54189351a1a)) (q (w 0x73441b84bf0f82 0x1bec3fc83e7107e 0x3b4c3e041cd908e 0x7a434588ef057f) (w 0x212425f82be8947 0x334c13e42bf839a 0x212467d827d9086 0x9f2265c847039a))) (q (q (w 0x1a0c265802b1c5e 0xae42381cd1092 0xae01582bf106d 0x210c3838a37100d) (w 0x734424851d19a6 0x258a13ec847003e 0x340c09386031982 0x7c13e883f0086)) (q (w 0x211c0e688490a3a 0x128c41b427d8056 0x2124015827d063e 0x1c07e402b839a) (w 0x11e423f8f4c81fb 0xae01590b2839b 0xc0213ec3db07e5 0x22ba15fc67f15a2)))))) (q (q (q (q (q (w 0x52c48043db8a3a 0x132e1b289008947 0x1c7a0e5c4570395 0x28aa2e8c06b00ca) (w 0x3eda2f9cf2900b6 0x190e17e82fb0e7a 0x1d52326c32f106d 0x1d6464f46b58ebe)) (q (w 0xd4e29283528d6f 0x117436d843d07e1 0x1bf463c443d8a42 0x1b8628c89108a43) (w 0x3f23a9c5cd0db9 0x8f41da40fd801e 0x204e6e886f88f0f 0x10c243ec5d1025d))) (q (q (w 0x8f408148c78116 0x2642468c3b1076a 0x1a8c3798dbd04f6 0x18ba477c6fd11a7) (w 0x16bc7f4490184f6 0xca43e949138aba 0x3542ad492d9066 0x1be433a830c8ab7)) (q (w 0x10d422149478d0e 0xcf412590cc8887 0x124c24a8f949297 0x12346588314929b) (w 0x1a242d981d7117e 0x256e46687a492ab 0x257e3df81510f9d 0x111c0fb82810cad)))) (q (q (q (w 0x18643828a2b0372 0x16ac794805b1d1e 0x974146854e92d3 0x7e456c8b5b04ee) (w 0x3d0c0c485d303ea 0x11ac23083c10afe 0x16ac2ae83f507e6 0x24fc45887c283eb)) (q (w 0xf4414a81f70372 0x16ac4b487d503ea 0x1f244af89930a72 0x43e987bf0f3e) (w 0x7d625e84bb0fa2 0x426c1ff84470f5d 0x19e463e82a1103a 0x1a0419285bd0602))) (q (q (w 0x28ac2278c5c851b 0x404083902a88c3 0xe4c1c4872288d7 0x13d41fd84f08a9f) (w 0x126e24d896c87f7 0xb0417583050e51 0x13d613d831489e3 0x1ebe34481db060e)) (q (w 0x3c40ecccd10d5 0x13c2458c6890aba 0xd241a188b101ce 0x157434484990cfa) (w 0x39c17743498582 0x6b42be825709e3 0xb042ae81db046e 0xbba1a4c349002a))))) (q (q (q (q (w 0x22c60d6857d04ae 0x1a2400783491039 0x224440a43498aba 0x207640d8181044e) (w 0x125c876877b0025 0x16418a83470cfa 0x8dc160859d1456 0x225c2ae8c2d19c6)) (q (w 0x1e622cec61b0d12 0xef44f8831917a2 0x15740c481b10eee 0xee23bbc1df0372) (w 0xbaa3bdc57f1482 0xc1455987991446 0x17ac3bb878101fe 0x36bc30c80b917e2))) (q (q (w 0x6c41de867d0686 0x16742d281df0ef6 0x338c11b82c10692 0x1a2444b855d185a) (w 0x77c3bd8bf10af6 0xd242ae859d0b4a 0x1dea2cec689112e 0x167c0ef83bb0362)) (q (w 0x225c1a4855d0b42 0x5a43c247778d12 0x1dec4b4c1b10f0b 0x22c4250857e8ef7) (w 0x1bb449a867d035a 0x1643d783151492 0x15743bd81df10d6 0x1a2444b83490582)))) (q (q (q (w 0xd263bb859d0eee 0x1592250c2271029 0x15960d8800d0796 0x4ba2cec95f0f3d) (w 0x40bc81047779426 0x1ebe1608e750632 0x20562d785ad0069 0x1ebc435c9d70f9d)) (q (w 0x20bc34484a10b32 0x22c61a485ab0b5e 0xa5c4198acd1069 0x24d401a8001075e) (w 0x9fa01ac225070a 0x164515845312c2 0x16b41608035062a 0x1a243d785950b5e))) (q (q (w 0xd242d584a10b32 0x2b201ac34f1162 0xedc11b87a304aa 0xeec0438a670686) (w 0xffc22984470672 0xc5417180591456 0x16b4160855d061a 0x1ebc657834f1162)) (q (w 0x266c2d785990d12 0xd242d584a1006a 0x20cc63487da92bf 0x257c1c283af052e) (w 0xd3c01a89fd1336 0xd242d584a10b5e 0x12542e840359162 0x1d2408589d5096a)))))))) (q (q (q (q (q (w 0x1ebc3df83d11f1e 0x3aea4afc0011066 0x1aec03284950866 0x12d42bc8a2b0d7a) (w 0x3fc02c81c7025e 0xe141d583151d7e 0x1efc000883312be 0xa5c14982891062)) (q (w 0x16bc2d682c10aba 0x16643d7859507a2 0x1a241a485ab0942 0x19447343ab9162) (w 0x4bc09584b50af2 0x25fc1c2831501fe 0xb3c3df8833076a 0x1ebc00083d10582))) (q (q (w 0x239e04a826e9163 0x206425485010a96 0x15dc0d68a0b0986 0x111c17783390312) (w 0x28ac48b849107fe 0xb0407f8059096a 0x22c400083d10b5a 0x166401a83ab0f5e)) (q (w 0xd242d785ab0942 0x248c18a40358d12 0xd242cc82c1006a 0x205201ac3ab0d12) (w 0x12842cc86890f5e 0xd601a83490b56 0x8dc28781db09e9 0x16ac25082c10d12)))) (q (q (q (w 0x51a1d5c0350692 0xeac0d682ef06ee 0xb046db837d09b2 0x15743448a6701ce) (w 0x1efc53d879e828f 0x2bc4287437d8eee 0x283426cc343046e 0x16ac25082c1122a)) (q (w 0x299c07380350692 0x1f5227ac55d0d12 0x1ebe3df87cf1ba6 0x5c46a2845b1861) (w 0x135c25483c10986 0xe0c35784d50e1e 0x135e1a180e70932 0x1c3e35290cb002d))) (q (q (w 0x20664198b071069 0x18a43d7870f09ae 0x16a425082371542 0x4741be8035060a) (w 0x16b42d7814701fe 0x299c1a183490b56 0x13d4170855d0d12 0x5d42a68f9c89af)) (q (w 0x2a41e48c7f0896 0x92c12a8359015a 0x126426b822506ee 0x2404380c314ce) (w 0x13d418285a90396 0x3c01a855d0d12 0x51c07f811d06fa 0x2a61a485ab0b5e))))) (q (q (w 0x13f4280854911cd 0x6b425484c30a96 0xdf405482ef0aee 0x12642d685ab0582) (w 0x51c08e808701fe 0x241a4800f0b5e 0x1ddc2ce40a981ce 0x14042a4809504de)) (q (w 0x12a4261854b09fa 0xd3c1778577035a 0x16b42d582c10152 0x47404380ff0932) (w 0xd2400785af028e 0x4c0e70012 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,2072697),(2,220453289377796),(4,1040457420286369939),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,702641815212294172),(15,16980410536),(20,139649251344409),(21,136901278269492),(22,2028384578034299047804910132412420),(26,1040457421360128181),(27,4787215711312213245700122248380584),(33,139103724535960),(35,77075810226505036154028182),(41,13825794191),(43,136354542321688),(45,1148550411634647175),(48,277316704827239893940847132676),(58,3800389597393611587600),(62,62870046267194771252543621),(68,92369178460297),(69,131956429430928),(80,6375989316),(82,1044962115666239513),(92,17047003262),(95,5071211535724672334564730135298228),(96,30829748429675369062522886),(98,9187518989632820895841),(104,30831334921729350308315176),(110,1918587496001439842308),(113,55012803184930330922893340),(114,623988277361513036796581281932),(116,66497856775238581711151237),(117,55617266207344130883035289),(123,8117414157133615865989),(126,810733705035423879),(129,279253416419729430),(134,222109872152620),(144,83573018370182),(145,1459221260285812740),(146,218256749289476),(153,77379554490089513994657937),(159,1121523316177797284),(161,3691323417),(162,619035913110468662295442718866),(166,4058770141607484596265),(167,1324114921604431912),(168,74962256284679070644772881),(169,136900472274968),(170,794641),(171,1135028614817218715),(172,55530035027973),(173,633902378470253115977607078050),(174,563017580164972605),(180,80273342496881),(181,3020234781),(183,77077913376038260135559344),(185,8855121772349846462488),(187,77380661420849018576715798),(188,1148554810352263352),(189,1148554810352263394),(190,77380661150554419477659670),(191,631424684191034964569100369974),(195,1139543212245418147),(204,10773132750418941878276),(205,10773348923201055662084),(206,10773348927599370608644),(213,69826371108886),(217,810742502202318980),(218,1026915284316102788),(219,1026919682631049348),(226,495452590436704303),(227,8254963734),(228,10846928735012546469894),(229,16040190086),(230,8892344073304956895284),(238,16980385816),(240,819750800968704134),(241,1335320),(242,1035923583082487942),(243,1035927981531652230),(245,9076870068535266394318),(247,56631426146372),(250,8523409164338612437016),(253,38085258954455229361668140),(255,77078245480485827631530006),(257,1031425481885761669),(258,9261337508720391168169),(260,311994743623349224523654709292),(261,123707138703412),(272,38085295852459622939607116),(273,495452588557721655),(275,1335409),(277,5030646720749273539747878333366455),(280,99517144965175),(282,34156250045217882449068076),(283,102266259734690),(289,4685734233740740468756),(297,633902378470289132129839653026),(306,8255291495),(310,1148557008300810281),(312,1116971880478941278),(314,564567155771003225575670390932),(315,68726725238854),(318,56629412298759),(326,2810232856300132929046583392310570332368117857),(327,1783487578738401321),(328,4026900497),(342,828762947890700311),(344,1144046259566682256),(350,3691298835),(351,633902378322665666335762530401),(357,9224480046622017282195),(358,74355948497810652570378341),(360,609138438975003868361523757204),(364,29139474219027),(366,100066832859161),(367,98967322034228),(371,68725986951245),(384,9187550532977523703905),(387,8781695141208258961583),(389,855785096552431766),(393,950360688592978068),(403,633901773896658352168356274396),(407,794679),(411,2271751207637107473953484406128649),(412,41875712476804072290849526162107039877),(413,6912983065),(415,123706333397032),(418,136905774383158),(420,1044962122512392373),(421,1040487),(422,136351656640609),(425,8523726945),(428,621515119063244966279559684252),(432,9335174030110903541857),(435,508962289538482180),(438,8295815049779761416236850053759005),(439,136355548954721),(445,131951596675096),(446,756688309946122262),(447,684627416702812180),(448,14966120473),(460,27203708975712865108738092),(463,6912663559),(468,76775866172376166591283348),(469,69823915529300741966889110),(470,56628473036825),(476,887298196832829572),(477,896305396087570564),(478,950348591616016516),(479,124804368744580),(487,125358017388676),(490,62129319985231),(492,5030510527697029477226265910714449),(493,69827377766462),(495,69822255308813959751778326),(496,8388976681),(498,1148554809681158351),(499,139104932913332),(501,139653010145335),(509,1567320846489067548),(510,224306412503116),(512,923326993851793540),(514,17531453724441157293981700),(515,932334193106534532),(517,1783460090746355756),(518,986377388634980484),(519,1033125766064871882756),(520,119860593524899),(523,6241755206),(528,508962289404715020),(529,72544109497576526230200526),(530,9482761497890326970464),(531,1153060606586691772),(534,1157564209166721181),(542,572024229395554372),(543,4685968442363652726854),(545,6912876623),(546,8523751503),(548,139648178307113),(550,7637744768020833730696),(556,56628540153881),(560,9408965512752000385158),(565,283750967458062340),(566,9408979025193706504214),(570,6510305309),(571,33853465129440271045066768),(579,77078356174386843682791449),(580,4990069519723467428908754277908646),(581,15033630841),(582,1071984270166769830),(583,1148554810352246968),(589,9076816018189959184531),(591,1126035161940902037),(592,1966243),(593,86321931657268),(597,1148553160078090418),(598,62128917282907),(599,74356280566225577106915463),(604,32989308690452),(608,1153058409375260853),(613,689132664993062964),(614,4169423582799421841433),(615,72846304058976641062584484),(616,574459795310133834047684739206),(618,1144052860663341242),(620,341684374835296258310650238973272806228130),(621,1002769818758124525847165739029),(632,846776247694688403),(633,4575211414528572620828),(635,100065759109144),(641,6912663577),(642,8301958157414907936913),(643,7583752233),(647,609138438938101360918879723692),(656,140204713058509),(667,217710886092849),(675,26576035900),(679,26105864236),(685,1769943792292634630),(687,15436906723),(690,76473007717344430653874309),(691,9371765713852778749977),(694,138554573168781),(696,9335097462319832539309),(700,1677901829),(713,1148557009375502524),(717,9335097462319832735908),(721,4686035996907550515246),(723,1148557009912176828),(735,28715308972093318854197292),(736,1148557009375518910),(738,68727060832285),(739,10201538657),(741,563012083211083817),(742,56631426015279),(743,2287666511357753573417),(744,218254735982601),(748,65894242622850079749456004),(755,37480832969660160073408558),(756,2250709958520020836358),(760,217711691661358),(761,1148550411634647246),(766,1135006072613863485),(767,1135039063399170220),(768,1135037413527748780),(772,255034690703814320419860791300),(773,562979093835259945),(774,4612140932571314167849),(777,8560320675683117465733),(790,633902378470275652120437309614),(791,1144046262788145326),(795,10939768893),(796,97927603583770076916531249),(801,118478493705750165850341382),(804,15053106167432971141196),(806,100067638517812),(807,5152356036069617329068758263267504),(819,8389402701),(820,1033125767164584837124),(845,4612240023311276949550),(846,69826371108911),(847,8523595835),(848,508936997549875225),(855,1144052860663316666),(858,1787984033016807494),(859,463924641380319239),(864,9999671321),(865,6789217068524472606781),(869,14966120470),(875,30239925542919),(880,29319956358351318570876972),(881,3800470661637148450825),(883,1810529),(890,1153061708313116862),(891,1121500773102297238),(897,1062975421308903557),(904,8389402653),(906,1080987062314131497),(908,213856219611140),(909,77380661420849012738146326),(910,62129789739049),(911,218254266122244),(912,633901471333153050184327233708),(913,213858904293420),(914,222652312633348),(915,224851335888900),(916,7748447747163028619411),(917,1153061699252051993),(920,3318037),(922,3219749),(923,3252517),(925,3350821),(927,3252519),(928,626453277144609765978617880598),(929,3350823),(930,216057927548972),(931,213861052039244),(932,217707194990636),(933,216060075294796),(934,222105241501740),(935,224854020571180),(937,4686022494356817854511),(938,1459221260218761286),(939,191870819483724),(940,56631425687559),(941,563017031214809165),(943,3252549),(944,3318085),(946,222657145061452),(947,9445881521099398504638),(948,217709342736460),(949,9187518980837935972488),(950,70126220757662197494333593),(951,3318109),(952,56631627161607),(953,1040409),(955,92368640614422),(957,594281345004146879235148103814),(958,1026900988382969956),(960,1134987379439861884),(961,1143994578694602878),(962,131951194325124),(963,4161249325),(968,819735405523927094),(971,1035908187637710950),(972,684627416702812184),(973,1008886589873487968),(974,810728206269186100),(976,657604719426961424),(977,92368641335345),(980,1153058409308151977),(982,4169369527510876217373),(983,9372026945724198912024),(989,1769949291864244268),(994,1328577834670768134),(998,616566985794377865346520776836),(1003,1121500773102297223),(1004,69827176546359),(1008,3689785716137936912454),(1012,67627347927078),(1017,824258248953725061),(1019,9408961006405741690977),(1021,9408924972110828724393),(1023,70126220762169645747806343),(1024,450613),(1025,9224493560170953719986),(1027,77380587629366377950445736),(1028,138550814466100),(1029,9445746396615083819142),(1030,129757943210147),(1031,990873288660639780),(1032,250091091644622525645348741157),(1033,631424986976067842365536960592),(1034,1049465722139508856),(1036,139654889537576),(1038,127008962273404),(1042,1842001386330562566),(1046,22541666254855),(1052,454900949786730537),(1056,9187564042126802657476),(1061,138548934582325),(1065,204820),(1070,18135842856281024290144260),(1071,454896551404675113),(1072,1117012568181407864),(1073,9150409303414520447096),(1074,26642989060),(1075,1116972980930379896),(1076,450610),(1077,131951596797993),(1080,8523669598),(1085,1153061705090916390),(1086,218254736015378),(1091,33551012273072582468943916),(1096,1139543212379906212),(1097,62125158727705),(1098,15089900568137686990852),(1099,135255501365411),(1106,491575),(1107,6912983122),(1108,609136323133309965395194380368),(1109,140204243116195),(1110,6936804533563372576901),(1111,69827377741886),(1113,68726725288027),(1114,13355458582),(1115,68723168157732),(1116,6912983062),(1117,69827377766455),(1118,4021822604766240948252),(1119,1071984270166614182),(1120,6241869894),(1121,69219341984054532276961372),(1122,8560329705973257527465),(1123,594282553745472044725884289164),(1124,77076031587437219002212504),(1125,12818817077),(1126,1677901841),(1127,67624126308374),(1128,34088551653398),(1129,77380661434359819607441570),(1130,34088551882774),(1131,572025879736918069),(1132,18112820773423618009964136053772451846),(1133,69827377725500),(1134,450389102479777817),(1135,6510133273),(1136,1148557009912430812),(1137,563012082606710829),(1138,60480052568134),(1140,201766424133708),(1141,92369245175848),(1142,1148557009912299708),(1143,77078356160951921304895650),(1144,1144037458238562400),(1145,59928753053766),(1146,63475837468670134038831197),(1147,53331616120854),(1148,6510190621),(1149,1823973793681522694),(1150,1148557008301686972),(1151,32989040255012),(1152,1144046262788145343),(1153,4161134633),(1154,1139509671972618264),(1155,756688860037414952),(1156,1116976830227611700),(1157,1548343),(1158,6678405983749633261592),(1159,6308438035),(1160,3320765255823988736044),(1161,1139537714687090857),(1162,103366442524819),(1164,9408695262688423854230),(1165,892973),(1166,855784545856987271),(1167,3691192327),(1168,140754468380829),(1169,1564720),(1170,833250047327371304),(1171,6825997952930667626524),(1172,105015844151461),(1173,8523620432),(1174,9298280511169976664088),(1175,8781695141206178586793),(1176,30225949706235849442795528),(1177,12684615735),(1178,1148522920622260386),(1179,8412399913481976782872),(1180,56629412569113),(1181,1148557009912398008),(1182,9445854497302006636713),(1183,8560329707622524969126),(1184,311994743918393529315901882372),(1185,69825498669118),(1186,950360688727212182),(1187,77077802650515278864507046),(1188,140204712927420),(1189,105016045478050),(1190,34155216914948768376627206),(1191,2617450503),(1192,77380144857964063808397509),(1193,1040406),(1194,72846562322414615743881385),(1195,572025878662783005),(1196,32989040254996),(1197,810727101253754902),(1198,7583809577),(1200,1450044),(1201,1121498015665127448),(1202,9408969982265559056532),(1203,68727060545581),(1204,8855468579212129091718),(1205,454896551270432809),(1207,1108009767845454002),(1209,69825498595398),(1210,7584096350),(1211,8523751521),(1212,33854018585810625662386222),(1213,90712930852902),(1214,13221101638),(1215,8389001245),(1216,1450039),(1217,572013784034893865),(1218,1040432),(1221,8523751465),(1222,1080947481975791640),(1223,34088551882790),(1225,83572547723273),(1228,76171182117838041390874820),(1229,1139514621721690274),(1230,77682818845547915690410132),(1231,9224480046622017282231),(1233,8523849822),(1234,67627213692964),(1237,828762948898160788),(1238,310770916827136005),(1239,76171182117838041390874757),(1240,62129655382057),(1241,8264965587876461969504),(1243,8855464076159572877366),(1244,7584096348),(1245,9445818464106941382829),(1246,633901471333153050184327495884),(1247,1148555905367113890),(1248,8389042224),(1249,1841994789260812297),(1252,896278454763593753),(1253,51681744576537),(1254,30240126844950),(1255,572010483688071193),(1256,72542264363739312596500505),(1257,68727664943149),(1258,204808),(1259,335897),(1260,98967321215001),(1261,131952670539801),(1263,68727060471849),(1264,38487470710809),(1265,38387896282777701094899756),(1266,1548415),(1267,563017029805252677),(1269,53332622761993),(1270,77380144857964065217847501),(1271,846777897297813668),(1273,1040433780048076967),(1274,130300517498972),(1275,1121496924677243028),(1276,6510313489),(1277,563009333827764284),(1278,851279847053607069),(1279,563012082607030325),(1280,1143993478645817425),(1281,1157562001888608368),(1282,9194119188),(1284,1121499673590669445),(1286,828761849185280148),(1287,26391030841351),(1288,1121499673590669476),(1289,92368640614409),(1294,45084674809881),(1295,10134208582),(1297,9999425558),(1299,450598),(1300,9445881522749001547966),(1301,13826056326),(1302,29138735923205),(1304,8523317296),(1306,925793),(1307,14831853662),(1308,13355458585),(1309,69825498497046),(1310,38486598270998),(1311,38486598271001),(1312,1044961022799282309),(1313,4698038294),(1314,2751668246),(1316,1144046262788087982),(1317,454892702174330888),(1319,62870636653085369849487502),(1320,563000534983155732),(1322,69825498677328),(1323,29138736037907),(1326,7583793193),(1327,2751668244),(1328,1564732),(1331,1126035161940942995),(1333,4868332964280174423327107244474504),(1334,76473745654672370307825840),(1335,450608),(1336,3691421734),(1337,563017031214735452),(1338,563017031214342189),(1341,4026867729),(1342,100617461989529),(1343,8255160390),(1344,76169374120719644240347284),(1345,1153061709319733421),(1346,139654687866976),(1347,26391030841369),(1349,9445818464106941358256),(1351,8523669529),(1352,60480052420678),(1353,60480052314134),(1354,62127104729096),(1356,17047216301),(1357,1121523316177813670),(1358,10201784453),(1359,66497856833787026402869393),(1360,631419243840446821342454792354),(1361,1135012122142802076),(1362,60480052568102),(1364,9076694401758298259591),(1366,38387490413869084560539692),(1367,56630419439654),(1370,828761849185206425),(1371,69827377872990),(1372,563017031214735420),(1373,9076870067985174544455),(1374,105011884302430),(1376,846777897163571353),(1377,8523251547150365376687),(1378,56629546762262),(1379,1153060608667295932),(1382,8523849790),(1383,9076843046387410083975),(1385,1022420481855627428),(1386,1022418282630906004),(1387,1085495069048594558),(1388,69827377856604),(1390,8523224525002509566087),(1391,6912884758),(1393,7382818854),(1394,828762948898070655),(1395,1135011021691650204),(1399,9445881521099733065791),(1400,9076874545743393079471),(1401,22541934731269),(1404,572019282331623472),(1405,65894242622850078675615876),(1406,62129655119889),(1407,631424381885793091214239760504),(1408,66497856797758229383905413),(1409,56631627399206),(1410,6913040422),(1411,1040509),(1412,1080961229026295973),(1413,633902378470018916152197423266),(1414,9408961009155191931064),(1415,69827377872958),(1416,1135007172124975158),(1417,633902378211998707192077582498),(1418,5192923327529778987905855465693365),(1419,8523276341),(1420,68726255394893),(1421,77075810226508334890238102),(1422,1040444),(1423,3557163037),(1424,563012082606669841),(1425,68727060865041),(1426,8523259933),(1428,126455917371444),(1429,1062977070778040541),(1430,218259366526980),(1431,27179868236),(1433,76473745654669071571763384),(1434,77078319244940828349309135),(1435,98966516506685),(1436,441403896880578610),(1437,77077913371508819166044296),(1438,9408924972107674493094),(1439,6752265019837868179496),(1440,8389058589),(1441,6752319063033396625460),(1442,3691421725),(1443,68726724976693),(1445,9408924972111030050985),(1446,77380587633821038034722840),(1447,990907379897245849),(1448,563012082606710825),(1449,1548336),(1451,846777897163571333),(1452,563009333827960868),(1453,69827377856572),(1455,29139809804293),(1456,62129320009807),(1457,31131979875570177766735876),(1461,91812442480676),(1462,115461875015701),(1463,1837530776884428881),(1465,495452590638030889),(1466,8389402715),(1468,1148554809748234424),(1469,4161200147),(1471,1080994217999442092),(1475,463924642386993193),(1476,68726255132717),(1477,1823973793681547270),(1480,508962289739964441),(1481,68726725271643),(1482,8523210793),(1485,8389533741),(1486,563012082607079492),(1487,572025879736918076),(1488,68916889231285583149793437),(1489,7449477167),(1490,68725651243067),(1491,68725651234845),(1492,69827176046639),(1493,69825296998447),(1494,1008892084880842777),(1495,74960337607122626161082516),(1498,90712461066248),(1503,69827377872993),(1504,8389361709),(1505,8389361723),(1508,59380540940324),(1509,56631426277455),(1513,1783495277937410077),(1516,77380587498732848476881044),(1517,1837537375027994718),(1519,1548350),(1520,8523251547150365376551),(1522,69827176439887),(1523,631425591586668718407550746814),(1524,8523849787),(1525,490947890089598984),(1526,53331616120840),(1528,108312969494662),(1529,4612140933121606918180),(1530,1024059),(1531,53330877554705),(1533,22542538678277),(1536,77380661294669605875736598),(1537,454889953395154949),(1538,26391030824985),(1539,9297974246605583335548),(1540,91812442480648),(1541,90712930852872),(1542,2751758353),(1544,4685977453961893036036),(1547,9445881440273816805401),(1548,9445881522748665594029),(1549,68725986951197),(1550,5645374791625588056116),(1551,1148557009375428796),(1552,33853944789827131569438764),(1554,16644833305),(1555,77078097884011944036024486),(1556,222105241526313),(1558,8892375605650314944687),(1561,8892168410377017901201),(1562,8389091383),(1563,9408947493957323702462),(1565,38386863166017186210103340),(1569,1139547059999326328),(1570,463926292258414633),(1571,631419243951253386574278500514),(1572,1121495271785504820),(1573,75264044833085625088704680),(1574,1139547611097522360),(1575,8523620444),(1576,68725987065885),(1578,9408915964911775596741),(1579,68727664812061),(1581,14966071376),(1583,6510329873),(1584,1564849),(1586,99515802632220),(1588,8389115933),(1590,8389001261),(1591,12684501033),(1592,5172638446277990208757447295500478),(1595,66498484090639526938181777),(1598,6789217068525882196125),(1599,1144046262788169902),(1602,3691372566),(1603,6913040431),(1604,68726255534157),(1605,28411786028905878771515396),(1606,572019281995685913),(1607,130307430326404),(1608,6510215247),(1609,794703),(1611,224851805790212),(1614,56628540227631),(1617,56631426162767),(1618,14462814868921438027822),(1619,38085295888482371839295534),(1621,68725651431484),(1622,68727664902197),(1624,14966907031),(1625,119859250946199),(1626,794716),(1627,1157563659545428159),(1630,515044718053547161499015979150),(1631,8523317303),(1633,563012083211083824),(1634,77380661434355418943291554),(1636,14965948486),(1637,9445872513900143747292),(1639,563012082606833724),(1640,563012082606833717),(1641,69826572509281),(1644,68915560935102388437680260),(1645,120960977502356),(1646,6912983078),(1647,6789226034488081432639),(1648,6789226047684301611105),(1649,8892375604550803300525),(1651,77077913344508114605703313),(1652,1153058409979633848),(1653,794704),(1654,1085497268072390820),(1655,9445854497302611009720),(1656,1153058409375260841),(1657,1121526065091354820),(1659,9187519006128649724039),(1662,8560118009301034123397),(1663,1080995317645303982),(1664,5192923331761462132468469508546741),(1665,1121527164602982497),(1666,1153058409308528824),(1667,572025878461669447),(1668,3468393252709913010180),(1671,62127104794641),(1672,68727060832333),(1673,56631627276329),(1675,139100570427549),(1676,29139004497942),(1677,4697825299),(1679,9445881521099398504670),(1680,9445881514501254799550),(1681,9445881516150522241214),(1682,463926291520200745),(1683,1067452079008948356),(1684,77078097838972647616594086),(1686,3689632565710375133188),(1687,68723033915428),(1688,4161085457),(1689,1080994217999245484),(1691,72846340682231216505757705),(1692,74357498236005667501842567),(1693,9335137996365948010660),(1694,71637304344289428509073540),(1698,9445746397715199426717),(1699,6912417811),(1700,1040457421158686884),(1703,68727060373533),(1705,69822679785497),(1706,7584202769),(1707,1135039063399170237),(1708,62129789599785),(1709,72845344589573134576918664),(1710,843831),(1711,1117020816129425449),(1716,218257822990340),(1718,9335137994716412084412),(1719,1148557009375502556),(1720,13503584177088541343783),(1721,9335174032860353724600),(1722,1148557009039925468),(1723,140204713017569),(1724,8523224525002509721750),(1725,7583793169),(1726,68723637919792),(1730,98967322140813),(1731,846777347407683732),(1732,1031424932129874068),(1733,1044961022799282325),(1734,8389115957),(1735,8560329651540652908569),(1736,255032272667680624427061526532),(1737,1008906378532003865),(1738,70126220762169095992148113),(1739,75264081708555524902273188),(1740,7382818914),(1741,8523251547150365376678),(1742,9408911461862038323398),(1744,9224412492627606724791),(1745,9408924972660920205478),(1749,7382818917),(1751,1040457421293019305),(1752,563017031214538822),(1753,1121496924677243037),(1754,981897982155882520),(1756,51681207705622),(1757,122608364740633),(1761,8449626711987856973988),(1762,29319771904421380357472300),(1763,563000534513369133),(1764,45083668135943),(1766,990873288190853190),(1767,828761849185247365),(1771,8560329705972250779782),(1772,51680737804313),(1773,1450046),(1775,9076653871010986516646),(1776,9408979012556504359090),(1777,14026547294),(1780,1121526065091354845),(1781,138003474841748),(1782,77380587593326032837787810),(1787,8560113501852780404871),(1790,6912868420),(1791,68725986533393),(1793,6913007638),(1794,4612194980717128024093),(1795,1135033558256828438),(1796,9408884439712303276198),(1797,1040439),(1798,67706598095883976588689504),(1799,563012082606768164),(1800,563012082606833700),(1801,1148557009912447198),(1805,8523726939),(1806,8523726873),(1807,745497),(1809,4685900878472160854060),(1811,124809335308436),(1812,6510329933),(1814,136905304703000),(1815,1139547611097129129),(1817,2140029502323630850052),(1822,71939646596753318401589398),(1824,8892402627796626940069),(1825,161079661477892),(1828,17531416839961858464342022),(1829,62129789739056),(1830,136905774579814),(1834,6510207044),(1835,609136323133350497794323972231),(1836,8744747577974843482260),(1838,8523220020303169265814),(1839,3542193746400837730332),(1840,247606143699950350403966746630),(1841,8707908163811694452869),(1842,572024230469533775),(1845,55528894382125),(1846,1031427681043259561),(1847,217709812637772),(1850,1031424932129742981),(1851,77078245444448234050519202),(1852,68727664844845),(1855,34088551882777),(1856,6308904985),(1861,1071983720276615337),(1862,13826056329),(1863,1148550411634647206),(1864,9076870068535266394247),(1866,30239321432084),(1868,1080947477479497752),(1869,743162665576996924),(1870,3320765255824324354092),(1874,45082728497159),(1875,37783101318059662709833774),(1877,508963389251592217),(1878,68726724984891),(1879,62126568210473),(1881,9445881521099197178046),(1882,6912663593),(1883,3557138452),(1884,62129655382033),(1887,589329282504707861550000816222),(1888,55617340012335922936791142),(1890,315282213036040214),(1892,67076786372627),(1894,6308683795),(1897,69825498374169),(1899,1466423),(1900,224854221955118),(1901,69825901346878),(1903,31131795439656287464644612),(1906,7382818910),(1908,1116971880478351369),(1911,55531914207237),(1912,554652452634508220337224466528),(1916,68723436593188),(1917,34088820334630),(1919,572024229798355023),(1920,16644243553),(1922,2545884884747247853574),(1924,8523849781),(1925,8523669595),(1926,33853944789819433645621292),(1927,9408663735840623763606),(1928,722987208006830026910370938884),(1929,8389492795),(1930,30829748465705265861550086),(1931,55528357437448),(1933,26391030702085),(1934,9297992278594801811480),(1936,252556090025577527100190015492),(1937,29140078370836),(1938,490917101146767368),(1939,572019281391763503),(1940,1148550411634647238),(1941,9408695262138332397718),(1942,26575626284),(1948,4563738631),(1950,76167972019532010070442038),(1952,9408979015306290380975),(1953,1085497268072390852),(1954,54407786769205916978675764),(1956,51131451678741),(1957,734156016010969188),(1958,981897982156111924),(1961,222105577119788),(1962,9408924972660920434886),(1967,1035947774888738918),(1969,9408924972108949561510),(1970,70126220951324678387548182),(1971,45083668160519),(1972,1085493419445690537),(1973,43985162919943),(1974,981897982156013608),(1976,88859848212345678522023959),(1977,68726725247029),(1978,67623992074276),(1980,5192928284126082183797983338430668),(1981,247606748421128088847904817158),(1982,222105442885678),(1983,756690507694317608),(1984,563000534983155748),(1986,671751),(1987,101167217795220),(1988,1040432130579177619),(1990,5503377415),(1991,8389115963),(1992,1040457421158785193),(1994,279801652587444636142385905670),(1995,131951865110556),(1996,1085469776657326242),(1997,3557007385),(2002,77380587633858429484122274),(2003,6678405983748827086872),(2004,6913007641),(2005,1157565307067269232),(2008,7583809583),(2010,72846303856306409681731734),(2011,10847144917140509089798),(2012,1139511872942481555),(2013,8523251547150365376681),(2015,1008890439170834528),(2016,490925348289396781),(2017,1819524076835577909),(2018,906210496653181138926179958844),(2019,77380144799411771899764896),(2021,69827176136751),(2022,572019282331172911),(2023,1121523313090568342),(2025,162184005533772),(2026,2515298598551167508531403343396908),(2029,628947897750361596845895303334),(2030,633902378470293655521213210786),(2034,9187519004478375534743),(2035,1153058409308160169),(2037,74357830281905344559308966),(2038,3691192340),(2039,9335178533710396661980),(2040,4848067889464883355353859535077400),(2041,9408884439714383716527),(2042,9408961000907847622825),(2044,623994323909329235073576566948),(2045,123707138146328),(2047,9408979025202364457129),(2048,6936804533563708219540),(2049,6789217066326523355284),(2051,631419546256495266526410383522),(2053,9408956494009484279928),(2057,98966314942516),(2059,1148549312122773638),(2064,609126650177158998776142250116),(2065,69823915520293541906776200),(2066,69826572509206),(2067,623994324093756122520821670036),(2070,1153058409173934249),(2072,75264524430416589580189750),(2073,1044936280432255139),(2074,3800434644936837709828),(2075,837766848812695697),(2076,69826572509278),(2078,60480051945479),(2079,9445872513895646904477),(2081,1117019159478935577),(2082,9445881522749001294014),(2084,4685927891273496297478),(2087,851279296895164548),(2088,8560329707621518287023),(2089,626473226597592430477972045996),(2090,77380587593326032367927453),(2091,631423775873356776761120276630),(2094,77380661434357071029395637),(2095,77078356138405333248000157),(2096,77380144848956864553672879),(2097,3691421721),(2098,15034212557),(2100,2751668231),(2101,27203708975707367282163756),(2106,222108932620341),(2109,1677885457),(2110,8523751527),(2111,1130507972356915350),(2119,224857711657009),(2120,76471347307691621823561876),(2122,77075773283475643096572054),(2123,574474000446768720772995268740),(2126,124809201172684),(2128,631419546256301607894142754978),(2129,631419546256306113692793381026),(2131,131952670416936),(2132,9187519006122944765993),(2136,1819487788119498793),(2141,1139532215585407016),(2146,123155503783960),(2147,727939572700690847966047551493),(2149,1139536614974398628),(2151,77380661420846272550281435),(2152,139103053660188),(2158,14905424104259827433478),(2160,125358352932996),(2163,74357461319966531831709758),(2164,51680737902599),(2166,125908712800453),(2170,8560329682331810914401),(2171,8892371075658582843489),(2174,1031432627436011654),(2176,1747451636101980164),(2177,44535388880904),(2178,204807),(2179,108306593292313),(2181,222109872128041),(2182,950363987329343654),(2189,1220633),(2190,16039862373),(2193,204817)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2739457 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x18ba043c6ab1541 0x315204ac6af0812 0x77c2d480950d52 0x95c1ac87030772) (w 0x8a40d682ef06ee 0xb042ae8689044a 0xd41a485ab0942 0x1cc40c40a98012)) (q (w 0xbbc1a787af025e 0x135407f84a90aee 0xb0433e85af0756 0xd242d586890aba) (w 0x51e3bb81f48187 0x130c2a58501197a 0x115c2bb80ff0952 0x31fc177831507fe))) (q (q (w 0xd0c1a382af0c5e 0x16a404380c3045e 0x12842d785ad0ac2 0x19f401a83490b56) (w 0x30e344855d0582 0x143c1a1896905dd 0x2a4061859703be 0x2401a83490b56)) (q (w 0x1a242ae82c10cfa 0xc6440a80010632 0x136417540a98692 0x1a2433e80a9141a) (w 0x16ac25082c10aba 0xdf2054c0350692 0x355c2618cb30a0a 0x30e1a780ff0706)))) (q (q (q (w 0x30c2b290cb0bb1 0x43b425082e10b02 0x142436840c3892e 0x2c3c3b987d283eb) (w 0x4c0fa8255872e 0x6c42ba80b9077a 0x18a418c80c305de 0x8dc301862715e2)) (q (w 0x1574344850f0756 0x12842d785ad0582 0x2401a83490b56 0x30e05484970ce6) (w 0x3e143a68b8b10a5 0x276c1db82970fb6 0xec41db83930476 0x95c74c87be84af))) (q (q (w 0x624177834f06e2 0xfb425a4257866a 0x180c18a8d5901fe 0x6e43ea85a9126a) (w 0x1f4c0fc81f3160e 0x1efc3e78001052e 0x3a9a137c4a10d12 0x180c31d863f0512)) (q (w 0x24d429683ed03fe 0x20cc41a84b3096a 0x1dcc4ea8e1f0216 0x9bc4ed88930002) (w 0xb042ae868904ae 0xd242d584a10b5e 0x2a42488673006a 0xd2440a80c3066a))))) (q (q (q (q (w 0x226c266883284af 0xabe0d68dc284df 0x24d4795811f04ad 0x1a240ef85a90c5e) (w 0xd242d584a10582 0x30c11783ff006a 0xc162ae83c9055e 0xc141de8e7504ad)) (q (w 0xd242d584a10152 0x15741e482af0012 0xc3417181448153 0x8bc31786ab126a) (w 0x77c25082c10d12 0x4ac12a87d4828b 0x3fc57882e52196 0x51455083ab046e))) (q (q (w 0x10040ef85a90c06 0x32407d80f301f2 0x128416086890152 0x2401a83490b56) (w 0xf24157840307fe 0x133444e40a98aba 0x2c3c1374145906a 0x228212ac001028a)) (q (w 0x20c412bc8991316 0x5141cb825484df 0x1584301826f059e 0x16a42d785ab0b0a) (w 0xd242d680350aba 0x4a0a2c68903be 0x1b6a12ac6250956 0x43e986970a5e)))) (q (q (q (w 0x16b40a287d10faa 0x16a412a86030692 0xb04054803503be 0x2b7201ac6890aba) (w 0xd418c8145823e 0xdcc06140358582 0x1c0c19c82ef0bf2 0x1e1407d8e750362)) (q (w 0xb042ae80a9006a 0x241a485ad0b56 0x283458d83a88013 0x413c0fa40358582) (w 0xc5449a89132196 0x77c004855d0d12 0x432a054c5f70d46 0x1a8c0fa40c38aba))) (q (q (w 0x413c1278c4683eb 0x242ae80c303ea 0x4c05482c70bee 0x2a6c6bb84c28153) (w 0x17dc0548059023e 0x51a054c01303be 0x16046c284310902 0x47c26190ed09fa)) (q (w 0x4c004856101fe 0x77c2ae8a9b1b5e 0x22404e805c8187 0x130c27e84310902) (w 0x1a242d486271536 0x15742c08d8503be 0xb52044cdaf0012 0x2cdc52e409d9096)))))) (q (q (q (q (q (w 0x27442388431042 0xc520fac2b3028f 0x142c0fa867d0dda 0x1a242d48013093a) (w 0x356441041f583be 0xacc04ec09d1086 0xec462b85fc84df 0x209c6ac8872855f)) (q (w 0x249c6ac87ea85c7 0x27432f82e3055e 0x9bc7608315070a 0x1740a480a702c2) (w 0x10c422d808b00ee 0x8a404484bd03ea 0x6248278d850366 0x161417990ed0b02))) (q (q (w 0x36bc00986d50012 0x157434485a90c06 0x128405480c303be 0x47c199405d8f0a) (w 0x24d41638315061a 0x189c02e85fb046e 0x1a246d78a9b0b52 0x4c0ef80090aba)) (q (w 0x15ea02ec4a10f0a 0x415c11b4077a1da 0x16bc6a48ff30346 0x154421840898d12) (w 0x3f401b809302c2 0x24d425481490bf6 0x2aa41858945058e 0x43b427e80890666)))) (q (q (q (w 0x164004855d0d12 0x128425d81df0026 0x33ca01bc78500ba 0x3f3c876813f1a4e) (w 0x16400480370986 0xec201bc78500ba 0x315c3ee40899096 0xe1404488471076)) (q (w 0x41940a386f50cbe 0x22625e84bf0e2e 0x2242858a6b118d 0x9242fd857b0b2a) (w 0x15740c48d850366 0x128405480130012 0x1e1402e805500a2 0x15601b84bd21da))) (q (q (w 0x165449a907f18e1 0x1542c0857f0bf6 0x1a2487684bf097a 0x2a400981df0aba) (w 0x1e1402e80590942 0x15143784055806e 0x68c6fb40898df2 0xdc02a85af212a)) (q (w 0x1e14250805d00b2 0x1a241f18d2880ab 0x34f409f405d83be 0x16b42ae90ed00ee) (w 0x10bc2158cf28117 0x110426389788127 0x1b7c36e82610c6a 0x1a5c656841f075e))))) (q (q (q (q (w 0x101a04ec35f11b6 0x24a2053c0e101e2 0x39c48640a9858e 0x38614a897e8187) (w 0xfe020803f1479 0x20f44218b9d108d 0x2bcc834871e81e3 0x3f1420f88e881fb)) (q (w 0x131c34b88db0d76 0x22bc22086970d7a 0x1aac8034147961e 0x19947c641498ce2) (w 0xf441f488a882c3 0x15a43308557096a 0x18dc1d841f58ade 0x2c0c6b888e484df))) (q (q (w 0x4ce2428132855f 0x2982171c17119cd 0xb96000881b0c6e 0x14fc2a084df1b89) (w 0x3edc17e43059c52 0x1bfc469433985f6 0xd260e48590868f 0xd660008b07108d)) (q (w 0x10e42f283c507e1 0x23ca1bbc765088a 0xdf620b8ad90832 0xddc21c8f6b0e3d) (w 0x12c424984951222 0x388c3c58ab7096e 0xdde3a6874f0e92 0xeae4578269156d)))) (q (q (q (w 0x1282113c2271e95 0x61c25043e995ae 0x30e07980c2830f 0x184a074c16d01d1) (w 0x1bf460c440981f6 0x10c637e905c8857 0x94a0adc6fd02b5 0x19c404342538df6)) (q (w 0x112e1e988f6810f 0xb6201acf870069 0x2c5436942d9819a 0x8ae344822a893b) (w 0x122213ac0f904e9 0x1cc37144898d12 0x5460f481508957 0x3962b68e5901c9))) (q (q (w 0x130e38286a9219d 0x2d6a26ac3630205 0x24d458944d78ba6 0x13d649a8dde89b3) (w 0x1362148c3630521 0xb9449a44d98d0e 0x14164a889bc89fb 0x19c44df826b0b41)) (q (w 0x1c02a426b8d0a 0xffc2ae8dd7001e 0x343c2450f8806 0xdb42778ad88a93) (w 0x1dd41fe86971d4e 0x894573436d8e8e 0x1a6426386bc8a97 0x154621d8d068a9b))))))) (q (q (q (q (q (q (w 0x159621c8437156d 0x19e41638f69046d 0x15be00088328adb 0x15d613182690b21) (w 0x48e1fa812307e5 0xd22bbcb6b0619 0x137440745978636 0x17662308aa08b3b)) (q (w 0x1822244c1d70911 0x186415f45f9993a 0x47479e42bf8e02 0x8c442c87f30bf7) (w 0xd042a582368bfb 0xb143948915141a 0x24743c046098932 0x216416087f31502))) (q (q (w 0x17f440d86090462 0x17ec42c42318646 0xf601e803e8bf7 0x3c7201fc4bd10ed) (w 0x17f601f8127065e 0x2162304c32f007d 0x228c2fe860915ca 0x147466f8eda8c27)) (q (w 0x147c703462987ae 0x2c6c49a80ff1586 0xfc40d8c7d0c26 0x182442c82c1141a) (w 0x1d22317c0f30bfa 0xa2c28f801b165a 0xedc07f85fb0726 0x20cc19a8b1b0762)))) (q (q (q (w 0x18bc11883830c26 0xb045608a0d069e 0xfc2fe860910b2 0x4c201fc81b01e6) (w 0xb9a118c12b1386 0x146c28a83fd16de 0x10bc30042e797b6 0x14741d5425984b2)) (q (w 0x14f460e8dcc866b 0x1e4c1a586148757 0x110c23784670eca 0x124c6cc82670756) (w 0xf5c4538cdd0cc2 0x10be7d487c08757 0x1d2c2e8910307e9 0x17ee30a878d0f1e))) (q (q (w 0x274a2fec9610ca9 0x442246018d2e 0x185a304c8470056 0x22cc3b287931746) (w 0x2c6421c82970baa 0x20442b446138c12 0xebc32d869904d2 0x330c21c8ead1572)) (q (w 0x17544d88b19052e 0xfb4604848c8c2f 0xfbc0fb448d87a2 0x2444539826702ba) (w 0x172424682771cbe 0x185c1b2835506c6 0x180c21c8b190c26 0x7a42b08cc31362))))) (q (q (q (q (w 0x182441f85d50c62 0x57636a868b052e 0x2c644888b931345 0x3c4c73289b11f9a) (w 0x57442486970c02 0x57614b86090baa 0x82c41d846f0c81 0x57414b86090baa)) (q (w 0x17540a68cc282bb 0x8d44599012829b 0xd8c4d8814d1632 0x5742ea861706aa) (w 0x41445c414d8c12 0x8d45438b631726 0xa5c2ac8c031912 0x17540ae814d0f82))) (q (q (w 0x185c304420b8c12 0xd541058cc2891b 0xa5c0398f17091a 0x536304814d0f82) (w 0x82e1e18b1907ed 0x2fb2246c10b096d 0x1d3c17345c987a6 0xac7d88f8f12ce)) (q (w 0x182652182fa8c03 0x30ca309c38f106d 0x2e6c48842a98552 0xe1c1c689b909ca) (w 0x1804088844b16ea 0x185e1b28e048c03 0x5fa317c663170d 0x18fe42488371fca)))) (q (q (q (w 0x12ec41d86010055 0x42a40ae883c8c03 0x210c300863f1042 0x1f0441d86d502f6) (w 0x2efa0aec4bb0b0a 0x210c2d883010c06 0xac0ae88491892 0x1e720aec4bb1076)) (q (w 0x24bc54e8aa9018a 0x1ea418f8fbb0dd2 0x2124300883702fe 0x53441085b51892) (w 0x19e43e084bb1076 0x12fc0ae855d107a 0x1c0487a8848818b 0x16c425d883b0f52))) (q (q (w 0x53642187c113b2 0x21243fb8dbb057d 0xac0a688371176 0x16c425d883b0f82) (w 0x31625f80c51086 0x237a0a6d1050e4d 0x20ec25f87c11652 0x2122062c0c50976)) (q (w 0x1a0c33f88371176 0x12ec41d802b018a 0xac1ac88448057 0x1db20aec849018b) (w 0x12a20bfc5af0346 0x196c1e08ab90996 0x2d6426e85691c22 0x211400088470baa)))))) (q (q (q (q (q (w 0x20f442181890056 0x8421acc7f902fe 0x2c8c3d28083206e 0x20f41ac8001108e) (w 0x11c015884502fe 0x210c16389450ff2 0x161436a8ec1167a 0x2a7a1acc1d702ba)) (q (w 0x32459b81710a02 0x28d442988471076 0xd3c01588450002 0xed414d87a50997) (w 0xe143fc80470762 0xd643e088430616 0x161436a8ec1167a 0x398a023c1d702ba))) (q (q (w 0xa9412680850062 0x68c0bf82132046 0x36bc2d780592146 0x256c3e0417f83ae) (w 0x11c07f808100fe 0x4590884686b3 0x210c14082a50f4a 0x20f40eb8b3b0422)) (q (w 0x1fe40ae804702fe 0x1f02300c02b108a 0x17c1ac8b43025e 0xd6602380ff0c02) (w 0x3fc300c05f025d 0x211a31fcb430f82 0x211400081f50baa 0x3fc34481f58056)))) (q (q (q (w 0x68431f8b3b1086 0x20f40eb83590312 0x1fe40ae804702fe 0x189c65886f882ff) (w 0x19e416382371542 0x5fc49a8fbb0cea 0x75c0ae86890ff2 0x5941da4047808e)) (q (w 0x2334037829b0146 0x255437c40a388e6 0x40dc0d1821482cb 0x355416390a10f4a) (w 0x375c3018acf04aa 0x3a2c2d7850f1e8a 0x1fe42b0855d1696 0x75c36a86890b0a))) (q (q (w 0x6240fa417f82ba 0x375c56782150216 0x28c3d282a50d12 0x24943e0817f107a) (w 0x75c02381e905e6 0x85402f89d486b3 0xd642ab85690312 0x442385d5054a)) (q (w 0x20f405187a503ae 0x7a449287c102fe 0xac42282f3008e 0x204c1f789d486b3) (w 0x3c41e283670a26 0x20f442185d50f82 0x155c7b240f1908e 0xc5407f80f10cc2))))) (q (q (q (q (w 0xd640a489352142 0x75c00086890ff2 0xbcc023892502ba 0x5fc015884503d2) (w 0x14e472f41499086 0x21c3018be70eb6 0x144c05083d10456 0x12cc25a84c706ca)) (q (w 0x19842b18a731572 0x28aa050c9350cb6 0x165402c827f0136 0x282043c087137e) (w 0x7d404380f10aae 0x211c344831501fe 0x28c3d281d70002 0x1f040bf883d1086))) (q (q (w 0x211417981e9124a 0x11c0a4820d0056 0x21e0ae87f9126a 0x8dc04b862704fd) (w 0x19d433c82c70bb2 0x1a243fc8935010e 0x210c05187a503ae 0x5740f489250f82)) (q (w 0x11c0a4820d05e6 0xa2470f8910810f 0x18ec31e845f08d2 0x1c5a04bc2390c06) (w 0x1a2437c8eb30a8a 0x17547898087012e 0x211c421817f107a 0x1f0401588450002)))) (q (q (q (w 0x57402381e9124a 0x114c056409b85e6 0x2cdc515808f088e 0x41fc1028ab900b2) (w 0x21c04b809b0d2a 0x3c4c0a4820d041e 0x20f42ea80a30f4a 0x4423884302fe)) (q (w 0x1f040eb802b108a 0xbcc02381e9124a 0xe1426583b0812f 0x28c3d28087012e) (w 0xbcc49287c11086 0x372043c04703d2 0x31a44ea885300ca 0x346c0ac8165070a))) (q (q (w 0x18647b1867107a2 0x5fc41e80870ff6 0x24943e08001108e 0x21140f481d7008e) (w 0x57434482f30056 0x21e4eb87c0808f 0x1be204bc04705bd 0x26e33984911992)) (q (w 0xedc0c983c517e5 0x1d943b48c2910ca 0x2fd471484df08ba 0x211c28f8cb519d6) (w 0x208404b90130002 0x25e0158845008e 0x2868768dc31e99 0x28e11b89bf1b41)))))))) (q (q (q (q (q (q (q (w 0x28c2f791071e85 0x3ca418383d10136 0x1a243fc86190b56 0x1f042ae882102ba) (w 0x26e04b883d008e 0x210c04b85850999 0x1f0402388210136 0x17bc720857c8137)) (q (w 0x76c2308447137e 0x16c2d58f290be6 0x3c62ae86891d1e 0x25347ca85290961) (w 0x1e741e080b51e72 0xffc21989af1332 0x16841e881df1456 0x20840ae86891b3a))) (q (q (w 0x442180470aba 0x41fa0a4c02b108a 0x113c23089470272 0x5242cc855d00ba) (w 0x25c41e80f10136 0x176344815d0ff2 0x1be475985310e2d 0x1c08f805520fe)) (q (w 0x166402e8a2b001e 0x3c40a480010d12 0x1fe40ae802b108a 0x17604b883d0136) (w 0x1aa4050829712f5 0x1e7424c8a670146 0x11c07888431042 0x76c0dc87f902ba)))) (q (q (q (w 0x1a2402e85a903be 0x4e604b883d0aba 0x1aa44df81af0141 0x12f438b40a18ff2) (w 0x26c3fc80f10002 0x76c09c80a11d66 0x2114344805d0b52 0x25c41e855d0056)) (q (w 0x25d441d40a182ba 0x230a09cc5130a66 0x26fc25481af09ba 0x4e437c86730d2a) (w 0x67209cc7f9079a 0x7dc03680671c86 0x28c11c829703e6 0x4e43ce80b50932))) (q (q (w 0x76c0ef80a1014e 0x210c02e85a90372 0x57434487f901e2 0x157400088471042) (w 0xac02388450136 0x404a02ec097107a 0x11c41082971c96 0x17430c88430c06)) (q (w 0x3fea02ec09b02ba 0x2fd4182409793ae 0x20ec28f83b50506 0x8e40008847012e) (w 0x13f401588451042 0x574023805d070a 0x1ae2023c02b108a 0x179412e82610fd2))))) (q (q (q (q (w 0x24441c98c87076a 0x1d943c48bf51782 0x137429d83aa80bb 0xac4228001108e) (w 0x20fc3e08cb519d6 0x110c1fe4097808e 0x25c093842e8137 0x25e023883f1076)) (q (w 0x397c3b480fd0759 0xbcc2968d47098e 0xf5c20b80970a72 0x25c7fd8047107e) (w 0x29e27f83468143 0xa2432d83d50d35 0x2d61db86bd0d7e 0x8d2078c2970759))) (q (q (w 0x3c4320863d08d2 0x1d32078c6990d66 0x2f0c1c980fd965e 0x144c05388471782) (w 0x3144248687012e 0x17c209cc0a10ff2 0xed414486390ebe 0x3c435c85db0272)) (q (w 0xbcc05a84bd0f82 0x29c4238bc11786 0x2ca4050883f0ff2 0x212434380970a26) (w 0x164205ac047018a 0xaba078c25d04c2 0x17209cc5591796 0x17943aa8b93086e)))) (q (q (q (w 0x1d3c3ca81390f16 0x17c43af8bc31782 0x2a4c0858ffa80bb 0x1e5402e83f90c2a) (w 0x1765e08bc30e9e 0x3c62ba80f10769 0x29c42380b500ba 0x2ca4050883f0ff2)) (q (w 0x212434380970a26 0x20fa02ec047018a 0x1f0402e80470676 0x11c25e8096808f) (w 0x14f420c86b8808f 0xe34391405d89ca 0x20ec023864c812f 0x21c053c4bd0143))) (q (q (w 0x11c30940879042 0x229408484d4816b 0x4e602781e6818b 0x11c41b8503107d) (w 0x20da0a4c0a70f82 0x29c3e08047014a 0x29604381490b66 0x73405a8ddb0cad)) (q (w 0x212438284c30c32 0x21c0a485b3014a 0x259c08140878142 0x12f43e08111071e) (w 0x21c4218001108e 0x211402388370142 0x8f4443402b8056 0x250c34f8e290a82)))))) (q (q (q (q (q (w 0xed458e83531756 0x14cc7e34047872e 0x28620d89e6810f 0x1b5a052c0e7180d) (w 0x362c17840a782c2 0xe3420540b595a6 0x1cdc39880d916f6 0x40e011819b0e72)) (q (w 0xaa0a4c343046d 0x37c3c2415d92ca 0x180c390416199b2 0x5fe000889882cb) (w 0x226a0d7c3571749 0xae476441cd8002 0x13c026830a83cf 0x2d6c12282da83eb))) (q (q (w 0xfc3e9420586d2 0x83e71484f2841b 0x16b42ae8ff9027d 0x2efc42d422b8366) (w 0xc948548822847b 0x24ec1a9885a84ff 0x2154180860304fe 0x16b425f804306c2)) (q (w 0x12ec426427f8aba 0x215213fc27f05bf 0x5ec11e4307946a 0x123211ec859060e) (w 0x9fc11e43478a26 0x157416f83010c06 0x3df4885423d8b5a 0x3540668725172a)))) (q (q (q (w 0x228c13fd10514be 0x24015855d02f6 0x15b424442df9066 0x1f4c16f831f06a7) (w 0x16b4616881d097e 0x40cc1a942df8aba 0x30b418f902d0c8e 0x2e21a9c55d0b5a)) (q (w 0x5ec1acc57d1e12 0x16b42ae80090056 0x43f424d801686c3 0xd842f785ed046e) (w 0xc0430d8c2d0d02 0xc521b0c5ad0aba 0x77c67b805914c2 0xac1af868106c2))) (q (q (w 0x25bc11b43158012 0x1f3442085ef001a 0x30b4340831519e6 0x157418083530c36) (w 0xd6218ac0090b5a 0xc5416382370bde 0x16b42ae8c2d02f6 0x1a0444b80090056)) (q (w 0x398216fc2df0b5a 0x15844ef82d7019a 0x33da18ac9db06be 0x20cc16f889b1392) (w 0x38b438e87be86a7 0x15741808603097e 0x1f4a1acc2df0b5a 0x3f947e74361897e))))) (q (q (q (q (w 0xd662ae83590757 0x1aa41f2808b002d 0x15743408a67012a 0x241158229044a) (w 0xacc18a83528117 0x292401b840304aa 0x1e1401d8cf707c6 0x8ac11282390116)) (q (w 0x1a041d58359024e 0x157418080090056 0x20ca01bc2df0b5a 0x6a43d189c12152) (w 0xf2c004802b027e 0xd7c53d408b806e 0x22c44d882f0f62 0x24015813f0352))) (q (q (w 0x22e01b82df0796 0x2c2404580530159 0xbc51585a503b6 0xf2c211813f0352) (w 0x157434083ff0126 0x1c16f85390b5a 0x16b42ae89af006e 0xeaa003c03705be)) (q (w 0x10c00340378aba 0x1e11e84bf0012 0x32b2029c0430e25 0x12ec43b408b8cbe) (w 0xa5c4e0802a8127 0x12ec0498873104e 0xf9c11e80070012 0x201a04ac23d0012)))) (q (q (q (w 0x157438385eb1656 0x2c1c43c42298b5a 0x15740bd84bb0457 0x200a114c2290126) (w 0x25212ac6ad09a6 0x8f401b80070452 0xc3433c83aa800f 0xc7c34086e9006f)) (q (w 0x2562da8cf103ae 0x75c18f8681006d 0x12941249052806f 0x1c4c029909105d2) (w 0x12844a584bb0942 0x24041ff8cf1063e 0x292446286790ce2 0x1c04a803704f6))) (q (q (w 0xcf480040538b6a 0x2f454c8237036e 0x84c10c804d212e 0x75c250805319fa) (w 0x292446286791af2 0x1c04a803704f6 0x1f2029c31f0b6a 0x86484b82b10066)) (q (w 0x3e2409a8137023e 0x19e46bc80530eda 0x292463f8457118a 0x128404a827b1202) (w 0xdc2da81d7063e 0xcc05582b080a7 0x4d409b90210432 0x75c250876d1f12))))))) (q (q (q (q (q (q (w 0xa04491803680fb 0x3ee425d8712812b 0x1c4a055c31f197a 0x2ac2a981751f72) (w 0x13441dd8a99036e 0x1f404a8cfd0426 0x75c18f84a10d02 0x111c1ff803719e2)) (q (w 0x1642da8a2b08a6 0x84c1528084806f 0x75c18f85b50ed6 0x32d409787c680fb) (w 0x1f4124821900be 0xf3c7c484a909ba 0x75c18f84a10776 0x1f651583ff0b6a))) (q (q (w 0x25654e81a10ed9 0x2541dd80bd00f9 0x3fc01b8e7716f2 0x32c402c86710cee) (w 0x24bc2d08e3d117e 0x1a0418f81d700a6 0xde2da84a1000e 0x14e01b88b51099)) (q (w 0x31f203ec1d31c11 0x19e469c40958942 0x400c04a88ad01c6 0x1f4250814b13fa) (w 0x1f430b87de80fb 0x213442c8007109e 0x16d4340832510aa 0x24f40298713006e)))) (q (q (q (w 0x213a029c5b50d02 0x1f6015800713fe 0x4ac06a80cd0299 0x2ae225809587fa) (w 0x137c27284bf0f86 0x2164029802b00fa 0x14e01b8855109a 0x14c25f810b0f85)) (q (w 0x12fc3e14053806e 0x3ffc495885a80fb 0x215423785b50086 0x213402984bf006e) (w 0xb7401bc4bb006e 0xd8c3a7405380fa 0xd7c04582d6817b 0x2a645518c4a81c7))) (q (q (w 0xe94561414d8fae 0x68601b89da82eb 0xedc14582830609 0x68471641b797ea) (w 0x6de28f81b68343 0x682114c23105cd 0x3a6c4fb4231946a 0x58450480ef069e)) (q (w 0x516160886d028a 0x224c0c48b5313dd 0x209c14b81450f8e 0x51400f8876828b) (w 0xac5a88826828b 0x68401b8053028a 0x12ec003823110da 0x8f6021887682c3))))) (q (q (q (q (w 0x14c0a284bf02c2 0x12ec11880070342 0x2d4411e4145806e 0x514190831b0056) (w 0x684118886d104e 0x1c01b80530976 0x389c0bd822a806f 0xb6c26e83c10192)) (q (w 0xd7c0c88f811072 0xdc436801f0126 0x24a029c1e9000e 0x5e443c8e2f160e) (w 0x21340298827063e 0x2c1c2124053806e 0x5e443c8c4d0c62 0xac2d884c10636))) (q (q (w 0x12ec01b884d00a6 0x12fc4eb87c280a7 0x5861af9048828b 0x334392810d1b19) (w 0x39e4882816101aa 0xa320d0c69702c3 0x400c112822b8c3a 0x31443ef823181f2)) (q (w 0x40c40d0802b0a3a 0x1ac43fe80370b0a 0x5144118007109e 0xafa0d0c05300fa) (w 0x58411ec85b1196 0x1c42780370b62 0xc94015805300fa 0x9260a288230342)))) (q (q (q (w 0x16c412486970479 0xc940158053006e 0x5160a288230342 0x10a0d0cc510fbd) (w 0x1c00f84bf064a 0xdc34085b11ae6 0x1ea40a2c14510b2 0x16c42608042847b)) (q (w 0x51401b8ce90642 0x9ee13f802a8493 0x92441989d706c1 0x253c7904249847a) (w 0x33406a80731496 0x183213fc0730262 0x17243a3428d86be 0x103c06c80670e5a))) (q (q (w 0x198c0c882db1dde 0x13941af896b0572 0x1f2414684df09d2 0x8f419087bf000e) (w 0x514260802b19d2 0x14c12480370b62 0x278c1e9837680cf 0x1c0b08828851b)) (q (w 0x9240338697047a 0x16c40a284c10056 0x16c4260827b006e 0x5860338145006e) (w 0x20d4442819104fd 0xac11e80070b0a 0xdc0b085b10982 0x26ea033c067028a)))))) (q (q (q (q (q (w 0xafc49a85131bc6 0xfa403387f70c32 0xdc02985b102c2 0x2a7466c4067828a) (w 0x58616080f9006a 0x14c01b90f70289 0x3fc00d8c10847b 0x534052803519b2)) (q (w 0x1c2c282c102c2 0x1a0428e87010c62 0x51411e8053097e 0x9ec01b80670e0e) (w 0x1c1c1b0823d1066 0x3c820a6c03700ce 0x64416c8a5f01aa 0x44140a6831b0056))) (q (q (w 0xd8411e883300e6 0x51400385851106 0x53601b80670e0e 0x67c115423d9e12) (w 0x1c0b08db318fa 0x225c033870700a6 0x1a040a2831b0582 0x31920b0c0370b62)) (q (w 0x8ae160803515ba 0x8ac07f844b13c5 0x14742c287e51cf2 0x12fc0b08c510d2e) (w 0x53411e802b0636 0x18c400386810a3a 0x1e01b814500a6 0x1122029cacf0f05)))) (q (q (q (w 0x19c3808007097e 0x2a74042414d806e 0x1dac7da82ab009a 0x16c41f480b90426) (w 0x20d40eb84bf0d22 0x19c3808007029a 0x3faa003c145006e 0xb14278403783a6)) (q (w 0x2161af895880cf 0x25840a2c6010435 0xb3c02188a306be 0x14a0a6c7d50222) (w 0x92c4f940318062 0xb1401882170436 0x2b5417682f10586 0x1c348814d0056))) (q (q (w 0x1a042da84bf0172 0x14e1af89608063 0xbf40dc86010429 0x10c15a88a300a6) (w 0xc4029c93d0056 0x16d425f87d50222 0x1c05c8681106a 0x50c3ea4031894e)) (q (w 0xc400384bf02c3 0x2e402988348063 0x1c25f87d50222 0x44452285b10d02) (w 0x14e00384bf0faa 0x12fc3ea8b911509 0x3a72115c89d110a 0x2dd42728e7f1cd6))))) (q (q (q (q (w 0xad445189ff0896 0xac02188790222 0x12fc49e84bb0faa 0x1a0411588350b6a) (w 0xc409f8885000e 0x14e029889d0172 0x12fc00381611069 0xb0c7cc8144827f)) (q (w 0x25840ec8212828b 0x373c1a780e70f06 0x207c0a282e905da 0x1c4c360899c828b) (w 0xc40a6802b028a 0x14c348868f0172 0x12fc3ea81110976 0x3fd2018c13f000e))) (q (q (w 0x14e07c900315aa 0x400c17586791fe9 0x1afa09fc32501f2 0xcbc00341458bc6) (w 0x5861af88a4829b 0x38b4380893d0056 0x8ae00385b50d02 0x431211ec1a70169)) (q (w 0x8c43dc42498976 0xc4106851d18a2 0x9243e787011ae6 0x3f9c3de86810ac2) (w 0x8c625d87c70b6a 0x15f432286c51aad 0x3e440d3823d0792 0x8c43e4855d1a06)))) (q (q (q (w 0x12ec3e38fe70b6a 0x34612e80d08463 0x92411588bb0061 0x1f1c11880430fa6) (w 0x1a115c0070976 0xca4021892d02c2 0x8c60f483250056 0x1c9211ec4bb0f8d)) (q (w 0x39ac7a9811b0046 0xbf415e82d505ae 0x8aa125c2b5131e 0x3482115c231097e) (w 0x12fc11e42318c4a 0x9ee15a85ce847b 0x9ea13fc5ad003d 0x382c01842b186be))) (q (q (w 0x33ac22d89bc857f 0x1c0430c87f720ca 0x16c411e86b10a72 0x1c15f82490f9e) (w 0x5ec15f42dd8ac2 0xb743e480070aba 0xac20bdc2490f9e 0x12fc0bd42498722)) (q (w 0x3ce079802a82f7 0x103a158c9a51959 0x9546da42bf89d2 0x3e9411b85a70586) (w 0x189c19585711336 0xf9435186fb1276 0x1f4c2ae85ad1a06 0x1c17984bf0f92))))))))) (q (q (q (q (q (q (q (q (w 0x5ec0f1823d0456 0x340438e87ce84ab 0x15740bd87d30f7e 0x8f468186030b5a) (w 0x1c1798d050656 0x1a9c7f842dd8456 0x340c0f182dd0d4a 0x34141958571047a)) (q (w 0x1f4c115800705e6 0xb762ae85ad02f6 0x166c67982e1084d 0x341419582dd0bee) (w 0x1f4c115800705e6 0xb762d6855d02f6 0x1f4c16e87071319 0x5ec11587bf0f92))) (q (q (w 0x95625f82550062 0x1f4a16ec6fb11a5 0x5ec11584bf003e 0x2bea0bdc2550ac2) (w 0x3dfc419422b801a 0xb7e38a882684ab 0x1522170c6030fb1 0x209a180c0170026)) (q (w 0x12ec0bd80070286 0xc864998006862b 0x3ec3cd82e11d21 0xdc19089152002) (w 0x5e40188697000e 0xac25d85b1064a 0xc8417540378d02 0xc401b86791446)))) (q (q (q (w 0xac18a832502f2 0x21cc003817b0222 0x37a440340378976 0x1c1c192801f0bd6) (w 0x21cc01b8093189a 0xb7a01bc4bb0056 0x12ec0158179864a 0xb8601b8631000e)) (q (w 0xedc0c4834f0169 0x9fc039829703f2 0xb8401b8827003e 0x9fe0bd84bb0056) (w 0x2b4c3c281d91fb5 0x42444cd80fb01ce 0xa7c3a043159b2a 0x1e145ef89148643))) (q (q (w 0xc540d283210ffe 0xc41c888cd0f56 0xb8413f85b51ffe 0x444402802b0d02) (w 0x18c4003817b0976 0x383c4364031806e 0xdc350800684ff 0x4fc3f142e182f6)) (q (w 0x9fa09fc34f06ca 0x4fc0298189034e 0x16d4340893d0e26 0xc404980370c62) (w 0xb82029c02b0976 0x14c3f18c69071a 0x12ec0188093000e 0xdc31882de8063))))) (q (q (q (q (w 0x5e425d80070062 0x1c25d80370c62 0xaa018c14d0056 0x4c115403781f2) (w 0x32e06585d080a7 0x28b207cc3510181 0x156c321413f80d6 0xad4097812b00ca)) (q (w 0x16140a1814d8222 0x1e018800702f6 0x4402018c35f197d 0x3f0435d41438e8e) (w 0xc94015417986d2 0x8ae1af88da82f7 0x1aba04bc387012d 0x177c3b4427f8686))) (q (q (w 0x35c6e4871f1cc2 0x1afc32e8699019e 0xdac6e386bd12b2 0x10d453f42df856a) (w 0xb861b582df0d7a 0x1bbc32a869513e9 0xc8647a802a862b 0x11a192cb570055)) (q (w 0xe3c06240478a4a 0x9541af8036818b 0x1a0c2cb43298d62 0xcf607f81111046) (w 0x1f6c1af84e914a1 0x324419890701da 0xd4637b802a8687 0xd0e1a1911b0f7d)))) (q (q (q (w 0xb5a162c2c50055 0xedc12f8eb720d6 0x137c29f43538762 0x1efc19e88b886b3) (w 0x1c415802b097e 0x40d425b433d8a3e 0xd64003882b09ca 0x32d409580d5019a)) (q (w 0xcf40a9851f0216 0xd863328178867b 0xcf641983430679 0xedc656823b1ee9) (w 0xfda1a1c35b1236 0xaa050c0a108d2 0xba4015419f833e 0xbb6176802a85d3))) (q (q (w 0xaa175c2eb0055 0xbbc015431b8636 0xbc6178802a85df 0xaa07ac0f50055) (w 0x39c01540df81be 0x3be077802a81cf 0xaa07dc0fb0055 0x69401543238646)) (q (w 0xc5e18b802a834b 0xaa18cc3190055 0xb0c01542c18582 0xdae1b8802a8587) (w 0xaa1b8c3730055 0x6b401541a7834e 0x6c60d8802a835b 0xcaa199c2cf0665)))))) (q (q (q (q (q (w 0xb3c196432b859e 0x6ce16781b2865b 0xaa1b9c3790055 0x2844015437993de) (w 0xeb64fe802a8757 0xaa1e5c9f70055 0x283401543cd8982 0xf96540802a87c7)) (q (w 0xaa1f3c99b0055 0x2c2c01543a98752 0x100e56a802a87df 0xaa205cbaf0055) (w 0x2f6401544199742 0x109663e802a8847 0xaa213c7d70055 0x3624015442f956a))) (q (q (w 0x10d64d5802a8867 0xaa21bcdb30055 0x248401544479b0e 0x113e73a802a8897) (w 0xaa229cef10055 0x3e9c01544579e1e 0x126e72e802a8913 0xaa252ce6d0055)) (q (w 0x3ffc01540eb81d6 0x130668b802a894f 0xaa265caff0055 0xb3c05f44318862) (w 0x13361678904817f 0xaa24ec49d0055 0x37b4015427584ea 0x134e361802a89a3)))) (q (q (q (w 0xaa204c4090055 0xb3c3e6425384a6 0x10e167804289ab 0xaa216c42d0055) (w 0x2d3c01544f19582 0x151648a802a8a1f 0xaa004c0090055 0x1dec0154035806a)) (q (w 0x154e671802a8a93 0xaa061c0c30055 0xb3c07242038406 0xfe01f802a81cb) (w 0xaa167c3130055 0x834015431394fa 0x2d605a802a841b 0xaa033c0670055))) (q (q (w 0x1a2c0a8402b814a 0x62c16d40a58c62 0xb7e27482de82a3 0xb7c28d82e10a79) (w 0x333c3e742df89d2 0x2c6448842e18f92 0x172c4d882690872 0xdac17744398baa)) (q (w 0x100c2bf453d8586 0x2f61aa80bc8ac7 0x15b62028a0f0e49 0x13e629884f905c5) (w 0x236c5ad854d1179 0x15c631782f88a9b 0xda40f9824116b5 0x7042b845918316))))) (q (q (q (q (w 0x62e0c58f248ae3 0x32b42cac41f0bc9 0x1d922cbc35f0d7a 0x150c29f84670a32) (w 0x28a44a586508b33 0x99c134898e8b37 0x2d1c0c8859484cf 0x29422cac21f1df2)) (q (w 0x17ac03b45a786be 0x13ec03bc511213a 0x125c02945118a1a 0x16425740538932) (w 0x15442c48978895f 0x137c6ec89cf0356 0xf6c56c839d09ca 0x30da0d5c1110a3a))) (q (q (w 0xcbc43a439d8cd6 0x1b1c83083e687b7 0x162670588568aa3 0x12c22d6ce0b1141) (w 0x146c30383dd1522 0x1a8c3758fdc8963 0x94e18d82528b63 0xd2681e87c50691)) (q (w 0x90435d865d1d01 0x16d45fa874c8b6b 0xec4882825f11f6 0x15bc487897f06ca) (w 0x1efc62888ea8b6b 0x16d63ed856f0b6a 0x3cb22e4c7051a45 0xa4c42989d50196)))) (q (q (q (w 0x1efc1d8897f105e 0xd22065c56f097a 0x20ac1eb82231a8e 0x1c1437a86030c32) (w 0x16d42898773106a 0xec41c2825f0196 0x43ed825512fe 0x32e2b784bd0f7e)) (q (w 0x13e40b88d5b1ed9 0x17244ea805f1426 0x12f43df82810052 0xec41db83850196) (w 0x5c450989d48447 0x208c1a384d884ab 0x17cc41583d70a06 0x6b43fa8705010e))) (q (q (w 0x14043df825504ea 0xd3c25e840b0196 0x88c1af83290d16 0x12f43df80290ade) (w 0x66470788288053 0x351c066882b0012 0x1d343a487250e6e 0x208c032825f0526)) (q (w 0x2fd41db83b10af2 0x214c06289d50216 0x20bc2b784bd0f7e 0x351c41540298052) (w 0x208c03280dd0012 0x3144ea810b0af2 0xd7c13a856f10a6 0x140412a8029069e))))))) (q (q (q (q (q (q (w 0x12f43df80cb0296 0xdb44bc40298ade 0xe841cd848d07a6 0x387c5478e1d0a5e) (w 0x324c4134087959a 0x10439340cb8052 0x42c25b8579025e 0x14fc71484df07fa)) (q (w 0xa4413856f121e 0xa4413851f0196 0x2c6c02388348083 0xa441380f307c6) (w 0x1efc49282c10fea 0x12ca065c8230082 0x20a428f853f0b3a 0x32c07f8b3f089e))) (q (q (w 0x208c18980f30312 0xa441380410f7e 0x1060148827065e 0x244423284630539) (w 0x2fd42a7825f0ea2 0x27041d88e2906b2 0x147c1af8ceb0686 0x10401488270ade)) (q (w 0x10628b83588053 0xcfa065c50b18ed 0x187c853414b8052 0x1fd433f88d32176) (w 0x209c19e8e130df6 0x6b601488310296 0x16dc3838b250799 0x3b4c6698823105e)))) (q (q (q (w 0x20ac25f87bf003e 0xa4418833d000e 0x52c41381ad106a 0x88e403801e835b) (w 0x20aa12ac67f05b9 0x95441a800719a6 0xcf40d687db0a1a 0x209c01488310fea)) (q (w 0x88c41742758296 0x6b43ed850d04ea 0x20c40a58827067a 0x334c41742238052) (w 0x95441a82230e0e 0xcf40d687db0a1a 0x20ac3fa814b104e 0xe040148831000e))) (q (q (w 0xa441880071056 0xa6014883102a6 0x39220a5cb7b1ef5 0x1c1c40340498092) (w 0x6b61ca8f2682a7 0x1fa2111c7870761 0x235213acba904ba 0x3d7a022c98f008a)) (q (w 0x1d3214ec861000e 0x288c21142dd8ada 0xbec33185690312 0x44444088a10722) (w 0x2b1c4a485d30002 0x7760ee84bb09fe 0x1c2437f80010b59 0x1f420eec90b03ba))))) (q (q (q (q (w 0x20040ee4329a0c6 0x1cf41c687ba83bb 0xc05b833911aa 0x125456f4003856a) (w 0xec419cc5f905ee 0xe341c382dc867b 0xcfe041801e85bb 0x24d431586250c59)) (q (w 0x1b3a1a4ccc50d0e 0x219a1cdc6cd16fe 0xe86014807f00f2 0x102e3e789df0fa5) (w 0x1ad2211cb070fa5 0x10fa232c76908ee 0x10fe2b2860f0a56 0x1b5400084230fa9))) (q (q (w 0x111c4ae802889f3 0x36343de8037075a 0x1f5463487b9074a 0xa2223c38509f2) (w 0x137418a44a5894a 0x27c0e581630a66 0x293c059804b0912 0x23c24281710e0a)) (q (w 0x324c2cc409f8f72 0xc1464986e08397 0x1ef418b8424860b 0xc5616087b9074a) (w 0xa0c0e584e50609 0x27c1da87c71852 0xa4698879f0552 0xec418a834f06aa)))) (q (q (q (w 0xe94343838518d2 0x1ef449a82390746 0x111c3e784f90faa 0x27204fc3851b1a) (w 0x405c2d241cb8722 0x4841a843158b42 0x11cc75c4121884e 0x86e10d802886a3)) (q (w 0xbb20d3c1a70051 0xbaa06fc0df058a 0x1ec01444478cea 0x85e10b802880f7) (w 0x2d6c5a382d30485 0x3ca467688790ba6 0x6241e883d710de 0x263a121c19110da))) (q (q (w 0x48c0f681f105ba 0x45438c81ed8eba 0x63c0c88243096a 0x7c615a860b0dae) (w 0x125438c824303d9 0x22dc0c7819103e2 0x7b615a86d70c16 0x16841e881b91d89)) (q (w 0x263a0f8c1110b3e 0x6e451340d181a2 0x1bc46308a8a8487 0xac60c882b085bb) (w 0x114239c0230cd1 0x168c2a6448991aa 0x1b7445786110c1e 0x291401444f98d2e)))))) (q (q (q (q (q (w 0x18dc5ad450b8222 0x38bc3fe45178ba6 0x400f81dd102e 0x78c29c80868a9b) (w 0x153e49c8028810f 0x21a2b2c1e30f2e 0xf242a687810826 0x2322043c7850772)) (q (w 0x61425d886705ca 0x49c043881f0306 0x1e5a2a6c3b903c6 0x1e442858f630e56) (w 0x28ac0c181e30a9a 0x21c40f870507fe 0x1592043c7850772 0xf043c285b90b56))) (q (q (w 0x21c1e743ff8772 0x203428b87808a17 0xefc3c285b71a76 0x145e28583b917e2) (w 0x18dc1ff84d71019 0xffe1dc80010f02 0xee41ff8517102d 0x1a1c3fe43ff8a16)) (q (w 0x172420888ab182e 0xf5c25d886705ca 0xffc40f82270e0a 0x21c0f1850b0ac2) (w 0xfca043c3b90f0a 0x1e844f080291a6e 0x1e142d28bf707a2 0x60c5f883c1077e)))) (q (q (q (w 0x89e043879b0772 0x30ea172c1e30771 0x3422020cbe50082 0x42c28f8e1f0af2) (w 0xf042098e5507ff 0xf3c043879b05ca 0xc7c3258d9685cb 0x1e02209c7fd205a)) (q (w 0xb942db8d3b02c2 0x104c3c283bf17e2 0x16dc2be83b90306 0x2fc41df878505ca) (w 0x78c1e089388827 0xa41dc80070f2e 0xc6c3fe44138826 0x104c3c188091da6))) (q (q (w 0x78c043879b0e02 0x16dc1df8bf11a76 0x135e3c283b905ca 0x1e4451f81c10051) (w 0x78c40483cd02f6 0xefc5f88d3b07ae 0x1c3cb87850b6e 0x104c26b82e50772)) (q (w 0x1a240d587908827 0x33b41f482270ba6 0x2fc40b487850b56 0x21c3cd82e50772) (w 0x174413e87268357 0x1da417780cd01aa 0x139426f834f07fa 0x1a5c77f8ad916b6))))) (q (q (q (q (w 0x18dc1dc42278192 0x17443ac812e84fb 0x137c1fe87690e4e 0x196c35f81ef09ca) (w 0x33406a827d0d76 0x78c0d587970ba6 0xee41e080870f36 0x17c17b812e84fb)) (q (w 0x163421982150f22 0xa0461486150052 0x1e4c13783b70b9a 0x137c32d81ef0eca) (w 0x1afc75686bb09ca 0x89c13e82ef069e 0x60c0c285d30ae6 0x78c0d587970192))) (q (q (w 0xee4043879b05ca 0x6160b483c117e2 0x61440685b90a9d 0x1e140f181ab0f2e) (w 0x6161dc82e50782 0x16e41558a050429 0x2fc43c28a5f0052 0xee45fb87a10306)) (q (w 0x21c3cd83c105ca 0x21e1dc818503c6 0xee404380011035 0x7a043c41310ce) (w 0x6163c08087030e 0x22ac20883a72089 0x8cc116867f0a42 0x12ec3cd41878e0e)))) (q (q (q (w 0x61c3c18ed30357 0x440b8e2f0f22 0x1e043c281e3030a 0x425f8860830b) (w 0x614200840d080e 0x3b4c3c141878f02 0x38bc253879103df 0x1da113c7850b7a)) (q (w 0x89c00f81530b6e 0x61c3cc84bb0f36 0x443087070896 0x6142008407081a) (w 0x7a03bc7810f0a 0xdd405f401f89aa 0x4344351867f183e 0x3b4c68c87830032))) (q (q (w 0x1e4408884bb0f36 0x218403b801f1c5e 0x21c1df87850002 0x10042068407077a) (w 0x61c3cc8781030a 0x34c86884a8803f 0x10b422540778192 0x54e0038be6817f)) (q (w 0x15220c2c35f09a5 0x13fc28841878942 0x8b61308274844f 0x3f2a119c6850629) (w 0x1bf42cd426f8d2e 0x9f6364855084eb 0x18e2172c3dd087d 0x52422342f78bb6)))))))) (q (q (q (q (q (q (w 0xa20a4c67507c6 0xa9401443158b7a 0xa9e1538028854b 0xa20cfc19f0051) (w 0x16e401443758b76 0xee62d78028874f 0xa2208c5b30051 0xaac014431f863e)) (q (w 0xa8615080288557 0xa214fc29f0051 0x20c01442018402 0x20604080288107) (w 0xa203fc07f0051 0x694014407980f2 0xc7618e8028834b 0xa218bc3170051))) (q (q (w 0x74401441cf839e 0x74e0e9802883a3 0xa20ecc1d90051 0x68c01441d783ae) (w 0x6a60d480288347 0xa2103c2070051 0x75401441fd83fa 0xc8e191802883ab)) (q (w 0xa20bdc17b0051 0x84401442138426 0x86610c80288423 0x782014c2150051) (w 0x7a40f241e183d2 0x6d60f481b483cb 0xcc20d9c1e90365 0x7a42e1421583d2)))) (q (q (q (w 0xcce0f483328663 0xcb2195c1e90655 0x62c5ad41e983d2 0x69c2bf418b86d2) (w 0x104e0eb85a4865b 0x2e2216c6110ea5 0xe9c2bf44338d0e 0x111e09381e2887f)) (q (w 0x174c045c08b1a5d 0x1e444e7879a8897 0x1a0c25d83d70f06 0x103414e86930cfe) (w 0x7f40c08401080e 0x7f64338785062a 0x7c0438321189d 0x4c2253c181077a))) (q (q (w 0x12a43b480c90ba2 0x2efc26e84e50c1e 0x2dd425382d9189e 0x1c34380879b0f06) (w 0x624043801f03fa 0x101c206829d077a 0x1e1443381810802 0xb5435981e683fb)) (q (w 0x17845828edf16c6 0x6447778bc91df2 0x7a0f3c559003e 0x14d44a3429d86be) (w 0x180c0dc829d14c2 0x103418e8dab160a 0x1d220f3c1e7080e 0x2dc274871f174e))))) (q (q (q (q (w 0x25640cb819508e6 0xafc65540b791fe 0x2dc56f40bb8176 0x256447f81970176) (w 0x49c2ac82b50d6e 0x99c0e240b7803e 0x79c3c8829d016e 0x32d205dc5590f36)) (q (w 0xef404380bb0642 0xb6a05dc79b003e 0x112a0cbcf8116da 0xe9c21f857b0312) (w 0x7c1df80870f0a 0x2ec7aa8796838b 0x79e1dd83bf0f0a 0x21c25484dd14a9))) (q (q (w 0x640768267877a 0x7c0f387831bfe 0x11c429c81c50efa 0xc7467042d98f42) (w 0x10b414e80b70f22 0x156405d87830d2e 0x1df400f85390f2e 0x96432740b7838a)) (q (w 0x5b4133845b0166 0x20c4ab801901da 0x79c16c87830556 0x1ac43c280b70822) (w 0x14e40e2877d0d16 0x12f43cd40b7803e 0x1e6a05bc447016e 0x12f40128ea5057e)))) (q (q (q (w 0x183416d86650572 0x7c0c8896b1072 0x2db407140bb824e 0x6242c085d31ee6) (w 0x2ec3be8197832e 0x21c0f1835f077a 0x2dc00f8127077e 0x2ee13981e0816f)) (q (w 0x716160831909e1 0x12f428786e70f35 0x2dc09381e3077a 0xe9c19640b7810e) (w 0x78e56c878283c3 0x219a0f3c6890825 0x309a05bc0b7097e 0x167a12cc1d70822))) (q (q (w 0x1e1430c83e90776 0x1e142088783077e 0xa7605b837e84cf 0x19841e98c891a11) (w 0x4cc28984b3091a 0x42c70f88cd0f42 0x2dc3cc801f0f0a 0x133c3cb41338efa)) (q (w 0xef445381810306 0x21c3c281970922 0x4cc00f835f077e 0x35440585550a26) (w 0x1e6414e80d30032 0x448c3d04133816e 0x60e05b879902e2 0x1845a38beb1df1)))))) (q (q (q (q (w 0x1bc1488a7b0efa 0x121402987a1032e 0x5a422d847908fe 0x3541df80870f0a) (w 0x7c1af829d019a 0x272030c0b70f32 0x2d6c20f810d09f2 0x15ea0cbc35f11b6)) (q (w 0x9043be8c05074e 0x136c0cb8e79048a 0x236c5ad85d3083e 0x4cc38287830d2e) (w 0x641af818300c2 0x21c3c2829d01a6 0x1e6429c801f077e 0x3e6c00c4061816e))) (q (q (w 0x2dc3cc80610a02 0x6465a879a8033 0x139464983fe80c3 0x7c05b879900c2) (w 0x2c3200cc0190f36 0x13940a240618cfe 0x51634282668267 0xc540bd806103dd)) (q (w 0x2dc3cc80190f0a 0x1e5c05b879908b2 0xc520c1c1ab000e 0x60c3c883cd13ae) (w 0x2dc3cc87850032 0xeac0f281fc832f 0x1abc13f830d045e 0xef4206867d196e)))) (q (q (q (w 0xc6c0cb87011012 0x60c3c882c10d06 0x7c35883bf0f0a 0x219c00380b70f32) (w 0x5143c141838032 0x79c40483ba828b 0xefc7058791062e 0x104400c801f0d62)) (q (w 0x8820a2c1450f0a 0x12dc36c84931796 0xf5c0888609143a 0x1e520cbc5591b32) (w 0x8841578493112a 0x23320d5cd4707ae 0x3c2c23b83fd192e 0xfd465181ab0c52))) (w 0x65c3c884ab062e 0x5a41eb8c8902b2 0x5143cb85590032 0x51600f80b70f32))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,2072697),(1,30829637780736124196659219),(2,220453289377796),(3,2040039),(4,127008962437172),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,80273342496821),(15,80273342496892),(20,8560081975006121230376),(21,1134989028707237940),(22,2028384578034299047804910132412420),(24,69827377422389),(26,9076626847211917049908),(27,10537312308),(30,3691061255),(31,138548733771828),(32,314474553411792001817219809324),(33,139103724306485),(34,34088551882759),(35,1040481),(36,21460573363691889757585447),(41,14161658060),(42,5172608729973948614067075218030724),(43,136354542321688),(45,1148550411634647175),(46,563017030140936269),(48,1148554810352271544),(51,103365100068916),(58,3800389597393611587600),(59,76472306650985532246663189),(60,79723788034088),(61,84121834545192),(62,136901411913752),(63,79723788017704),(64,84121834528808),(65,84122371432488),(66,68723168157716),(67,108311694327940),(68,9408965512754617917630),(69,68726724927524),(73,138555176222816),(74,3320765255823653019670),(75,213859239911468),(77,1837525278856454220),(78,572025878998401077),(79,7047480478460130828312),(80,563017031214538760),(81,631419243840500862888850063522),(82,1031390842704961553),(83,3691323399),(84,860288146155643045),(85,3579073716051115188246),(90,8560320677882342178868),(91,84122438516868),(92,17047003262),(93,860287595594170409),(94,224858516987950),(95,139104932306996),(96,30829748429675369062522886),(97,81922609283096),(98,8389058585),(101,7564011834922329342097),(104,30831334921729350308339752),(110,1918587496001439842308),(111,828752501658509364),(112,68722228437009),(113,68726724927508),(114,623994324093756107127457480757),(115,10000425012),(116,8117414155484079988869),(117,55617007907890002828402740),(119,84122639835188),(120,6912786479),(121,10268876852),(122,86321663090740),(123,8117414157133615865989),(124,252558206088528760762347610118),(125,10000310324),(126,427883749934743596),(129,247604632210589398945356775445),(134,222109872152620),(144,9187334333252072808500),(145,1459221259547115524),(146,218256749289476),(153,563003284903133229),(156,1035927981531652233),(159,3556974597),(161,3689754181594427990020),(162,657599221734350888),(163,4686036006255144190012),(164,9261094283002015547444),(165,247606748421137097697098268678),(166,459397402118651929),(167,1324114921604431912),(168,270245117720600596),(169,77078319285472674971369662),(170,794641),(171,1135028614817218715),(173,77078356138415229255475362),(174,9408969982263881269300),(176,8389058613),(178,633901471333126026384050061423),(181,3020234781),(183,77077913376038260135559344),(185,8855121772349846462488),(186,9408879910273146044591),(187,77380661420849018576715798),(188,563017027187785773),(189,136901613223976),(190,77380661150554419477659670),(191,139104865878128),(193,80273342496888),(194,828760198239723581),(195,72544109497576520995094580),(197,4686035973815725793288),(204,10773132750418941878276),(205,10773348923201055662084),(206,10773348927599370608644),(207,95118829191208),(208,6715317473098133651510),(209,125905692565544),(210,90718635196456),(211,125905154768936),(212,125905155432488),(214,69826572435503),(215,68725651234869),(216,125905155432500),(217,774709854475821097),(218,1026915284114505769),(219,68725986787369),(226,103366375186484),(227,8254963734),(228,10846928735012546469894),(229,572025878998343733),(230,131949717823600),(231,100617059360808),(232,96218475716648),(233,127005338427432),(234,100616522227752),(235,127005875298344),(236,127004801294376),(238,139103523577911),(240,8892362092100639424552),(241,76772176598353402007486556),(242,1035923583015108649),(244,1116994424627699753),(245,9076870068535266394318),(246,72846045336129163326038057),(248,74357719601440902301016089),(250,855785096552194183),(253,38085258954455229361668140),(255,77078245480485827631530006),(256,101716705206312),(257,1031425481684066356),(258,572025875709927444),(259,101716705189928),(260,311994743623349224523654709292),(261,68726255362056),(262,138546787024920),(263,37480279499793302372859932),(264,6789194543930004275240),(265,8560118009300832780328),(266,1116994424628510761),(267,8560118003803140194344),(268,8560118009300832550952),(269,8560118009300698333224),(272,38085295852459622939607116),(273,507949),(275,76473450466229845768126668),(276,4612194978514346385428),(277,69827377725493),(278,69825900978223),(280,9445881510652964102334),(281,9408884439714182250630),(282,34156250045217882449068076),(283,102266259734690),(286,16710893592),(289,1368119),(292,572025875844210729),(293,454896551404675110),(297,9408979025199075967028),(298,9408979025201693687970),(299,1144050660901060649),(300,77078097884011393944313896),(306,8255291495),(309,631425288912419899384035377314),(310,1148557008300810281),(311,69827377463343),(312,1116971880478941278),(314,5172640920948884669455339540160674),(315,68726725238854),(317,279256165937225769),(318,5132046386948660105942762339450932),(326,172884214058002181911204283133629259169836),(327,1783487578738401321),(335,97318524297256),(336,132503030849576),(338,97318390079528),(339,132503030833192),(340,1085469776657268881),(341,132503030603816),(342,828762947890700311),(344,563009333827641385),(350,3691298835),(352,12282388532),(353,12550823988),(354,12013690932),(357,9224480046622017282195),(358,74355948497810652570378341),(359,950360687451996212),(360,609138438975003868361523757204),(366,633902378359595188228473028813),(367,4612122897831369703453),(368,72543961576791229438853144),(369,77077913344508114605678737),(370,69827377815631),(371,224308761600097),(372,846777896962129972),(373,846777896961998900),(374,828760198978109492),(375,846774597487591476),(376,846777896022474804),(379,11954053171846933168177),(384,131956026753228),(386,4612122909376577388588),(387,131953609941046),(389,855785096552431766),(393,100616321048628),(394,136905372803112),(395,101717106917416),(396,101717107744820),(397,136901614297140),(398,101717107744808),(399,136901614297128),(401,101715093651496),(402,846777896961876020),(403,633901773896658352168356274396),(404,1116976278525108277),(405,833265996822650921),(406,8560320698773867495464),(407,794679),(408,1080992019110461481),(409,1116994422614433833),(410,69827377766447),(411,2271751207637107473953484406128649),(412,31132164392555458901368836),(413,6912983065),(414,31132053712091016644059140),(415,1139536060319146121),(417,8389042221),(418,136905774383158),(419,14965850137),(420,633902378470248612377576964258),(421,1040487),(422,136351656640609),(424,7584186385),(425,3320765255824123011092),(428,68725987065947),(432,563017029201076269),(435,508962289538482180),(437,103916399468596),(438,2576175538829280073252304631316526),(439,136355548954721),(440,139100906020916),(441,139100905906228),(442,136904835899432),(443,314474552932082067113249194028),(444,846777897297674292),(445,131951596675096),(446,69827377602630),(448,14966120473),(460,27203708975712865108738092),(461,77380587633869427754631340),(462,1148548762098712766),(463,6912663559),(464,9150242665829321605160),(467,132506789388328),(468,76775866172376164510892084),(470,851275997957562420),(476,128108608659496),(477,896305396087570564),(478,950348591616016516),(479,124804368744580),(485,1121496923536261172),(486,1153058409375260724),(487,125358017388676),(490,62129319985231),(492,5030510527697029477226265910714449),(493,136354475212855),(495,69822255308813959751778326),(496,8388976681),(497,828760199582089268),(498,76169374120717993496444980),(499,1139514621251829812),(501,139653010145335),(503,633902378470018916152197267508),(509,1567320846489067548),(510,224306412503116),(513,1022418281489924148),(514,17531453724441157293981700),(516,1044961019980455988),(517,9298239960626623750168),(519,1033125766064871882756),(520,132506789404712),(523,6241755206),(524,68916889231285581740482612),(528,508962289404715020),(529,138548666687512),(530,6789203555527171481652),(531,1121500773101920308),(533,1148557009375166637),(535,828760198978150452),(536,9408979020803848200244),(537,135801968304254),(538,828762947757178932),(539,1121496923536334900),(540,309519165702396843493268226089),(542,572024229395554372),(545,6912876623),(546,8523751503),(548,139648178307113),(550,7637744768020833730696),(551,1031424930250530868),(553,554652451601477028214857269300),(555,9408663727593414115380),(556,56628540153881),(560,9408965512752000385158),(562,277328795487595776311523065872),(565,283750967458062340),(566,9408979025193706504214),(569,1365185175439756402694),(570,6510305309),(579,77078356174386843682791449),(580,18740379584585983353618453),(581,15033630841),(582,6308806681),(583,1148554810352246968),(589,8523220017003157962804),(590,633901773380099974109601497140),(591,1126035161940902037),(592,1966243),(593,86321931657268),(594,1031427681042202664),(597,463924641313005577),(598,62128917282907),(599,9076694405056833142919),(600,62129319977039),(604,32989308690452),(608,139100570230836),(609,1148550411634614491),(613,631424381885793075820741197876),(614,1139494275453984792),(616,77380587593326032367927348),(620,77380661380303427321823394),(632,846777896962039860),(633,4575211414528572620828),(634,631423775873361286408464285858),(635,100065759109144),(638,1148522920622260345),(641,6912663577),(642,633901471333153050184327495877),(643,7583752233),(647,990907379897016372),(656,140204713058509),(667,217710886092849),(670,842263300809064500),(674,103366442246196),(675,26576035900),(677,138551150108828),(681,8892375604550803234868),(685,1769943792292634630),(687,15436906723),(689,70126147029240944149037108),(691,9371765713852778749977),(696,463909248687333417),(698,56629546967087),(699,609123930094064865852847890468),(700,1677901829),(708,136351656697976),(712,4686035973815725793318),(713,1148557009375502524),(714,110016861775403971802210345),(715,110016861820450416187842604),(718,666588276429840420),(723,68725651185684),(726,139654620708919),(728,77078356057357582922604706),(735,28715308972093318854197292),(736,1148557009375518910),(738,68727060832285),(739,10201538657),(740,1148550411231813822),(741,563012083211083817),(742,56631426015279),(744,218254735982601),(755,37480832969660160073408558),(756,2250709958520020836358),(761,1148550411634647246),(765,2555860942179922658157415312334866),(766,9445818464107209818172),(767,1135039063399170220),(772,38487068172310),(773,562979093835259945),(774,4612140932571314167849),(779,563012082607071261),(804,15053106167432971141196),(819,8389402701),(846,69826371108911),(847,8523595835),(869,14966120470),(890,1153061708313116862),(904,8389402653),(908,213856219611140),(909,77380661420849012738146326),(911,218254266122244),(913,213858904293420),(914,222652312633348),(915,224851335888900),(920,3318037),(922,3219749),(923,3252517),(925,3350821),(927,3252519),(929,3350823),(930,216057927548972),(932,217707194990636),(933,216060075294796),(934,222105241501740),(935,224854020571180),(938,1459221260218761286),(939,191870819483724),(943,3252549),(944,3318085),(946,222657145061452),(947,9445881521099398504638),(948,217709342736460),(951,3318109),(952,56631627161607),(953,1040409),(958,1026900988382969956),(962,131951194325124),(968,819735405523927094),(971,1035908187637710950),(972,684627416702812184),(973,1008886589873487968),(982,4169369527510876217373),(1008,3689785716137936912454),(1024,450613),(1042,1842001386330562566),(1046,22541666254855),(1052,454900949786730537),(1065,204820),(1070,18135842856281024290144260),(1071,454896551404675113),(1073,9150409303414520447096),(1075,1116972980930379896),(1076,450610),(1077,131951596797993),(1080,8523669598),(1085,1153061705090916390),(1086,218254736015378),(1096,1139543212379906212),(1106,491575),(1107,6912983122),(1115,68723168157732),(1116,6912983062),(1117,69827377766455),(1118,4021822604766240948252),(1119,1071984270166614182),(1120,6241869894),(1126,1677901841),(1127,67624126308374),(1128,34088551653398),(1129,77380661434359819607441570),(1131,572025879736918069),(1132,18112820773423618009964136053772451846),(1133,69827377725500),(1134,450389102479777817),(1135,6510133273),(1136,1148557009912430812),(1137,563012082606710829),(1138,60480052568134),(1142,1148557009912299708),(1143,77078356160951921304895650),(1144,1144037458238562400),(1148,6510190621),(1150,1148557008301686972),(1151,32989040255012),(1153,4161134633),(1156,1116976830227611700),(1157,1548343),(1160,3320765255823988736044),(1164,9408695262688423854230),(1165,892973),(1167,3691192327),(1170,833250047327371304),(1173,8523620432),(1176,30225949706235849442795528),(1178,1148522920622260386),(1179,8412399913481976782872),(1180,56629412569113),(1181,1148557009912398008),(1183,8560329707622524969126),(1184,311994743918393529315901882372),(1187,77077802650515278864507046),(1188,140204712927420),(1189,105016045478050),(1193,1040406),(1196,32989040254996),(1201,1121498015665127448),(1203,68727060545581),(1205,454896551270432809),(1209,69825498595398),(1210,7584096350),(1211,8523751521),(1212,33854018585810625662386222),(1214,13221101638),(1215,8389001245),(1216,1450039),(1217,572013784034893865),(1218,1040432),(1225,83572547723273),(1231,9224480046622017282231),(1238,310770916827136005),(1241,8264965587876461969504),(1243,8855464076159572877366),(1244,7584096348),(1245,9445818464106941382829),(1247,1148555905367113890),(1248,8389042224),(1253,51681744576537),(1254,30240126844950),(1256,72542264363739312596500505),(1257,68727664943149),(1258,204808),(1259,335897),(1263,68727060471849),(1266,1548415),(1269,53332622761993),(1270,77380144857964065217847501),(1276,6510313489),(1277,563009333827764284),(1280,1143993478645817425),(1281,1157562001888608368),(1294,45084674809881),(1295,10134208582),(1297,9999425558),(1299,450598),(1300,9445881522749001547966),(1304,8523317296),(1306,925793),(1307,14831853662),(1308,13355458585),(1309,69825498497046),(1311,38486598271001),(1312,1044961022799282309),(1314,2751668246),(1320,563000534983155732),(1323,29138736037907),(1326,7583793193),(1327,2751668244),(1331,1126035161940942995),(1334,76473745654672370307825840),(1335,450608),(1336,3691421734),(1338,563017031214342189),(1345,1153061709319733421),(1347,26391030841369),(1349,9445818464106941358256),(1351,8523669529),(1353,60480052314134),(1354,62127104729096),(1358,10201784453),(1362,60480052568102),(1366,38387490413869084560539692),(1367,56630419439654),(1371,69827377872990),(1372,563017031214735420),(1373,9076870067985174544455),(1374,105011884302430),(1377,8523251547150365376687),(1378,56629546762262),(1388,69827377856604),(1391,6912884758),(1393,7382818854),(1399,9445881521099733065791),(1404,572019282331623472),(1406,62129655119889),(1408,66497856797758229383905413),(1410,6913040422),(1411,1040509),(1415,69827377872958),(1416,1135007172124975158),(1419,8523276341),(1421,77075810226508334890238102),(1422,1040444),(1423,3557163037),(1426,8523259933),(1431,27179868236),(1433,76473745654669071571763384),(1434,77078319244940828349309135),(1436,441403896880578610),(1440,8389058589),(1442,3691421725),(1443,68726724976693),(1446,77380587633821038034722840),(1448,563012082606710825),(1449,1548336),(1452,563009333827960868),(1453,69827377856572),(1455,29139809804293),(1456,62129320009807),(1457,31131979875570177766735876),(1465,495452590638030889),(1466,8389402715),(1469,4161200147),(1476,68726255132717),(1481,68726725271643),(1487,572025879736918076),(1492,69827176046639),(1494,1008892084880842777),(1498,90712461066248),(1503,69827377872993),(1505,8389361723),(1508,59380540940324),(1513,1783495277937410077),(1520,8523251547150365376551),(1524,8523849787),(1530,1024059),(1533,22542538678277),(1536,77380661294669605875736598),(1541,90712930852872),(1542,2751758353),(1549,68725986951197),(1551,1148557009375428796),(1552,33853944789827131569438764),(1554,16644833305),(1556,222105241526313),(1562,8389091383),(1569,1139547059999326328),(1570,463926292258414633),(1575,8523620444),(1576,68725987065885),(1581,14966071376),(1583,6510329873),(1588,8389115933),(1590,8389001261),(1591,12684501033),(1602,3691372566),(1603,6913040431),(1604,68726255534157),(1605,28411786028905878771515396),(1606,572019281995685913),(1607,130307430326404),(1608,6510215247),(1609,794703),(1611,224851805790212),(1614,56628540227631),(1617,56631426162767),(1618,14462814868921438027822),(1619,38085295888482371839295534),(1621,68725651431484),(1622,68727664902197),(1626,794716),(1631,8523317303),(1634,77380661434355418943291554),(1637,9445872513900143747292),(1639,563012082606833724),(1640,563012082606833717),(1641,69826572509281),(1645,120960977502356),(1646,6912983078),(1653,794704),(1654,1085497268072390820),(1655,9445854497302611009720),(1663,1080995317645303982),(1671,62127104794641),(1672,68727060832333),(1673,56631627276329),(1676,29139004497942),(1677,4697825299),(1679,9445881521099398504670),(1682,463926291520200745),(1686,3689632565710375133188),(1687,68723033915428),(1689,1080994217999245484),(1693,9335137996365948010660),(1698,9445746397715199426717),(1699,6912417811),(1703,68727060373533),(1705,69822679785497),(1706,7584202769),(1707,1135039063399170237),(1709,72845344589573134576918664),(1710,843831),(1711,1117020816129425449),(1716,218257822990340),(1718,9335137994716412084412),(1719,1148557009375502556),(1721,9335174032860353724600),(1722,1148557009039925468),(1725,7583793169),(1726,68723637919792),(1734,8389115957),(1735,8560329651540652908569),(1736,255032272667680624427061526532),(1737,1008906378532003865),(1740,7382818914),(1741,8523251547150365376678),(1745,9408924972660920205478),(1749,7382818917),(1752,563017031214538822),(1756,51681207705622),(1764,45083668135943),(1776,9408979012556504359090),(1781,138003474841748),(1790,6912868420),(1791,68725986533393),(1793,6913007638),(1797,1040439),(1798,67706598095883976588689504),(1799,563012082606768164),(1800,563012082606833700),(1801,1148557009912447198),(1805,8523726939),(1807,745497),(1809,4685900878472160854060),(1811,124809335308436),(1812,6510329933),(1814,136905304703000),(1817,2140029502323630850052),(1822,71939646596753318401589398),(1830,136905774579814),(1835,609136323133350497794323972231),(1839,3542193746400837730332),(1845,55528894382125),(1847,217709812637772),(1852,68727664844845),(1855,34088551882777),(1856,6308904985),(1862,13826056329),(1863,1148550411634647206),(1866,30239321432084),(1874,45082728497159),(1875,37783101318059662709833774),(1877,508963389251592217),(1879,62126568210473),(1882,6912663593),(1883,3557138452),(1887,589329282504707861550000816222),(1888,55617340012335922936791142),(1894,6308683795),(1897,69825498374169),(1899,1466423),(1900,224854221955118),(1901,69825901346878),(1903,31131795439656287464644612),(1906,7382818910),(1908,1116971880478351369),(1911,55531914207237),(1916,68723436593188),(1917,34088820334630),(1919,572024229798355023),(1920,16644243553),(1922,2545884884747247853574),(1924,8523849781),(1925,8523669595),(1926,33853944789819433645621292),(1928,722987208006830026910370938884),(1929,8389492795),(1930,30829748465705265861550086),(1931,55528357437448),(1933,26391030702085),(1937,29140078370836),(1940,1148550411634647238),(1941,9408695262138332397718),(1942,26575626284),(1948,4563738631),(1952,9408979015306290380975),(1953,1085497268072390852),(1956,51131451678741),(1961,222105577119788),(1971,45083668160519),(1976,88859848212345678522023959),(1977,68726725247029),(1980,5192928284126082183797983338430668),(1981,247606748421128088847904817158),(1982,222105442885678),(1984,563000534983155748),(1994,279801652587444636142385905670),(1995,131951865110556),(1997,3557007385),(2004,6913007641),(2005,1157565307067269232),(2015,1008890439170834528),(2017,1819524076835577909),(2025,162184005533772),(2026,2515298598551167508531403343396908),(2029,628947897750361596845895303334),(2037,74357830281905344559308966),(2038,3691192340),(2039,9335178533710396661980),(2041,9408884439714383716527),(2053,9408956494009484279928),(2064,609126650177158998776142250116),(2066,69826572509206),(2067,623994324093756122520821670036),(2076,69826572509278),(2079,9445872513895646904477),(2081,1117019159478935577),(2082,9445881522749001294014),(2088,8560329707621518287023),(2090,77380587593326032367927453),(2095,77078356138405333248000157),(2097,3691421721),(2100,2751668231),(2106,222108932620341),(2109,1677885457),(2110,8523751527),(2111,1130507972356915350),(2119,224857711657009),(2136,1819487788119498793),(2147,727939572700690847966047551493),(2158,14905424104259827433478),(2160,125358352932996),(2163,74357461319966531831709758),(2164,51680737902599),(2166,125908712800453),(2178,204807),(2182,950363987329343654),(2189,1220633),(2190,16039862373)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2739457 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1cc05b89d50f31 0x1df40a280b70f32 0x297c782812e828b 0x1054039893120d2) (w 0x1e5c1eb893907ea 0x78403985610012 0x21c1df8019028a 0x56605b87990f0a)) (q (w 0x12a479484dd03c5 0x15fc0c083bd0776 0x3247a185ab0ba6 0x1e4422c8e950f2e) (w 0x640a281e102b2 0x21c1df80b70f32 0xa200fc01f0f0a 0x17bc67640878346))) (q (q (w 0xa9c1508236816f 0x5660eb8218828b 0x5a63d98ee91529 0x2282091c7630245) (w 0x84434382811462 0x6060ea81f5061a 0x12e059804b015d 0x2732057c2cf0951)) (q (w 0x19840888a1d0b0e 0x65e15982ee8167 0x7a0d5c3d71589 0x76c0ef82370282) (w 0x78600087d28283 0x439a0f1cb070ee6 0xc2c18883850cf2 0x1a240eb83df01fe)))) (q (q (q (w 0x7be18e852f03cf 0x3c54392806d03ed 0x44c08b8f7d06b6 0x254c0d682971d5e) (w 0x14bc34f852f072e 0x2162089c2f303de 0x44c58b8001160e 0x2c1c446411383c6)) (q (w 0x44e83e81130002 0xb5c0d6c0230335 0x1d141ab82b71df2 0x333c43941e38e6a) (w 0x47400f41ef90da 0x47481041fd823e 0x9160d28312845f 0x2902133c2ab0435))) (q (q (w 0x9fe1dc855d0352 0x3be07781a505e1 0xc2c18880a90431 0xa460e782368153) (w 0x2c6c49a82c70616 0xabe153821a853b 0xafe08f811d0305 0xb3e3028fd515f1)) (q (w 0xb660008b0710ed 0x10d2190c4bf10ea 0x65c17c435b834e 0x65e17883230376) (w 0x67c14181bb03e5 0xc8c27842f98312 0x8dc1618a270376 0x20141c6819705f2))))) (q (q (q (q (w 0x65e0e2884d04b6 0x21bc208808302b1 0xa1c55288730f56 0xa04130825d0512) (w 0xd3c1ad886d0766 0xe4c18c80f3032e 0xec20acc3931206 0xd3c0ac884d071a)) (q (w 0x3dea0acc0f3032e 0xebc5bd8c9d01a2 0xe3415a827b008a 0x75c208821881a3) (w 0x754706829c832f 0x86c10c81a30352 0x21bc552886d074e 0x21cc3d58083032e))) (q (q (w 0x98412e8289050e 0x6a618e88050502 0x6a413dc393075d 0xa0c13d41a986be) (w 0xd7c068884d0352 0x21d4000887702b2 0x5661908879097e 0x12ca0d4c3570971)) (q (w 0x251a13dc4b50876 0x36c41cc42878d96 0x78c2208ca485f3 0xc845718b05114e) (w 0x21d4000887702b2 0x964437437f897e 0x18c433c82c106fe 0x96619088790d0e)))) (q (q (q (w 0x2c141bf835b10d9 0x75c0ea886f1f7e 0x1a1c31882590622 0x21e418e829d0472) (w 0x38f212cc8050642 0xdfe208861903ae 0xb5416b811708e5 0xd7c1c282b318d2)) (q (w 0x49c22b830b0622 0x21dc19088790d0e 0x3fc25f88750002 0x6e45578258822f) (w 0xdfc43783d7022e 0xc74190887901fe 0x75c0d5886e84b3 0x105c5e141ab8372))) (q (q (w 0x1e3411c874b0e8a 0x1104143861509fa 0x2b7c45c86030926 0x8ba143c3d71526) (w 0xdfc6d188bf0102 0x21bc2088619032e 0x201412c81ab050e 0x12fc43a800110ee)) (q (w 0x21e4343863102b2 0xa2117c31d0642 0xc8c45b81890276 0x443b822f109a) (w 0xcf209dc4bf10ea 0x21b4437824b1cd6 0x8c09d83a70822 0xd7c15a88b7010a)))))) (q (q (q (q (q (w 0x21dc117884d0646 0x4ee25f88750002 0x21ba12cc2f50671 0x8bc42684111aba) (w 0x43843108652850f 0xd042878237191e 0x67c09b80c702ae 0x12641628545034e)) (q (w 0x6247df801f116e 0x864109807b0102 0x21dc402813b050e 0x21e425f88750002) (w 0x90c117884d0642 0x912063c22f109a 0x75408e801f1382 0x804121884d053a))) (q (q (w 0x21d40008877100a 0xa041908879097e 0x4ee34384f4826f 0x21e409d8a6f1099) (w 0x51409b82810642 0x4de06382a7100a 0xa0409b89c10645 0x21d40008877018e)) (q (w 0x59c1d840c7897e 0x118209bcadf114e 0x33b479485ef137e 0x21bc74781db03be) (w 0x21e43438805026e 0x4dc437413b8642 0x21e41818e8f02af 0xd7c09d41678642)))) (q (q (q (w 0x12fc43a800110ee 0x107c1a18f0c8277 0x6240458f811df2 0x5642b081670276) (w 0x443b835f0c62 0x12fc06381e910ea 0xf142f08e3282cf 0xac47528ef90572)) (q (w 0x5640c8896b1072 0x21d4000887706be 0x24d42bb41df897e 0x107c78682390516) (w 0x34bc7c08ef90566 0x55a0f4c68706be 0x7a40c4815799da 0xc8443c88050ba6))) (q (q (w 0x21341af863102b2 0x21dc063886d03da 0x7a625f88750002 0x4ec27e85ef02ad) (w 0x21340f4808b0312 0x77c436816703da 0xd7c063832110f2 0x12fc43a800110ee)) (q (w 0x328c1ee87548277 0x33b43b2876110de 0x21b42e9841f0f12 0x32b435e85970312) (w 0x124c697860b12d6 0x4ec332865d0cc2 0x21dc1af80c70c62 0x4ee25f88750002))))) (q (q (q (q (w 0x1606d80050e5d 0x55e15e8bfb014e 0x3a3c00481b9109a 0x31c1908879024e) (w 0x7040ab41678276 0x113c4d9803482af 0x55c42686870632 0x21e4093816710de)) (q (w 0x4ec06480c70642 0x177c07e88b882af 0x3fc1db8bc90516 0xd45fa81850312) (w 0x1a1c18c82c10626 0x5641908879109a 0x12fc43a800110ee 0x2fec4a0416790da))) (q (q (w 0x7045b98c45057a 0x564190877102ce 0x4ec06480c70c62 0x3d4a0efc15710da) (w 0x46c01e82ff1e2e 0x36c39687310e32 0xe7455d403d857a 0x2dec28984b5070a)) (q (w 0x147668495022a 0x1a1401e81b9037e 0x16a41e883f2800b 0x740dc856b0aae) (w 0x760c98bfb004a 0x7fc398849501b5 0xedc49a81491852 0x6141f1817501fe)))) (q (q (q (w 0xc64160845317ea 0x186400e8005109a 0x21b40ef886f0d0a 0x2014064813b02ae) (w 0x31c1908879024e 0x12fc43a800110ee 0x7fc2ce8caa800b 0x21bc30c81750292)) (q (w 0x1e6c0d8886d02ce 0x3fc08f811d126a 0xd40c283e30312 0x1a1c18c82c10626) (w 0xc8443c8805109a 0x3cc0008877018e 0x101200ec4bf10ea 0x39e41c3803d9dde))) (q (q (w 0x198424a82fd05f6 0x443b86650cba 0x1c9206dc4bf10ea 0xbfc3318f531dde) (w 0x6e405382bd05fa 0x19c434a85a91cf2 0x21d40008877018e 0x21e430c8685097e)) (q (w 0x39e401e41158642 0xbfc46786630576 0x54c1c28b7b05f6 0x12cc1e88513022a) (w 0xc8443c80db096a 0x21d40008877018e 0x3bea01ec01d097e 0x36e1458c291ea6))))))) (q (q (q (q (q (q (w 0x7443781190079 0xf600e80c71d6a 0x36c0f98c6d0339 0x29c38c87250e66) (w 0x21d40008877057a 0x3ca443740a7897e 0x15fa06dc3d107ae 0x15742d581b9176a)) (q (w 0x26b405341159d1e 0xf0408a886f0382 0x36c00e80c707e6 0xc8443c803d10da) (w 0x704747886e81b7 0x36c03680a70372 0x21e400e803d10da 0x3c3200ec0c70642))) (q (q (w 0x29440d48191083e 0xd7c16d8f2301c6 0x18c40638005003a 0x21d4000887702b2) (w 0x277c4394005897e 0x21d40008877000a 0xee449f401d897e 0xf44437803d83ae)) (q (w 0x443b82f71b32 0x21cc31a84bf10ea 0x1d3c3b189c1000a 0x3be442686630bba) (w 0x56445b8d2f0116 0x443b800510e6 0x1aea036c4bf10ea 0x2b8c7b886350cb6)))) (q (q (q (w 0x6e443781ab07ae 0xc7410d82110772 0x21d40008877109a 0x1eac0418281097e) (w 0x22e00288730536 0x1ccc04b80450295 0xad404280230336 0x8ec0f1873d0116)) (q (w 0x443b835f02b2 0x1b40c484bf10ea 0x5da045c86d003a 0xa7434a865d01fe) (w 0x29e343823913a6 0x4743cd801b1a59 0x33fc378401b823e 0x89433a81d70de6))) (q (q (w 0x6c14e89190616 0x2134343831d014e 0x22c6be83851002 0x21e4402801d00da) (w 0x1c5c43988770642 0x12fc43a8001000a 0x3b5c426401b90da 0x69c191843505da)) (q (w 0x76436801b01e6 0x1b600288730a0e 0xc64160818514b9 0x22c036884c8117) (w 0x14439801b003a 0x12fc43a800110ee 0x3abc0c684388037 0xf0426e80af0646))))) (q (q (q (q (w 0x7bc35f86990312 0x3c4c2b08ab91c1e 0x6c07988730baa 0x21d40008877000a) (w 0xcf4060401d897e 0x745a8824b11c6 0x197c32e80271b92 0x56455c8e0f03de)) (q (w 0x6c2ea8f130ac2 0x443b800510e6 0xed2036c4bf10ea 0x19d414b85cb15de) (w 0xbc417783230cde 0xf140928366814f 0x2d6420d84ef1726 0x1dfc05381891c22))) (q (q (w 0xd8c05e80f30e92 0x1b41a7835f06ca 0x1c5c0ac832110f2 0x21cc00d85d51e26) (w 0x21d40008877000a 0xd3c0e2406d897e 0x76036884d003a 0x9ec43781d7022d)) (q (w 0x197434c891116c2 0x32b4471831d0836 0x745a88cd11ee6 0x6c2ea8f1302b2) (w 0x443b800510e6 0x1b442684bf10ea 0x6e18a8d72800b 0x21bc402825311e1)))) (q (q (q (w 0x1a0c00d8873000e 0x14341938254803b 0xdd40858d190fc6 0x201449d86a30df6) (w 0x1a0c00d80050f8e 0x6c43988f1003a 0x76003886f0d06 0x182036c0a9042d)) (q (w 0x252c1094061862a 0x184458740a7861a 0xc7c00e40a9872a 0x2adc2e685be803b) (w 0x156455686dd11ca 0x6542b440af8d2e 0x67c10d40c78bc2 0x13e0e8804f046e))) (q (q (w 0x36e20881d31fd5 0xe9c2f782a70cb1 0x45e2d589ec822b 0x18640b789bb04d5) (w 0x223422c88588237 0x5c0098018823f 0x13c1094125801a 0x4c006801e809f)) (q (w 0x4e23c800d802e 0x5e23f85f50ca9 0x6205bc1a3016d 0xb2400cc07b0102) (w 0x4ee0cf837880f7 0x5260ea80790421 0x4ee18b83730275 0xfbc09d84a50735)))))) (q (q (q (q (q (w 0x4ee18b84a10d46 0x23420a5d08f07f9 0x2ce2084c38f0212 0x3d2486e41538992) (w 0x24443b284f3070e 0x54e15a8e6b02a6 0x13c10d8081003d 0x128c075853d0542)) (q (w 0x69c19180df074e 0x24404c830081bf 0xc02025c04b0162 0x12e025848108f6) (w 0x4ac149806b08d5 0x2461d883b70262 0x3543a4846b10f9 0xe241c98343019a))) (q (q (w 0xf5475340918122 0x19743308493195a 0xf5c2ba81370712 0x32b431a8d988133) (w 0x26432e86611afa 0x14b42fd4099826e 0x123470f8a9301e2 0x2c66a383d70216)) (q (w 0x3dca075c4631921 0xd0c08141578bbe 0xaba081c085116e 0x252c1084159833e) (w 0x88c07c41678612 0x29bc452825d008a 0x1f1a022ca71071e 0x5140cb40f9800a)))) (q (q (q (w 0x366c08e83a30032 0x75c45f831d1c7a 0x8620a2c6190822 0x5be20882a103a6) (w 0x131c29184e50295 0x25d42a183b70712 0x1cb20bbc46f0762 0x8c06c8489012e)) (q (w 0x1b204bc1950006 0x24fc119805100b2 0x75c342855d0772 0xd7c04883b080a3) (w 0x19747b380c080b3 0x238c55c824b168e 0x355a048c35f0baa 0x42c41d840c18852))) (q (q (w 0x4243e940d9876a 0x3adc79680d8830b 0x41c034871f0e4a 0x1a609581310202) (w 0xbba06cc5f71ae9 0x1ee207ac0f51602 0x24da0c6c7d31a9e 0x29614c8afd014a)) (q (w 0x3c42031c0630e3d 0x3c6c13482630b96 0x8a41b1873b017a 0xa5c1da83b705ce) (w 0x7ec753863c8327 0x6ec0e0843b0a52 0x259c3048db90576 0xe3c08c8869144e))))) (q (q (q (q (w 0x16c05d4195852e 0x18c09740bb9d1e 0x2d7c066846b1e5a 0x65e1c4830480c7) (w 0x1c1426181170019 0x122445b41178c32 0x1be03783368337 0x1d520cdc19b0109)) (q (w 0x3df442e419d8ec2 0x41c080806b0e4a 0x1ae75b812b0262 0x65a080c4fb0019) (w 0xec412f81078cce 0xd7c0d5c9c10686 0x2c008801e8363 0x17c108400b802a))) (q (q (w 0x97c0cb40118502 0xd7c1a183b70762 0x87c6108b46802b 0x11ac037812e832f) (w 0x1ac1a180d5019a 0xd7c4e083b104be 0x1a4145806280d7 0x1ee2031c3b70762)) (q (w 0xe4c05e40698e22 0x1d9461483b7076a 0x2dd45fa8c9307fa 0x75c6d1406f8cce) (w 0x2ab434e891083a3 0x1d841e3843c83a7 0x25ac3c4818f1842 0x2d1c1ab85951df2)))) (q (q (q (w 0x139434b821f056e 0xb1c148418f89be 0x77e187830b0472 0x22820e9c21d03a5) (w 0x52c1db41e3964a 0xd7c6c6838901d6 0x7a61dc857c81d7 0x1a4a0f6c55d0346)) (q (w 0x77c08641ef86ea 0x60a0efc00b070a 0x5c4226804b011a 0x23603c801e8097) (w 0xf1a0a8c36902a1 0x58444f4183804e 0x7ce005823682c3 0xeb20ffc00b137d))) (q (q (w 0x2c49a42018016 0x87e00583e6843b 0xeea111c00b07dd 0x2c1de42258016) (w 0x8be00584248453 0x415211bc00b1989 0x2c82f42438016 0x976005903e8497)) (q (w 0x13420adc00b02b5 0x2c12942698016 0x9ae00588ee84a7 0x252a143c00b11a5) (w 0x2c26c42918016 0x28e00580a28533 0x9d214dc00b0551 0x2c2d842758016)))))))) (q (q (q (q (q (q (q (w 0x9560058254854f 0xd2213ec00b04f9 0x2c06f42a98016 0x516005814481bf) (w 0x13a0b3c00b02cd 0x2c0a0404f8016 0x46e005811a8283 0xa72053c00b014d)) (q (w 0x2c74450400b8016 0x6f411681f6853b 0x84c09c821a837b 0x14ac3ab84ec8273) (w 0xf5c81c8417098e 0x227c021888b19a6 0x22644508f091142 0x8b683e888a8437))) (q (q (w 0x2264450889f0086 0xa140dd8a86855f 0x86c11582ae8377 0x42c055421b9142) (w 0x8ae44c8d1109be 0x26e20f4c55d03d1 0x10c44f88990456 0x4c2115c88b0fa2)) (q (w 0x39bc1fe85d1104a 0x8aa142cb750a36 0x215a115c7d11f52 0xe0414342af8652) (w 0x10c37f84ff1116 0x1a1c11588750fa2 0x25210dc21b055e 0x168204ac5290a5a)))) (q (q (q (w 0x8ae2ae81d70772 0x33438f85371381 0x2264095910501aa 0x86c44f835f0fa2) (w 0x151a10dc7d10216 0x2f4a157c3f50ba2 0x34c28e81310ba2 0x325a158cd19020a)) (q (w 0x13941fe80ab027e 0x4fe34b8c4f1dfe 0xaf63e8904310e9 0x22fc257867108c1) (w 0x199c05542c78b42 0x2ae085851f06b2 0x21d415e8043113e 0x92c60f42bd8fa2))) (q (q (w 0x92c0ee88568593 0x22843f688fd1ade 0x1f44085852f1a32 0x227c15e84ff0436) (w 0x222c19d87d08497 0x10e125889f0086 0x92e3e88f9b0fd9 0x1a5c46d88bd0d75)) (q (w 0xbd64ea87d085cf 0x3512021cf090085 0x92c0b88d5b2016 0xaac02188a10e0a) (w 0x17c7748073090a 0x86c3e882bd05ea 0x79e18e81e68087 0x95c669888b0a3a))))) (q (q (q (q (w 0x215c45080431132 0x1ec036421b8b5a 0x1a2420881d70622 0xd2c450406d863a) (w 0x1ec0f3888a80f7 0x215c450851d0086 0xa544c2407b8b5a 0x14c72b82288497)) (q (w 0xf3c2548e270932 0x6cc0a08891067e 0x57c0b18863011e 0x1ecc0b680cb01d2) (w 0x215c45086890496 0xd3c03d821b0b5a 0xd7c44f80ed0a1a 0x10c0f187ed053a))) (q (q (w 0x1ec1a5888a80f7 0x187c621407b9142 0x1bf4351826b0dde 0x2c07f88b881d3) (w 0x8da005c6fd1506 0x310c0ad861f0856 0x314444f86fd0016 0xc741b781451116)) (q (w 0x215c28f807b0086 0x267c0f9400b968a 0x18846b78a830abe 0x41145148c4300a6) (w 0x1bf435186870b82 0x28dc15341b38a42 0x1c4444f81b301d2 0x1a1c0058a5d1132)))) (q (q (q (w 0xd7428f8b4510ae 0x242c60f400b80f6 0x1fb41b781610a1a 0x3a642b807b0016) (w 0x4f20b0c50d0591 0x1ecc0b68083143e 0x222c1eb851f02aa 0xdbc03d8145063a)) (q (w 0x2c3f680ed01d2 0xd7c0db413d8086 0x58444f813d02ab 0xdbc00587ed00f6) (w 0x12f4021400b81d2 0xf2005c00b10ea 0x334c3f8404387a2 0x213203dc7eb0fce))) (q (q (w 0x2222074c86f191a 0x222209ec007146a 0x297400e41b392ea 0x41f443741b786ba) (w 0x4f20f1c87310f2 0x1f3a09ec00b19a6 0x1ec09e821b9f36 0x223a09ec00b000e)) (q (w 0x1c09e87d51f52 0x2c00381e30016 0x2c9451a889c827b 0x14005800700f6) (w 0x28d410d407b827a 0x42c1eb846c827b 0x2c00387e70f72 0x2c25f807b027a)))))) (q (q (q (q (q (w 0x21bc1eb8486827b 0x6dc42641e3800e 0x3e443987e303c6 0x1ee03d800b027a) (w 0x1ec51a87111135 0x2eb407c407b9f2e 0x12ec005407b80f6 0x95203dc07b027b)) (q (w 0x11bc4bb888f18b6 0x12fc3e541b7800e 0x223428681b683c7 0x364a0dbc00710de) (w 0x760058a35003a 0x24c03d8e03036d 0x76085800b003a 0x6de35186fb0e35))) (q (q (w 0x7410dca3501f1 0x223c63788ec803b 0x3aac286800712ee 0x8a600e800b00f6) (w 0x2c0038eab1119 0x21e2114c01d0452 0x21343419025036e 0x1c43783d708b2)) (q (w 0x8a4085800b0126 0x1c0f1401d803a 0x12fc3ea41b78016 0x7600e821a83c7) (w 0x23b2107c20f0a7d 0x226c769889d1216 0x4ac88680768453 0xa9c1548d33039e)))) (q (q (q (w 0x238454181ef04ba 0x227450186a304aa 0x215418f86831476 0x42c44d850d0452) (w 0x1ec003888907ae 0x2914005801d10e6 0x2c00e8e2d0216 0x7ea00ec00b0976)) (q (w 0x1de32082611712 0x74688851901d5 0x1ec1ac80ea80f7 0x25203dc01d1a22) (w 0x295c15740958216 0xd7c04a84690216 0x1ec43783d7003a 0x21ba00ec00b000e))) (q (q (w 0x7400580070676 0x4cc3a4401d80f6 0x354066871f050a 0x3fb448f8c9d186a) (w 0x222203dc35f056a 0x21cc00580071f52 0x147c07c401d803a 0x7407c8975003a)) (q (w 0x12ec005801d1c5a 0xb4c35f401d8016 0xc7c349409596b2 0x1fc04640eb8d06) (w 0x332c3388d3a80ff 0xf5c03d89ca811b 0x337203dc88f10f2 0x214c2ad873d0392))))) (q (q (q (q (w 0x1f7c286824304b6 0x214400e91050562 0x213428e800b000e 0xa1c30f81008267) (w 0x726290867f1c26 0x4cc42d83d7068e 0x1c428801d10b2 0x4fa099d0630016)) (q (w 0xa1209fc51d06b2 0x324c1fe41fb8cce 0x2ac0994229904a 0x3ac09e9063109a) (w 0x2ae005801d062a 0x2142099cd5310b1 0x4f600580071aa6 0x4cc018813f1099))) (q (q (w 0x7405587070e1a 0x216a018c13d0016 0x1c0188a0300f6 0x2ac38687010c62) (w 0x3b6a018c01d0016 0x35439280ff03be 0x12dc28e9105019a 0x223428e83d710a6)) (q (w 0x2ac38380070126 0xc418f8683003a 0x21e203dcb070016 0x1c04386807b0a3e) (w 0x12dc00e800b0156 0x1c03d888f07ae 0x2c00e80ab0e02 0x17c13387b68267)))) (q (q (q (w 0x8a405c813120f6 0x43c0fd853f09ca 0x21e45ba8133020a 0xc418f807b1406) (w 0xc5405587010e1a 0x275c00e86310016 0x1ee241800c8063 0x872055cc970245)) (q (w 0x43e2e4861f1376 0x48e677866b1665 0x3ae25f80eb0f85 0xd2c099c031036d) (w 0x4fe29d87e0827b 0xc4005813d03c5 0x116c4be8582827b 0xf5c08a81a30bde))) (q (q (w 0x68e6008608822b 0xc54018880101d5 0x2c00e813d0e02 0xcac24787c881d7) (w 0x7400582f31a26 0x56c11341b78062 0x77e2908d6f0b26 0x77c0f1c1550fa5)) (q (w 0x1f0c00e800b0b6e 0x307a0efc031036e 0x14fc02984dd02b6 0x144c4b582b31bc2) (w 0x1a8c29081c9169a 0x6dc3e1801d0e02 0x1f2400580070abe 0xc40f1803103be))))))) (q (q (q (q (q (q (w 0x145428d8220803b 0x4f425f801c82b7 0x8f409980eb0016 0x8aa005c00b0062) (w 0x4446401d8d12 0x3ae00087ee8063 0xbe2099c48b0015 0x17341ea849314ea)) (q (w 0x39fc0598a1d038e 0x22e2059c3d70222 0x12b209ec3d702fa 0x1242c6417d89be) (w 0x73c18640498b16 0x1cfc863871e836f 0x408988a283bf 0x18cc1fb41e38016))) (q (q (w 0x60c2778e1b0ba2 0x9bc3b0876f0e92 0x17542ee835f1f86 0x7a444241838bb6) (w 0x62446e8183111e 0xb6c2e985d50572 0xd7c07185a705ae 0x35f2071c1a90a72)) (q (w 0x1d241478a8704c6 0x20b4096810503be 0x38c03981511d2a 0x198425540e38352) (w 0x42c56f812d020b 0x4cc0f180e30166 0x1da46b483f281c7 0x2a050c0a10286)))) (q (q (q (w 0x117c1fa41138226 0x4b61058e5f07a6 0x13bc09685d10ef1 0x2ae41e18f730d32) (w 0x4b61af8cd10baa 0x4b44428a5d03d1 0x35ec3db817101ca 0x223c3f8850106be)) (q (w 0x4cc29c81130172 0x1ac406680d30192 0x282089c0e303c6 0x71c29686610956) (w 0xf5c085848d15be 0x397a050c0b31c3e 0x2d84644809504ee 0x2841eb85590baa))) (q (q (w 0x34c06681e30226 0x4cc29c80e301aa 0x28c07281ec812b 0x1543da849702e2) (w 0xf44312800f1a1e 0xf47f9822b0466 0x14042ae827f0772 0x1902050c1d70d0a)) (q (w 0x175c2108f2d047e 0xff483a83fb08d2 0x14b441287250ef2 0x27541b380650ba2) (w 0x2844418e1f0216 0x429c814d10b2 0x3ac06680d50192 0x275c005803101a6))))) (q (q (q (q (w 0x256099809510a6 0x42c4ea810515bd 0x254059c5030143 0x21440f4884e812b) (w 0x28c1528086819b 0x3a340078055092e 0xf41198ff30c4a 0x157413f83b90456)) (q (w 0x252007c1d70d0a 0x4a4055405580b2 0x4035889a80b3 0x1564eb800b00aa) (w 0x2ab44888575161d 0xb94785837d040a 0xdda043c1a907ae 0x1f0c3e485db0086))) (q (q (w 0x2d6c137838b13a6 0x27434b81cb173e 0x1f4c1af87cf0f96 0xb2021c055099a) (w 0x3c4c2ff82390006 0x7a42bf85d30852 0x2443e4855d0772 0x22dc06881890046)) (q (w 0x1f2c3e782b5010a 0xe26687d306be 0x3c3018d550f3d 0x3e34287cf0456) (w 0x18ec31e845f0295 0xb43018088805b 0xf0c78986950d32 0x1f2417085d51572)))) (q (q (q (w 0xc3e1809f001e 0xd7c02187d50d0a 0x4cc3e584cd0fa6 0xe02a87cf0016) (w 0x784007c35f0131 0x15400580030f9e 0x154266840a8007 0x78400540038006)) (q (w 0x1f3c001800f00aa 0x7c442c400380aa 0x742007c55d0456 0x228c0a688591472) (w 0xb600580310822 0x7ac006867105b9 0x21dc7d584c3166a 0x1a1430c800f005a))) (q (q (w 0xc420887731146 0x2c00186310002 0x17845ad400f93ae 0x63c0d7402d86d2) (w 0x18c318806a8087 0x3e007800306be 0x4ba02ac2c703a1 0x42c46f851f13d6)) (q (w 0x4e23f801280c7 0x2c2035c00110b1 0x3c0018a8f0c62 0x1a5c711828c801f) (w 0x3c26684228113 0x75c04f80548123 0x13dc30c86850822 0x13343e980910faa)))))) (q (q (q (q (q (w 0x3c001800b0f96 0x2465f4891080ab 0x25634b8eff09be 0x363204cc559018d) (w 0x22dc0118d9104b2 0x27615a839f010a 0x2540868f4905cd 0x236c05480870eca)) (q (w 0xf5c172837d1e16 0x107435f408786be 0x25623384e507e2 0x27b2051c5c70015) (w 0x14c4772800d0c06 0xe9c08a82990a26 0x41fc37840a98e0a 0x36ac58286030372))) (q (q (w 0x4f407f80a90f92 0x28c3e387050b92 0x27c04387d50d0e 0x784001809d0f86) (w 0x1560058055001e 0x21e34b836112e5 0x2c0f0834300a9 0x14240804055801e)) (q (w 0xe2c20f8088813b 0x51c5ad88db04de 0x8c408780ba8113 0x1c142f985ab08f2) (w 0x27c6f587668153 0x1f0c1e084dd0192 0x217c41c860d05b6 0x1c1405487c90322)))) (q (q (q (w 0x1f2c00180a30f8e 0x3c02a81e106be 0xacc5f040a38016 0x5e41c287c30b22) (w 0x1a5c0a382490112 0xd7c19980a30faa 0xc318868b0f96 0x2c02a800f03c2)) (q (w 0xcd4021874c8147 0x1c40de89108087 0x2ae1be8465032e 0x2ac0c88ef9015d) (w 0xb941be87650086 0x26a021c3d71e16 0xf5c786875504ee 0x67204dc74f0ec6))) (q (q (w 0x165461087890886 0x6bc5a384171182 0x1c423240ab87ae 0x10c04c818b010e) (w 0xf5c78582e506fa 0xa0c2ba83ae8087 0x1af430a826480e3 0x1d3c1fc84170f2a)) (q (w 0x10c1eb80ab0136 0x25ac1e28ede8087 0x10e0218d25160a 0x10c3058665026d) (w 0x28c1eb835f00e2 0x18c4007805503c2 0x2562001c00b0006 0x1922007c8ff035a))))) (q (q (q (q (w 0x12f4002404389ca 0x1c608d8d1e80ab 0x1c2043c0550005 0x142038c4790a66) (w 0x6410b4051863a 0x51403680b9023a 0x1044001831d03ae 0x3a3482882188033)) (q (w 0x7401e8fdb08a2 0xee418e868903ae 0x1c408b401d8aba 0x14400e403d8e0a) (w 0x215200ec0030032 0x21c035835f02ee 0xb2a028c01d0016 0x8940f981ff0932))) (q (q (w 0x3ca402d80db016e 0x7442d868500a2 0x21c023855d04fe 0x21c0d8806a803b) (w 0x25d444d40518016 0x6428f8e29002a 0x2c000808700a2 0xb446b8088802b)) (q (w 0x79c427806b06be 0xc00e80150a3a 0x560058585010e 0xc09382df0205) (w 0x22dc16f8085012e 0x660438003024e 0x5600a85850089 0xc09390e91915)))) (q (q (q (w 0xad416b82d50046 0x1d940218156803b 0x3d4c28d85150e9e 0xd7c0cd801d070e) (w 0x49c64e81031cd6 0x6416f82b50006 0xedc11d800e8033 0xff439b8ed911fe)) (q (w 0x11bc233815b1cde 0x145428d82b5193a 0x4fc2ac8152801f 0x1d41f889f90836) (w 0xc093851b001e 0xf5c15a8c9d073e 0x11bc2338ca6801f 0x317c24980750886))) (q (q (w 0x327400788a71dca 0xc09380190062 0x21c00582b5002a 0xd7c0d58086801f) (w 0x23046498fd28033 0x147c65a814f1c52 0x64018805507ae 0x2c00780150006)) (q (w 0x5400c80310696 0x2004035400f8016 0x3a9420740158016 0xb6c33282b9078a) (w 0x49c0c8896b1072 0x5200cc00f0006 0x5600180550362 0x7600280471145))))))))) (q (q (q (q (q (q (q (q (w 0x8e001800b0002 0x229c1e88f290061 0x117427984931182 0x32d4675851f08ce) (w 0xc00280230016 0x3c0c88c0c8047 0x7600e8002805b 0x187c01881410b51)) (q (w 0x49445383d11c4e 0x124c46083cf011e 0x3dc0b1815f098a 0x147c64984dd041e) (w 0x5b407680cb196a 0x641a7801d0d0e 0x8c441802d0f6a 0x40758003000a))) (q (q (w 0x226c25e80150016 0x2e001800b0002 0x12f40018a350009 0x140aa80030016) (w 0xc25e800f0006 0x25ac1e38f388017 0x35c06782b70e4e 0x1da41a989110ebe)) (q (w 0x5ac649828307fa 0x11d41ae8b1f11f2 0xc002800b001e 0x3de2001c003097a) (w 0x11c02a400b8e0a 0xc000803e801f 0x215c4f281c4802b 0x6600184bf1c16)))) (q (q (q (w 0x12fc45084cb0699 0x154001801901e6 0x660c28015802a 0xec409581d50559) (w 0xd6c1a780c90056 0x640358317094a 0x7600180150fa6 0xf5c097802500b1)) (q (w 0x74039893914be 0x6403580090062 0xc00a87d30ac2 0x13c43340198002) (w 0x87c1b880e70542 0x12941ad83a70406 0x215c44c82c1062e 0xc0d38ed319a6))) (q (q (w 0xee46c78856803b 0xc00e888b0012 0x1c2c1d3808c803b 0x2262011c003034e) (w 0x8e27f8023045a 0x21d401180090b11 0x227c00a87d1003a 0x3c0200ec0030032)) (q (w 0xf5c0d14023802a 0x215c7a081111116 0x36410f813b2016 0x13fc4a486ff1ade) (w 0x74450802310ea 0x6444f80150fa2 0x188c2fe401d8006 0x1a9424e90ed08f2))))) (q (q (q (q (w 0x3fbc134834f0ce6 0x13fc2f5870b1ada 0x6444f802310ea 0x91c52e40258006) (w 0x1814293863d059e 0x1584004888b2072 0xb60018445052e 0x6fc09585e9076d)) (q (w 0x6ec2608a870fda 0xb442b82150222 0xa5c00a87d1113e 0x6400e80251132) (w 0x9b4450402d8006 0x21d40128899005a 0x6444f801d0046 0x29c0ea802a8033))) (q (q (w 0x1a0c16084a506b6 0xc1ba817b034e 0x6e402f8216803b 0xf5c011ca3f07ea) (w 0x228c247889b08de 0x24c003888d1da6 0xc1ba817b034e 0x543e9801d10b2)) (q (w 0x275c3e9401d8032 0x48a00ec01d002a 0xc1ba817b0e0e 0x3e43ea8173004b) (w 0x5ec1ba84bb1276 0xb600180070f96 0x48c07c898312c5 0x1f2c38385b70976)))) (q (q (q (w 0xb6001802d000e 0x1f3c0038cd30f95 0x12ec07c8015005a 0x272016c01d0032) (w 0x35bc0e4827508aa 0x19fc2f585b70b26 0x1f541bd80318df6 0x12ec00a80f9005a)) (q (w 0x29a016c01d0032 0xd6c090821f04e6 0x69c34182c1094a 0xfe001837502f6) (w 0x147481c83d713a1 0x21ca022c51d0366 0x9401f804501d2 0x12ec0168007002a))) (q (q (w 0xb44eb801d0032 0xf342b3888e808b 0x1c1c2db80250062 0x8a012c003000e) (w 0xdd449d889d08de 0x9422c81a702f6 0x216a011c00307ae 0x5ec1ba893b007e)) (q (w 0x5401189d70006 0x6400e802d008a 0x8e0bd81ee802b 0x1bec129884d08b2) (w 0x12ec00a88790cfe 0x6400e802d008a 0xc01140158006 0x223c72686fb13ae)))))) (q (q (q (q (q (w 0x740168045002a 0xe0a00ac019000e 0xc1d380df0aa6 0x761c285708033) (w 0x15fa011cb070029 0x1ac41dc81e90182 0x9600181a7002a 0x12016c32f00a9)) (q (w 0xcbc3e34031865e 0x35743e5403f805a 0xa2022c3a7007a 0x61c3cf81d900f2) (w 0x17fc0338351049a 0x9419685d30852 0x1f2c2ae83b903d2 0x1ac402287cf1aba))) (q (q (w 0xc00a87d5034e 0xa60168e0b007e 0x7041eb801d10f5 0x7605487050f96) (w 0xfc00e81950f9d 0x5401687d50052 0x464701401d9c16 0xb1407382ec8053)) (q (w 0x76084801c805b 0x15740f48025204d 0xdc0d380150d62 0xc016403f8006) (w 0x176c2758ad8805b 0x1d0c0a78978808b 0x324c19a804309be 0x14745df805d0a7e)))) (q (q (q (w 0x75406140478d2e 0xc5c1ad809f0616 0x14600180150f86 0x37f404a80210285) (w 0x12c40be83d707ea 0x9442a885108de 0x14161834f0032 0xc4c21782f10806)) (q (w 0x15840798925097a 0xc0d380150d62 0x110446c86ba800b 0x2a4c0e386611956) (w 0x22e41eb8adf0076 0x3fc3e5834f0186 0x2418b84a506b6 0x5400287c300a2))) (q (q (w 0x1bc07c40058006 0x6600a801d000a 0x8600e87c3097a 0xb94785837d0121) (w 0x3f2012c3d701e2 0x36c44538a5d06aa 0x1c1432d86610f9e 0x3cac0dc887b0b1e)) (q (w 0xf8407880250faa 0xc1eb809f0582 0xc00487cb0077 0x1f3c17187d480a3) (w 0xfcc7ca80251326 0x140425483c107c2 0x9600183d7006e 0x38435e84eb08c9))))) (q (q (q (q (w 0x1ee4358818d06ca 0x12542c781c3004a 0x110424886610926 0x2b7c54981c70a26) (w 0xf5c02880ff1172 0x6429c84bd0f96 0x542b080210012 0x16001801d000a)) (q (w 0x7400280631099 0x13ac48d8f0c8033 0x865f488db16b6 0xe9c01e80b110a1) (w 0x1e9a012c85b10aa 0xfc2e9817106a2 0x18c40508851019a 0x15842808773004a))) (q (q (w 0x82012c003034e 0x1ac44bf8b111752 0x158431886970fbe 0x138c1b64021802a) (w 0x2c441448be911b6 0x1f7c02286b112fe 0x540108855088a 0xf405088508043)) (q (w 0x94010885b074e 0x2cbc74040218a72 0x1afc3a6865d09d6 0x3342e98f130d76) (w 0x2c4414982890142 0x21543ef86b112fe 0x69c2b080250042 0x1400e8003002a)))) (q (q (q (w 0x6600289d70032 0x84c10b829103e9 0x8600181d5062e 0xc5c4bf80110261) (w 0x446c1ad40118006 0x644eb8003062e 0x8c4504005800a 0x7442b80f30996)) (q (w 0x6600180050fa2 0x5a40c082910291 0xf5c01083a71132 0xb4101834f10ce) (w 0xb040d38317094a 0x7442b80091116 0x160018019000a 0x10c1aa81d30179))) (q (q (w 0x313c58e84e509be 0x2634b8eff0a4a 0x1600c89d70009 0x100c1e48d570af9) (w 0xc00a86b10ac6 0xdc60d87b88033 0x1843e7801908de 0x1f0c07c8e0b0faa)) (q (w 0x69c05a84bf002a 0x1425d817b06ea 0xa84027401d8006 0x8e001820106d6) (w 0x4e41558a011835 0x21e401187f10a96 0x1c00a86b100c2 0xb400f84bb016a))))))) (q (q (q (q (q (q (w 0x5ec1ba8409034e 0x62012c003000a 0x44465f80251446 0x69c05a801d069e) (w 0xc002817b06ea 0x314401187de803b 0x8e669851d10aa 0xdc2378c1b0fbd)) (q (w 0x8c012801910aa 0x7c00e8851109a 0xb405a84090976 0x540d3817b06ea) (w 0x660018005000e 0x763e785c50f71 0x1c25f8eb50f95 0x62011c019000a))) (q (q (w 0x8e0118111148a 0x8e011807d0009 0x6601189d70031 0x543e580090fa9) (w 0xc6c24784bf000e 0x260018019000a 0x12940168021003d 0xc6c1608203034e)) (q (w 0x22010c003000a 0x642db802113ae 0xdd40104009800a 0x3fc7014021800a) (w 0x1f2c00e8037006a 0xc6c0048683000e 0x5400c8005097e 0x302c21b40098006)))) (q (q (q (w 0x275c00440158006 0x3e2004c0190042 0x8400284bb13ae 0x782002c0090032) (w 0xc17440099176 0x7600182ec8033 0xbba010c00305d5 0xc17840238006)) (q (w 0xde0018036804b 0x3ea01ec00301cd 0xc0cc403f8006 0x13e00182c0808b) (w 0x2422028c0030585 0xc1bc40558006 0x16e001896280b3 0xf2a02fc0030401))) (q (q (w 0xc1e640678006 0x1c600183e280db 0x87a03ac00307c9 0xc11140798006) (w 0x216001815c80fb 0x372043c0030831 0xc11740898006 0x23e0018426811b)) (q (w 0x10ba048c0030649 0xc1d440938006 0x25e001849a812b 0x94a04cc0030861) (w 0xc05f409b8006 0x28e00184f08143 0x1512053c0030a1d 0xc01a40a98006))))) (q (q (q (q (w 0x2ae00180c2806b 0x832057c0030625 0xc01540b18006 0x2d600180f28057) (w 0xc6a05bc0030631 0xc13e40bb8006 0x2fe001817a817b 0x692060c0030645)) (q (w 0xc18b40c38006 0x336001819e818f 0x3ba067c0030389 0xc04540d18006) (w 0x34e00181588117 0x3d206ac0030489 0xc0c940d78006 0x3660c480228007))) (q (q (w 0x1ea06dc05103e5 0x79203dc0ad08fa 0x11f405e40ad8a96 0x2a4048801e817b) (w 0xf401f801e8123 0xfc061801c807b 0xfc061802481bb 0xf2012c0a9003e)) (q (w 0x1f4201fc31103aa 0x22e2004c0c10012 0x28a054c1190a3a 0x34c03c81f300a2) (w 0x9c2051c41102de 0x444580a3067e 0x1400480a90a3a 0x5fc05880010fa2)))) (q (q (q (w 0x36c04640098162 0x28e208816f01a6 0x2676988bb0011 0x222a054c0010161) (w 0xafc03c809710e2 0x1f4442b80d5019e 0x2428e80b10152 0x92004c009008e)) (q (w 0x31c0e781d500f2 0x266128008804b 0x12fc1c88edb0f95 0x3b4c00480070a3a) (w 0xb341c28eda808f 0x2234069c04f0d06 0x1c28e888310b2 0x29b206ac005017e))) (q (q (w 0x116c3d382ab223a 0xd14427854118be 0xc5406a801b0d06 0x6e00280bf0a3a) (w 0x941eb8a1f0621 0x226c42a804f0d06 0x1c28e801b1112 0x6e0048047017e)) (q (w 0x2efa012cabd0599 0x1c434682a102ca 0x1ac405f866f011a 0x3560028037062a) (w 0x3bfc0218743029d 0x313c34b851d10a2 0x73c55e830c8087 0x36e28e808d0086)))))) (q (q (q (q (q (w 0x35406d804f0085 0x1f92021c0bf000e 0x1f9a06ac00518a2 0x1a0c06a8c51004a) (w 0x147402181a1009e 0x2152012c0bf000e 0x9443f888901a6 0x2405f80070a3a)) (q (w 0x2600280470036 0x19b403d82790599 0x2dc02780a719b6 0x2f404e401b8546) (w 0x317c6af87b30036 0x33c03c88810b0a 0x24aa00dc0050002 0x25c561813507b2))) (q (q (w 0xcc017801b1116 0x1c403c81b50072 0x13c05b80cf015e 0x1f4402a8e0b10ae) (w 0x147405880011132 0x6e61280050012 0x17419a83e10081 0x6c004851d0d2e)) (q (w 0x9603881b48037 0x260c02d80d30f85 0x147425f87c90f96 0x1400d80070012) (w 0x1f42004c00913ae 0x1ac42b401b83c2 0xce0e68898805f 0x220a004c9770011)))) (q (q (q (w 0xe600288810002 0xb62020c08f0079 0xfc04a40438012 0xd2c437403f809e) (w 0x10c43a8009000e 0x1fb2004c4bb0012 0xd3c1b28021006e 0x8c12881b48087)) (q (w 0x1401b816301ae 0x72023c0870cf6 0x242012c005004a 0x1c047830d015a) (w 0x15634180bb009e 0x9c39187330089 0x1160618166804f 0x2c1c00787730035))) (q (q (w 0x12f443640098012 0x143e48005065e 0x144278039018a 0x46470180f8801f) (w 0x16e00d802f097a 0x49c0008185005d 0x7741ed405b80b6 0x1402d8857113e)) (q (w 0x1765a087ec80b7 0x324c5ba89750441 0x3e464480090a3e 0x3c02d8559097a) (w 0x3e2007cd5d0f86 0x2cc007405b897a 0x7c0428a66801f 0x75404680ab00f7))))) (q (q (q (q (w 0x1f54343830d039e 0x13c06380dd013e 0x10cc01a40858012 0x21405a80af03fa) (w 0x24063804f01ba 0x16142af80a9010b 0xaa047c005001e 0x13c188803503aa)) (q (w 0x244518687018e 0x12411a85e68057 0xedc120841d0712 0xd3c5e4856b0762) (w 0x387c00e80210312 0xac07f812b0192 0xe42ac8c870002 0x13c063808f05e6))) (q (q (w 0xe940db4021801e 0xae34380c7009e 0x4201cc03d00f5 0xdc01e87f103aa) (w 0x13c05c801d0192 0xe2008c009018e 0x288c03a40398d0e 0x754188830d01fe)) (q (w 0x1a1c015808d0072 0x37401086b10022 0x31c02785850abe 0x46002808f001e) (w 0x874066816700b1 0x754188830d009a 0x13c06e808d0072 0x860158687018e)))) (q (q (q (w 0x157c00780111142 0x3e00280090b0a 0x30405c8ed70125 0x228a008c0090faa) (w 0x216c0088001018a 0xcbc02d40118012 0x322464289108057 0xaec29685291cf2)) (q (w 0x21a46dc88cf0cc6 0x40588119071e 0xac01cc0050f92 0x215404180a28057) (w 0x147c62f89750f4e 0x1f7c25e80f90182 0x3c01588510f86 0x186415586528093))) (q (q (w 0x215422d85d30822 0x185c2a186bf0f4e 0x213c1b284e91bfe 0x1f0c02d8059800a) (w 0x2c4024802b10a2 0xae008800f0002 0x141416840498212 0x130c0098b350a02)) (q (w 0x1864031884d0e0a 0xdc34280010822 0x1dc31d405b800a 0xd9c68d852d07da) (w 0x27542bc80650112 0x26dc789810b10a6 0xac3ef805b10aa 0xbc0078851109e)))))))) (q (q (q (q (q (q (w 0x1400480490022 0x4c545800a8057 0x104430c87050986 0x9c4fd400b800a) (w 0x21544db8e0f1e26 0xa045c4825f0016 0x25fc1b28c69109a 0x2144017802b00b2)) (q (w 0x440008049109e 0x1eb2005c005001e 0x4627084e71926 0x21d2013c00b0699) (w 0xae005802700ae 0x130c00989810cad 0x215c20886190e0a 0x21d4450800f1116))) (q (q (w 0x4e004800b004e 0x10c1d082070095 0x126424b80530046 0x5c406580870cf6) (w 0xec4466834f0f66 0x227c01580130222 0x140401b885703ba 0x14005802710ea)) (q (w 0x1740058857071e 0x9c43a81dd113e 0x2e002800b10ae 0x4e002855f0109) (w 0x7f4040804501a1 0x75c7608d9b013e 0x31c02780a90026 0x8444740138012)))) (q (q (q (w 0x9e00280090abe 0x2e4064834f0045 0xe1407f812b0762 0x13c0eb8ec11b36) (w 0x3c0098027018e 0xf2009c0090016 0x6400e8167009a 0x366c00984fd019a)) (q (w 0x3c01381d71d82 0x2400580c7009e 0x2040b380d08027 0x59a00ec0c703fa) (w 0xb400c801f009a 0x2a7400fc0c7009e 0x366c10e80cd003a 0x228444581d71d82))) (q (q (w 0x2c02780c70026 0x12fc005c009001e 0x1c01487ca801f 0x2c00787c70f86) (w 0x62007c00b0976 0xa940f9805116a6 0x1fc1088281053e 0x233451f87b70372)) (q (w 0x2e4016811107ae 0x2fc003885b111e 0x4e004800f0016 0x4c030832f060d) (w 0x21ba009c00b017e 0x4c25d884d0a06 0x3e005800f000e 0x374033801f0081))))) (q (q (q (q (w 0x13c05f80b9007e 0x24005800f0d06 0x2c003855f0042 0xd2005c005001e) (w 0x19fc01b8025153a 0x3e00580bb009e 0x4e00483eb10b5 0x2c00480af0891)) (q (w 0x4e00480b90026 0x400cc06f0161 0x215a00ec00b01f2 0x1f0a00fc4bf0062) (w 0x7e00f87c7065e 0x860058005008d 0x6200ec01d003d 0x6600580f902c2))) (q (q (w 0x2c200fc6fd00f9 0xa2c141801f020e 0x33c1a783b70762 0x782011c00b016e) (w 0x3e400c802300d2 0x5d402f87ec8033 0xb3429f888b09d2 0x220410e80b10a3e)) (q (w 0x12fc127801f01f2 0x13c05780b7019e 0x1a200fc0050d0e 0x1f4404d80b1001e) (w 0x7400c801f0f8e 0x275c005400f8026 0x21ca007c00f0027 0xca00cc00f065e)))) (q (q (q (w 0xb34444800700de 0x2d405b8071043a 0x1a1c027887f0f9e 0x24005889d10aa) (w 0x21cc00c89d7000a 0x1f0a007c00b001e 0x1f2a00cc4bd0072 0x1f0c3e880071a26)) (q (w 0x3c00c84bd0f92 0x1f5200cc0050016 0x7600480b9015e 0x2d8c07f849504f5) (w 0x2c1401d8eef0412 0x1f241f0855907ae 0x7e00280090016 0xa0414d899303ed))) (q (q (w 0x6e40ed81f3002e 0x19c435585131d7e 0x130c3b386f5001a 0x1724382804f0c32) (w 0x2fd400f400d8016 0x1f4404f800d0f96 0x26425d80b1097a 0x275c0078019003a)) (q (w 0x12f4435400d8016 0x36005800f001a 0x424426800300d5 0x442a140038016) (w 0x86c006400f88de 0xc51a88748023 0x21bc00787e68007 0x2142007c00b08b2)))))) (q (q (w 0x3c42680179d56 0xc003811f0142 0xe005800d0022 0x3fc0ba8e031115) (w 0x2dc067803500f2 0x3e4000801b016a 0x2c400e809b0d0e 0x60098003009e)) (w 0x1cc250021 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta4 : List (Nat × Nat) := [(0,1835132),(1,2031840),(2,229),(3,2040039),(4,127),(5,40),(6,112),(8,1835032),(9,25),(10,9187302793754049847304),(11,69519949751644095653421081),(13,136349643407384),(14,17047150616),(16,120958896832669),(23,136351656673334),(39,1499315),(42,9298280513922716106793),(54,140754200363191),(58,9298019301845458190484),(62,9445881522745175900343),(69,824242852837859369),(82,45943793376372016097198097),(88,16912449560),(91,12416639129),(93,16711622839),(108,103366039601189),(132,450585),(202,567522280109170729),(238,139103523577911),(408,1080992019110461481),(556,56628540153881),(591,1126035161940902037),(687,15436906723),(1188,140204712927420),(1327,2751668244)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : fits4 (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).1 delta4 = true := by rfl
set_option maxRecDepth 65536 in
private def bank4 : Store4 := carry4 6 s2739457 delta4
set_option maxRecDepth 65536 in
private def prog5 : Prog := (q (q (q (w 0x3e0058109002d 0x3c426845910dd 0x1d2007c00b000e 0x5402a86e5093e) (w 0x1a0c05d806d0e26 0x157c198800f009e 0x440398003000e 0xa5c31880010d62)) (q (w 0x6002800b001a 0x2c400281dd005d 0x1628080208007 0x2400581950005) (w 0xc25e87c28007 0xe0098001001a 0x252403e80b70035 0x12003c0b10dfe))) (q (q (w 0xd943cf87b902e2 0xedc25e80a5069e 0x1f42002c00b052e 0x7400380050116) (w 0x2c0018001001a 0x3241a780d8800b 0x1cc52f83b703f2 0x1402782970016)) (q (w 0xe005800d0006 0x184bb0001 0x0 0x0) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1.H2 := by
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
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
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
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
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
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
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
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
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
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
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
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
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
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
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
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h15 h16 h28 h32 h33 h36 h43 h44 h52 h53 h58 h59 h64 h79 h96 h106 h107 h108 h122 h188
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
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
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2739457 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3992,(R u1 Z3 1),(R u1 Z3 1)⟩,Z1020,(R u101 Z1890 101),Z2804⟩,⟨⟨Z181,Z4145,Z181,Z181⟩,Z1182,Z2052,(R u121 Z3027 121)⟩,⟨(R u15 Z513 15),(R (R Z1367 u59 59) u155 155),(R u106 Z2368 106),Z3295⟩,⟨(R u85 (R u65 Z862 65) 85),(R Z1548 u96 96),(R Z2592 u122 122),Z3756⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4017,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u21 Z1049 21),(R Z1931 u166 166),Z2841⟩,⟨⟨Z353,Z4166,Z353,Z353⟩,Z1215,(R u106 Z2152 106),(R Z3129 u53 53)⟩,⟨(R (R Z560 u79 79) u107 107),Z1430,Z2390,Z3322⟩,⟨Z921,(R u15 Z1573 15),Z2642,Z3899⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4045,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u21 Z1080 21),(R u37 Z1972 37),(R (R (R Z2885 u52 52) u64 64) u184 184)⟩,⟨(R u65 Z441 65),(R u121 Z1265 121),(R u108 Z2268 108),Z3188⟩,⟨Z650,(R u85 Z1481 85),(R (R (R (R Z2460 u16 16) u44 44) u64 64) u176 176),Z3505⟩,⟨Z945,Z1712,Z2695,Z3923⟩⟩,⟨⟨⟨Z146,Z4090,Z146,Z146⟩,(R u21 Z1133 21),(R u36 Z2018 36),(R u57 Z2926 57)⟩,⟨(R u106 Z489 106),Z1325,Z2333,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z721,(R u32 Z1514 32),Z2541,Z3639⟩,⟨Z983,(R u43 Z1785 43),Z2771,Z3948⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4002,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1028,(R u101 Z1895 101),Z2813⟩,⟨⟨(R Z192 u100 100),Z4150,(R Z192 u100 100),(R Z192 u100 100)⟩,(R u32 Z1191 32),(R Z2059 u100 100),(R u121 Z3040 121)⟩,⟨(R u15 Z518 15),Z1384,(R u106 Z2372 106),Z3302⟩,⟨Z883,(R u32 (R u15 Z1556 15) 32),Z2613,Z3816⟩⟩,⟨⟨⟨(R Z61 u130 130),Z4026,(R Z61 u130 130),(R Z61 u130 130)⟩,(R u85 Z1062 85),(R u101 Z1937 101),Z2851⟩,⟨Z400,Z1224,(R (R u106 Z2168 106) u122 122),(R u121 Z3143 121)⟩,⟨Z567,Z1440,(R u43 (R u15 Z2395 15) 43),Z3328⟩,⟨Z925,(R (R Z1603 u79 79) u96 96),Z2646,Z3905⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4049,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1103 85),(R u101 Z1986 101),Z2896⟩,⟨Z459,(R u121 Z1277 121),(R u37 Z2281 37),Z3204⟩,⟨(R (R Z670 u69 69) u79 79),(R u85 Z1490 85),(R u108 Z2472 108),Z3521⟩,⟨Z957,(R u106 Z1755 106),(R Z2699 u100 100),Z3932⟩⟩,⟨⟨⟨Z155,Z4100,Z155,Z155⟩,(R u21 Z1144 21),(R u36 Z2023 36),(R u121 Z2935 121)⟩,⟨Z496,(R Z1336 u122 122),Z2345,Z3246⟩,⟨(R (R (R u15 Z746 15) u16 16) u143 143),Z1518,(R (R (R Z2563 u52 52) u58 58) u178 178),Z3665⟩,⟨Z989,(R u36 Z1819 36),(R Z2778 u53 53),Z3956⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4008,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1036,(R u101 (R Z1904 u69 69) 101),Z2824⟩,⟨⟨Z288,Z4155,Z288,Z288⟩,(R u32 Z1196 32),Z2064,(R u108 Z3097 108)⟩,⟨(R u43 Z522 43),Z1391,Z2379,(R Z3313 u96 96)⟩,⟨Z898,(R u32 Z1560 32),(R (R (R Z2619 u52 52) u59 59) u179 179),Z3823⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4031,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1068 85),Z1957,Z2859⟩,⟨Z404,(R Z1232 u96 96),(R (R (R (R u43 Z2191 43) u44 44) u59 59) u171 171),Z3158⟩,⟨(R (R (R (R Z591 u16 16) u28 28) u44 44) u140 140),(R Z1445 u96 96),Z2411,Z3418⟩,⟨Z929,(R (R (R u32 (R (R Z1629 u16 16) u28 28) 32) u64 64) u160 160),Z2678,Z3914⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4058,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1108 85),(R u101 Z1996 101),Z2907⟩,⟨Z470,Z1296,(R u101 Z2304 101),(R Z3209 u122 122)⟩,⟨Z691,(R u32 Z1501 32),(R u108 Z2479 108),Z3545⟩,⟨Z968,Z1765,(R u101 (R u85 Z2746 85) 101),Z3937⟩⟩,⟨⟨⟨(R u36 Z160 36),Z4136,(R u36 Z160 36),(R u36 Z160 36)⟩,(R u85 Z1159 85),(R u36 Z2029 36),(R u121 Z2939 121)⟩,⟨(R u106 Z500 106),(R Z1340 u122 122),(R Z2352 u42 42),Z3259⟩,⟨Z818,Z1532,Z2571,Z3689⟩,⟨Z1001,(R (R (R (R u36 Z1839 36) u44 44) u52 52) u164 164),Z2793,Z3960⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4013,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1040,(R u37 Z1908 37),Z2837⟩,⟨⟨Z333,Z4162,Z333,Z333⟩,Z1201,(R u121 (R u106 Z2100 106) 121),(R u57 Z3111 57)⟩,⟨(R u43 (R u15 Z531 15) 43),Z1423,(R u15 Z2386 15),Z3317⟩,⟨Z904,(R u15 Z1565 15),Z2630,Z3866⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4037,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1076,(R u37 Z1961 37),Z2875⟩,⟨(R u1 Z414 1),(R u57 Z1245 57),(R (R (R u43 Z2196 43) u59 59) u171 171),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R u108 Z601 108),(R u21 Z1452 21),Z2435,Z3495⟩,⟨Z936,(R u101 (R u65 Z1692 65) 101),Z2686,Z3918⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4063,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1112 85),Z2009,Z2911⟩,⟨(R Z481 u42 42),(R (R (R Z1312 u28 28) u58 58) u154 154),(R u101 Z2322 101),Z3231⟩,⟨Z709,Z1510,(R u57 Z2490 57),Z3602⟩,⟨Z972,(R u43 (R u36 Z1774 36) 43),Z2766,Z3942⟩⟩,⟨⟨⟨Z173,Z4140,Z173,Z173⟩,(R u85 Z1169 85),Z2045,(R u121 Z2943 121)⟩,⟨(R u106 Z504 106),(R (R (R Z1363 u28 28) u59 59) u155 155),Z2359,Z3263⟩,⟨(R u21 (R u1 Z836 1) 21),Z1544,Z2586,Z3745⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),(R u37 Z1873 37),Z2797,Z3984⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3999,(R u1 Z9 1),(R u1 Z9 1)⟩,Z1022,(R u101 Z1891 101),Z2806⟩,⟨⟨Z184,Z4146,Z184,Z184⟩,(R u32 Z1187 32),Z2053,(R u121 Z3029 121)⟩,⟨Z515,Z1372,Z2369,Z3296⟩,⟨(R u85 (R u65 Z868 65) 85),(R Z1550 u96 96),(R Z2593 u122 122),Z3773⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4018,(R u1 Z43 1),(R u1 Z43 1)⟩,(R (R u21 (R Z1059 u5 5) 21) u53 53),(R u101 Z1932 101),Z2842⟩,⟨⟨(R (R Z378 u16 16) u136 136),Z4167,(R (R Z378 u16 16) u136 136),(R (R Z378 u16 16) u136 136)⟩,Z1218,(R u108 (R u106 Z2154 106) 108),(R u121 Z3132 121)⟩,⟨(R (R Z561 u79 79) u107 107),Z1434,(R u15 Z2391 15),Z3323⟩,⟨Z922,Z1592,Z2643,Z3900⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4046,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u21 Z1081 21),(R u37 Z1974 37),Z2886⟩,⟨(R u65 Z443 65),(R u121 Z1268 121),(R u108 (R (R Z2274 u100 100) u107 107) 108),Z3193⟩,⟨(R (R Z665 u69 69) u79 79),(R u85 Z1482 85),(R (R (R (R Z2461 u16 16) u44 44) u64 64) u176 176),Z3506⟩,⟨Z946,(R u36 Z1724 36),(R Z2696 u100 100),Z3924⟩⟩,⟨⟨⟨Z149,Z4094,Z149,Z149⟩,(R u21 Z1140 21),Z2019,(R u57 Z2927 57)⟩,⟨Z491,Z1326,Z2339,Z3239⟩,⟨Z723,(R u32 Z1515 32),Z2551,Z3641⟩,⟨Z984,Z1810,Z2773,Z3952⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4003,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1030,(R u101 Z1896 101),Z2814⟩,⟨⟨(R Z193 u100 100),Z4151,(R Z193 u100 100),(R Z193 u100 100)⟩,(R u32 Z1193 32),(R Z2060 u100 100),Z3052⟩,⟨(R u43 (R u15 Z519 15) 43),Z1388,(R u106 Z2373 106),Z3304⟩,⟨Z894,(R u32 Z1557 32),(R (R (R Z2615 u52 52) u59 59) u179 179),Z3817⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4027,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 Z1064 85),(R u101 Z1938 101),Z2852⟩,⟨Z401,Z1227,(R u43 Z2181 43),(R u121 Z3144 121)⟩,⟨(R (R (R (R Z588 u16 16) u28 28) u44 44) u140 140),(R Z1441 u96 96),(R u43 Z2399 43),Z3352⟩,⟨Z926,(R u32 Z1608 32),Z2674,Z3909⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4052,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u85 Z1104 85),(R u101 Z1987 101),Z2900⟩,⟨Z460,(R u121 Z1280 121),(R u37 Z2284 37),(R Z3205 u122 122)⟩,⟨Z671,(R u85 Z1493 85),(R u108 Z2474 108),Z3522⟩,⟨Z959,Z1757,(R u101 (R u85 Z2736 85) 101),Z3933⟩⟩,⟨⟨⟨(R u36 Z156 36),Z4102,(R u36 Z156 36),(R u36 Z156 36)⟩,(R u85 Z1156 85),(R u36 Z2024 36),(R u121 Z2936 121)⟩,⟨Z497,(R Z1337 u122 122),Z2349,Z3247⟩,⟨(R (R (R u15 Z748 15) u16 16) u143 143),Z1519,(R (R (R Z2565 u52 52) u58 58) u178 178),Z3666⟩,⟨Z990,(R u36 Z1822 36),Z2790,Z3957⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4009,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1037,Z1905,(R Z2829 u53 53)⟩,⟨⟨Z293,Z4157,Z293,Z293⟩,(R u32 Z1197 32),(R u57 (R u43 Z2076 43) 57),(R Z3100 u122 122)⟩,⟨(R u43 (R u15 Z525 15) 43),Z1392,Z2382,(R Z3314 u96 96)⟩,⟨Z899,(R u32 (R u15 Z1561 15) 32),Z2625,Z3824⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4032,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1069 85),Z1958,Z2862⟩,⟨Z405,Z1235,(R (R (R (R u43 Z2193 43) u44 44) u59 59) u171 171),Z3167⟩,⟨(R u108 Z595 108),(R Z1446 u96 96),Z2416,Z3488⟩,⟨Z930,(R (R (R u32 (R Z1630 u16 16) 32) u64 64) u160 160),Z2680,Z3915⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4060,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1109 85),(R u101 Z1997 101),Z2908⟩,⟨Z471,Z1305,(R u101 Z2307 101),(R Z3210 u122 122)⟩,⟨Z700,(R u32 Z1503 32),(R u108 Z2480 108),Z3546⟩,⟨Z969,(R u43 (R u36 Z1770 36) 43),Z2753,Z3938⟩⟩,⟨⟨⟨(R u36 Z161 36),Z4137,(R u36 Z161 36),(R u36 Z161 36)⟩,(R u85 Z1166 85),(R u36 Z2030 36),(R u121 Z2940 121)⟩,⟨(R u106 Z501 106),Z1341,(R Z2354 u42 42),Z3260⟩,⟨(R (R Z824 u79 79) u96 96),Z1533,Z2579,Z3694⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),(R (R (R (R u36 Z1842 36) u44 44) u52 52) u164 164),Z2794,Z3981⟩⟩⟩,⟨⟨⟨⟨Z35,Z4014,Z35,Z35⟩,Z1041,(R u37 Z1910 37),Z2838⟩,⟨⟨Z336,Z4163,Z336,Z336⟩,(R u32 Z1202 32),(R u121 Z2109 121),(R u57 Z3112 57)⟩,⟨(R u43 Z532 43),Z1424,(R u43 Z2387 43),Z3318⟩,⟨Z906,(R u15 Z1569 15),Z2636,Z3868⟩⟩,⟨⟨⟨Z88,Z4041,Z88,Z88⟩,(R u21 Z1077 21),(R u37 Z1969 37),(R (R (R Z2880 u52 52) u64 64) u184 184)⟩,⟨(R u1 Z415 1),(R u57 Z1248 57),(R u108 (R u106 Z2261 106) 108),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R u108 Z611 108),(R u21 Z1458 21),Z2437,Z3496⟩,⟨Z941,(R u101 (R u65 Z1698 65) 101),Z2688,Z3920⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4064,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1129,Z2011,(R u57 Z2923 57)⟩,⟨(R Z483 u42 42),(R (R (R Z1314 u28 28) u58 58) u154 154),Z2325,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨Z714,(R u32 Z1511 32),(R (R Z2511 u33 33) u53 53),Z3613⟩,⟨Z980,(R u36 Z1775 36),Z2767,Z3943⟩⟩,⟨⟨⟨Z175,Z4141,Z175,Z175⟩,(R u85 Z1170 85),Z2046,(R u121 Z2944 121)⟩,⟨(R u106 Z505 106),(R (R (R Z1364 u28 28) u59 59) u155 155),(R u106 Z2361 106),Z3291⟩,⟨(R u21 (R u1 Z842 1) 21),Z1545,(R Z2588 u122 122),Z3746⟩,⟨Z1016,(R u37 Z1875 37),Z2798,Z3985⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),Z4000,(R (R (R u1 Z18 1) u5 5) u33 33),(R (R (R u1 Z18 1) u5 5) u33 33)⟩,Z1024,(R u101 Z1892 101),Z2811⟩,⟨⟨(R Z189 u100 100),Z4147,(R Z189 u100 100),(R Z189 u100 100)⟩,Z1189,Z2057,(R u121 Z3036 121)⟩,⟨(R u43 Z516 43),Z1375,Z2370,Z3298⟩,⟨(R u85 (R u65 Z873 65) 85),Z1553,Z2594,Z3774⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4021,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 Z1060 85),(R u101 Z1934 101),Z2849⟩,⟨(R (R Z379 u16 16) u136 136),Z1220,(R u108 (R u106 Z2156 106) 108),(R u121 Z3137 121)⟩,⟨(R (R Z563 u79 79) u107 107),Z1435,(R u15 Z2392 15),Z3325⟩,⟨Z923,Z1597,Z2644,Z3901⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4047,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u21 Z1083 21),(R Z1983 u167 167),Z2887⟩,⟨(R u65 Z447 65),(R u121 Z1271 121),Z2276,Z3199⟩,⟨(R (R Z666 u69 69) u79 79),(R u85 Z1484 85),(R u108 Z2467 108),Z3517⟩,⟨Z954,(R u36 Z1728 36),(R Z2697 u100 100),Z3927⟩⟩,⟨⟨⟨(R u36 Z150 36),Z4096,(R u36 Z150 36),(R u36 Z150 36)⟩,(R u21 Z1141 21),Z2020,(R u57 Z2928 57)⟩,⟨(R u106 Z492 106),Z1328,Z2343,Z3241⟩,⟨(R u15 Z741 15),(R u32 Z1516 32),Z2560,Z3661⟩,⟨Z985,(R (R Z1813 u100 100) u107 107),(R Z2776 u53 53),Z3953⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4004,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1033,(R u101 Z1898 101),Z2815⟩,⟨⟨Z284,Z4152,Z284,Z284⟩,Z1194,(R Z2062 u100 100),(R u108 Z3084 108)⟩,⟨Z520,Z1389,(R u106 Z2374 106),Z3307⟩,⟨Z896,(R u32 Z1558 32),(R (R (R Z2616 u52 52) u59 59) u179 179),Z3820⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4029,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1065 85),(R u101 Z1939 101),Z2855⟩,⟨Z402,(R Z1229 u96 96),(R u43 Z2183 43),(R u121 Z3150 121)⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),(R Z1442 u96 96),(R u43 (R u15 Z2400 15) 43),Z3412⟩,⟨Z927,(R (R u32 (R (R Z1627 u16 16) u28 28) 32) u160 160),Z2675,Z3910⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4056,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1106 85),(R u101 Z1988 101),Z2903⟩,⟨Z462,Z1282,(R u37 Z2285 37),(R Z3206 u122 122)⟩,⟨Z688,Z1496,Z2476,Z3524⟩,⟨Z962,(R u106 Z1758 106),(R u101 (R u85 Z2742 85) 101),Z3935⟩⟩,⟨⟨⟨(R u36 Z157 36),Z4133,(R u36 Z157 36),(R u36 Z157 36)⟩,(R u85 Z1157 85),Z2025,(R u121 Z2937 121)⟩,⟨(R u106 Z498 106),(R Z1338 u122 122),(R Z2350 u42 42),Z3252⟩,⟨Z814,Z1520,(R (R Z2566 u58 58) u178 178),Z3668⟩,⟨Z992,(R u36 Z1825 36),Z2791,Z3958⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4010,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1038,(R u37 Z1906 37),(R Z2830 u53 53)⟩,⟨⟨(R Z298 u69 69),Z4159,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u32 Z1199 32),(R u57 (R u43 Z2080 43) 57),Z3105⟩,⟨(R u43 Z528 43),Z1393,(R u43 Z2383 43),(R Z3315 u96 96)⟩,⟨Z901,(R u32 Z1562 32),Z2626,Z3825⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4033,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1073 85),(R u37 Z1959 37),Z2863⟩,⟨Z406,(R u57 Z1239 57),(R (R (R (R u43 Z2194 43) u44 44) u59 59) u171 171),Z3168⟩,⟨(R u108 Z598 108),Z1447,(R (R Z2430 u79 79) u107 107),Z3489⟩,⟨Z932,(R (R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64) u160 160),Z2682,Z3916⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4061,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1110 85),(R u101 Z1998 101),Z2909⟩,⟨Z473,(R (R (R Z1310 u28 28) u58 58) u154 154),(R u101 Z2310 101),Z3211⟩,⟨Z705,(R u32 Z1504 32),Z2485,Z3551⟩,⟨Z970,(R u36 Z1771 36),Z2764,Z3939⟩⟩,⟨⟨⟨Z162,Z4138,Z162,Z162⟩,(R u85 Z1167 85),Z2031,(R u121 Z2941 121)⟩,⟨Z502,Z1352,(R Z2355 u42 42),Z3261⟩,⟨(R (R Z826 u79 79) u96 96),Z1536,Z2580,Z3742⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),(R (R (R (R u36 Z1843 36) u44 44) u52 52) u164 164),Z2795,Z3982⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4015,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u21 Z1044 21),(R u37 Z1911 37),Z2839⟩,⟨⟨(R (R Z350 u69 69) u79 79),Z4164,(R (R Z350 u69 69) u79 79),(R (R Z350 u69 69) u79 79)⟩,Z1205,(R u108 (R u106 Z2144 106) 108),(R u57 Z3117 57)⟩,⟨Z541,Z1428,(R u43 Z2388 43),Z3319⟩,⟨Z908,Z1571,Z2639,Z3870⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4042,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u21 Z1078 21),(R u37 Z1970 37),(R (R (R Z2881 u52 52) u64 64) u184 184)⟩,⟨(R u65 Z434 65),(R u57 Z1251 57),(R u108 (R u106 Z2262 106) 108),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨Z612,(R u85 Z1475 85),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3500⟩,⟨Z943,(R u101 (R u65 Z1703 65) 101),Z2691,Z3921⟩⟩,⟨⟨⟨Z139,Z4086,Z139,Z139⟩,(R u21 Z1130 21),(R u36 Z2016 36),(R u57 Z2924 57)⟩,⟨(R Z484 u42 42),Z1317,Z2329,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨Z719,(R u32 Z1512 32),(R u121 Z2516 121),Z3632⟩,⟨Z981,(R u43 Z1782 43),Z2768,Z3944⟩⟩,⟨⟨⟨Z178,Z4143,Z178,Z178⟩,(R u85 Z1171 85),Z2047,(R (R u121 Z2945 121) u122 122)⟩,⟨Z506,(R (R (R Z1365 u28 28) u59 59) u155 155),(R u106 Z2366 106),Z3292⟩,⟨(R u21 (R u1 Z847 1) 21),Z1546,(R Z2589 u122 122),Z3747⟩,⟨Z1017,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2802,Z3986⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4001,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1026,(R u101 Z1894 101),Z2812⟩,⟨⟨(R Z191 u100 100),Z4149,(R Z191 u100 100),(R Z191 u100 100)⟩,(R u32 Z1190 32),(R Z2058 u100 100),(R u121 Z3038 121)⟩,⟨(R u15 Z517 15),Z1378,Z2371,Z3301⟩,⟨(R u85 (R u65 Z875 65) 85),(R u32 Z1554 32),Z2610,Z3810⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4025,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1061 85),(R u101 Z1936 101),Z2850⟩,⟨Z388,Z1221,(R u108 (R u106 Z2158 106) 108),(R u121 Z3138 121)⟩,⟨Z565,Z1436,(R u43 Z2394 43),Z3327⟩,⟨Z924,(R (R Z1600 u79 79) u96 96),Z2645,Z3902⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4048,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u21 Z1085 21),(R u101 Z1985 101),Z2894⟩,⟨Z455,(R u121 Z1274 121),(R u37 Z2278 37),Z3200⟩,⟨(R (R Z668 u69 69) u79 79),(R u85 Z1488 85),(R u108 Z2468 108),Z3519⟩,⟨Z956,(R (R Z1737 u33 33) u42 42),(R Z2698 u100 100),Z3931⟩⟩,⟨⟨⟨(R u36 Z151 36),Z4098,(R u36 Z151 36),(R u36 Z151 36)⟩,(R u21 Z1142 21),(R u36 Z2022 36),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨(R u106 Z495 106),Z1331,Z2344,Z3242⟩,⟨(R u15 Z743 15),Z1517,(R (R (R Z2562 u52 52) u58 58) u178 178),Z3663⟩,⟨Z988,(R (R Z1815 u100 100) u107 107),(R Z2777 u53 53),Z3954⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4006,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1035,(R u101 Z1901 101),Z2823⟩,⟨⟨Z287,Z4153,Z287,Z287⟩,Z1195,(R Z2063 u100 100),(R u108 Z3095 108)⟩,⟨(R u43 Z521 43),Z1390,Z2375,(R Z3312 u96 96)⟩,⟨Z897,(R u32 (R u15 Z1559 15) 32),(R (R (R Z2618 u52 52) u59 59) u179 179),Z3821⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4030,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1066 85),(R u101 Z1941 101),Z2856⟩,⟨Z403,(R Z1230 u96 96),(R u43 Z2188 43),Z3155⟩,⟨(R (R (R (R Z590 u16 16) u28 28) u44 44) u140 140),(R Z1443 u96 96),(R u43 (R u15 Z2401 15) 43),Z3417⟩,⟨Z928,(R (R (R u32 (R Z1628 u28 28) 32) u64 64) u160 160),Z2677,Z3913⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4057,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1107 85),(R u101 Z1995 101),Z2906⟩,⟨Z465,Z1288,(R u37 Z2287 37),(R Z3207 u122 122)⟩,⟨Z690,Z1500,(R u108 Z2478 108),Z3525⟩,⟨Z967,(R Z1761 u100 100),(R u101 (R u85 Z2745 85) 101),Z3936⟩⟩,⟨⟨⟨(R u36 Z159 36),Z4134,(R u36 Z159 36),(R u36 Z159 36)⟩,(R u85 Z1158 85),(R u36 Z2028 36),(R u121 Z2938 121)⟩,⟨Z499,(R Z1339 u122 122),(R Z2351 u42 42),Z3258⟩,⟨Z816,Z1525,(R (R (R Z2567 u52 52) u58 58) u178 178),Z3670⟩,⟨Z995,(R u36 Z1831 36),Z2792,Z3959⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4012,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1039,(R u37 Z1907 37),(R Z2832 u53 53)⟩,⟨⟨Z332,Z4161,Z332,Z332⟩,(R u32 Z1200 32),(R u121 (R u106 Z2096 106) 121),(R u57 Z3106 57)⟩,⟨(R u43 (R u15 Z530 15) 43),Z1422,Z2385,(R Z3316 u96 96)⟩,⟨Z903,(R u32 (R u15 Z1563 15) 32),Z2627,Z3854⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4034,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 (R Z1075 u69 69) 85),(R u37 Z1960 37),Z2869⟩,⟨(R u1 Z408 1),(R u57 Z1242 57),(R (R (R (R u43 Z2195 43) u44 44) u59 59) u171 171),Z3178⟩,⟨(R u108 Z600 108),(R u21 Z1449 21),(R (R Z2434 u79 79) u107 107),Z3491⟩,⟨Z934,(R (R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64) u160 160),Z2684,Z3917⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4062,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1111 85),(R u101 Z2000 101),Z2910⟩,⟨Z476,(R (R (R Z1311 u28 28) u58 58) u154 154),(R u101 Z2316 101),Z3227⟩,⟨Z707,Z1507,Z2488,Z3557⟩,⟨Z971,(R u43 (R u36 Z1773 36) 43),Z2765,Z3941⟩⟩,⟨⟨⟨Z172,Z4139,Z172,Z172⟩,(R u85 Z1168 85),Z2035,(R u121 Z2942 121)⟩,⟨(R u106 Z503 106),Z1358,Z2358,Z3262⟩,⟨Z830,Z1543,Z2583,Z3743⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),(R (R (R (R u36 Z1844 36) u44 44) u52 52) u164 164),Z2796,Z3983⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4016,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u21 Z1046 21),(R u37 Z1913 37),Z2840⟩,⟨⟨(R (R Z352 u69 69) u79 79),Z4165,(R (R Z352 u69 69) u79 79),(R (R Z352 u69 69) u79 79)⟩,Z1214,(R u108 (R u106 Z2147 106) 108),(R u57 Z3118 57)⟩,⟨Z546,Z1429,(R u43 (R u15 Z2389 15) 43),Z3321⟩,⟨Z920,(R u15 Z1572 15),Z2641,Z3895⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4043,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u21 Z1079 21),(R u37 Z1971 37),(R (R (R Z2884 u52 52) u64 64) u184 184)⟩,⟨(R u65 Z440 65),Z1256,(R u108 (R u106 Z2265 106) 108),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R u15 Z622 15),(R u85 Z1478 85),(R (R (R (R Z2458 u16 16) u44 44) u64 64) u176 176),Z3501⟩,⟨Z944,(R u101 (R u65 Z1704 65) 101),(R Z2694 u100 100),Z3922⟩⟩,⟨⟨⟨Z141,Z4088,Z141,Z141⟩,(R u21 Z1131 21),(R u36 Z2017 36),(R u57 Z2925 57)⟩,⟨Z488,Z1320,Z2332,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨Z720,(R u32 Z1513 32),Z2537,Z3635⟩,⟨Z982,(R u43 Z1783 43),Z2770,Z3945⟩⟩,⟨⟨⟨Z179,Z4144,Z179,Z179⟩,Z1180,Z2051,(R u121 Z3026 121)⟩,⟨Z512,(R (R (R Z1366 u28 28) u59 59) u155 155),(R u106 Z2367 106),Z3293⟩,⟨(R u21 (R u1 Z849 1) 21),(R Z1547 u96 96),(R Z2591 u122 122),Z3749⟩,⟨Z1019,(R u101 Z1889 101),Z2803,Z3990⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  have checked4 : Good4 f bank4 := spliceBase (depth:=6) (n:=217) (p:=prog4) (a:=delta4) baseGood checked3 ready4
  exact refute (finish_target 6 217 checked4 prog5 ready5)
