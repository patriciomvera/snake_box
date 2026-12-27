import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s2588912 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 548899) (lf 57349) (lf 57349)) (lf 127004935774343) (lf 16040845519) (lf 2056419)) (node (node (lf 11342520455) (lf 126458065109076) (lf 11342520455) (lf 11342520455)) (lf 12819243183) (lf 999917328870719638) (lf 3416479)) (node (lf 10268876933) (lf 101716973658265) (lf 53332555735073) (lf 3350935)) (node (lf 14832607381) (lf 12027736546106338197510) (lf 13429734148749316948012) (lf 3211631))) (node (node (node (lf 873787397950718084) (lf 16107462768) (lf 873787397950718084) (lf 873787397950718084)) (lf 97318121824421) (lf 15101206733) (lf 2056315)) (node (node (lf 918828891648401540) (lf 131956428636256) (lf 918828891648401540) (lf 918828891648401540)) (lf 7583703085) (lf 9224371956933029675162) (lf 3326229)) (node (lf 5838659603) (lf 1548349) (lf 1153045214564843680) (lf 3162443)) (node (lf 1318945) (lf 114362498449544) (lf 7584211023) (lf 3219847))) (node (node (node (lf 13221666949) (lf 138549740404776) (lf 13221666949) (lf 13221666949)) (lf 1417379) (lf 5839151123) (lf 141304224768189)) (node (node (lf 7674638247921714299016) (lf 16913465468) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 1466419) (lf 123709890928845) (lf 3227943)) (node (lf 1261025489527685128) (lf 12819316910) (lf 13208364209916567371846) (lf 3473751)) (node (lf 319523) (lf 1925339) (lf 62129856946225) (lf 10939924496))) (node (node (node (lf 13355901063) (lf 15033172035) (lf 13355901063) (lf 13355901063)) (lf 11879686285) (lf 121510330785989) (lf 141304224751841)) (node (lf 29138736029715) (lf 1387141674136010772) (lf 6510338127) (lf 3178801)) (node (lf 1532059) (lf 1613893) (lf 197919140266024) (lf 3228003)) (node (lf 11342749829) (lf 15906480269) (lf 1153054011731837136) (lf 98966247473176)))) (node (node (node (node (lf 548871) (lf 14227767331) (lf 548871) (lf 548871)) (lf 1035923583015338118) (lf 62128917192783) (lf 1859763)) (node (node (lf 10268778629) (lf 16644735060) (lf 10268778629) (lf 10268778629)) (lf 11745419407) (lf 9076798001593970114710) (lf 3358983)) (node (lf 117108257235077) (lf 101716906541208) (lf 1585320401457250336) (lf 3473729)) (node (lf 990895282853200012) (lf 15503909063) (lf 16175177901) (lf 3408241))) (node (node (node (lf 4630585349) (lf 16912769148) (lf 4630585349) (lf 4630585349)) (lf 101716705222821) (lf 123709085556881) (lf 1007707)) (node (node (lf 11745239183) (lf 15772467302) (lf 11745239183) (lf 11745239183)) (lf 7583703057) (lf 68725718605909) (lf 3408153)) (node (lf 118207768879251) (lf 8389107765) (lf 1892579) (lf 3293515)) (node (lf 1319065) (lf 13960249480) (lf 7449731119) (lf 3441021))) (node (node (node (lf 1543577607) (lf 117659824472116) (lf 1543577607) (lf 1543577607)) (lf 1532079) (lf 14698602707) (lf 139104127525053)) (node (lf 1543675923) (lf 483379) (lf 15101305037) (lf 3424553)) (node (lf 101715631349909) (lf 21475328032) (lf 13208364209366475784230) (lf 3178845)) (node (lf 1368227) (lf 6241787981) (lf 62129454063665) (lf 13087408144))) (node (node (node (lf 13745036271623) (lf 876611) (lf 13745036271623) (lf 13745036271623)) (lf 15906218149) (lf 117112082825364) (lf 141304157569248)) (node (lf 46730922074117) (lf 101716973625493) (lf 123710025195735) (lf 3424565)) (node (lf 14698111123) (lf 13758931077) (lf 893035) (lf 3408231)) (node (lf 1368103) (lf 6376005711) (lf 1153054011597390000) (lf 117657945423896)))) (node (node (node (node (lf 1204357) (lf 15033172003) (lf 1204357) (lf 1204357)) (lf 57727112241189) (lf 62128917192721) (lf 16712130775)) (node (node (lf 11342585993) (lf 14362173526) (lf 11342585993) (lf 11342585993)) (lf 16040452239) (lf 104576584825608357357961242) (lf 3227913)) (node (lf 14295670933) (lf 4094124083) (lf 141302345490593) (lf 3178821)) (node (lf 10403111055) (lf 118211393151111) (lf 16980484301) (lf 3539313))) (node (node (node (lf 9463472261) (lf 116559507521576) (lf 9463472261) (lf 9463472261)) (lf 828759099802173604) (lf 16174948497) (lf 16846119099)) (node (node (lf 13892968591) (lf 16107044971) (lf 13892968591) (lf 13892968591)) (lf 132503030849681) (lf 68725718556749) (lf 3162395)) (node (lf 14429642899) (lf 12685107381) (lf 15168209060) (lf 3391829)) (node (lf 15100813465) (lf 745539) (lf 132507191861423) (lf 3383707))) (node (node (node (lf 4764917767) (lf 15772057652) (lf 4764917767) (lf 4764917767)) (lf 1417261) (lf 1744981) (lf 1139548160517701820)) (node (lf 12013707411) (lf 12550824083) (lf 16980353237) (lf 3162411)) (node (lf 828750302635278484) (lf 565315) (lf 1108016365720846502) (lf 3375457)) (node (lf 29140078370853) (lf 7315628109) (lf 13577312605488242360368) (lf 126453501706256))) (node (node (node (lf 22541666230281) (lf 16107044931) (lf 22541666230281) (lf 22541666230281)) (lf 8707709976289488437388) (lf 52232641372183) (lf 3195139)) (node (lf 10182981044251920580612) (lf 846776247694688404) (lf 15101321423) (lf 3359031)) (node (lf 12684845205) (lf 14295867589) (lf 1941739) (lf 3539303)) (node (lf 6912548903) (lf 7449862223) (lf 811091) (lf 15771828248)))) (node (node (node (node (lf 1335431) (lf 1925155) (lf 1335431) (lf 1335431)) (lf 10920940892388331929636) (lf 14027448465) (lf 140754200477880)) (node (node (lf 11611021453) (lf 138552827412566) (lf 11611021453) (lf 11611021453)) (lf 3288719377) (lf 14967070931) (lf 3178773)) (node (lf 47830433718291) (lf 12685107355) (lf 1153045214564942032) (lf 3162439)) (node (lf 999903581619568790) (lf 14027382981) (lf 1957999) (lf 3539315))) (node (node (node (lf 10000375941) (lf 11275165736) (lf 10000375941) (lf 10000375941)) (lf 828759099802157192) (lf 5839167571) (lf 1711436586065690684)) (node (node (lf 44533509398537) (lf 16912449643) (lf 44533509398537) (lf 44533509398537)) (lf 132503030800529) (lf 15101305051) (lf 3195173)) (node (lf 18143619768341) (lf 139100905971885) (lf 61029942616135) (lf 3539285)) (node (lf 15100813457) (lf 1695939) (lf 1080995317913600174) (lf 3506559))) (node (node (node (lf 11208302727) (lf 14227767363) (lf 11208302727) (lf 11208302727)) (lf 4094009381) (lf 1531274456545771540) (lf 25636585582)) (node (lf 12013756563) (lf 33538661720085) (lf 53332690034775) (lf 3309867)) (node (lf 155035032051730) (lf 1614019) (lf 9076870067985174806694) (lf 3490145)) (node (lf 99517413531813) (lf 14832738501) (lf 141303419363505) (lf 138548129792016))) (node (node (node (lf 92918464454791) (lf 16912449603) (lf 92918464454791) (lf 92918464454791)) (lf 3154436111) (lf 1540282755446259734) (lf 3293443)) (node (lf 117108257235091) (lf 20804157462) (lf 1843297) (lf 3506487)) (node (lf 10805747853) (lf 56630687948871) (lf 1941613) (lf 3309929)) (node (lf 6912532487) (lf 16040730831) (lf 2056439) (lf 11274616867))))) (node (node (node (node (node (lf 155653) (lf 1597475) (lf 155653) (lf 155653)) (lf 127005338427527) (lf 16040714383) (lf 2056403)) (node (node (lf 84122371432581) (lf 14227955796) (lf 84122371432581) (lf 84122371432581)) (lf 11879702671) (lf 1108007568553951382) (lf 3449251)) (node (lf 12147957909) (lf 136901614280873) (lf 1585320401457348688) (lf 3375425)) (node (lf 846764701211852940) (lf 14430101703) (lf 13429788191944845393964) (lf 3285391))) (node (node (node (lf 1089541) (lf 2031651) (lf 1089541) (lf 1089541)) (lf 101716168335525) (lf 16174948557) (lf 1024123)) (node (node (lf 1216014781417381894) (lf 16644833376) (lf 1216014781417381894) (lf 1216014781417381894)) (lf 3288670225) (lf 1810525) (lf 3277079)) (node (lf 5838659591) (lf 4094124085) (lf 1153045214430625952) (lf 3195211)) (node (lf 2214797329) (lf 114362498449544) (lf 7584210991) (lf 3375485))) (node (node (node (lf 13221798021) (lf 12080144436) (lf 13221798021) (lf 13221798021)) (lf 1532077) (lf 14430150867) (lf 141304224653533)) (node (lf 7674638256168252850316) (lf 434227) (lf 139103322218709) (lf 3309863)) (node (lf 1261025489527668744) (lf 4094042145) (lf 13208364209916567371814) (lf 3490135)) (node (lf 417827) (lf 1053962173398220994) (lf 62129856913457) (lf 92368640737296))) (node (node (node (lf 13356032135) (lf 15033983072) (lf 13356032135) (lf 13356032135)) (lf 15906250925) (lf 117112149942421) (lf 141304224686305)) (node (lf 46730922074131) (lf 101716973740197) (lf 6376087639) (lf 3211569)) (node (lf 1794203) (lf 1459208065340948484) (lf 1621357445551800360) (lf 3309923)) (node (lf 12148121765) (lf 8707854109071898083468) (lf 1153054011731837104) (lf 10201096216)))) (node (node (node (node (lf 548883) (lf 14228414548) (lf 548883) (lf 548883)) (lf 1384489) (lf 53331750412305) (lf 1728691)) (node (node (lf 11342520453) (lf 138552693194836) (lf 11342520453) (lf 11342520453)) (lf 16040452263) (lf 1794139) (lf 3383707)) (node (lf 117110136316053) (lf 136351858458792) (lf 1585320401323032608) (lf 3506497)) (node (lf 990895282450497676) (lf 14430036103) (lf 139104396091597) (lf 3441009))) (node (node (node (lf 2483200005) (lf 98967321215016) (lf 2483200005) (lf 2483200005)) (lf 97318121808009) (lf 132505178579089) (lf 1007675)) (node (node (lf 13892722831) (lf 131956831289446) (lf 13892722831) (lf 13892722831)) (lf 91882494582086001678942224) (lf 53332555767885) (lf 3424537)) (node (lf 10268893319) (lf 8389107757) (lf 15906414757) (lf 3342667)) (node (lf 1319057) (lf 647245) (lf 110620845065368920025317422) (lf 3506557))) (node (node (node (lf 2617319431) (lf 123157382692916) (lf 2617319431) (lf 2617319431)) (lf 1925295) (lf 14430134419) (lf 1153060609606910172)) (node (lf 82814444134824463330082835) (lf 417811) (lf 16980386013) (lf 3457321)) (node (lf 101715094446217) (lf 21475229728) (lf 127008828350631) (lf 3277149)) (node (lf 1466531) (lf 7315529805) (lf 13577312605488510992464) (lf 116557896908816))) (node (node (node (lf 22541666164743) (lf 1925187) (lf 22541666164743) (lf 22541666164743)) (lf 12684992653) (lf 990909030104334484) (lf 141303889133792)) (node (lf 46732801155093) (lf 846777897163571364) (lf 15101321435) (lf 3473717)) (node (lf 10805797013) (lf 1745093) (lf 909419) (lf 3424615)) (node (lf 3154452519) (lf 7449747535) (lf 1007715) (lf 123155503644696)))) (node (node (node (node (lf 1335429) (lf 15033720928) (lf 1335429) (lf 1335429)) (lf 26940786647049) (lf 12396716465226540220432) (lf 16577781975)) (node (node (lf 11342651529) (lf 15772336214) (lf 11342651529) (lf 11342651529)) (lf 1450033) (lf 14967087323) (lf 3244303)) (node (lf 117110136283269) (lf 8254890043) (lf 141302345474257) (lf 3260741)) (node (lf 14966546583) (lf 127007486173319) (lf 16980484269) (lf 3359091))) (node (node (node (lf 10000343173) (lf 117659019165736) (lf 10000343173) (lf 10000343173)) (lf 792726454291169416) (lf 132506252353681) (lf 1135045110511911098)) (node (node (lf 927837190414786694) (lf 16108052592) (lf 927837190414786694) (lf 927837190414786694)) (lf 97318390276241) (lf 12839492374438441861196) (lf 3195163)) (node (lf 14429642887) (lf 139100906021045) (lf 129757540286628) (lf 3424597)) (node (lf 15100813457) (lf 12175328519692063703106) (lf 131407143362735) (lf 3408255))) (node (node (node (lf 4765048839) (lf 131953475846196) (lf 4765048839) (lf 4765048839)) (lf 3288703013) (lf 51132995624981) (lf 1153060608667254972)) (node (lf 10403111059) (lf 837768498751226002) (lf 16980353229) (lf 3195179)) (node (lf 828746454143238280) (lf 581699) (lf 1071983720075411622) (lf 3408225)) (node (lf 29139809902597) (lf 14027432133) (lf 13577312604388730732592) (lf 9664552976))) (node (node (node (lf 9739988966106397196292) (lf 16107724912) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 1433647) (lf 1540282755446358086) (lf 3227907)) (node (lf 10182981059645083369476) (lf 846777897163456660) (lf 14967070935) (lf 3408183)) (node (lf 14832328853) (lf 13758931077) (lf 1958123) (lf 3178857)) (node (lf 56627600613383) (lf 6375989263) (lf 811059) (lf 131951596797976)))) (node (node (node (node (lf 1597575) (lf 1335403) (lf 1597575) (lf 1597575)) (lf 10920940888539839889416) (lf 132506252353743) (lf 140754200477880)) (node (node (lf 13758505101) (lf 126458870415456) (lf 13758505101) (lf 13758505101)) (lf 7583703087) (lf 16846151899) (lf 3227925)) (node (lf 1677910023) (lf 12819325083) (lf 1013431976714698912) (lf 3211591)) (node (lf 999903581619568782) (lf 13356277897) (lf 7584211047) (lf 3252619))) (node (node (node (lf 11074117765) (lf 15771959336) (lf 11074117765) (lf 11074117765)) (lf 385069) (lf 6107603027) (lf 1711436586065559612)) (node (node (lf 97317584773257) (lf 16913358972) (lf 97317584773257) (lf 97317584773257)) (lf 797232803100295312) (lf 139103053766869) (lf 3227941)) (node (lf 18143619768329) (lf 16980091061) (lf 57731273252903) (lf 3359063)) (node (lf 123705863905425) (lf 1794255) (lf 1076488969238724782) (lf 3539327))) (node (node (node (lf 13355786375) (lf 14228676692) (lf 13355786375) (lf 13355786375)) (lf 7315234853) (lf 1531270608053633044) (lf 25636585566)) (node (lf 14161240211) (lf 1387141674136125476) (lf 6510338139) (lf 3326251)) (node (lf 155037179535378) (lf 1630403) (lf 62129454243881) (lf 3514795)) (node (lf 11611218085) (lf 15906480325) (lf 141303419347153) (lf 10200834072))) (node (node (node (lf 9731907719) (lf 16913031292) (lf 9731907719) (lf 9731907719)) (lf 7449468967) (lf 12617996332616565440534) (lf 3318163)) (node (lf 12147925139) (lf 170427658059798) (lf 53332690051153) (lf 3522871)) (node (lf 12684894357) (lf 56630151012359) (lf 68727060930637) (lf 3342697)) (node (lf 88859811084653856798556166) (lf 14027448463) (lf 2023651) (lf 11275624488))))) (node (node (node (node (node (lf 548869) (lf 1335363) (lf 548869) (lf 548869)) (lf 783718705347707014) (lf 8781650092566125265038) (lf 2056371)) (node (node (lf 9731907717) (lf 15772319828) (lf 9731907717) (lf 9731907717)) (lf 16040468655) (lf 1108003719927611542) (lf 3514795)) (node (lf 14295441557) (lf 136901614280857) (lf 1585320401457348640) (lf 3408193)) (node (lf 990879889287708812) (lf 15503843527) (lf 16980517101) (lf 3342703))) (node (node (node (lf 1409359877) (lf 2031779) (lf 1409359877) (lf 1409359877)) (lf 101716705222823) (lf 14027432081) (lf 8389615707)) (node (node (lf 9731956871) (lf 138553498501216) (lf 9731956871) (lf 9731956871)) (lf 7583703081) (lf 53332555817045) (lf 3293463)) (node (lf 10256777027746147745798) (lf 8389107771) (lf 1859683) (lf 3244363)) (node (lf 6509830169) (lf 13289160840) (lf 7449927759) (lf 3391869))) (node (node (node (lf 7231862348606289805445) (lf 13087703092) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1925293) (lf 14698586323) (lf 141304224653501)) (node (lf 7674638256168252850312) (lf 3959857203) (lf 15101305045) (lf 3375401)) (node (lf 101715094462613) (lf 175925887369248) (lf 13208337187768711561254) (lf 3539287)) (node (lf 811043) (lf 1679437) (lf 62129856716849) (lf 98965710602256))) (node (node (node (lf 7305658333200028598407) (lf 15435874371) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 12684992677) (lf 120960574963908) (lf 141303956250849)) (node (lf 46732801122323) (lf 103915996995749) (lf 6376054863) (lf 3375413)) (node (lf 14698111123) (lf 14295867589) (lf 197919610052648) (lf 3342691)) (node (lf 12148056197) (lf 1695823) (lf 1085498367919390896) (lf 13087473688)))) (node (node (node (node (lf 9518817198302440767492) (lf 14362001443) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 26940786663461) (lf 62128917192781) (lf 1126035161941164210)) (node (node (lf 92919001391241) (lf 123159664394326) (lf 92919001391241) (lf 92919001391241)) (lf 12819226767) (lf 6376104027) (lf 3178761)) (node (lf 12147925125) (lf 136351858360472) (lf 141302345490653) (lf 3522881)) (node (lf 990895282853150860) (lf 15503777927) (lf 139104396091565) (lf 3457393))) (node (node (node (lf 4630683653) (lf 11274838056) (lf 4630683653) (lf 4630683653)) (lf 101716168319113) (lf 16175079633) (lf 16980599003)) (node (node (lf 11745222791) (lf 16644882534) (lf 11745222791) (lf 11745222791)) (lf 97318524493969) (lf 68725987057749) (lf 3490073)) (node (lf 14429659287) (lf 68723570810925) (lf 15839543492) (lf 3211601)) (node (lf 1843361) (lf 745549) (lf 132507192058063) (lf 3539325))) (node (node (node (lf 4764803079) (lf 126455917625396) (lf 4764803079) (lf 4764803079)) (lf 1925307) (lf 14698569875) (lf 1153060609606910140)) (node (lf 10134659219) (lf 12550840499) (lf 139103053717709) (lf 3506473)) (node (lf 6789122479188201341064) (lf 175925887369248) (lf 131407143297191) (lf 3211615)) (node (lf 1859747) (lf 6241755205) (lf 13577312605488510992432) (lf 117657408552976))) (node (node (node (lf 13745036271621) (lf 1597547) (lf 13745036271621) (lf 13745036271621)) (lf 15906349229) (lf 120960574849172) (lf 3162371)) (node (lf 46732801122309) (lf 846777897163571348) (lf 123710025162959) (lf 3506485)) (node (lf 12684894363) (lf 14295801989) (lf 876643) (lf 3457383)) (node (lf 56628003282983) (lf 6375989319) (lf 1007699) (lf 126454038577176)))) (node (node (node (node (lf 1597573) (lf 15435874339) (lf 1597573) (lf 1597573)) (lf 57727649128485) (lf 15101206735) (lf 141303956299961)) (node (node (lf 6198790635083801870468) (lf 131955757547606) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 3288719401) (lf 16846135515) (lf 3326223)) (node (lf 1237015) (lf 11585104750433446281242) (lf 141302345474209) (lf 3293509)) (node (lf 855771900466610318) (lf 127008023044231) (lf 15906480301) (lf 3391859))) (node (node (node (lf 11074084997) (lf 123156577386536) (lf 11074084997) (lf 11074084997)) (lf 828755251310133384) (lf 8855446076609906966672) (lf 2072701)) (node (node (lf 1187857) (lf 2031723) (lf 1187857) (lf 1187857)) (lf 132503030833321) (lf 123709890978005) (lf 3244315)) (node (lf 963853893275631750) (lf 16980091067) (lf 15839297700) (lf 3473749)) (node (lf 10805780625) (lf 1695949) (lf 1080995317913796814) (lf 3441023))) (node (node (node (lf 79187223900077411688054791) (lf 16644472884) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 4094042157) (lf 51132995510293) (lf 8255299679)) (node (lf 12013723795) (lf 1482805) (lf 9298167940976811344076) (lf 3244331)) (node (lf 828750302635278472) (lf 680003) (lf 1108012517094375590) (lf 3440993)) (node (lf 10773096719422698307588) (lf 14832771277) (lf 141303419363565) (lf 131951059927056))) (node (node (node (lf 9740061023700435124228) (lf 2031683) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 3288719399) (lf 1540282755446358038) (lf 3252619)) (node (lf 10268876947) (lf 3422871575) (lf 14967038159) (lf 3424567)) (node (lf 12684845197) (lf 14295801989) (lf 1925347) (lf 3211625)) (node (lf 3154436103) (lf 14027448519) (lf 679987) (lf 16644243480)))) (node (node (node (node (lf 1335443) (lf 1925283) (lf 1335443) (lf 1335443)) (lf 10920940892388331929608) (lf 123709085573265) (lf 16712122552)) (node (node (lf 13758472325) (lf 15033262176) (lf 13758472325) (lf 13758472325)) (lf 3288703017) (lf 14967070875) (lf 3277077)) (node (lf 47830433718279) (lf 12550824091) (lf 1153045214564941984) (lf 3227975)) (node (lf 999903581619536014) (lf 14027366537) (lf 62129856897103) (lf 3449251))) (node (node (node (lf 13221601413) (lf 131952670539816) (lf 13221601413) (lf 13221601413)) (lf 10994736881380318609442) (lf 5704933395) (lf 1711436585126035516)) (node (node (lf 6493974569610265067656) (lf 16644964464) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 1080961229026328744) (lf 14832853205) (lf 3309861)) (node (lf 1261025489527685140) (lf 16980091053) (lf 56631493189671) (lf 3408215)) (node (lf 1335331) (lf 1925327) (lf 1974385) (lf 83572547584016))) (node (node (node (lf 13355835527) (lf 14362001475) (lf 13355835527) (lf 13355835527)) (lf 7315365933) (lf 12544200348022960848916) (lf 25636487262)) (node (lf 7748434236364146507923) (lf 1387141674136125460) (lf 53332690001999) (lf 3359023)) (node (lf 155037179789339) (lf 1728707) (lf 197919610052710) (lf 3539297)) (node (lf 99517145063557) (lf 13758931085) (lf 141303419347121) (lf 10939990040))) (node (node (node (lf 92919001325703) (lf 117661971955796) (lf 92919001325703) (lf 92919001325703)) (lf 11142328842871013425166) (lf 122609976533143) (lf 3326211)) (node (lf 14295408787) (lf 20804059158) (lf 53332690051105) (lf 3391803)) (node (lf 14832607393) (lf 56630687883271) (lf 68727060930605) (lf 3178861)) (node (lf 96218610196615) (lf 14966972615) (lf 2023635) (lf 12080021539))))) (node (node (node (node (node (lf 155655) (lf 1597603) (lf 155655) (lf 155655)) (lf 1035923583082487970) (lf 1712209) (lf 1859795)) (node (node (lf 92919001325701) (lf 131955623329876) (lf 92919001325701) (lf 92919001325701)) (lf 12819226791) (lf 1108007568553853078) (lf 3547567)) (node (lf 99516071190661) (lf 136901614182553) (lf 12986944728738600452128) (lf 3440961)) (node (lf 990895282853200020) (lf 13893165191) (lf 16175177933) (lf 3375473))) (node (node (node (lf 2483101701) (lf 16912449571) (lf 2483101701) (lf 2483101701)) (lf 101716168335497) (lf 132506252353741) (lf 8389615675)) (node (node (lf 96216999387271) (lf 15435915366) (lf 96216999387271) (lf 96216999387271)) (lf 62125695639569) (lf 68725987057755) (lf 3375385)) (node (lf 10268893331) (lf 4094074925) (lf 13060772241828601151522) (lf 3260747)) (node (lf 6509830161) (lf 13960265864) (lf 7449927727) (lf 3416479))) (node (node (node (lf 1105927) (lf 116560312827956) (lf 1105927) (lf 1105927)) (lf 1433763) (lf 14295916691) (lf 141304224522429)) (node (lf 7674638256168252833928) (lf 3557187603) (lf 139103322218701) (lf 3408169)) (node (lf 101715094462601) (lf 21475328048) (lf 13208364209916567142438) (lf 3391835)) (node (lf 1351843) (lf 5436448837) (lf 62129722695761) (lf 9664225296))) (node (node (node (lf 1122313) (lf 15436636262) (lf 1122313) (lf 1122313)) (lf 11611185293) (lf 120960574963860) (lf 141304157634800)) (node (lf 29138736029701) (lf 103916265447589) (lf 12913153249393756520526) (lf 3391797)) (node (lf 14698373275) (lf 1679557) (lf 1925227) (lf 3359079)) (node (lf 6641602578041397330052) (lf 5436465223) (lf 1153054011731607728) (lf 116558433779736)))) (node (node (node (node (lf 1106053) (lf 14362632278) (lf 1106053) (lf 1106053)) (lf 22542605918217) (lf 53331750395921) (lf 16712130791)) (node (node (lf 10268844169) (lf 126458199326806) (lf 10268844169) (lf 10268844169)) (lf 16040583343) (lf 6376087635) (lf 3211529)) (node (lf 14295408773) (lf 1531963) (lf 141302345490641) (lf 3547567)) (node (lf 10805797015) (lf 127008023109831) (lf 132507057627309) (lf 3482023))) (node (node (node (lf 4630814725) (lf 13087604776) (lf 4630814725) (lf 4630814725)) (lf 101716705222793) (lf 15101206673) (lf 16980598971)) (node (node (lf 13892706439) (lf 138553901154406) (lf 13892706439) (lf 13892706439)) (lf 132503030849705) (lf 68725987057741) (lf 3522841)) (node (lf 118207768879239) (lf 11658900734477227950124) (lf 15839543460) (lf 3375445)) (node (lf 10805780625) (lf 647235) (lf 132507192058031) (lf 3359103))) (node (node (node (lf 2617434119) (lf 12080472116) (lf 2617434119) (lf 2617434119)) (lf 1053944579064430754) (lf 8043744303020015894674) (lf 1153060609606779068)) (node (lf 10403094675) (lf 12148170899) (lf 14832804045) (lf 3522857)) (node (lf 720660063086346376) (lf 1597507) (lf 1108016365720846534) (lf 3318163)) (node (lf 1351717) (lf 7315497029) (lf 13577312605488510795824) (lf 123154966773776))) (node (node (node (lf 22541666164741) (lf 1925315) (lf 22541666164741) (lf 22541666164741)) (lf 15906218125) (lf 1761367) (lf 3187075)) (node (lf 10182836929063844724740) (lf 828761849185206420) (lf 15101321431) (lf 3522869)) (node (lf 14832378011) (lf 1613957) (lf 1007723) (lf 3506535)) (node (lf 2751782919) (lf 7449731143) (lf 1007667) (lf 10201423896)))) (node (node (node (node (lf 1204359) (lf 15436374118) (lf 1204359) (lf 1204359)) (lf 10920688686960707141640) (lf 16174948559) (lf 17181909238)) (node (node (lf 9731940485) (lf 16644751446) (lf 9731940485) (lf 9731940485)) (lf 26941189333009) (lf 14832853147) (lf 3391763)) (node (lf 1677910035) (lf 12819341499) (lf 141302345375905) (lf 3342661)) (node (lf 999887088542466190) (lf 8486466157489704943750) (lf 9298240007368015970476) (lf 3506547))) (node (node (node (lf 13221568645) (lf 126455112319016) (lf 13221568645) (lf 13221568645)) (lf 828759099802173576) (lf 1728595) (lf 1711436586065690716)) (node (node (lf 18143082831881) (lf 2031851) (lf 18143082831881) (lf 18143082831881)) (lf 132503030833297) (lf 139103322218715) (lf 3178789)) (node (lf 1253401) (lf 12685058221) (lf 1892455) (lf 3490133)) (node (lf 15100813465) (lf 1679555) (lf 1080995317913796782) (lf 3473791))) (node (node (node (lf 10134560903) (lf 138550545711156) (lf 10134560903) (lf 10134560903)) (lf 7315267629) (lf 1531274456545771588) (lf 210014909087838)) (node (lf 14161207443) (lf 33538661834773) (lf 1826911) (lf 3260715)) (node (lf 828750302635262088) (lf 811075) (lf 1108016365720617126) (lf 3473761)) (node (lf 10773132750418740527108) (lf 15906513101) (lf 141303419363537) (lf 16644177936))) (node (node (node (lf 84122371432583) (lf 2031811) (lf 84122371432583) (lf 84122371432583)) (lf 7449485359) (lf 1540278906820018198) (lf 3260675)) (node (lf 99516071190675) (lf 20804157478) (lf 1008928926708973774) (lf 3473719)) (node (lf 14832607387) (lf 1630279) (lf 2056427) (lf 3228009)) (node (lf 6912598055) (lf 14966989007) (lf 1666398938913718322) (lf 138548666662936)))) (node (node (node (node (lf 1597587) (lf 16107044899) (lf 1597587) (lf 1597587)) (lf 10920940892388331913224) (lf 132505178595473) (lf 17181909176)) (node (node (lf 13758734477) (lf 15772418144) (lf 13758734477) (lf 13758734477)) (lf 26941055115281) (lf 14698569883) (lf 3293461)) (node (lf 5838675991) (lf 16845856923) (lf 9445746397716005126304) (lf 3342663)) (node (lf 999903581216882830) (lf 13960265924) (lf 62129856897071) (lf 3187075))) (node (node (node (lf 11074183301) (lf 16644374568) (lf 11074183301) (lf 11074183301)) (lf 1433773) (lf 6107619411) (lf 141304224768237)) (node (node (lf 7674566190327676371080) (lf 138554572243056) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 1080961229026328720) (lf 16980353243) (lf 3211559)) (node (lf 1261021641035644936) (lf 1135011022429913260) (lf 61029808136231) (lf 3424599)) (node (lf 303139) (lf 1794243) (lf 62129856946257) (lf 9663963152))) (node (node (node (lf 11208417415) (lf 14362894422) (lf 11208417415) (lf 11208417415)) (lf 11879686309) (lf 1531274456545656852) (lf 141304224751857)) (node (lf 1220629) (lf 1387137825643986964) (lf 6510338135) (lf 3457327)) (node (lf 1269907) (lf 1859779) (lf 1621357445551800360) (lf 3195235)) (node (lf 12148088997) (lf 15906611405) (lf 141303419117745) (lf 92369177608216))) (node (node (node (lf 10268778631) (lf 123159530176596) (lf 10268778631) (lf 10268778631)) (lf 11879702695) (lf 1108007568553951430) (lf 3350935)) (node (lf 117110136283283) (lf 170427658059798) (lf 53332689952801) (lf 3277117)) (node (lf 14832279693) (lf 12027664488512300269574) (lf 62129722466349) (lf 3309933)) (node (lf 127005338443943) (lf 16040714439) (lf 2023603) (lf 12080930868))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x230e1bc84dd08e5 0x1d52462c4d10ca1 0x232635588c78f3a 0x77608681dd05e5) (w 0x11d2465c6230cb5 0x99c0c148cd8872 0x17b422b48cf84ca 0x17b432d48d18c6e)) (q (w 0x674030840491a7 0x2356140828509e2 0x235e03f80890041 0xb721eec3dd0141) (w 0x236e16188d981d6 0x1bc246ec7b10e75 0x238635388df8f62 0x238e161813d05f2))) (q (q (w 0x1e9c3d248e581d6 0x18dc474c75311cf 0x1bc00648eb8a0a 0x7ac17b48ed80d6) (w 0x1adc36a81d5047a 0x19b4339866f0cea 0x47c09e48ef801a 0x23ce2cd865891e3)) (q (w 0x1a9a47ac5850c95 0x17bc17c48f791ba 0x1ed437c88f98cb6 0x1cfc3a186830d0a) (w 0x13c427583c291f7 0x23fe2fa847491fb 0x119c02080fd0041 0x180c233490188ca)))) (q (q (q (w 0x241616182f89207 0x1eba483c43908b1 0x242e3d189098f62 0x24360af80fb0305) (w 0x243e093812b0041 0x120624085fd090d 0x11a2243c4ed0706 0x244e089891186da)) (q (w 0x245644385851115 0x192a48bc3030c39 0x6c40aa49198bf2 0x247608584669237) (w 0x198448fc3070c3d 0x2154425882b10ae 0x248e3d8872e9243 0x1e9c38249258e76))) (q (q (w 0x24a63d08722924f 0x1ebc495c7b10ea1 0x17da497c509125b 0x20fa3c9c68b0f26) (w 0x1ba2498c301060a 0x1e3c3a049338f3a 0x237c37249358eda 0x24e63d38730926f)) (q (w 0x1614296493b8ea6 0x24fe495873a927b 0xe242aa494188e6 0x1d663ad87589287) (w 0x251e28489458e16 0xb7a4a4c9270dcd 0x12124a5c6810dce 0x1e74399494d8712))))) (q (q (q (q (w 0x25462778482929f 0x11924a9c5ed0cad 0xc1c42a495586ca 0x12024abc9311056) (w 0xc0c30f49598716 0x25763d8870292b7 0x552359c7a10d65 0x237c381495f8352)) (q (w 0x258e1a582f712c3 0xb824b2c1a90329 0xd161a287071266 0xbda4b3c5ff05d9) (w 0xd94236427984f2 0x25ae0d4819692d3 0xb7a4b6c42d0a45 0x1ec43c3496f8586))) (q (q (w 0x25c62c286528f0f 0x1e22352c67b0d49 0x1d3c39449738f4e 0x25d611e83b30db2) (w 0xbb24bbc6110c35 0xe2c0104979859e 0x8f433f86da92f7 0x25f6308861c8db7)) (q (w 0x11ca4bfc44308cd 0xcec327498191a6 0x26160d4814e9307 0x261e0818105108d) (w 0xf0a4c4c4d108cd 0xe9a4c5c4bd099e 0x1b9a4c6c3a507a6 0x21dc010498f8f4e)))) (q (q (q (w 0x162c3294877904a 0x1d6c376499189a6 0x265616f89938e6e 0x2666161899788b6) (w 0x11b24cdc38b0909 0x25743d7499d81fa 0x1cda4d0c34b133f 0x264c22d49a38eb6)) (q (w 0x269e1818618934b 0x8d24bdc35b12f5 0x12024d4c1c70392 0x1ec43b349ab89de) (w 0x26b6314865a8ecf 0x116a4d7c0cf0329 0x1b6411e49b18bea 0x26d626585229367))) (q (q (w 0x14723c3c7870f5d 0x132c4c149b7892e 0x124c1ec83c29373 0x26ee290852307fa) (w 0x59622681650941 0x11d24dec99f11e5 0x217c48749bf91a6 0x243a4e0c12d101e)) (q (w 0xd22487c85b1016 0xfc29849c392c2 0x1ea24e3c041138b 0x262c48049339266) (w 0x24ce499863a9203 0x133c1b2810f08d9 0x111422383c30042 0x133c4b449019202)))))) (q (q (q (q (q (w 0xea41ea846c92d3 0x111c1e188d706ca 0xdac23448d7888a 0x235e1ad88d71317) (w 0x235c08480f90041 0x26bc01048d786b6 0xa240a28149138e 0x7241838205050e)) (q (w 0x26be047814e8293 0x6840d387cd1382 0x22541528962938f 0x15e429749c98cbe) (w 0xb6c31e89cb839e 0x1c1434086e70f4a 0x226425683290692 0x2f24e6c2c31392))) (q (q (w 0x6841a649cf812e 0x242c31c49d18526 0xbdc46f87a293a7 0x14b24eac6230c76) (w 0x27661e989d787ae 0x276e3f38305108d 0xbda4eec7030691 0x249c3d249df9386)) (q (w 0x55a4f0c349124f 0x1e7438349e38202 0xf6c2cb49e58d92 0xff424e84f693cf) (w 0x235a4f4c19d032a 0x235e03181c9070a 0x18324f5c36b0a61 0x13344aa46318c62)))) (q (q (q (w 0xecc494878093db 0x1d0c4c047818b56 0x1be434186850f6a 0x260626f82f70dea) (w 0x1cfa4f7c1cf0a5d 0x27ce3da89f18f3a 0x17d432d89f588e6 0x260626f89810bde)) (q (w 0x1ed437ac79d0de9 0x27e632d82f713ef 0x1b544fdc79b0ce5 0xd8429649fd801a) (w 0x14c4134859693ff 0x9a411c4a018a5a 0x93a501c59704c6 0x1e7436443398672))) (q (q (w 0xcce1998338940b 0xecc00689fb0e49 0x27ee2bc86388673 0x18ea503c15f033d) (w 0x24ac37848e991d2 0x282616182da9257 0x14b2505c4df08e5 0x58c2504a0d8af2)) (q (w 0x58c25f84a0941f 0x284e2c8852c9423 0xbda50ac5910a5d 0xcf41274a178586) (w 0x286e0c68a19866a 0x196a50ec1df0a5d 0xc6c1a04a1f925a 0x19f218dc19d032e))))) (q (q (q (q (w 0x17744f3467d8cfe 0x14bc11c853104c6 0x140a33fc30303be 0x27fc22b49e78eb2) (w 0x288e3ad87429443 0x1c441b14a258df2 0xecc39087118cde 0x25e607d8978944f)) (q (w 0x2602514c1dd0042 0x1fa4515c1e906ee 0x1ed44654a2d8712 0x11cc39fc73f0d06) (w 0x18b43064a2f8872 0x126627b84991463 0x185a519ca0d0c6d 0x188c31d4a358c1e))) (q (q (w 0x28e60e782de946f 0xd2251dc7a30c75 0x141251ec505128a 0x1ea431b49419282) (w 0x28fe22c87330d06 0x18ea520c43908e5 0x25241a44a4393c2 0x2122523c2dd148b)) (q (w 0x23a42824a498712 0x292e152834a91d3 0x293613f82250409 0xbea527c9270c71) (w 0x15f431c4a25944a 0x294e2e0863894a3 0x1422357c6870d5d 0x253c3d44a558822)))) (q (q (q (w 0x15e41b0863708be 0x116252bc52f0a62 0x1ea439b863b0bda 0x1ba437686830d0a) (w 0x1cde339800c8dd3 0x73c52b4a598cea 0x1a0c399845894b7 0x18ec16e87a90bea)) (q (w 0x73c29a4a5d8dd2 0x282a530c57914bf 0x298e21c8459124a 0x6944c08a4b1065) (w 0x299e2f782fa94cb 0x29a6075832914b9 0x18dc20385790bc9 0x1d4c3d48a6b8a16))) (q (q (w 0x1cc439986810d06 0x1e8c5354733895a 0x18da535c4ad0ea2 0xa4c1a54a6d879e) (w 0x29ae3818a6b14df 0x1c84337877d0b01 0x37c22f4a718766 0x142c46386c894e7)) (q (w 0x1b3e34386ce918f 0xbdc37dc6870df5 0x774167802094eb 0x7fc1274a7785da) (w 0x25be075896e94f3 0x8f2343c6870ddd 0x15e431b46ef93fa 0x17bc37482dc93fb))))))) (q (q (q (q (q (q (w 0x29a419480eb0dd3 0x8f253dc82b14d3 0x17cc17b4a7d8daa 0x1c9639283b294ff) (w 0x2a0619b8331049d 0x18f253bc30314ee 0x17b431d4a83924e 0x1a0439887a508ae)) (q (w 0x1e363c7878c950b 0x181417847578eae 0x1e9c3544a879306 0x3ac16f4a898dce) (w 0x36606c82d29517 0xbdc546c5ef0cb5 0x2a3e34586f10f5e 0x2a460d285090ea2))) (q (q (w 0xd2a549c0970319 0x164c2974a958e0e 0x285c4708142952f 0x23840a04a9981d6) (w 0x24e43544a9b85fa 0x19bc336800c953b 0x28a61818a288cdf 0x2a7e340873108b1)) (q (w 0x1d0c34286f905f9 0xddc550c11f08ee 0x2264516843903d2 0x1e3c3654aa38712) (w 0x34388866c8d97 0x23c447b84768cdb 0x694388c439023e 0x11da552c0eb06ee)))) (q (q (q (w 0x137c5174aa7944a 0x116454e813c945f 0xd842f78a329553 0x1e8c37c845705f6) (w 0x1d0c34586850e5e 0x10e408f84770e76 0xddc256854b03d2 0x6fc0e18a8a8d0b)) (q (w 0x2aae2568a689467 0x237c5354aad945a 0x29ae27c866905ee 0x2124557c60f122d) (w 0xe245518685155a 0x1c145254ab1945a 0x1cc43998681112a 0x12b42f785f508b2))) (q (q (w 0x6945354733834a 0x20cc13f87330c46 0x7a40e48ab1040a 0x28d4342854d00c6) (w 0x153651683891546 0x1cce0e48a770409 0x2882525c36108ad 0x18f431d85790bda)) (q (w 0x292a510c7a50e62 0xf2c1d98a0d0876 0x18da506c89110ba 0x142c1f98a0d14ce) (w 0x1bc43aa80550a0a 0x1aac34586830d12 0x3408d81410d4e 0x19ec339872911da))))) (q (q (q (q (w 0x8f436a86d90cea 0x1e94510832b064a 0x203442e84ad0e62 0x50202ac1a51122) (w 0x23b400683f38236 0x8f436a86750ce6 0x1c141a4832b064a 0x69402a86810d52)) (q (w 0x1ccc13981ff1066 0x153406f80e301d2 0x22444498aad1092 0xd6c342885d101a) (w 0x152c03181e906ee 0x1565518389145a 0x25bc33a80270e6d 0x1a2c11e86e50daa))) (q (q (w 0x46c19183270536 0x277c4b186f1022e 0xb0c17b8a9911ca 0x19ce3ce86aa8a9b) (w 0x19ee09e86758e0e 0x2034448854d1129 0x197c0f48aa510ba 0x2604424454d834a)) (q (w 0x2502342c1e906ee 0x73c10b468989be 0x1f3417880710d57 0x6740cf81ab02d6) (w 0x1bc436482fd022a 0xb0434586830932 0xa1c3818707070a 0x299415289c90512)))) (q (q (q (w 0xcec5148833040a 0x15343428a2b112a 0xddc1ad865f034a 0x7a40e484f90c1e) (w 0xe2402a854b00c6 0x7245264055945a 0x126621c8a0a82d7 0x15630780550c2d)) (q (w 0x21f22a6c95d0e75 0x7a41bb89810712 0x1a161b3852c8d07 0x1a2e06f84a308cd) (w 0x14c2364c4070751 0x17d423b46d586ea 0x1cce3118a428db3 0x187202ac0550d05))) (q (q (w 0x39c0a146838c1e 0x1d5626b84828e6f 0x2402476c15f030d 0x240603181c906b6) (w 0x1e9416e85ef0c75 0xd22340c6810dce 0x1e7c35846e78e0a 0x1874111852e8d63)) (q (w 0x24041258571040a 0x152c03181c90c1e 0x14ba02ac055070a 0xdd423642218442) (w 0x24061b584648f4b 0x3724a0c4df1065 0x2514285495d82be 0xc144c08a48928b)))))) (q (q (q (q (q (w 0x187402a837703d2 0x1ec436249c98c1e 0x20ca378c6f1141b 0x273443e4a219302) (w 0x273a514c1a11302 0x69c4e387cd0112 0x7a443e89cd0292 0xe244e4854b06b6)) (q (w 0x92c0b588d70512 0x18c0e48307040a 0x183c02a86170c3a 0x271e0b181868293) (w 0x288451489810291 0x92c46b854b06ee 0xc1c03181c9040a 0xe2430786170c3a))) (q (q (w 0x1560f480551392 0x52604781af02a9 0xb6a2a5c1a902a1 0xc1c30e48d7948a) (w 0x273622184829393 0xc7e18f831d0c19 0x24a61d989290e99 0x55a4e7c319067d)) (q (w 0x28a61838a218126 0x1872515c2a30699 0x7941774a2d860a 0x291649b82dc9487) (w 0x29261a5896105f9 0x1872525c4ef0a35 0xb54526c60f0612 0x299e1ed852e94cb)))) (q (q (q (w 0x19ec1a64a6b8a62 0x2a660d48a2894ef 0x2a8e23b85f10a81 0x195a552c0a90189) (w 0x1e1c2e84aad8b36 0x2ac63ce87b48f0f 0x2ace30786650c31 0x2ad630785290aa9)) (q (w 0x11fa55bc4ed08fd 0x1cea55cc44909d2 0x249422c473b941a 0xffc2dc4925919a) (w 0x2aee133818c941b 0x2af62d285a712e9 0x154255fc5f10a89 0x1e743c54ac18a52))) (q (q (w 0x19623c5c76b0b9a 0x151c3b5879d0f6a 0x2b0e2cd862303e2 0x5523c5c78b0a85) (w 0xd41774ac580b2 0x1512563c10702ae 0x1d0c2f9875b0ede 0x1dbe2f585408e87)) (q (w 0x1d0e23b8743154d 0x2b2626384210a45 0x1eba558cab10ed5 0x214447e47af9246) (w 0x1e3c3b648fd908a 0x13a425c851c8edb 0x2b2e04489e29247 0x2b360aa803302a1))))) (q (q (q (q (w 0xbca567c6650c3d 0x2afc23b4ad18206 0x2b4e21685e6957f 0x153a56ac4cb0c9d) (w 0x16143264ad78b32 0x221c2cd888095b3 0x2b7602d855495b7 0xbaa56fc10b08d1)) (q (w 0x18241774ae18c12 0x19f633e800c95c7 0x312572c42f0189 0x267c32e4ae7814a) (w 0x17344b9873095d3 0xe341d3473188b2 0xa9415187d492e7 0x1c36387870c95d7))) (q (q (w 0x22fa387c0ab0809 0xe9a576c7d9054e 0x2ac432e4aef885a 0x1dae3ce876a95e3) (w 0x1a123cec4c308cd 0x135c28e46858b0e 0x2b5e1bb8ad695e7 0x153a57ac3f50751)) (q (w 0x10e44924af78a52 0x2be601b8468924b 0x2bee2fe810902ae 0x2bca4e9c9d31195) (w 0x188c32c4afd8946 0x2c062bd8a2695ff 0x2c0e32586010a65 0x81a1eec03d07b9)))) (q (q (q (w 0x72c16942078392 0x18ce2bb863285a7 0x16d22ddc5730b75 0xd6c1cb45b58ae6) (w 0x16de2b985b6872f 0x812227c35d089d 0x72410442058392 0x16e62b985b88413)) (q (w 0x79a2cbc5710b2d 0x184430b41e7838e 0x36618e80d8960b 0x160a18ec5731419) (w 0x15a42c045838ad2 0x7ee0e081fa8b03 0xdfa1b1c35106c5 0xd4c1c0437f86a6))) (q (q (w 0x16ae2b585aa8703 0x752293c56d0a4d 0x6fc0eb41d5837e 0x26ee1ac89ba83af) (w 0x2c02501c5711405 0x15ac55e4a0d8ad2 0xa0e14188d4957b 0x23ba46ac55b1585)) (q (w 0x19e400648ef837e 0x19c6338800c8cf3 0x32a006c6770019 0x1b4411e40cb8d2e) (w 0x1a5e369823c8cef 0x9f211ec6d70479 0x1b7c13e46d18dba 0xc5637e831484fb)))))))) (q (q (q (q (q (q (q (w 0xeca369c7210765 0x1c9c1d946d78e46 0x1b7e39483b28dbb 0x12421d9c72b0765) (w 0x1d8429344918e8e 0x1c863b285268dfb 0x149a391c75f0a4d 0x1e542fb45278ec6)) (q (w 0x1ca63cc85f68e4f 0x1b422fbc7970bed 0x1e9c06546d18f62 0xc563d383148197) (w 0x1c9a248c7a70921 0x1e3c13e47278f4e 0x1ab63ad86ac84fb 0x19da38cc79f0e31))) (q (q (w 0x1e7c36946778f3e 0x1ae63d086b88da7 0x1a5a338c7a10ce1 0x1e8436b46978f42) (w 0x1c8e3d087228daf 0x1a6a348c79b0d21 0x1e6c35d469b8f36 0x1b063cd86c08d77)) (q (w 0x1dda38ec79b0e39 0x1e6c37e472b8f36 0x1c4e3c187128dfb 0x8f2006c7830019) (w 0x1e0c36e423d8f06 0x1a7e3a7869e8dbb 0x19e238ac74f0e29 0x1d3c36f46798e9e)))) (q (q (q (w 0x1a5638086948dbf 0x82350c7010d41 0xee4010470190de 0xd761ae80208773) (w 0x821acc3590041 0x21b401047479006 0xd3e1a780208e9f 0x821adc35b0041)) (q (w 0xedc010435f86be 0xefe1df8020876f 0x823adc82f0041 0x21ec010475f90b6) (w 0x1d8e43980208ec3 0x823b2c85f0041 0x1f94010477790ce 0x1e3e43180208f07))) (q (q (w 0x823cac8450041 0x7c1e140218f92 0x1e5e40383c2803f 0xf0a00ac0150785) (w 0x20743cb401b8036 0x1c0640e87008787 0x1d1a06cc1cb01b1 0x206c3a741bd837a)) (q (w 0xd3e402834e8e8f 0x1c821afc1cd06bd 0x7142934721838a 0x1c8e0e287228a4f) (w 0x1d6a37ec1c50df9 0x202c3af474f8ff6 0x1d7e41487608eb7 0x1d923b0c8210ec5))))) (q (q (q (q (w 0x205c3bb4763901e 0x1dde3ee87828ecb 0x1e523c1c8130f1d 0x1f04010478f8ffe) (w 0x1e561a88a0c8043 0x5400d801f10ed 0xdbc1d44797916e 0x1c123cdc42d0f33)) (q (w 0x1bec17c479f8d02 0xbba3d3c7bb0f43 0x21323d8c1df059e 0x23323e0c8530b36) (w 0xb0417c47c991f6 0x200e01f82ea8fcb 0xce621e843b0671 0x50c21dca9d08bd))) (q (q (w 0x24e44d882dc887b 0x1ba452e4807931e 0x7b40f986ee8dd3 0x1bbe08b8a5883e7) (w 0xeca417c4db1359 0x1d6a422c409081a 0x180c242485b81f6 0x128c310864e90bf)) (q (w 0xd32431c5030cb6 0x6fc10c4867854a 0x1124508486d8382 0x372437c62d09e6) (w 0x57c167844b0262 0x1f94178487381f6 0x160a43dc0df0272 0x14124d8c6df0efe)))) (q (q (q (w 0x136c4178a0d925a 0xb2c17c4a11894a 0x1412561c11714bb 0x1162580c4a509b6) (w 0x1d4449c890911a6 0x1bfa469c5050ea6 0x1a72197c32f047a 0x7c42a246ff801a)) (q (w 0x3fc089834e960f 0x2c2e1c383a09613 0x1e5a586c11108cd 0xbda587c4f509e6) (w 0x7bc17d4b118bde 0x25c04280c69627 0x2b9e03d8ae6962b 0x21400a8419018d))) (q (q (w 0x10342854b17812e 0x1bbe08d86ee9633 0x23e258dc13312b1 0x1d4437d88f99212) (w 0x12b42854b1d8eba 0x15bc31c88b8963f 0x37c2334b218ad2 0x2c962b786369647)) (q (w 0x12024cdc1331335 0x189c31d4b2789ea 0x2c5457388769653 0x4c409988769657) (w 0x2cbe13b8658965b 0x2cc61aa835108ad 0x2cba599c30d05e5 0x11fa588c2751622)))))) (q (q (q (q (q (w 0xbf259ac6130712 0x15a45924b3784ea 0x95612a863c964b 0x3ca594c3251651) (w 0x3a40a146ff8dfe 0xfc42a04b3980de 0x15ac32b4b3b87da 0x18ac32d4b3d8ade)) (q (w 0x2d061c4854e967f 0x195a5a1c4310745 0x2d16270850907d6 0xbc25a3c04306b1) (w 0x1ac1f94b4981be 0x95612b825487e7 0x12025a3c1c7168d 0x19625a5c37709ae))) (q (q (w 0x7c1ad4b4d8c56 0x16ae3c285aa969f 0xd223c2c8c90281 0xa744d94b51864a) (w 0x6c3b14b53852a 0x2d56449801f002a 0x872595c1ab1655 0x25d24f2c34b13ca)) (q (w 0x1c1c1a44b57967e 0x19d40a14b598ce6 0x2d76484865c96b7 0x1e5a574cae90695) (w 0x19425afc4d3097e 0x2c3c2404b618c5e 0x237c47c4b63965a 0x2d96316879691f3)))) (q (q (q (w 0xe9a59ac4431669 0x108c3cb4b678712 0x25c0614b69882e 0x2dae4c887968187) (w 0x232a5b6c62f0c99 0x2d6c1a54a0d941a 0x2dbe00d8b4696b7 0xd225b8c6fb0ee1)) (q (w 0x136c36f4a4f949e 0x238417e4b7389c2 0x138426d872491c3 0x2d765ae875096eb) (w 0x19725bbc7bb0cb9 0x2dee4848b798b32 0x264632f833b1321 0x14125bec4a30a09))) (q (q (w 0x103c2854b7f895a 0x122430385549703 0xe0c1c58b4e9707 0x7c00d8760969f) (w 0x237c17c4b859166 0xd6a5c4c703170f 0x21142e84b8b81fe 0x2e3e2218912971b)) (q (w 0x10945c8c3690751 0x15f4541834c9727 0xe242404a838656 0xe0c27a847e972b) (w 0x2e6603d83a6972f 0xf0a5cdc419074d 0xd7c1ad81cb1462 0x153c1458204973b))))) (q (q (q (q (w 0x19cc54a4b9f8aaa 0x45458e8508952b 0x2e4e0428b929743 0x1ec5d1c431074d) (w 0xe9c4c68434974b 0x2e9c1fb83a6974f 0xe9c01b839e974f 0x23e4381834a9753)) (q (w 0x2eb646f82fc9757 0x27925d7c0ff08d1 0xc8431e4bb183e2 0x141449d84589767) (w 0x200e40182ec9277 0x2141b484250741 0x188c4de834a976b 0x2ede225835c937b))) (q (q (w 0x24b6282892d0cad 0x195a3f2c6fb0fc9 0xddc1d34bb98c46 0x2ef62fe84669777) (w 0x2d225dfc3f90b71 0x2d261a4813d0642 0x14225e0cb3110b1 0x14c1bf4b3b9676)) (q (w 0xd8c38a877e9787 0x19c11947158b02 0x2f160fb82f68eff 0x2cec1f583e70a81) (w 0x7a4149823687d7 0x2f1e19486389677 0x2b7e2fe836b15bd 0x14825e4c5850ca1)))) (q (q (q (w 0x2f362788bcb882a 0x6640cb828d0165 0x2f3e1dd84eb0167 0x55a5e8c7270f65) (w 0x5fc05f4bd3811e 0x2f561fe839682ff 0x2f5e044810702ad 0x2f66093812b0e9d)) (q (w 0x11b25edc44f0c19 0x1e342e84bdd8986 0x2b7602c8adc97bf 0x17a25f0c5870a69) (w 0x17b423a4be38b0e 0x141449f847497cb 0x2f9e0418156927f 0xd725f4c05b0e9d))) (q (q (w 0x4ac0aa4beb80fe 0x2fbe03b81af17db 0x1d3a5f8c59b0cb9 0x135c58d4bf3824e) (w 0x54402b815697eb 0x2fe6571853097ef 0x25d25fdc5fb0a61 0x196c1f785a30c56)) (q (w 0x237448484730cba 0x16240f1852e97fb 0x3d4080874e97ff 0x153c02a85509803) (w 0x3016294852e9807 0x1d3a603c5290a59 0xdac2364c0981f6 0x44c07f874e9817))))))) (q (q (q (q (q (q (w 0x303e5588542981b 0x141230cc65f0c31 0x14a46014a1f943e 0x246430c4c118c1e) (w 0x24d42a249198b0a 0x304e2218464926b 0x2a8a521c10d1485 0x17a2551c8dd0ece)) (q (w 0x237423b4c15885a 0x30260868c08982f 0x129c26c843f127d 0xcac12a834c887f) (w 0x3066216852084ab 0x123e246848f08b1 0x70460dc1c305ed 0x307e08f8476983b))) (q (q (w 0xb72610c5290c19 0x1042334c238586 0x10ec09e4c2588ca 0x278e04389e28877) (w 0x2cc2613c12d0905 0x69409e4b31895a 0x305e60b87029853 0x23ea615c8fb08f5)) (q (w 0x307c08f8c2d89be 0x1472617c35306aa 0x294c32c4c318362 0x1ecc3d18a53868e) (w 0xca439387930e0a 0x188c1ab83550586 0x30d62cc8c109867 0xd4c60f4c378cba)))) (q (q (q (w 0x19846184c3986aa 0x30f64c982dc9877 0xbcc16781e5069d 0x41c1a74c3f85da) (w 0x310e21685189883 0x11aa622c10f0f49 0x43c1a74c4786d6 0x6cc28d4c49819e)) (q (w 0x188c3c989dc9897 0xd5c1aa851b0342 0x286a4eec3290586 0x21ac40280970152) (w 0x31360f282f09437 0x52627c3850a9d 0x2f406380ab0856 0x21c43e38083012e))) (q (q (w 0xa4c43582a50546 0x1e4c51d4c518352 0xd5c1aa82c30652 0x314e203851a9477) (w 0x2d0262ac4150a35 0x315e2948b418c26 0xd3a62cc15f069d 0x106c62dc01f002a)) (q (w 0x317e1b783a098bb 0x1212630c089029d 0x14a45cf4c638c26 0x319e13481e698cb) (w 0x2532634c09302a5 0xd4c583494d8c26 0x109c62e4c6b86ae 0x31060678c4098bb))))) (q (q (q (q (w 0x1d12636c3890749 0xb0c5c347a18f42 0x30a44218b878d4e 0xdd423480df1612) (w 0x5427a8483022a 0x18442218c25099a 0xd3c4358c2f10ba 0x31241ba8bdc98df)) (q (w 0x13443d24c71869e 0x4546154c738212 0x1f8a63ac35506a6 0x31c44308c6f18e6) (w 0x4346264c6f869e 0x752638c33b189b 0x3ac4b7843d041e 0x29f435186bb024a))) (q (q (w 0x18ac1938b11047a 0xd241a58a1705f2 0x1bec34389090f26 0x115c39c872f0e1a) (w 0x20041aa83530d12 0x2c004800510d2 0x16161835706a2 0x4b442e84df18e9)) (q (w 0x1f1c0808083029e 0x6840d281a70fc6 0x166388843000a 0x1e4a004c3051005) (w 0x2e1ab83550c42 0x83c14982331059 0x19c50b834b03d2 0x1c3437d86af0286)))) (q (q (q (w 0x116c4cc8739039e 0xd441aa81a501d6 0x634018814e887b 0xd3c0d480318202) (w 0x1972315c43d0fc6 0x1ee41a585090b8a 0x2374511870d0ea2 0x1aee24c84df0e8a)) (q (w 0x1aec42e812d0c55 0x21c421e87e306a6 0x1f1a315c8750cbe 0x6840d3818d012e) (w 0xc1c4bb885c9007 0x314439e882d0932 0x2c381834b0e4e 0x200c315864f0c42))) (q (q (w 0x58c1ab835506a6 0x10f43f181010586 0x3182005c34f10ea 0xd22315c101025a) (w 0x18ac42e84990a9a 0x216421e87e306a6 0x23e408a814e8a9b 0x2f414983470e06)) (q (w 0x13f43e380831436 0x5d40b6854d034e 0x1f8c080800b0642 0x128c6388843087a) (w 0x31bc42c834f000a 0x52002c16310ea 0x2e29184f107ae 0x236a0b6c6611876)))))) (q (q (q (q (q (w 0xd441aa80eb134a 0xf4c01a8b0282eb 0x13c40c98015029e 0x1f8c61d816d0a46) (w 0xcec0b8884302ea 0x21ac19081ad0996 0x2c28e416d8cc2 0x21ac2658653035a)) (q (w 0x14430816d0cc2 0x21d40b18c6f10b2 0x19844dc4005869e 0x1a245cb885c8017) (w 0x5b60d2835506a6 0x5c63f18305187d 0x128c269801502da 0x43419d886b1306))) (q (q (w 0x30fa0b6c00b10c2 0xb8c2974175821a 0xcec304864302ea 0x17fc302860b02da) (w 0x6340c7848282db 0x14c400a803d09ea 0x21740ba82e30b22 0x434304886b185e)) (q (w 0x17fc305800b10c2 0x181419d816d0ca2 0x36419d810d02e2 0xd3c43a8163000a) (w 0x5b6582885c800b 0x12120b8c41d0a41 0x184424141758706 0x15360d789ae831f)))) (q (q (q (w 0x2b52315c30505d9 0x57c00246898cc2 0x119c1ec8468800b 0x23e63118a3a9007) (w 0x6a40ab83051086 0x312400288790112 0x1e924bbc875069e 0xd3c62489770946)) (q (w 0xd3c62489108f4b 0x128c364850a92ef 0x504033836d08da 0x1d1446e86af0ea2) (w 0x110c42e811f183e 0xd541a981a512ee 0x1e943f1834f1892 0xd22364c15f10c2))) (q (q (w 0x25de19487a59712 0x31644d2c3211899 0x18ec16082c31086 0xd5c1aa86230f26) (w 0x268c3d5872f10f2 0x21e44308b31095a 0x37c4c24a1b90b2 0x30ee151834a95ab)) (q (w 0x1b2600286c91435 0x277450dc86b18b9 0x30cc51d88710946 0x188c1828843187f) (w 0x30fe3118c3e9893 0x156c0db8a291059 0x3104438860f10ca 0x187c4218665145a))))) (q (q (q (q (w 0x313643c8c49187e 0x31463118bd11195 0xb0c1ab835509ae 0xc144218c4918b3) (w 0x6dc0bb851c9893 0x5de30d85ff0c56 0x166c4798ab10a81 0x219230dc35706a6)) (q (w 0x21c4558c61b0d06 0x210c62081770cca 0x31246268623187e 0x21d400288790d92) (w 0x188c558417782c6 0x64c0aa4ab190f2 0x21942ad882d0126 0x2ac430f85110d06))) (q (q (w 0x58c43a86c91892 0x5de002887902ee 0x31240bb8acf10e1 0x21d400288790d92) (w 0xb0c393417782c6 0x1db43db88ca8a23 0x312662c88429883 0x3104635882d0606)) (q (w 0x3106332861f09ae 0x19946208a3510c9 0x14840b785189883 0x286c620816f8cca) (w 0x21642518a569883 0x25c36a887b031a 0x57c1a781e5021a 0xc840d081a30f8e)))) (q (q (q (w 0x1c3437d83470696 0x11bc09a47c78c46 0x57c3a6819d09ce 0xcac19281a10d2e) (w 0x20041d783470696 0x1443c83b110d2 0x4d60bb86c909f2 0xbf408f838910b9)) (q (w 0xa1c09a870311be 0x15440f482050512 0x196c32c85990b46 0x14a45cf87c70f76) (w 0xc0c307882d054a 0x30fc30d884310ca 0x1f8c62088711562 0x188c0b186c902ee))) (q (q (w 0x4d643a800510f2 0x21740cec11f08f5 0x232c3da89f109de 0xebe43c835506a6) (w 0x1f8c364813509ae 0x217209ac00502ee 0x187430883b19872 0x232c3da89f10e9b)) (q (w 0x14a43e3480189ae 0x1f1e152855b10ca 0x210c3dd8303105a 0x200426b8c591196) (w 0xd541a9819c9003 0x21a6277885c833b 0x199439f819d02d9 0x200626b880110e2))))))))) (q (q (q (q (q (q (q (q (w 0xd5c1aa82c30bed 0x286c0b745f78c46 0x21ec3e3887090f7 0x1d144008303105a) (w 0x17de51185f71086 0x183c43888f310c9 0x17dc30f861d0cca 0x17de51187b90c46)) (q (w 0xec23e3c4c108d9 0x183c2948b9f0712 0x20b4438855b10ca 0x17dc400830310f6) (w 0x58c0028879026a 0x21d436481770fc6 0x21e409a85f70e9a 0x5dc3f18163000a))) (q (q (w 0x210a1d8c8750d92 0x4d440083b1187e 0x1443c887502c6 0x160bb87e30d92) (w 0x4d623f80610905 0x1874183843d0fc5 0x2c1433088610c22 0x1844221813482ef)) (q (w 0x10f619488da8763 0x31222fbc55b0c35 0x2dfa30dc611145a 0x1b260d28a8f0ea2) (w 0x1d3626b84ef10c2 0x7c43a6861b0fc5 0x2164221899a8c37 0x210a30dc6110c36)))) (q (q (q (w 0x184462c874d922e 0x186e58d861b105a 0x1502400c2b90465 0x197c438859b15e2) (w 0xd5c1a9861710f7 0xdac04083a49563 0xc240bb88590716 0x4dc42186110c3a)) (q (w 0x21c42ad882c987f 0x187432f83031883 0x21ea624c6110c2e 0x2ac243dc35706a6) (w 0x135c3088c3f1892 0x21ec1838c409563 0x1f8c30b861d0cbe 0x135c30d88791562))) (q (q (w 0x186e30880051636 0x153c10184010b71 0x112400d4ab18aaa 0x2634242848107ee) (w 0x16402f8611074e 0x31060998488987f 0x312630886650c2d 0x1552626c5850a5d)) (q (w 0x21941ca8529187e 0x1844002886b0c36 0x14c42ca81e68c37 0x288c3dc8c368b2b) (w 0xd4c61bca0b09be 0x2efc1d34c5d86aa 0x2b742a7820318c3 0x183c1c68529156a))))) (q (q (q (q (w 0x3174430866518d7 0x31be0d6851c98bb 0x21740028c5d1469 0xb9c2974c5d8c36) (w 0x185c2fc800a98e3 0x1e742fe86168017 0x18742fd867e8f3b 0x17dc41680810606)) (q (w 0x21c43118c331086 0x21ac330866510f2 0x5bc26b8c2a98e7 0x2b3c18287e3023e) (w 0x20b42fb8871085a 0x188c1aa835312b6 0x128c21689dc82df 0x31646198a3b10e2))) (q (q (w 0x5be311816f1086 0x15242f78a750ee1 0xd5c1a9859b0bee 0x26ec1d449dd83e2) (w 0x30ae03f81b1074e 0xbe437c8a231871 0x30ac62cc7e3023e 0xb0c002886b085a)) (q (w 0xc1c62c4c2b9086 0x30ac43889dd105a 0x187c00588430586 0x2184639816f10f2) (w 0x186c42e8c5d10ca 0x7c44c04005800a 0x1f8c183882d02df 0x30ae1a9861f185e)))) (q (q (q (w 0x3174432861b10ba 0x137c4654c59800a 0x21e450589f318e7 0x31d61aa83530cbe) (w 0x27cc63bc4df17e1 0xd4c63a88711416 0xa4c57449f386aa 0x7a40aa82370342)) (q (w 0x1dac23d8549022a 0x166c63b87b513e2 0xc1c1ab835506a6 0x37c16e447b89be) (w 0x144f98c5898eb 0x186c42e8c5d10ca 0x186e08a8984800b 0x26224f9c44313d9))) (q (q (w 0x31762218c59820a 0x193a63cc4170751 0x13d458d4c7b8c06 0x16002887498fb) (w 0x256263fc07f029d 0x2c6a4acc12f09de 0x13146054c8189de 0x3216095814c9907)) (q (w 0x146a4dbc49d136d 0x10b428f4c878842 0x286e00d8a1a9913 0x316a645c1b10a45) (w 0x16145b64c5b8036 0x106c4358a1a96db 0x316e4358c5a9437 0x165a3cdc0890f35)))))) (q (q (q (q (q (w 0x12dc2504c8d84de 0x3246223898a991f 0x146a649c5290a61 0x13142334c9589e2) (w 0x30f661e845a992f 0x13c464cc4eb18b5 0x32761b5839e9937 0x192a62fc08918bd)) (q (w 0xf4c1eb84650c06 0x32860d8851a993f 0xe7c308807f072d 0xc143418a2d0752) (w 0x21c2651c3b506ce 0x198433288791866 0x328c4218c8b194b 0x13045e04c8b8992))) (q (q (w 0x6b42914bc18946 0x67439e89391782 0x135c4348c8b0fc6 0x67433083ae833b) (w 0x67664587e309ae 0x146a1d7c32b14a1 0x29462648869835a 0x24120cec875033a)) (q (w 0x1f8c4218bc1823e 0x7c441683070606 0x2174432859b0a92 0xd5c1a986110c1e) (w 0x1c9c37d87691917 0xd5c1aa86230e52 0x6b42904ca38586 0x165a653c19d1936)))) (q (q (q (w 0x14bc1758ca984da 0x77c30e85fb0bfe 0x21c42fb882d0606 0x31922fbc8790c46) (w 0x18741818c6b070a 0x210c2fb88650c1e 0x329c3308665194a 0x146a632c875033a)) (q (w 0x11340d6860d092a 0x31ac1b7834f059e 0x14a45008c6518b6 0x21943078c9b10d6) (w 0x199465288430bee 0x21d46538661033a 0x319625c84a0833b 0x2e7a64dc4490269))) (q (q (w 0x21945008c6b0732 0x21ac216887113ba 0x18d4105819d10ea 0x329e20a8c5a98d7) (w 0x31ac300860718c9 0x31ae0ce8ca7000a 0x142fc85fd18c9 0x31ae0ce8ca718d6)) (q (w 0x185a655c4b7194d 0x31ac43c8cad8cc2 0x12846534caf90ea 0x17e42fe8cab000a) (w 0x6746358879195e 0x329e3078c2098d7 0x31ac64cc3f71931 0x32943a64c6b833a))))) (q (q (q (q (w 0x31ac41688750c2e 0x128425b88788e9b 0x187c4218c5b1946 0x674002895b082a) (w 0x17f42fc8c6b105a 0x286a635c8750e9a 0x14635887118ca 0x1d342fe85f9033a)) (q (w 0x32942fb8842800b 0x219400286610cca 0x326443a874d0c1e 0x160ce8421033a) (w 0x1bec3b68c8b0c3d 0x185c61c87450e82 0x67448f87e2833b 0x183c4ee8864833b))) (q (q (w 0x6760ce882d0c2e 0x5b22fbc2a50ba1 0x24c23d416d833a 0x219443d855b105a) (w 0x30bc3f184df0c1e 0x1443085bd0cd2 0x1e342e7419d82da 0x277461b886488f7)) (q (w 0xd4c30e8307105a 0x218461787e306aa 0xb6a0cec19d000a 0x18d433447418652) (w 0x1d360b685bd000a 0x286e55a8c3f173d 0x184443583030a52 0x2dda617c85d0712)))) (q (q (q (w 0x14242e28b778df6 0x45458e8bab05f2 0x110c59a894d09ae 0xc24161817710b2) (w 0x4dc0d28c2f1086 0x184430e800510c2 0x1d3443c819d10ba 0x30de225894c966b)) (q (w 0x286e1c486111435 0x1f8c4e48c3f8a52 0x2174308886b166a 0x17242844b35833a) (w 0x454574887b163a 0x166c23f848509ae 0x21844e487e3034a 0x5dc42c8443000a))) (q (q (w 0x184430e83031086 0x2cd443289dd105a 0x21743a6887902da 0x12ec480416d833a) (w 0x110c0b6838318b6 0x210c0bb885913e6 0x2774416861d0606 0x21743088b3510ca)) (q (w 0x5b63a68879033a 0x19720bbc10302a1 0x8b41d2419d925e 0x262c4cd8b088e9b) (w 0x26941a7487b8886 0x2c6c3c988730582 0x2cc426b87330e5e 0x21ec42c86c9095a))))))) (q (q (q (q (q (q (w 0x21e431181a503e2 0x30bc32f882d10ca 0x187430b87e30606 0x21841ab8355145a) (w 0x11bc0b68871000a 0x12b451d487b8c22 0x185c32f88790c46 0x5b4438800510c2)) (q (w 0x24be43d88430c22 0x128c3438c7512fd 0x188c19488f90e52 0x2164582865f10f2) (w 0x21ec42182c3125e 0x5b4438835706aa 0xd5426f8c5090f7 0xb0c002886106ae))) (q (q (w 0x262a47cc87b10ba 0x2b7c516492f8bfa 0x1ed44f88c390fc6 0x137c51788cb10b2) (w 0x21841a988f91086 0x1f8e43d885d000a 0x185c615860f10c9 0x21ec42e800510c2)) (q (w 0x21e40b688710cbe 0x26c06340058fc6 0x25c23f1c42b02db 0xfe42f1487b8676) (w 0x16c42f148f98bd2 0x27760848910934b 0x21d251dc36b1825 0x13cc2414005800a)))) (q (q (q (w 0x11242414adf8892 0x14c4633852c9613 0xea2598c607163b 0x37c51c4b35885a) (w 0x3e607c8c909473 0x25c2615c1b702a1 0x42c1774c2f8cc6 0x77c07b82ee9873)) (q (w 0x316e049815498a3 0xbc2133c26703cd 0xca41a44c678676 0x31d607588f098d7) (w 0x1d6a645c8ff05f5 0x221400d8015003e 0x120c1ca8bb69933 0x27e25dbc6130902))) (q (q (w 0x188c4ef89d509fa 0x77c16682ea9947 0x16bc15785e2994b 0xe5a655c6531432) (w 0xe7c1d483ff00b6 0xf4424683b2995f 0x12b431188ea9963 0x32ce02181e691d7)) (q (w 0x32d6297852d04ca 0x16144b8864b0c02 0x10643874cb78cbe 0x32e6311892c8e1f) (w 0x2d861278a1916c1 0x32ee07280ed0cf9 0x1dda65ec4ad1509 0x1fc400a801b003e))))) (q (q (q (q (w 0x1054210801a997f 0x47c47f82f89983 0x93a661c8dd11be 0x545c24317862e) (w 0x1bec39c4b859166 0xac33e8cb0998b 0xb6c31d82dd0c72 0x33260958984998f)) (q (w 0x2552665c08f0299 0x333630389558982 0xcb416d825b0c79 0x26fa667c8e7131e) (w 0x70c3a04cd189be 0x10dc3934741837e 0x137c40686110906 0xbdc37989f909ae))) (q (q (w 0x188c0e281c30382 0x19c0d0814e99a7 0x1b2c38182170696 0xa9417b86f711be) (w 0x70c0e083070ff2 0x335e2a58cd5837e 0xa943df808d0ff1 0x37c66b4cd98552)) (q (w 0x334c413865f103e 0x335e06f854a99a7 0x199440f8cd51855 0x334e06f8cd31022) (w 0x85a66ac703068d 0x21c37b87f90d96 0x70409381bd05f6 0x19c08a81bf0386)))) (q (q (q (w 0x137c4fc4cdb80ae 0x2044311812d101a 0x207c32f8665104e 0x70c0e08cdb19b2) (w 0x336e0d4815699b3 0x1eec37c8a2319a1 0x70417d8cdd8df6 0xc143fe4cdf8386)) (q (w 0x6c441381570e82 0x263c66f88110cc2 0x4b440682fb0de6 0x336408a81c30382) (w 0x24923a0c0df19a6 0x3340de4cd38946 0x2d665ac813c99b3 0x2d6a66fc6831029))) (q (q (w 0x3025adc0710546 0xea2060c0c502f2 0x254c23a41798862 0x3386038814292a7) (w 0xbba436c2a510d9 0x45448d4ce38c16 0x6c00f81bc99cb 0x19844114ce7802a)) (q (w 0xbea674c8230016 0x289423a4ceb823e 0x204426f88cc944b 0x185a676c11f19d2) (w 0x37c6768809125e 0x1be43568a23027a 0x70c0e0811f05f6 0x187c18287db034a)))))) (q (q (q (q (q (w 0x2032497cce91022 0x2a5a497c92f160a 0x110c4c54ced83c6 0x33c630389ea99df) (w 0x1fe2497c92f1045 0x197c181881f10da 0x24bc37b86cb1046 0x21b60e181c105ee)) (q (w 0x166c411865f103d 0xbdc37b876d0a86 0x33ce0e281c30382 0x33cc40a86831045) (w 0x303a436c92f10da 0x7140e088f30b36 0xd2c4b08c1c981f 0x137c4be880c99e7))) (q (q (w 0x166c3fc865d0606 0x207c67488110ab6 0x205267ac92f0cbe 0x1bec3dd8cf5155e) (w 0x21b40e081c305ee 0x69451687da99ef 0x33dc3fc82a519e6 0x207c67a88150c1e)) (q (w 0x1bec3dd88230cbe 0x20440e181c105ee 0x21b6436892f19d2 0x30fa497caf10a85) (w 0x303a578c3031032 0x199440f86230ab6 0xc0c3fc886d104e 0x2bc440a8617181f)))) (q (q (q (w 0x16f43344af18c22 0xddc5d14ce990da 0x1efc10d854500ce 0x1bdc15186cb0eda) (w 0x33a440f82f712c6 0x6fc0e181c10c2e 0x20440d28611038a 0x1fe418287db15e2)) (q (w 0x2c540de4ba38606 0x2c6c0d5843110e6 0xa4c15184d70f7e 0x207c311896313f2) (w 0x70c0e08ba30ab6 0x21b441383030ff2 0x1f6c5788811034a 0x27dc32c41bd860a))) (q (q (w 0x188c5d1c2f715e3 0x21b441381c30382 0x6f461f881499d3 0x295a0dec8190606) (w 0x6f44be4cf381be 0x207c2cd8cde837b 0x188c32c861f0cca 0x209c60e86fb0f76)) (q (w 0x2a45724cdf90da 0x18c3df820502d6 0x153c03380710342 0x166410b89630aa2) (w 0x207c2948ce9054a 0x303c3328615102a 0x1b2c18187f9037e 0x1f6c08f82fb0dee))))) (q (q (q (q (w 0x337c0de880d060a 0x1c9a0b5c1c30382 0x1efe0e281c30872 0x17f44f582e91315) (w 0x1efc40486170bf6 0x1bcc43688270c46 0xc143ed811f05f6 0x70466f81bd101a)) (q (w 0x33aa0b5c16b0386 0x30e23fcc1c30382 0x27e240ac61d0bfe 0x209c31181c30382) (w 0x6f440684df10da 0x241a0b5c16b1022 0x160431c41bd895a 0x5ae0b58822903f))) (q (q (w 0x339a436c1051315 0x206640c84cf097a 0x10dc16f80df1315 0x7140df81c30e4e) (w 0x263c404816b0ffa 0x8041c68554920f 0x241e311890695cb 0x70448386f31835)) (q (w 0x303e1eb83a8920f 0x307437986230f7d 0x198c47a47bf920e 0x306e049814c920f) (w 0xd8422b84a31791 0x2c662558b189793 0x188439386f3142d 0x1ff40e281c30382)))) (q (q (q (w 0x101c1cf41c582d6 0x137c431836106ee 0x128c40884571302 0xb6c190864f0996) (w 0x263c49c87590f76 0x285c37986f90df6 0x7140df81c30382 0x209c21c816b0ffa)) (q (w 0x1d043ed41c58f7e 0x6fc0e18a3305be 0x285a431c16b0ffa 0x218c519c6e511be) (w 0x7140b587fd0382 0x28cc17041c59046 0x193c233832101be 0x130c30b85f90bfa))) (q (q (w 0x1ff40df81c10cc2 0x209c0e2880902d6 0x13443274c398f7e 0x1bcc4c782db0642) (w 0x70c0e085f905ee 0x20240b587fd037e 0x185c3df8827038a 0x1fe408f8cdc838b)) (q (w 0x1bca3dfcc391022 0x70c0e082f71296 0x1d040b587fd037e 0x5ae0e287bf0fb6) (w 0x53a0dfc2ad1549 0xfdc29141c18126 0x5ae0b588228387 0x71660a89d10a45)))))))) (q (q (q (q (q (q (q (w 0x1d0631187ad0c75 0xe923dfc3291945 0x15c66c47db86ee 0x20341d284850066) (w 0xe0c40c405782d6 0x262c1b58a3b00ae 0x5ac40684430c22 0xca425686e880af)) (q (w 0x1b9446f8c1c8ff3 0x15c43188088ffb 0x203430886170ffa 0x4a461b405782d6) (w 0x1ff6033821a82d7 0x2402404c4d30c95 0x18cc306480d8986 0xc7e18f80d902c6))) (q (q (w 0x149a02bc0571045 0xd5c37e452786ae 0x1bf61ab87208c67 0x32321abc3570e45) (w 0x110c0c743e187c2 0x1c863078c02831f 0x2542391c3d5193d 0x197c48c48118c22)) (q (w 0x208e2b48cb09033 0x2052413c30118a1 0x15a44d84815860a 0x24660d18b5a90c7) (w 0x155a4a8c2a11505 0x209a2a9c5530bf6 0x2443eb4557859e 0x20443b4827907e)))) (q (q (q (w 0x12ac1d949b1907e 0x132c43d49d1894a 0x2a0e00f8b6e90f7 0xb82336c0570cd9) (w 0x128c19084591326 0x260a4c9c64b0c9a 0x187a552c62d097e 0x17e430b4b5b8cbe)) (q (w 0xcec5b7c65f15b2 0x237c46e8c8a9807 0x30de2178522983b 0x23de09e88f71199) (w 0x2e2a53fca7f0a85 0x30e62338b8b8226 0x19b41d984a908ad 0xbea628c0570cfa))) (q (q (w 0x115a645c1210596 0x239c49c84b114da 0x19bc34c80ee94db 0xc0460d40ef80ae) (w 0x327e12981d6991b 0x5425f3c10717cd 0x1e0a651c12901ee 0x1efa658c12b024e)) (q (w 0x70c28e47bf8586 0x48409180ee8387 0x9ec2e84cd9823e 0x2e241a34cdd84ea) (w 0x9ac18b4b898586 0x25ac0c28187051a 0x13c092426b8332 0x2eda146c2f905ee))))) (q (q (q (q (w 0x7400884ef0262 0xc5e3c3865c8023 0x1e1e30983891571 0x2ae631484e30cad) (w 0x25d238fc71f0701 0x337e02b84e309ca 0x11aa673c2c511b1 0xf24282446b8c0e)) (q (w 0x197c30b4ce98a12 0x15c55e4ceb8c22 0x7ce02b81f2957b 0x32337c0570cdd) (w 0x15c338400d80ae 0xce602b83388ce3 0x296233ec0570cf9 0x15c33c4a5980ae))) (q (q (w 0x26ce02b89b28cf3 0x29f236dc0570db5 0x15c33b4a7d80ae 0x1a5e02b86968cef) (w 0x2d5a11ec0570479 0x15c4ba4b5780ae 0x2d4e02b8b5292eb 0x1bfa197c057065d)) (q (w 0x15c37746ff80ae 0x2ff602b8bfc8ddf 0x32ea663c057198d 0x197c443405780ae) (w 0x40443b4cbb9116 0x1b0c0fd4cf581ea 0x19e44d94cf78cf2 0x33ee0758a4699f3)))) (q (q (q (w 0x179267ec5fd1201 0x1a3267fc26904be 0x340603a868d8cde 0x340e0ea86790d79) (w 0x84e5458213004e 0x234a682c4e50cb9 0x129449d4d0789be 0x137c32e4d0989b2)) (q (w 0x343608f88f69a17 0x7c00a801b0f05 0x19f41d94d0f913e 0x134c25f8cbe9a23) (w 0x169c5788a169a27 0x9b40c64d1583ee 0x72453c4d1784de 0xb740158d0294f3))) (q (q (w 0xe542aa4d1985b6 0x3ba68dc6130402 0x13643924d1d8192 0xf5c28d4d1f89ba) (w 0x4242364d2187be 0x28143da4d2386da 0x156c0f886590432 0x1932692c6230b36)) (q (w 0x153a693c5710aee 0x15d42b9855100c6 0x1c9438e83809a53 0x34b607a81509a57) (w 0x34be0aa80cd02ad 0x23ca698c1f1142d 0xdac2964d338c46 0x86269ac5750ae2)))))) (q (q (q (q (q (w 0x27be2ba857113de 0x154a69bc57d12e9 0x47c23c4d3986ee 0x1c7e33e871e9a77) (w 0x307a69ec8c51175 0x14b269fc2fb0bea 0x914659c52f1966 0x11d26a0c5750ae2)) (q (w 0x17c5624d438242 0x351619082f0958b 0x227c33284330bc1 0x15d42b885730e42) (w 0x115c0168cd89a8f 0xaf46a388b69a93 0x351e12582450576 0x6bc5d5811f0fe1))) (q (q (w 0xd6a6a5c2930342 0x2eaa020c041019e 0x2eae26f81a5023e 0x353626f8c2d08f1) (w 0x53c08080f506b5 0x15c450e4d4f836a 0x8943414a1d8aea 0x15cc45b860f0aa2)) (q (w 0x14ba6a3cd470aea 0xca469e4d518452 0x34f62b885770642 0x21426a9c47105f9) (w 0xc9c36d4d55943a 0x25241a34d578646 0xc940fb8cde9293 0xd1c17e83af08ea)))) (q (q (q (w 0x1c3437d88e713e2 0x1eec3d987b514da 0x22cc45d8d330c46 0x47c44f86650cc2) (w 0x184444984391756 0x21ac2b3861f0c3a 0x35446a388a90526 0x2df26a8c5750ae2)) (q (w 0x34444f897f034a 0x183440884d705a6 0x224c3088443031e 0x1c2c08a811f0eb2) (w 0x214469e83471712 0xa4c2ba824d0aee 0x22dc6a88885143a 0x55c0be82ec9023))) (q (q (w 0x2054085891d0456 0xc1c30e85ff0bfa 0x232c2728cc682fb 0xb0c43585670c46) (w 0x22cc63b889e8457 0x8ac45d865f0cc2 0x48c484898f11ce 0x2e2438187050242)) (q (w 0x5f44288d3d068e 0x22a4149897d1126 0x5f6183861f1a8e 0x55c697803f0e01) (w 0x8d426f8d4b17de 0x227c308808d1126 0x197c330861d057e 0xc1c30f824b048a))))) (q (q (q (q (w 0x8ae45b88110fe2 0x7e42d280571045 0x196c16e8639146e 0x263c4738a170cb2) (w 0x1c0c38288df1212 0xca431182c3068e 0x21ac11588bb0acf 0x22146a388a90526)) (q (w 0x22dc40887f102fa 0x8ae08182ee82fb 0xe9a0bec17d1aa9 0xddc3f88811811e) (w 0x227c44989811756 0x187433285df0c22 0x2a4240ac2930c3e 0x101c219889f09be))) (q (q (w 0x184430a88930bc2 0x2e9248ec5710ae6 0x224c225835d0716 0x1834332889f1756) (w 0xc143f8891d0c2e 0x350440a804305c6 0x15dc0f8852d0a5e 0xa4c2ba8571103a)) (q (w 0xaec41d8d471152 0x9161258245057a 0xaee16282c703e5 0x2dd20bec17d0489) (w 0x10c42f0424594b2 0x5f60be88b6902b 0x2afa039c68d00e5 0xd2a346c37d0246)))) (q (q (q (w 0x4b4240481d834a 0x26062ff82ea923b 0x354a548c1f30431 0x15c41104abf8df6) (w 0x92c103817d0aea 0x14ba0becd4702fa 0x812103c5750ae2 0x88630785511a52)) (q (w 0x132c4548721113d 0xc1441d88511a62 0x2df62ba8573060e 0x137c5d2cb051125) (w 0x1c84454859b0cba 0x5f42f188b30aea 0x227a63bc5710ae6 0x242463b8d298996))) (q (q (w 0x349c19083490e06 0x22ec2bb85710c96 0x237c1528cd498ef 0xc841838b7d1076) (w 0x1fc40d28d2896fb 0x349c3258c7716fa 0x178c45985771176 0x2df62b8857302fa)) (q (w 0x15d412585730441 0x2e944e18bc08443 0xca418387f1034a 0x270e5be830310a2) (w 0x37c30b84c51779 0xb0c46d82dd110a 0x227c18188510652 0xc1c3f88b7d1386))))))) (q (q (q (q (q (q (w 0x237c5e08ba49387 0x1fc442889c30dca 0x27ba4e1c3070606 0x6941a58707140a) (w 0x73c10349ef854a 0x88415288a91a4a 0x22cc5be89c31076 0x15c42b9817d0bc6)) (q (w 0x25f444949c38c3e 0x18742fe8c5896fb 0x33c03f8700974b 0x6640a88155159a) (w 0x27c446681150352 0x22141a0865d0f6a 0x22a42cd824d0496 0x22cc2ba85730e42))) (q (q (w 0xf041de84f70cbe 0x227c4be889309be 0x92e5d289c30cc2 0x93618383051a81) (w 0x1e9c32e424b8496 0x137c08f8c2d11fe 0x1c84454859b077b 0x197c45985750ae6)) (q (w 0x198444f824b0fe2 0x1c065be83c19386 0x27ba5bec2a51075 0xc0c41d81f10ab6) (w 0x1c84454865f1166 0x15d42b98661113e 0x270c380824b0fe2 0x84e109814293df)))) (q (q (q (w 0x1c3435786870696 0x120c21b84590e72 0x194425188d309ae 0x45c08d8321064e) (w 0xb0c4728a47022a 0x15dc4f7885101d6 0x18540d2886b0ae2 0x1fc469a88850e02)) (q (w 0x270c330889f0496 0x279a125c3c11126 0x232c23387b90946 0x22ec30e810b0bfa) (w 0x92c33485e5080e 0x15cc0be89c309f2 0x25f444984df0ae2 0x1d4448488ca8783))) (q (q (w 0xf0444284ad0a06 0x19a42f284071176 0x5f44e184f90496 0x224c26f85710ae6) (w 0x73c11843c192fa 0x7c4343883b05b6 0xb0c3df87bb03d2 0x137c194817d1196)) (q (w 0x92c45d897d1126 0x15d42b987211152 0x5f612683c110a2 0xb7417c80c91a31) (w 0xebc0fc82c31a62 0x1bec3118329142e 0x1ecc47387bb0d0e 0x28745be424d9a66))))) (q (q (q (q (w 0x40c31543af868e 0x93442885ff0642 0x1994459860f1152 0x92c45d817d113e) (w 0x21441d7886b1386 0x34cc3dd870d049a 0x22cc435860f1152 0x270c0be889f0cca)) (q (w 0x285a0bec24b1176 0x27246a043af83d2 0x27e20bec17d145a 0x30b46a688ff0a7e) (w 0xf0608f83bd09be 0x7c44288a1d1075 0x1eec37d82fd049a 0x227c33288b311e6))) (q (q (w 0x22a4449811f0782 0x188c30e860f0c22 0x92c45d89c310d6 0x1b22315c17d0fe2) (w 0x112c4428b4717ea 0xf040f888930886 0xc0c171883b0c1a 0x18540be87f10aee)) (q (w 0x22ec31189c30c56 0x15cc39088a90496 0x81c2b885750a5a 0xca416188d68ae3) (w 0x81c0e7857110a2 0x1fc412588bb034a 0x934454417d82fa 0x22a41528d248ae3)))) (q (q (q (w 0x22ec18182211076 0x1994459862b0496 0x73c4e1817d113e 0x15442b84221840e) (w 0x8844288d410446 0x227c33288b3040e 0x22ec315861502fa 0x15d42b989c30496)) (q (w 0x414234417d90d6 0x23ec47f87a6840f 0x92e08f82219196 0x151a2b8c9f51559) (w 0x267c1a3457396e2 0x1bbc53e45759a66 0x18ae01f81e68aef 0xbda364c4df1a75))) (q (q (w 0x139439247018592 0x10bc28d47a789c6 0x20ee36d88448fe3 0x214653e81ef14b1) (w 0xd1a435c4a31475 0x129c4224885854a 0x19f2253c5050a12 0x2ab2449c119023a)) (q (w 0xa841a3489f8c46 0x1a4453e48a98656 0x694635469180ea 0x1b743a584b29167) (w 0xfb445dc3cd0dbb 0x1340258d3e91f7 0x10bc28f48ff823e 0x279e34b86be9387)))))) (q (q (q (q (q (w 0x7ea1e4c3c90ba5 0x5f445b49e793ce 0x1dbe3b788f282fb 0x10e453648b78b36) (w 0x287603b8cc893df 0x150a5bec1031919 0x166c5568bbd8bd6 0x2e062578b8098d7)) (q (w 0x1a3263bc12314b1 0x2c644ba468d83f2 0x285c10682da991b 0x1c3437d8687068e) (w 0xa3400686a29993 0xa360d38c3a801b 0x1742351c0ed14b1 0x34021f4c3f107d2))) (q (q (w 0x198c4dc4c3b809a 0x11cc1f78bb89373 0x10bc1d14bb989ca 0x349e038821e9a4b) (w 0x195a3a4c7490965 0x21ea694c6510c42 0x189c40f487b8cc6 0x12a436989750efa)) (q (w 0x34d61a8866c903f 0x1d26369881f0e91 0x87240fc2a50439 0x19b264fc21b193e) (w 0xa43364d3b879a 0xfb40148a269a7b 0x23342478477027e 0x10e422c845b079a)))) (q (q (q (w 0x34fe29f865c891f 0x139431189ef0765 0x10b41cf4d4189c6 0x352e0d8896c9a8f) (w 0x354607b807f0ebd 0x12a44ba83250e91 0xc4e18987928e93 0x87e012802b043d)) (q (w 0x354e2b7856d0f25 0xb8214bc29714f9 0xeca6aac1d1064e 0x197432d83ef0c52) (w 0x34760028d1c87df 0x7444774d5980a2 0x19f437e41d18586 0x356e052806491df))) (q (q (w 0x116a6aec3e70a11 0xd8a69dc4591a76 0xf34259874b0e26 0x1c4e29387928967) (w 0x1d2e25884a90e49 0x14d214bc29f052d 0xc8c548429f8b0a 0x1cc10d4793864e)) (q (w 0x296453e829704ea 0x140f98219000a 0x2a46265889c852f 0xf226afc4cb1a95) (w 0x99a1e4c6dd07a2 0x12341e44d618076 0xf3c43143c987d2 0x358e193834687d3))))) (q (q (q (q (w 0x1c4a6b2c3cf144d 0x14b232ac6550b36 0x48452e47138c02 0x359e2c981e694bb) (w 0x93a6b4c2a50ba5 0x5f44dd424f82fa 0x19fe0be867e9377 0x2a0250cc17d1431)) (q (w 0x5f45004a8182fa 0xcce0be83329403 0x6a00ac17d0029 0x5f400f401b82fa) (w 0x2c5e0be8b16803f 0x286a5a7c17d169d 0x5f46554a1b82fa 0x30fe0be8c3e9957))) (q (q (w 0x2d82660c17d1981 0x5f41354b6182fa 0x2a0e0be8a8284d7 0x3ba0bec17d14f1) (w 0xb2418940ef800a 0x29e6093875e8627 0x1d7a6b5c0150f1d 0x330400a8d6d803e)) (q (w 0x1d926b7c421082a 0x35c600a801f0036 0x35aa6b9c0931669 0x35d600f8d6b8036) (w 0x16260ed85890a5d 0xbc26bbc11502a1 0x14d430485791766 0x1e342e64bb38a62)))) (q (q (q (w 0x5400f874e9af3 0x35f6194863c9af7 0x2fe26bfc04d08ed 0x17bc16d4bf983be) (w 0x28860d88a209b03 0x35b600a801b1ad9 0xb6c68c8253068d 0xc8c19389b29b07)) (q (w 0x1fac075884a9b0b 0x36066c0863a9b0f 0x36260e581c705dd 0x362e3f980eb10a5) (w 0x363608a87db08ed 0x363e20c83850745 0x64450c82ad0179 0x2f604b8185031a))) (q (q (w 0x64607a81010f05 0x364615782b5049d 0x7021e4c3430791 0x24c4af4d9381be) (w 0x365e0178d3a9b2b 0x1925bec1a916f9 0x29526ccc1fd015a 0xab450c4a55834e)) (q (w 0x109404d80c7031a 0x9ae0af826a818f 0x1dda6cdc3d70745 0x364a6cec0fb021a) (w 0x365c16f4d938362 0xc8c4d94d9f88b6 0x365c1704da19a32 0x35ee00d8d7a9b2f)))))))))) (q (q (q (q (q (w 0x340e01783271a05 0x2fca6cfc9391b3d 0x2fce0a88bd717ee 0x33a444983e70765) (w 0x4e407485091602 0x27ea09cc35309be 0x32121f3c52f0642 0x49c13549fb80fa)) (q (w 0x21c2ab875e84d7 0x9ec0fd4c8580fa 0x38c074867c84f7 0xf9a6d1c48f19d3) (w 0x1d221f3c2f315c6 0x289a3a4cd330b4e 0x168c32c4da586a2 0x9ae00e826a9b4f))) (q (q (w 0x1b726d4c0931235 0x36ae1bc8aad0c52 0x147a6d6c25b05b5 0x17326d7c6630836) (w 0x6dc0e04db18b46 0x285c13d865c9b67 0x36d62758cbe84f7 0x1542510c1031441)) (q (w 0xd841d14db7863a 0x14d41f080449b73 0x1d5e3ab85d09b77 0x1d64466813908e5) (w 0x19a209cc4391446 0x2a5a6dec2370bbe 0x4ac43b4dbf83b6 0x1cfc4664dc1824e)))) (q (q (q (w 0x16bc2a8473f89be 0x371625c87969b87 0x10e422d8a9d11e1 0x371e1578238953b) (w 0x2daa49ac935183d 0x1e5a5b5c62d09e2 0x2dac6444dc989e2 0x230419d89b90cc6)) (q (w 0x13c46d749b9835a 0x5a60b48bce96d7 0x2f3e26f8c2d1199 0x19c54d81a3104d) (w 0xabc11c823103d2 0x3226412820b1502 0x8e4118805910ed 0xbcc0ee8d9101f6))) (q (q (w 0x28843fa8c89194a 0x14d20eec1df104a 0x135c6374c898b2e 0x18d4333824b1b5f) (w 0x37364518dcb8fea 0x24e43568a23091d 0x37326e7c6f30df2 0x228c25181dd1442)) (q (w 0x1eb43f282ee9b9b 0xc846e58a370302 0x373c17c418183be 0xbac06f82c10fcb) (w 0x1fd40ee818105e6 0x77c0028dcd1442 0x21c43b41819146 0x155c08189fb029a))))) (q (w 0x45408f87f50362 0x1fd20a6c8a30302 0x1cfc08a811f16fa 0x1f943fa414d829a) (w 0xbac06f81030582 0xc0c33b05e6 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,67),(4,9187325324955051303045),(5,1153060609539711157),(6,767548818697252895871090081796),(8,127008694263955),(10,119860593524869),(13,119860593524871),(15,119860593524883),(16,657604719426961424),(24,8117414157133347471493),(32,7342691439533838475398),(42,1121523314164293729),(43,15089819494550180372486),(57,19948161548430509430849540),(89,67102983767830900373586054),(94,42041297915283468525867320578510225541),(96,7674638250120938897544),(97,7674638256168252850309),(99,5131994385304842168997379719700616),(101,126033542186047456325828627),(108,12081062043),(119,1918569481602930360324),(124,14295441555),(154,1108007568553951367),(156,1062184593820167800035664404501),(164,101165338640529),(166,614073876751733421038476386389),(178,1126021967399051411),(180,68010157747885589478375558),(181,127008022667411),(182,7674768869354546274440),(183,463924093772152873),(184,9445746397715132317841),(186,1108003719927685270),(187,828761847977156758),(188,132504305672328),(190,1040433780048076967),(191,66800826099900788803485832),(192,42041865859896314496215025904412803094),(199,1121518367436087446),(200,1008890439170834528),(206,495449291633590304),(222,12544348973408069525524),(223,7674633757517434462344),(224,761196308224721044),(225,1153045214430617760),(226,792359005287492328952507793468),(232,51509734935509093717681610144325091332),(234,1315075283132653572),(235,1315079681447600132),(243,810742502202318980),(249,2150190453584585897409895756611588),(253,10847144907794660253702),(258,95668787273862),(259,117112082825369),(260,126455515504774),(265,28137028738654647421836568972277260217357418250246),(271,10920940892388331790341),(272,68725785681942),(277,828761849185206425),(286,1806001728584532012),(290,262472608284849956897687650308),(293,68725785681945),(294,563012082741035061),(295,102266259734690),(298,14020966716625668907040),(307,810740302977540228),(309,8191345248616261517459),(316,170427658133519),(317,945879892612195597967782379526),(318,15680227885003563122702),(321,68009752131199995640807559),(326,175928370339857),(331,3300654586388159879863221498903696558469988356),(335,139104395755684),(349,2150190453584401461496005454520324),(361,102266662445202),(393,1860040527677202491),(394,15385134029617613914138),(395,4169459613798282952752),(397,999894785526513806),(398,131957435981998),(399,9298267022916855431323),(407,37480611392548597437677612),(409,1139514621721690274),(412,262468981064678267941168398340),(418,2213848006016092078100),(423,80273342496835),(427,26374619235),(428,887298196832829572),(429,896305396087570564),(430,950348591616016516),(431,124804368744580),(433,178125984538628),(447,1468220762757849094),(448,1468229558850871302),(459,1035945575865442438),(471,20805115957),(472,1121518367436087431),(473,15053020595190753755202),(475,923326993851793540),(476,932334193106534532),(478,60479649800217),(479,986377388634980484),(480,549495785898303513),(481,119860593524899),(484,500916249433730844350698202408922259103777),(494,108313439240333),(496,138554573168781),(499,114854742080450599152754810),(500,37480722203628425146023980),(501,886471457437845056170932953120),(503,123324527390597732566097986),(505,1261030437799796743),(541,27808430103891370167156756),(542,1387177410411536409),(543,4612122917624860639254),(551,981902380739747986),(565,1022438075987951764),(573,15680241429891399680048),(576,122060220711062),(579,123709488226454),(583,56831393532348856878730946588411346964),(584,126035018123768025208995866),(588,1540284404713824326),(595,8276094665860639745236720700375072),(601,4575224926977527422980),(648,1878068121400131637),(659,27112816739),(677,101165338640532),(678,84122707067025),(681,130857387475110),(683,99517144965267),(691,4612149935922680864816),(696,36876406926329292692013126),(697,11474370266987869290534),(698,563012082740985904),(699,262463237744553761984097738756),(704,1639371844329504812),(705,1639378441399271468),(708,132506319167657),(714,71637193663833783150116996),(715,1135039063399170220),(725,15053047628335000698926),(730,131957436235982),(731,131957436235950),(732,131957436039342),(733,131407076245678),(763,13577312605488242360361),(780,1139547611433148600),(781,84122572750871),(789,810742502202318997),(792,9076816018191502762162),(793,26643054691),(810,124836496353389806770339890),(822,2804215883863232135172),(823,1751936540138848260),(824,1769950938648330244),(825,3449113),(826,2629913),(827,1751958533056086060),(828,1823994134176776196),(829,1445673074249875476),(830,1842008532686258180),(831,77682782190773638266167432),(832,15385147558008749203476),(833,16711999672),(834,16175087821),(835,3547445),(836,1139548161390158012),(837,117112081981461),(838,13209409045030117236743),(840,2150079032935904588249800676261892),(842,3350799),(843,1769972931565568044),(845,3252501),(847,3318037),(848,3350805),(849,119989023840511190087385094),(850,3318039),(853,10921215611965601529864),(854,3514649),(855,3547417),(856,3186971),(857,3219739),(860,3219749),(861,4169401057656674238496),(864,3252519),(868,1540284404713701401),(869,3481897),(871,3547433),(872,15237506027234533883918),(873,14352044320389790793794),(874,124259109470341),(875,14499618272979467206722),(876,1540278906014556182),(877,1842030525603495980),(878,307041169819187842248950251586),(879,14942340130748496445506),(883,27917778976),(884,4612100396326377136148),(887,1787965337627713540),(888,2548009),(890,3449143),(893,3547447),(894,27381252195),(895,25389877416323669033009156),(896,20804231206),(902,3547457),(903,1071978770998018193),(904,3210116313278843133972),(905,16846258372),(906,4132561606656395673604),(908,3187015),(910,3252551),(911,30830486412040401280090116),(912,1121527164602957921),(913,1153060607123661005),(914,14610298737421724516418),(915,1878068121400131634),(916,1945622115810689074),(917,3252585),(920,2292184664666116008306736972038164),(921,68725651243040),(923,10330415389651463372805),(925,2810153),(927,563003285574426646),(928,237502900961340),(929,31435871731117794965897238),(931,80273342496875),(932,34897588903022656639611077259817905594519427498028),(933,119688268305299409180672066),(934,891820490775404709),(935,756685010740740136),(938,1108003719927218271),(939,13023910283276955811888),(940,3514721),(941,954843394345042004),(943,1134987379439861884),(944,1080944183911415920),(945,963850593599782998),(946,1035908187637710950),(947,3383655),(949,3449191),(950,3481959),(951,115465624150921100235956294),(955,684627416702812184),(959,792726454291169289),(960,2271904730338006202848682145497134),(961,1008886589873487968),(962,1589788262325731336),(963,127008694296791),(965,279807698323500495343442067494),(966,3481969),(967,810728206269186100),(969,3300654586388159899675400504979053442463055876),(970,37783101318059662709923844),(971,136354073264332),(972,13959757957),(973,132506251894917),(974,9445872513349314060436),(975,11843372695856515293204),(976,23018749974),(978,32988704538646),(979,14610298740171107565634),(983,3137877),(984,828761848581095571),(991,68725986730022),(992,1080990366486618164),(995,1013427027905642644),(996,51682885672982),(1005,13154451527),(1009,8892253978219376681096),(1016,1013431976714305681),(1020,563003285439946772),(1022,10921089541962360733732),(1024,8892091843135501639816),(1025,117112082899092),(1027,15384967400829514850324),(1028,1153060609606910157),(1030,139103322153170),(1032,114362498097297),(1034,1153054011731837073),(1036,1139547611097432248),(1038,175928370397209),(1039,10920981455571303841800),(1041,15053034108739421585474),(1043,136348636086288),(1047,25636380763),(1053,2292174757820739162940200808988716),(1058,123314603042287727034376258),(1064,2150098843603384418182525842767876),(1069,7822234720708013883476),(1071,1130538760830238870),(1073,37480722203628425615786028),(1075,1441214007192395808),(1076,123709958095056),(1077,14430150749),(1078,14295908505),(1079,16980336855),(1081,14429888659),(1083,136349240836228),(1085,139104395993269),(1090,175929444237353),(1097,15089828501747556081668),(1103,1720443784716410974),(1108,175930249977901),(1113,1441220606745288729),(1115,14094924823110083207238),(1117,307041169819187842248950194242),(1121,12618036870511105556559),(1122,1139548160517644476),(1123,1337622421817655328),(1124,2892057),(1125,25636610142),(1126,1540282755446382614),(1127,779213455983067284),(1128,114860497212369227316109380),(1129,3579091739247865233428),(1130,563012082741067817),(1131,270245118056103968),(1132,11363577188362316300313),(1133,1387155418501259289),(1134,3383639),(1135,3383607),(1136,18857902102),(1137,238708374114582548),(1138,382835107532316694),(1139,3416445),(1140,37783433305411993916112928),(1141,4612172460519766794272),(1142,990895282853150867),(1143,3763581683684949934084),(1144,1261055726567235604),(1145,210014909112423),(1146,1153060609606951132),(1147,28412966877236173258014740),(1148,1153054011597381808),(1149,2515281263158860604197090915557442),(1150,1013432525396541492),(1151,12618969110132251762695),(1152,14765695186),(1153,138003474981012),(1154,20804182038),(1155,1139548160853287132),(1156,3383679),(1157,3137917),(1158,846776246486589580),(1159,954847243776589908),(1160,117112082432133),(1161,117112082702469),(1162,1067469668241768532),(1163,136905707921577),(1164,22541666254865),(1165,1013411081497002120),(1166,122060220711065),(1167,140754199847065),(1168,6641516985454590066728),(1169,1153045214363574432),(1170,3468402264857574031380),(1171,3121473),(1172,12950091770787864870978),(1173,2892087),(1174,4501501003276764282912),(1175,4058752127208774156326),(1176,101716973527080),(1177,1391681012522254396),(1178,257522661627167870579594543129),(1179,2548021),(1180,3416405),(1181,29319919527918515347783700),(1182,139104396001476),(1183,29319919527919614859411478),(1184,963862685744357416),(1185,1108012517094514854),(1186,1445708812874547232),(1187,1445708813008764960),(1188,20737130544),(1189,1878030185027371028),(1190,127008023134358),(1191,3449173),(1192,563012082002665504),(1193,14094852763866106617878),(1194,123709354033357),(1195,101715093651496),(1196,123709487784071),(1197,140754199945385),(1198,945853788350218387),(1199,101165338640520),(1200,2629943),(1201,27491012231200),(1202,855768601864618126),(1203,1112492474403037332),(1204,14295867540),(1205,999883789940473998),(1206,1153054010859290784),(1207,1387155418031357977),(1208,1153060609002799292),(1209,127007552766087),(1210,262470492037476332793191841836),(1211,562979093835153430),(1212,103366442524819),(1213,968383332164452484),(1214,16711868600),(1215,120960709206164),(1216,1112492474403037348),(1217,1153060609606779061),(1218,84122707067016),(1219,84122639433780),(1220,139102516822164),(1221,14295908500),(1222,13758939272),(1223,3416373),(1224,1139547611097309365),(1225,5192923331761277002917761473871892),(1226,1535756613347213332),(1227,25692699239112873404039188),(1228,3136315825087020564500),(1229,135254360342663),(1230,120960574849171),(1231,3137857),(1232,25703088160),(1233,3514709),(1234,9445818463005751771311),(1235,1153058410314768553),(1236,101166412488840),(1237,123709488152726),(1238,25636356187),(1239,720660063086346385),(1240,1116972981131706408),(1241,1819512527466643500),(1242,1153060607928959136),(1243,1153045214363123867),(1244,9150670551779957448828),(1245,9445746390018014355616),(1246,563012082740887584),(1247,1720563080452825110),(1248,84122774044758),(1249,9445746397716004733073),(1250,124257968496773),(1251,990912327162527892),(1252,136905707823257),(1253,15167496229),(1254,1108007568553975958),(1255,1135011022027194523),(1256,123314344747336099095494722),(1257,563017030879133756),(1258,563000534983131174),(1259,124258841370820),(1260,15168315597),(1261,9187433413538822389784),(1262,117112082473093),(1263,32988704587808),(1264,25568968736),(1265,828755250907390085),(1266,3837138962656239288328),(1267,262474118076930293647676858374),(1268,67707742001203571661652110),(1269,15168348324),(1270,139102516822221),(1271,15385147574503235821645),(1272,3449175),(1273,139102651064525),(1274,1724930340168548422),(1275,3137847),(1276,67076517937190),(1278,1711498158918287452),(1279,15839543365),(1280,1135039062660972740),(1281,76171182140342292813521032),(1282,3449129),(1283,999903580948422798),(1284,169328817643556),(1285,1540284404713799750),(1286,563003286044246048),(1287,1126021967399051474),(1288,53332421550112),(1289,139103389196484),(1290,139103389196452),(1291,20804182054),(1292,139100905914530),(1293,1121523315976626344),(1294,84122572824711),(1295,549492487162134560),(1297,3514711),(1298,3468379744108309430294),(1299,32039854985043497856811012),(1300,1121489226686472340),(1301,1441184868859117585),(1302,136905707921561),(1303,563003285574426694),(1304,9335160511064878760114),(1305,20737073190),(1306,17181909223),(1307,208915598639164),(1308,1387199404939059250),(1309,14765711573),(1310,436900847075950624),(1311,37783433354950489835978772),(1312,1540282755446382662),(1313,101167217918085),(1314,1400652473018236948),(1315,270245118056071188),(1316,26390829465622),(1317,1013430876867526816),(1318,1121523312889233560),(1319,563017030878855200),(1320,123709957996749),(1321,115466436739913713867169852),(1322,1585329197751713809),(1323,68310359903299754909147156),(1324,1787965337157812228),(1325,68308921043734713537437716),(1326,20804460563),(1327,15839297573),(1328,13154230309),(1329,3579082729299831734292),(1330,1121523312083796021),(1331,124258572869796),(1332,563000536660877337),(1333,15168282788),(1334,15385147574503101579341),(1335,21476286496),(1336,277331515939624790701357154348),(1337,1531305793096949828),(1338,29058547750),(1339,2213825479221123923988),(1340,9297848146914723266684),(1341,54407860551667615931891737),(1342,1783483730447679532),(1343,13209264933140643504166),(1344,103915996954786),(1345,981897982156251301),(1346,15385147558010427047996),(1347,77380587498732848476881044),(1348,2531609),(1349,11363577184513824161817),(1350,25636356147),(1351,27716730918),(1352,139103052849248),(1353,8117414157133011886213),(1354,18857984032),(1355,139103388934308),(1356,136900540309652),(1357,171154379704025096),(1358,3210116312179331506196),(1359,1878051627853299732),(1360,391858252255903769),(1361,124825649627337670324174870),(1362,140754468692149),(1363,3210102802481169088534),(1364,27808430166941764950343700),(1365,563003285439946777),(1366,1720442135448969310),(1367,136904701288617),(1368,74357793383910848532627591),(1369,1121528813870391480),(1370,136904701427878),(1371,9076811512392852299974),(1372,210014103625815),(1373,8117414164280978440340),(1374,33551491928950896100589612),(1375,1950110871292796966),(1376,135255904018598),(1377,20803952659),(1378,828754151395762311),(1379,6789217068524942598277),(1380,1153060607928934560),(1381,101165808427141),(1382,828750302635278469),(1383,136905372737720),(1384,846777897163456665),(1385,1153054011731746992),(1386,84122706968597),(1387,1108012517093662791),(1388,1153060609606951100),(1389,1080990368634101844),(1390,1108012517093875847),(1391,135254628819094),(1392,1022420481855627428),(1393,1022418282630906004),(1394,1108012517094137991),(1395,936845490254913671),(1396,60479448154144),(1397,131951059410985),(1398,9298239956233342033961),(1399,132506252263560),(1400,20871856238),(1401,1153045214430232671),(1402,113812809744520),(1403,135255904018630),(1404,959382179284066437),(1405,9113650940298956841093),(1406,1153045210403168349),(1407,25636610158),(1408,1585320401255964704),(1409,9445872506202152796324),(1410,17181909207),(1411,13208337187768711561257),(1412,1108007568822427798),(1413,936862535100989575),(1414,120960574963893),(1415,136354408882380),(1416,210027525054511),(1417,1396143375027191815),(1418,936845490254913669),(1419,8043699247229109936261),(1420,12987016787981436035104),(1421,14899929223),(1422,1017921280006226052),(1423,12987070831176964505632),(1424,208924121587772),(1425,120960574963733),(1426,208915598762076),(1427,118211393142934),(1428,208915598639163),(1429,1117007068609527953),(1430,136353871487108),(1431,210014908588079),(1432,950367285595668612),(1433,74960337607122626161082516),(1434,132506252247176),(1435,170427591024662),(1436,10330559509787811454981),(1437,828755249295925287),(1438,25636462686),(1439,25636356155),(1440,130857387704535),(1441,1085476375001964680),(1442,14094897806459651350560),(1443,108312969494662),(1444,792366256628539485556299735062),(1445,118207567093831),(1446,25636487227),(1447,8043748802220791185540),(1448,175930249535520),(1449,1819512527466668073),(1450,981902380337037398),(1451,7748142940296344128765738736795692),(1452,270233571506176020),(1453,139104932995256),(1454,23690330206),(1455,139104865722574),(1456,9335115471767049961634),(1457,1117010918779699332),(1458,1139548711078707404),(1459,127008023117960),(1460,136355616866513),(1461,9335137992517053178016),(1462,1153060609002537147),(1463,139104932995260),(1464,2941239),(1465,14942340134597927993410),(1466,14610298741271156064322),(1467,20871757918),(1468,25637544030),(1469,27717918814),(1471,12987070831177568526368),(1472,12987070831176427241489),(1473,74357461301979076122427542),(1474,1080983771162443888),(1475,18858024982),(1476,32988905996310),(1477,7859209291242790887558),(1478,67798091991572551582523688412303081520),(1479,118211795656837),(1480,114362967720069),(1481,13758505093),(1482,127008492937366),(1483,135254360342735),(1484,114362498031751),(1485,113812742217864),(1486,5132058759699407531524040141357188),(1487,9076838540037124849798),(1488,680096876355780640),(1489,67077591679014),(1490,1139547609218089113),(1491,8855446084305950998664),(1492,13960265861),(1493,53332152811545),(1494,27716272150),(1495,959382182505652371),(1496,3837386664484236689416),(1497,114855184802308368181993564),(1498,112713230590085),(1499,8523395679379461947524),(1500,14094852772111974023247),(1501,13959757895),(1502,13208422760010325221414),(1503,131957436063918),(1504,170430141210649),(1505,1468220762757849127),(1506,170431214927919),(1507,1711436586065690677),(1508,841875700496606724906189234258),(1509,1153045214564835488),(1510,140752589545632),(1511,53332153114646),(1512,1724945734069534770),(1513,828750302635262097),(1514,1035950524204638342),(1515,828761847977156741),(1516,756688860172288040),(1517,619044376919506660841263349906),(1518,1139534415078654100),(1519,15680241429891131244592),(1520,132504910069924),(1521,1153054009718317232),(1522,1540298698834763798),(1523,6789217058628868120709),(1524,7342560826347343609896),(1525,7785255666367503343748),(1526,828750302635163783),(1527,101165338599559),(1528,210014305050718),(1529,55617266180320333491503144),(1530,14429511775),(1531,828750302635262087),(1532,882806694182461588),(1533,16577495204),(1534,68623687457153195983484299110966116396),(1535,132506319233197),(1536,756688860038086696),(1537,139104932995253),(1538,15839584420),(1539,15839584452),(1540,815243901531111464),(1541,14765695124),(1542,7859128219301800099880),(1543,130305886814344),(1544,136905171460193),(1545,120960709206212),(1546,1153054011597529264),(1547,1445703314645237782),(1548,1153054010859307168),(1549,6789163015433339715732),(1550,1860038328989302806),(1551,1540278906820018201),(1552,1126035162276708530),(1553,169328817643540),(1554,120960574963845),(1555,1108007568553951385),(1556,1261061223655587860),(1557,1013411081497002132),(1558,188572754436118),(1559,1139543211977179324),(1560,1153045214564941977),(1561,68727060586549),(1562,136904700715105),(1563,1153045214430232721),(1564,66498779337645340180627590),(1565,21460868448531279285133316),(1566,25692699239116721896177684),(1567,136904701567144),(1568,9076798001593970114695),(1569,1153054010859307228),(1570,14765695109),(1571,120960574963860),(1572,136905372737751),(1573,1013431976714698897),(1574,139104396001444),(1575,1108016365720846543),(1576,462804790350056342200316504162916678811652),(1577,1013431976714305617),(1578,1013431976714690720),(1579,15973802199),(1580,139102516822169),(1581,828755250907390102),(1582,139102651064473),(1583,114362498097285),(1584,1080995315497418888),(1585,1040449725517054102),(1586,9224385468831423414426),(1587,1139510223473770644),(1588,828755250437603476),(1589,115465624150917801633890342),(1590,127008023019656),(1591,140752589668572),(1592,1062973769558466741),(1593,210015110307927),(1594,10330568541177731350553),(1595,14647106643978392584196),(1596,132505044287624),(1597,1153060607593439420),(1598,14430101639),(1599,720660063086346375),(1600,15101255815),(1601,15101239444),(1602,9297974257601169399932),(1603,1013431976714674336),(1604,9298239989223523713188),(1605,170430141087763),(1606,3925084980185476497832361012339842531199385632),(1607,76473782476094126723580058),(1608,14295400595),(1609,15503753380),(1610,1013430876397756576),(1611,123709354033300),(1612,981901280825409620),(1613,1108007568822427783),(1614,14295892166),(1615,732948758678933967724783665156),(1616,1013431976714698905),(1617,7932928713543084351635),(1618,846779546632364201),(1619,1126036811544150194),(1620,1135039063399170237),(1621,633901773564598946092073427106),(1622,139104933036257),(1623,1076486769141743812),(1624,1008890439305035872),(1625,1062973768954380456),(1626,1062973769558425768),(1627,9335174030110164943016),(1628,4612181467719021592608),(1629,9482747966750479745108),(1630,15385147560759206117436),(1631,981897982155882520),(1632,123709689569415),(1633,227055460081689),(1634,2793783),(1635,34714098371530974360876913147404806476809793323014),(1636,1950091627557437481),(1637,6789122479188201341073),(1638,124809670992077),(1639,15385147558008279416877),(1640,1720563080654151702),(1641,8153884266779054882836),(1642,27649343536),(1643,101165338640405),(1644,3210030734989714432004),(1645,101165338624136),(1646,13577312602188096593959),(1647,262472003526792244406432153644),(1648,10330361346455935025169),(1649,950360688592978068),(1650,1013411081496887319),(1651,11363577188362718978073),(1652,15089819494548301324294),(1653,139104932995287),(1654,139103388999853),(1655,14430150804),(1656,14295916708),(1657,68310360011387797246804053),(1658,136349710721158),(1659,252559716987521837668862312452),(1660,262463237744553761983627837444),(1661,3136216737648679845913),(1662,16577691861),(1663,1085498366040055973),(1664,19948751844240868136501252),(1665,170855674948147609082993459206),(1666,210014103593039),(1667,3579082729299831422996),(1668,29319808824936074953621524),(1669,210014103674967),(1670,3468379745756368805908),(1671,1008926177124515936),(1672,262470492037476332790507159556),(1673,1139532215585275928),(1674,67077121941551),(1675,1067474069577007252),(1676,6247145584145743035067464222392326),(1677,1040455773166313607),(1678,1918569482702643314692),(1679,119687567288493311217205314),(1680,1067476821644779680),(1681,120960574496901),(1682,1013418780964036744),(1683,89464347790445215033270289),(1684,115461750888668854173417566),(1685,262474119257666047147430658054),(1686,828750302635278483),(1687,828750302635253896),(1688,170431214952489),(1689,210015110439015),(1690,342311506039324676),(1691,20771479616327491572077834781940203566),(1692,130857387212871),(1693,841824919413288674461464182788),(1694,2804215883863232159750),(1695,1720431688813174823),(1696,1032565307809771293662220296258),(1697,1540282755446358035),(1698,815249400095998013),(1699,132506252263620),(1700,6896247072506069346554818867683349),(1701,1153054010859290777),(1702,53332152991766),(1703,60150036960040899428024454),(1704,76169005046208986663125116),(1705,227056332455986),(1706,1387137825308483604),(1707,1842030525804879918),(1708,2619671858843062804484),(1709,7305658333200229924999),(1710,12986944728737727963168),(1711,1153060609002840217),(1712,98967322140813),(1713,175925417607213),(1714,32947139699609123483566084),(1715,9335119953376042066052),(1716,13577312604388730732585),(1717,8043708269822869651508),(1718,1135026966690889852),(1719,1135030815786934396),(1720,1035947774888738918),(1721,1085491218409136281),(1722,981897982156111924),(1723,828750302635261975),(1724,15680241429891399876656),(1725,981897982156013608),(1726,1711436585126035509),(1727,12617964804666367746055),(1728,114859316620739711664037924),(1729,6491133664182224201560955526725638),(1730,1819512527668027438),(1731,8264952076524132671509),(1732,101167217795220),(1733,8855247886883912065045),(1734,12618455734966553337938),(1735,1040445326530584712),(1736,1085469776657326242),(1737,1013402835159793685),(1738,101166412406934),(1739,462835196014521888904536679894824343715846),(1740,7305698876042572267655),(1741,1067465824917815432),(1742,815235105438089240),(1743,69292256472921256682627201400486117382),(1744,549947482372173118310294888807235863068678),(1745,556758783676187675082959588704961205288966),(1746,3911115110478942609412),(1747,210014909112367),(1748,1013411082570768534),(1749,4259611131750837436435789586578192525781688386),(1750,11363685274753373192237),(1751,140752589652063),(1752,13577312604388730470447),(1753,1013402835159793812),(1754,8302039249149590962200),(1755,74357793383910846921818278),(1756,114362497957957),(1757,76171181955672715442585733),(1758,636377350784403881446568411272),(1759,139103388934313),(1760,136349710737540),(1761,9076883578784056729766),(1762,1117016417478754508),(1763,8892159402078050222216),(1764,1117016417613070540),(1765,74962256266693262055546967),(1767,770030744179842629739735072788)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2588912,get4 s2588912 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2588912 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6020eec2c105d5 0x60646081df000a 0x93a3f2c33b15a1 0x77c3f249fb8b26) (w 0x288654b824e8fcb 0x60408f87e50fe9 0x28820a6c14d1182 0x9fc1998ca515c2)) (q (w 0x24c0c0c2350472 0x4ac48d433383be 0x1f43af4a2180fa 0xf6c2cb4ad1810e) (w 0x19fa5bec5310a5e 0x2724049861f0bf6 0x1c343c84ca5829a 0x37462cc85509b9b))) (q (q (w 0x19142974dd38cb2 0x77c4d481809bab 0x1f963f28ca48303 0x23c24d4c2850aa5) (w 0x7e43a14ca5952a 0x17bc32c4dd786fa 0x376e4848dd985f2 0x93a6eeccc10a35)) (q (w 0xbb417982cd03b2 0x23fc0a04ddf9502 0x37862568aa891ff 0x32a20cdc15f0335) (w 0x14c46f1c52f06ce 0x187456785fb1302 0x37c1f34de583be 0x1ecc49c88e708b2)))) (q (q (q (w 0x10e431184df1196 0x7dc2a143e7895a 0x15ec69b459f8b3e 0x1fdc1f387ea9a6f) (w 0x18721f3cde503be 0x379e0ef82ef0bfe 0x7f417d8a8103b9 0x1e0c040823503d2)) (q (w 0x47c6e780fb021a 0x77606f80051026 0x7746f4c11f179d 0x379c6f281df07ce) (w 0x187a0eec14d0fca 0x36743d843e78cc2 0x3ec3d84de78eee 0x1ec41ac4deb8f06))) (q (q (w 0x37aa6f6cd8917f2 0x22c1f38de71bd2 0x5340ee81810102 0xf9c6f2414d8fca) (w 0x1f96093878e83bb 0x379625c84c9003d 0x34bc09581010f1d 0x6c46f7cda91452)) (q (w 0x4544af4df18126 0x37c4425873f1be7 0x53442b88550126 0x174c6e6834a9be3) (w 0x10bc3e281a30552 0x27c46d14df5880e 0x1ed435789391a82 0x375c69987bb0f66))))) (q (q (q (q (w 0x214c1258683109a 0x21540028439159e 0x37c43f0811f10ae 0x1cfc4254da3829a) (w 0x37c43f0811f1b46 0xf9c39fc14d10ae 0x23326d1c14d10aa 0x2fc43da89f11be6)) (q (w 0x1a0c5ad884d10a6 0x21543f084df0126 0x5346d1884b0e7e 0x5346d1884b1bd2) (w 0x1cfe26589b8829b 0xbf4561804b1a01 0x1a9c0d186fb027e 0x23346618d0d0e8a))) (q (q (w 0x128c43449b9823e 0x228c6e5842d09ae 0x2002434c4a30606 0x200610587d7104e) (w 0x139469587490cb1 0x22b23a4c4a90962 0x68c5a44d018aa6 0xbe40f482c11002)) (q (w 0x1abc37d870d05fa 0xa4c41382329003 0x82c1a483470346 0x4fc014845a9693) (w 0xc8417880df1372 0xbe40f482c11692 0x1c34105843905fa 0x24e43a286af0df6)))) (q (q (q (w 0x26e608f88cd0e7a 0xc0c3fa88690495 0x343654a814090d3 0x359622b8d650c6d) (w 0x2d226d1c7390f5a 0xbe40f482c11a8a 0x351638686fb05fa 0x1eb422b83611765)) (q (w 0x2ece0ef8d450e72 0x10bc052817f1b95 0x6840d188010fae 0x2aa44d888770e72) (w 0x37c07d810d08b2 0x47c10584391766 0x21a418187f503be 0x2eca400c3031146))) (q (q (w 0x10e40d28de101be 0x1fd440084ad023e 0xab41ee48018606 0x6b40fe8233031a) (w 0x93c1b788771362 0xb341678a970a62 0xcec26582f10c12 0x77c412820b01be)) (q (w 0x1e341e48b4890d3 0x1ce439a81e90e1a 0x373c22d8a9d05fa 0x1b741e6811f0872) (w 0xcec61788bd09ca 0x128c45188c103be 0x228c43487f5091a 0x34e445643c99182)))))) (q (q (q (q (q (w 0x23cc60f86dd8b32 0x17bc46e89090cb2 0xbf417c872f03d2 0x47c21c8dcf08b2) (w 0xcec2658c2f117a 0x1fd443489b90792 0x2f3c45188c103be 0xc0c3fa811f1002)) (q (w 0x82c0a68957000a 0x146c26b824a8793 0x6840d187c5085e 0x26e60338a9a9003) (w 0x1f1415480691a19 0x146c332842f10a6 0x1d2c0d68a590a3a 0x3a407184a309ca))) (q (q (w 0x24243a44b4989ae 0x1a9c195805311ce 0x1c445ac82fd0d52 0x92c5a48dcf027a) (w 0x212c08f88010c46 0x14623a4c4a310aa 0x135c42985791bea 0x17e43e489070c96)) (q (w 0x1984251811f0c2e 0x255c3f0874910ae 0x212c1058005029a 0x1c7a3a4c3c910aa) (w 0x307c32c80530a7e 0x3592400c8dd1212 0xbf440087a30e5e 0x38c0748da30df6)))) (q (q (q (w 0x1f2427184e50872 0x307a400c623023e 0x237421780911776 0x11640d1872f0f8a) (w 0x47c21c88011552 0x2d262658c6e9003 0x200442b8b598cc2 0x47c00287c909ae)) (q (w 0x53410589570fc2 0x1d241e488551096 0xf243f0811f179e 0x536105814d12ae) (w 0x14d21e4c4c91b89 0x35aa3a4c58706ce 0x370a400c4b91bca 0x35d25d9c24f02fa))) (q (q (w 0x30f25ddc4b7098e 0x704161836101be 0x36c2617cd73036e 0x24dc5e04d398536) (w 0x35163f9893791b6 0x55461580f515a1 0x4ac53c4ad1836e 0xea41fa83969857)) (q (w 0x16642a94d65874a 0x35ce6e78bc09ad7 0xdbc29a4da3823e 0x57c43b4db183c2) (w 0x6c1b383a29b87 0x21dc4d8805d015e 0x37162108796815f 0x360a6e5c2c30f41))))) (q (q (q (q (w 0x15a6f0c70d0d0e 0x1b7c16e85270d1a 0x1c9c4f7876d1446 0x1394271898f1a82) (w 0x1f2437986f70df2 0xca421c862305f2 0x21d408a85278586 0x1fd2346c8c1029a)) (q (w 0x149c333811f185e 0x53419488750872 0x123a346c68d1182 0x1bb446e86ad1346) (w 0x350646d87278dca 0x1a0a6f8c6071401 0x149c0a64df3860e 0x36a26fac005022a))) (q (q (w 0x142934df7860e 0x15c37e87289bf3 0xb0c12681231bc2 0x14194843901ca) (w 0x1c1452946fd8c46 0x37844c787ad0f76 0xb0c091812105ba 0x1bf4529c6230652)) (q (w 0x82c6fb8d451bf2 0x3516002814d0652 0x3506075811f1a81 0x1a343328df51a89) (w 0x49c4f1875e9a8b 0x278e0d683070256 0x278c3fb80eb1b9d 0x53408a82c305f2)))) (q (q (q (w 0xc1c56849e390f2 0x37de0758da295a3 0x21e44f18ad10fee 0x1a360a6868d1a8a) (w 0x5cc0b18ddd10ed 0x33e06781b10202 0x5ce0f0836f17f5 0x372c043836f1b19)) (q (w 0x278e21c81151b82 0x2612568caab0fea 0x2b4437480df0126 0x2aac19484ad0fea) (w 0x1a340a688c11146 0x2a26544813c930b 0x1c9a568c3071b29 0x361c3f582dd023e))) (q (q (w 0xb541618df515a2 0x53419489850d1a 0x9fc1044d45800a 0x372e11c82350413) (w 0x13c6eecde10f75 0xb0c3df8bcf18e6 0x12b419486e901ca 0x82c0028d451beb)) (q (w 0x4545e74d45829a 0x22944c283071b2a 0x289a4c2cd450d1a 0x13744b784ab005e) (w 0x2a7468487271552 0x3ac0d2811f11ee 0x21e44c287f71bf3 0x53421c8d45114a))))))) (q (q (q (q (q (q (w 0x16844ba468d8d1a 0x12c42548974930b 0x37ee06f8a989a8b 0x1c7a6cac1151b29) (w 0x294c45e4dfd8b42 0x149c08a8d93185e 0xca443a820b0872 0x1fd4451814d1182)) (q (w 0x278e4f1814c985f 0x37fe51b890b18e5 0x5341948ad50dd1 0x278c04988c1095a) (w 0x35024f1c7f5185e 0x23040a6832910ea 0x109c29149e393c6 0x30be1838ace95ab))) (q (q (w 0x148c27584c9197d 0x35062168bcd0a42 0x334a700c11f0a4d 0x47c290852309ae) (w 0x5346a080eb085a 0x6b44f18c2f0d1a 0x35061bb83a299a7 0x247a701c1ad1831)) (q (w 0x149a702c9e30d1a 0x53410587f30dfa 0x294c29346fd800a 0x82c70287f30dfa) (w 0x149e6698005029a 0x149c37ec91f0fed 0x368a293c9e30d1a 0x53429380eb000a)))) (q (q (q (w 0x37d448f87ea8a4f 0x144f1868d0416 0x149c0a68e01029a 0x1a3437e4a53800a) (w 0x21e46fc8a5313c6 0x10e42938a53114a 0x7241184527829a 0xde4688468d838e)) (q (w 0xddc6b549e386fa 0x334e20885d094a7 0x12fc22b8b691b71 0x263c6cf4da38946) (w 0x166429f8d009b3f 0x340632e81e906ee 0x2c543eb4df58932 0x2c5a6fcc2930552))) (q (q (w 0x1f5c21280bd097e 0x209414982a91bf2 0x2c5e154834a817b 0x12ac5134df9834e) (w 0x57435886b6944f 0xc9c19181d5094a 0x116400181210196 0x24e46cf82dd05be)) (q (w 0x32e21c82c3131e 0x22b20aec0ab0189 0x1e3466e46b19ad6 0x285c13d8cf70f6e) (w 0x526b5c6710d7e 0x10542108321138e 0x132c05e851b1712 0x37c6c981151b82))))) (q (q (q (q (w 0x12ca05ec1b10126 0xb7c22d8459005e 0xbe4379898f1272 0x2824e3c2c30872) (w 0x146c0c4842104c2 0x132c06781010fe2 0x266419081cf0466 0x6c404982c3187a)) (q (w 0x174c19383e884c3 0x10bc3eb82a9068e 0x9841b083a9080e 0x1bcc3c48a1703d2) (w 0x4840e08d9f0e0a 0x2f44e381150246 0x10e426b84e509c6 0xb0c43a85270c6a))) (q (q (w 0x228c0d88093029a 0x19740f486dc87d3 0x285c5208bf10dbb 0x367c379873d0f66) (w 0x48c0908d930f13 0x22f41f487c9022a 0x149c21c88a30cc6 0x1fd40a682c310ea)) (q (w 0x1cd43c685d287d3 0x29f422b857f0542 0x29644e888450766 0x15fe07680e500ae) (w 0x32c22c8001144d 0x15fa2e9c4391272 0xbdc6f08cdd0646 0x1ce437d88450586)))) (q (q (q (w 0x274422b87350f1a 0x137c1f4457f80ae 0x126425583ee944f 0x24e451187bb08ae) (w 0x10e437986f90df6 0x1e863d088cc87df 0x10440d389471bf1 0x197429f827a99bb)) (q (w 0x126646e89090932 0x13dc18d8b69015d 0xf94139862d02be 0x27446d08651030e) (w 0x115c19083270946 0x1c0c372872f1b06 0x21d41f78a170932 0x48c08a843909f2))) (q (q (w 0x161423782c30f42 0x1bec24c8a16815f 0xf1c281875d0ea2 0x36c405784550cda) (w 0x15c06f820b0b0a 0x48c33886bf0cf2 0x21d407682c30f42 0x6a427c866b01ca)) (q (w 0xfa43fa8527029a 0x37d450b40af944e 0x32c379873d0f66 0xfa443a8bcf0246) (w 0x2bc513820b029a 0x1cf46bf813e815f 0x1a3a1f4c11d0d52 0x9c03a81d50d72)))))) (q (q (q (q (q (w 0x1d609e813f0346 0x116c22c80030965 0x1d435489391b3e 0x10e416e8a8b064e) (w 0x116203ac0eb0e4e 0x1d224cc45b1176 0x21d431a820b0586 0x149c271814d015e)) (q (w 0xb746818a8a80eb 0x24e424c44b381d6 0x2bc08f807489ef 0x1d427b83e880eb) (w 0x18d421c84e509c6 0x2bc29380eb10ea 0x174c22d4075829a 0x10e409e86a91272))) (q (q (w 0x53407588750416 0x2bc0d284d909ba 0x1d6057811f00ea 0x116c45d85a11a09) (w 0x1cf451189390f72 0x3ac21c88cd124a 0x22f40a68635023e 0x1d429388a30cc6)) (q (w 0x34921f4c875015e 0x50c0d187d7104e 0x46408e83771a7a 0x116c247847306c2) (w 0x1ed4357893913e2 0xeb44d687bb0f66 0x82c21c88a307d2 0x53405780eb10ea)))) (q (q (q (w 0x69447b43ad80ea 0x46469e43e981d6 0x47c1f4448f823a 0x5340578075075a) (w 0x2be5a488a280eb 0xeb60fc837d154d 0x1e5a1f4cac91145 0x35aa27bcbcd09d6)) (q (w 0x129422a884507de 0x15c07680e50416 0x134c063453f829a 0x174e27189c6818f) (w 0x2dac483842716c9 0x17a43178d908cdb 0x20942c2866d120e 0x2bc1f484f68cdb))) (q (q (w 0x2be45187f50362 0x137c27bc52700ea 0xbdc6808a408d1f 0x367c379873d0f66) (w 0x21d421c8c1b01be 0x196a35cc1a90586 0x25c431083211bba 0x140a35fc2c311ea)) (q (w 0x1eec2038bf10a7e 0x28646f081bf0eba 0x21d4293820b0642 0x48c16181a9104a) (w 0x1f5c0468bcf0242 0x53427b868f19ba 0x10640df47278fea 0x18b42c98797049e))))) (q (q (q (q (w 0x1c9c32786530c5e 0x6a441280df018e 0x22f466e87d7011a 0x2f3c09181210d7e) (w 0x82c293887500ea 0x1fd40a684f70d1e 0x82c35f88bd0f12 0x1a3c03a88750a4e)) (q (w 0x48409182c30872 0x1c9e27b814d179e 0xcd450c8d911349 0x2db46c888f8866b) (w 0x124219ac585066a 0x2fc42bf87b30c52 0xc3c456836102b2 0xff412785530746))) (q (q (w 0xc6c04c82250802 0x10640df80bf018a 0x82c0768a590d6a 0x48435c81a910ea) (w 0x128c5e781150246 0x2ac3fa808d07ca 0xcd445e8cdd0fae 0x1e5c347882500ea)) (q (w 0x149c39384d3097e 0x56627b814d0872 0x20bc281840d17f9 0x24243a98327044b) (w 0x1ce439789391bc2 0xcd445e815908b2 0x128c26984bf0f2e 0x2f3c09181210e4e)))) (q (q (q (w 0x209443a85270416 0x13dc161868f00ea 0x201a0acc439029a 0xc3e4c789391b2e) (w 0x192a248c34d0e0a 0x13de2c883670e26 0x1c44554848b11f5 0x10540d18797153a)) (q (w 0x270c28f87d70842 0x21d431a843909ae 0x147e45181ad023e 0x47c2bfc2c30f41) (w 0x228c265851e8d1f 0x239228fc68f01d6 0x47c28f86b5834a 0x5340ac80750a4e))) (q (q (w 0x19846fd87ea80eb 0x1faa0acc0750a4e 0x5642e9811515a2 0x149c31a80750cc2) (w 0x47c2e94159829a 0x5340ac80eb0a3f 0x1f220acc5270c6a 0x1a3c3f583071b2a)) (q (w 0x1d40a681590cc2 0x1ae626f81598a4e 0x1044154875714a9 0x53435c857e8e4f) (w 0x1d41838d950aff 0x22ee54f86f28f13 0x23e65f88d9f0f65 0x9ea47dc2c30872)))))))) (q (q (q (q (q (q (q (w 0x115c1f7872f1212 0x24ac281427b8872 0x32fc24588451ad6 0x14fc13d83611b1e) (w 0x1b0c02b820b0fda 0x48c076827b8cf2 0x2440638121000a 0x33743de857f0356)) (q (w 0x1ae403a865f0fe6 0x1f740a6815901be 0x26ca1f7c5270f12 0x1bec1938323178a) (w 0x14fe5f887bb1bc2 0x82c076867907de 0x48c16180050d72 0x1fcc0a6857f0242))) (q (q (w 0x149c03a865f0f12 0x1bec1d7823487df 0x116c4cc8739039e 0x30443d98b78875f) (w 0x1fb4361c0051b3e 0x1e243f983ef11f6 0x149c03a865f0872 0xb0c00286b902b2)) (q (w 0x15fc0908123029a 0xfbe08f87c882b3 0x361a0acc6b902b2 0x135c26f891f1692) (w 0x56403a852705aa 0xc1c2a5457f829a 0x6b44b646b981be 0x1ae46c387f30996)))) (q (q (q (w 0xb5416187a1022a 0x3ac0ac80750a4e 0x377235cc57f029a 0x1e845f883210246) (w 0x183c16186890fda 0x247c6c386170bf2 0x1d416a820b0d72 0x1407281590a4e)) (q (w 0x1ae62bf814d01d6 0x1e260ac891f00e9 0x1afe19a8d130d7d 0x1f743f98bcf0246) (w 0x564293820b0f12 0x534075800501ca 0x9ea483c6b90afe 0x140768bcf0246))) (q (q (w 0x6ac04880c701ca 0x1ae42bf8cdd0f7a 0x1e243ee80df120e 0x14fc293814d01d6) (w 0xb0c5e781230cf2 0x142bf86b9120e 0x53410580e501da 0x9ee26b8e02818f)) (q (w 0x15fe577822d1899 0x290435ccd9f0e79 0x48c090857f06ee 0xb0c2fd827b0f42) (w 0x1fac3f98b5b0c2e 0x31c0ac814d0872 0x1e242938075000a 0x15fe26b8b4884f7))))) (q (q (q (q (w 0x53413d851f0d1d 0x9ee29380c70c6a 0x1b0c28fc91f0fd9 0x1a3c16184390f13) (w 0x2f3c090812309be 0x285c69f8a40920f 0x32c379873d0f66 0x137c00280c70416)) (q (w 0x53413d8bcf0246 0x1d40a6827b120e 0x2fea13dc0c702b2 0x22dc3f6474d8e9a) (w 0x1ecc18386170c1e 0x11c46cf861f0ed2 0x174c08f81230242 0x149c03a86350872))) (q (q (w 0xb0c13d80c702b2 0x147a238c005029a 0x48c09088f9146a 0x10e4238868f0f42) (w 0x9ec063815900ea 0x11c6002814d0586 0x48c09088fb0f11 0x11c426f8bcf0d1e)) (q (w 0x31c13d82c3000a 0x56403a814d0872 0x5660e78748818f 0x9ee06c815f17b5) (w 0x2082238c11f0d69 0x742293c1c7189a 0x48c1d641d183a6 0x11d457e8458875b)))) (q (q (q (w 0x1b9437688dd1346 0xc4c0e846b58872 0xc4e39c872f0df6 0xc4a3c4c99508b1) (w 0xb7416f81d311de 0xc4e16187390d0e 0x153c0f48377154d 0x1bec69848b78aa2)) (q (w 0x367c3798d3091df 0x23ee161800511f3 0x16cc20084030635 0xa444f48ab48637) (w 0x100e2dc828b051e 0x187a483c0511bf9 0xc6c201492b860a 0x25b618286828807))) (q (q (w 0x323a4cac9ff08b5 0x154a4ccc4eb136e 0x2b3c42949ad8b5a 0x9940f349b79096) (w 0x27fe65a8ad8938f 0x14b401d86430319 0x70c3cb403b8a62 0x7bc5124a278c5a)) (q (w 0x168c4ba4a558246 0xdbc080803a953b 0x24243a982248077 0x14b46b38530844b) (w 0x1f5a5b2c36115fb 0x7942984b6b9996 0x17c2aa4b7986de 0x2bf40118d3a97b7)))))) (q (q (q (q (q (w 0xd844d181230242 0xb7461e86ed0d6a 0xb5421c88a10586 0x12fc2698d7a8d6b) (w 0xdbc0f08c929837 0x1d9c4848c6a991f 0x1b9446f8c8a98d7 0xb0c1d682dd11f6)) (q (w 0x155247dc43903e2 0x10645954cb59b6e 0x58c0af809b0f2e 0x26b2665c187031a) (w 0xd9c50949ad870a 0x16362c6824e9427 0x24ea627c5ad189d 0x226a680c0eb034a))) (q (q (w 0x16c42f04d038d12 0x344e4cf8a8c9a0b 0x17a2692c9df0692 0x17ec4ff425f84be) (w 0x27fe32f85850bf2 0x10e422c88ef0e71 0x359e00781e69a7f 0x35ae32f89ff0c2d)) (q (w 0x2da4659825f0a5d 0x194c32684bf0c02 0x34143cb425f8b0a 0x23d426984bf16d2) (w 0xcf450c8cb30c02 0x35ac412858504be 0x18b425f865084bf 0x294e0f48a529a0b)))) (q (q (q (w 0x34c450b86dd1415 0x137c379873d0f66 0x1b7466b8d9e8dbb 0x29543fa81150242) (w 0xc2c1618471179e 0x97c33188a309be 0x10e46b5887510aa 0x97c6b5883e84bf)) (q (w 0x16640f4855284bf 0x2a3432e837705ee 0x1bec46e89091416 0x1b7626f87390e5e) (w 0x99e0c6803104cd 0x1cbc48484df1519 0x1e2466bc43908b2 0x9bc0c147898872))) (q (q (w 0x24e459c8d3a84df 0x35ae3dd87b30d5e 0x2b240e184eb1af5 0x35fe26581ad1692) (w 0x363e20a84f10a31 0xd1a4c2c5a31309 0x15343e14d938e0a 0x36565e78cdd022a)) (q (w 0x16441ec8a5f1325 0x9cc4ba499389ee 0x1c1252fc24f07ca 0x12441a68351100e) (w 0x27ee31789fa8923 0x12426cbc3090c3d 0x10e453b811d0232 0x20262c888088923))))) (q (q (q (q (w 0x90e05082430681 0x193c1a0c6210cb5 0x35745054a778642 0xa7439e875316ae) (w 0x29dc248830f052a 0x342445888711ad6 0x10e468084ab0946 0x69447b8119023a)) (q (w 0x35ac32d4a7789be 0xc843278621034a 0x47408c82a50922 0x340447b8a770946) (w 0x1426f8439034a 0x29de6cf86f28923 0x7c452a8a170242 0x28d445582c3179e))) (q (q (w 0x2d5e00284df0872 0x18bc2c98a5f197d 0x13dc32786530c5a 0x1fbc25184ab094a) (w 0x24e411244f78fba 0xc8c27b84590e5e 0x137c21c8321064e 0x1fb2112c7ef000a)) (q (w 0x13de2cc859b1822 0x89611288fb0fd9 0x14437d8d5303a1 0x249466b87390e5e) (w 0x128c22c878914c6 0x10e419083230c9e 0x364a028c00509be 0x10e416181231b3e)))) (q (q (q (w 0xa940288bcf000a 0x128c09089248f13 0x23ee26f83210c9e 0x2334044803f0c35) (w 0xd8446e8bfb15fa 0x23ec16e8c3d0dca 0x17e42fd8789058e 0x2d5c51a82250c2e)) (q (w 0x89626f84390922 0x48c5f880cb0f65 0x20f451a8837179e 0x89600284df044a) (w 0xd1c32d862100a1 0x4846cf87050f66 0x10e41618bcf0246 0x34fa028c00509be))) (q (q (w 0xc843278d030946 0xc3c6c944918bf2 0x22840d886b4861f 0xa94002830e8c37) (w 0xa945c481230242 0x17ec18484910c36 0x10e430b8a350c3e 0xc3e12f8005044a)) (q (w 0x6c45e689991af5 0x365c2fc85fd1326 0x89418788350c2e 0x1f52112c25f0872) (w 0x237c2a68703051a 0x22ac5e78d31022a 0xc3e06f8d8b146a 0x1eea248c73b042d))))))) (q (q (q (q (q (q (w 0x13dc3f6865d11de 0x1fc4ae80208c37 0x17f42ff808f0112 0x186c0d48617029e) (w 0x28d45e78cdd022a 0xc3c26f80eb01be 0x19744fb8a16861f 0x186e6c285a303d6)) (q (w 0x20f435acd950fbd 0x3ac06f84df061e 0x14742758b84861f 0x132c0db88091b1e) (w 0x1cee30b85f91142 0x34c43c4c9f717e1 0x20244da889a9013 0x53c0448afd073a))) (q (q (w 0x28d43e481a9022a 0x185c30f83090bf6 0x2a443788296873b 0x193c2ad83ad1a62) (w 0xb6419383231a06 0xb6a14bc2c30642 0x19544c78b4d03a2 0x237c4848d5303a3)) (q (w 0x48c38187050cf2 0xb0c14b8b89068e 0xc2439d82a5073a 0x185c51a861f0bf2) (w 0x39407680df0872 0xa5e18780eb000a 0xc3c14b8d7f1069 0x22aa112c25f044a)))) (q (q (q (w 0x1ecc698865d186a 0x29540908d9f0de6 0x137c21c82c3179e 0x100c6084297800a) (w 0x1ecc2808a9e861f 0x166c5f8831715d2 0x11621cec2a50ab6 0xc4c2d086db13a2)) (q (w 0x1974193832303d6 0x1ecc1a38a17167a 0x4846cf87050de6 0xb0c5e78a551012) (w 0x137c21c8297054a 0x123c22d4297800a 0x10e4353872f0286 0xc9c523448f91ee))) (q (q (w 0x123c4848bfd151a 0x6946808d090956 0x123e00284df0872 0x367c41b87b317e1) (w 0x4540908123061e 0x1f7c1618bcf0352 0xa5c41c883d091e 0x137c330843908de)) (q (w 0x8c57e4297800a 0x14a422d8d3b06c2 0x2024090889b0626 0x10e416187c914aa) (w 0x123e44e8861106a 0x173432ac3cb10c5 0xc4c24c46f18bee 0x48c6cf86f31a62))))) (q (q (q (q (w 0x138c16185d30242 0x218444e848f09ca 0x10e414b88a1106a 0x34c214bc6610c6a) (w 0x1f54455828d12c2 0x2f3c08a854d061e 0x11bc41e8d8b0352 0x19e430d448f81be)) (q (w 0x137c00280e501da 0x1cee26f8a548c37 0x15bc2b68bd11679 0x10e416b873b0c36) (w 0x2fc448342d789be 0x242450588cd0cba 0xb5c1a3870311ba 0x1407280ed0872))) (q (q (w 0x123c35a82a509be 0x3ac06f866109be 0xe6c57e42d7852e 0x14a4307854f0112) (w 0x45444d8403029e 0x228423787c91012 0x2dc1a5448f906a 0x9f438182170146)) (q (w 0x285c37b88df0d96 0x361434985a303d6 0x2de152867914b2 0x14a43078377173d) (w 0x48c0f7889b154e 0x186e41a8047075a 0x74205bc2d9016d 0x1c0c38288df1212)))) (q (q (q (w 0x186c33c80b7068e 0xb0c0d4848f09ca 0x20d46c3889d054a 0x39400282d71142) (w 0x198414b80df01da 0x2de12f8439044a 0x21320e8c06b0281 0x10e451a8225873a)) (q (w 0x2eaa14bc4df10a6 0x15343e242d7854a 0x2f3c393848f822a 0x28d43e0884d0ab6) (w 0xa5c06f82d70fc2 0x23f214bc4df10a6 0x2f345dd851d1592 0x212c6cb81b10c37))) (q (q (w 0x2dc415825f052e 0x19846f4884a852f 0x1f140d7830e8d27 0x11bc5e78cdd022a) (w 0x1f8442584df10a6 0x214c21c8693044a 0x896330884b09be 0x137c5e78cdd091d)) (q (w 0x89406f82d70fc2 0xa5c330884b10a6 0x2de12f80b71056 0x286432789fb0ca5) (w 0x1e346aa86f0844b 0xa9439c87350d0e 0x13942718499052f 0x126614d8d84891f)))))) (q (q (q (q (q (w 0x148c29084c711f9 0x32ca263c1b10cc2 0xf8a349c645067a 0xd9c26984250136) (w 0x251c1a646b58b22 0xb643c946f1834e 0x1aec56b8ae88e4f 0x10646dc46bb89be)) (q (w 0xa94028473b870a 0x14627c866b117a 0x1fd23c9c1011525 0x215443a88b51bee) (w 0x48c1894809816e 0x1ce437d8a5d120a 0xec57e836108b6 0x6b44048137015e))) (q (q (w 0x21d445a84390642 0x215441f80511146 0x2dc294853704be 0x2b2c5b28c3c90c7) (w 0x14a442a830b0586 0x27140a748ef8362 0x202247bc08906de 0x228c21c886311de)) (q (w 0x97c42a883f00a2 0x289c3274809816e 0x1fd40db84cb07d2 0x344c52343e99146) (w 0x18d421c848e90c7 0x2ae41bc8296891f 0x1cbc46e890908e6 0x87214bc59b0ab6)))) (q (q (q (w 0x1df4033867703da 0x17341bb85830742 0x1b3c4f8878d08e6 0x1eec3da87b7080e) (w 0xd841e68bf1062e 0x123c14b845b08b2 0x18d421c83270646 0x7b62cd855b054a)) (q (w 0x23744848dab08e5 0x116c22c83cd19aa 0x18d421c848f052e 0x7b42cd855b054a) (w 0x22d40288809115a 0x22f442a883f10ea 0x2daa028c25f016e 0xc2c5e78cdd022a))) (q (q (w 0x3ac3fa80df0352 0x97c45e805109be 0xf720f6c0b710aa 0x53c133808f152e) (w 0xec57e8dc1031a 0x37c190852907d2 0x7b445181b70996 0x215402880eb0fea)) (q (w 0x35dc5c4403b816e 0xec133c8550616 0x97c45e883f054a 0x7b445181b701be) (w 0x215402880eb0fea 0x314c2fb403b816e 0x1b3c635879109ae 0xc8c39381f30d8a))))) (q (q (q (q (w 0x166c2ad82a5064e 0x6dc01d88ad04ce 0x1fd40f688a30996 0x37c07580ed01ca) (w 0x215443a88b500a2 0x20fc12f88bd054a 0x127c227403b816e 0x252416e405181b6)) (q (w 0x198c6af40db8586 0x7ce0dd87f083db 0x149a12fc30718b5 0x199460c4267839a) (w 0xce61aa8338852f 0x1ca1aac6131705 0xd4c38f4073800a 0x113e1a98d3c87d3))) (q (q (w 0xcca00bc01702d1 0x36246ef41698602 0xcce1a98d2a8603 0x278a247c5691a6d) (w 0x48c6eb435386a6 0x149e0d58cca893f 0x31422c1c1471b19 0xcec4bc471f8672)) (q (w 0x113e026844e8e4f 0x9aa0eec30303b9 0x183c30c426b81ea 0x23be3308a349013) (w 0x259a47dc377073d 0xc14516833b0206 0x24960da8156920f 0x251e2c28c7115b1)))) (q (q (q (w 0x14bc38485791af1 0x25761b38a829293 0x313c6038c050c5a 0x197c30c8585128e) (w 0x100a4a3c5290c1e 0x1c3c55a8b9f00be 0x264e294860f070a 0x29455a805f032d)) (q (w 0x58c0b283bf071a 0x264c687862d097e 0x23bc40986b50356 0x1f243e784d702cb) (w 0x14a45bc89471232 0x47c5e7846f11de 0x68426b8296832f 0x26660d08af29327))) (q (q (w 0x17a42f08285049d 0x7c46e782fc936b 0x2f3c44d889d138b 0x10bc1d349e3823e) (w 0x2e330800a93f7 0x65e002819713c6 0x1fcc0d082a50d75 0x14a460889470806)) (q (w 0x25b43f58bcf022a 0x100e237860f11de 0x180420b8ced1369 0x2a943268b6d197e) (w 0x24ac3ee833b1322 0x2dc0cb85850cbe 0x251e0d88bcc8d77 0x264621c84df0739))))))))) (q (q (q (q (q (q (q (q (w 0x24bc3dd85f314e9 0x1cc2497c59b17e2 0x193432785790946 0xb9c4a483468e63) (w 0x17e42fd87310642 0xa942cd86170c3e 0x24ac3f687f30ab6 0x65c20186bb0872)) (q (w 0x5243e84731816e 0x2f3c66e8305022a 0x226c3f688ab09be 0x1fcc4c887ea9293) (w 0x1cc43308949120e 0x2dc0cb84030d76 0x100e46f8dda832f 0x1f2441a84d716b1))) (q (q (w 0x24aa35dc11f179e 0x5243e147318cbe 0x137c5e78cdd022a 0x20f44958661106a) (w 0x1aec3ef83050e62 0x17420cbc0b7032e 0x18bc2c645d18caa 0x163650c864f0ca6)) (q (w 0x47c5e785d30d1d 0x1a9c29d8bac8cab 0x186c0d088f10e22 0x1984477814d109a) (w 0x2f3c32a884b109e 0x1afa0a6c635023e 0x1f74002820b0cbe 0x282c29d87ec8d1f)))) (q (q (q (w 0x1bcc39e86c3142e 0x10e43f780c70196 0x137c16180050416 0x2b445e781210246) (w 0x285a35dcbcf022a 0x1ae4520853b14ee 0x31c00287a10242 0x10e416183ad0fde)) (q (w 0x1984477851f0afe 0x1afe35d83070fd6 0x16441cb8bef0869 0xe941d4852d07ea) (w 0x1fac04983af06c2 0x187c30e86610bf6 0x1aec35f868316b6 0x65c0a6843908de))) (q (q (w 0x11d408a8ad0875f 0x1f0432e87b513e2 0x24843418b5b09be 0x5341d787e1060e) (w 0x65c10584390c6a 0x2040458dea829b 0x2f3c18183e70302 0x22c6f343af823e)) (q (w 0xc0c0c080930102 0x65c0a683af875e 0x21344048852829b 0x9ee0b1827a832f) (w 0x2d240e18ac91b69 0x195223ac4cb035a 0x53442a87f50c6a 0x1aee2758dc88cab))))) (q (q (q (q (w 0xddc0f4853b0d61 0x1ecc5058a170cba 0x10e406586b90de6 0x48c26f82c310ea) (w 0x1942065cbcf0242 0x82c065453b8c02 0x228c0a688b500ea 0x32e0a688550076)) (q (w 0x16e2336c6630cd9 0x36641d3855307f6 0xfee1c6820100ca 0x323c6e081c119ea) (w 0xe9235cc0930362 0x9844b5836100ba 0x2fc40f484d7019e 0x24c37987b3142e))) (q (q (w 0x1760d881c119ea 0x172067c5d30f91 0x1ae445683ad1b3e 0x22f40678121022a) (w 0x10e416184cb0cda 0x13e401d86550362 0x18d443a88550196 0x1c4c328405d829a)) (q (w 0x24ec22d84a306c2 0x17431a873e8197 0x11cc1b08d40819f 0x10e439c874508b6) (w 0x5341f787f484c3 0x2f3c06788a287df 0x33e0a687f5023e 0xaf41c682031351)))) (q (q (q (w 0x14a45bc8ced10ee 0x174c4e288ac8ba7 0x1f5c21789791656 0x22d441f830d1232) (w 0xcec5e788a310ea 0x1fd408f805d019e 0x170c20145d3829a 0x47c4788ca50d4e)) (q (w 0x1f5c26587f08807 0x1d420181a10346 0x135c06788bd0ba6 0x47c5e788a307de) (w 0x33e0a688b50fea 0xc463f8dc3030d 0x6c408184cb0676 0x108420a801487df))) (q (q (w 0x14a436e89948807 0x24241a045c38872 0x32c251872f0ca2 0x32e26f84391a0e) (w 0xbdc22d87af1519 0x9841d186fb06c2 0x32c0d387d7011e 0x22b40f8816f06ee)) (q (w 0x5a441f84390b86 0x2da426f80cf104a 0x17419d85851a0a 0x198c05740cb829a) (w 0x33c09b80cb1146 0x1cec22d40cb829a 0x2a9435a86dd0f2e 0x19ac21c839d115a)))))) (q (q (q (q (q (w 0x137c66e87d7011e 0x5a441f80cb117a 0x534451882500ba 0x315400a40cb819e) (w 0x37040c98163013a 0xcec1f7818d030e 0x5a60d881030996 0x53402e80cf0196)) (q (w 0x32e5b8854480bb 0x662067c55b0431 0x218c1a4414d82c6 0x66602c83a28327) (w 0x47c49a85f3154d 0xe341018ab484c3 0x25242ad821e8407 0x1eec18780ef0d9e))) (q (q (w 0x13dc574865d0342 0x1fcc15282d508de 0x48c064811509be 0x9640eb40ef979e) (w 0x1b2c3818219068e 0x19e437b88df0d7a 0x7c42ad849f05fa 0x300c07741d79136)) (q (w 0x3432077cde90fbe 0x59210fc0710346 0x1f3c0eb852916f2 0x1f2415284d7043e) (w 0x38c08f8c031142 0x3bc3f5883501d2 0x11bc05b82d5000a 0x2ba2077c05d0872)))) (q (q (q (w 0x6845758bb10a72 0x5440b78067011e 0x2f3c08a894902a6 0x59626f8305026e) (w 0x4543e181af02a1 0x59441e8bcf19ba 0x25b418280df09be 0x6845d841658e62)) (q (w 0x75e0a9815100ce 0x22412cc36f0749 0x49c3a1878306ee 0x156c0eb81150256) (w 0x226c45081f1054a 0x1cc44b68165106a 0x37c21c80b7060a 0xcba077c0ef00ba))) (q (q (w 0xd2414a829d167e 0x1c2c3dc81a5103a 0x18d43fa80eb0272 0x137c41f88b500ba) (w 0x282c149849082cb 0x26b41c085e503d2 0x1e5c38c83e50636 0x14a42ae8a130ee6)) (q (w 0x2da42c285bd0a6e 0x23c6d1852683af 0xa3410b87d70526 0x1ecc38686cf1272) (w 0x14e41bb865d0f76 0x75c45681f102de 0x45402e80df0872 0x6a426f87c90246))))) (q (q (q (q (w 0x2f220ebc5851a0a 0x14b43cb8c4f0bf2 0x10e429486dd1426 0x1b1210bc5851a0a) (w 0x22b40f8821b151e 0xac01281d7042e 0x4dc02e833b1a3a 0x137c3e4812305aa)) (q (w 0x6540328dc283af 0xaf4140827f13d2 0x106405f80c50132 0x23c35a87970156) (w 0x337455287d70352 0x8c0eb88bd0cd6 0x1f2408a81231a3a 0x59409b803b05aa))) (q (q (w 0x3bc41f88a309be 0x37e2032c05d08de 0x3be0d38411128a 0xbf20b2c083029d) (w 0x2c03241d793ee 0xc34176400b816e 0x215419d89830c0a 0x37c3fa80eb0996)) (q (w 0x2de005806500ba 0x2c03284f9015d 0x1e5a057c0b7026e 0x1f5c35a85270506) (w 0x93c660811f043e 0x58c0af816110ee 0xa9441281ad030e 0x78c0f2833b0996)))) (q (q (q (w 0x37c3fa833b1666 0x198c45e883f00ba 0xec0058065015e 0x2c0b48064815f) (w 0x23ca005c0af0076 0x1960f8803b977a 0x237c46e867311fd 0x2de3818707015f)) (q (w 0x5862d38b771789 0x15820b4c65f1469 0x1a3c3bd8d8b0a7e 0x2f3c09180570cf2) (w 0x14005820b0586 0x17407680e50fde 0x1fbc06384df0fc2 0x1746c3800b1bd2))) (q (q (w 0x3ac0d6861a842f 0xa0610b866100ba 0x85c140866108e9 0x37c54c800a842f) (w 0x196210bc21700ba 0x15bc2b5856d17a2 0x2c1d782168503 0xdbc0408358842f)) (q (w 0xa0e5fc87b10302 0x1dd43388123179d 0x1d443a820b0ac6 0x2c07680e5116a) (w 0xaf62de821700ba 0xeb402b877b0ac9 0x82c21c85bd057a 0xb0c45a807510ea))))))) (q (q (q (q (q (q (w 0xaf610b805d0016 0x22b21a0c5370ac1 0x19e43bd83410a7e 0x137c5e7812300ae) (w 0x82c16182bd117a 0x22d4005807510ea 0x215407680e51146 0x1fd203ac21700ba)) (q (w 0x2c10589311bd2 0xa0c03a82171146 0x2c412805d01be 0x1b6a03ac075042e) (w 0x2f2141c2a10536 0x22f408a87c909ae 0x1d406f81ed1b66 0x17407587f50016))) (q (q (w 0x2f610b8855042e 0x2c05e886900e9 0x4e2005c21700ba 0x147202ec4df167a) (w 0x325203ac4b709d6 0xe341ad40bd882a 0x7b609587e48273 0xb7a10bc0930fe5)) (q (w 0x46616381191512 0x23f215ec8ef10fd 0x302a163c51d0e46 0x14b457e8643007e) (w 0xd061b589eb0c2e 0x27ac57e803f17b9 0x146a1c0c52906d6 0x13346bd439d883a)))) (q (q (q (w 0x1d5c28443af8976 0x3f4223898887df 0x1246464813c88eb 0xdd436a803f08d9) (w 0x2c1c08888893f 0x149e1918b528703 0x12661a484990695 0x14fe04b810f0319)) (q (w 0x1e5a2b0c52913d5 0x1dfa2b2c4bb099a 0x15b61a681430526 0x170e29481e10da9) (w 0x254a2e9c0791ab5 0x186e3648c1d14a6 0x23b232ac0fd0f1d 0x36dc55a466d81fa))) (q (q (w 0x8cc15685290ce3 0x80411982b90c1e 0x73c29f866d0f06 0x134416e82df0642) (w 0x1bcc45187cf131e 0x19c16189051852 0x47c09e81a1027e 0xea41b286ba8a7f)) (q (w 0x22243eb842f0a36 0x21fa347c8ef0996 0x30a4005868f0a7e 0x68c0d0813f00ce) (w 0x47c5c3811f027a 0x2374484861a8a7f 0x30a435384df023e 0x21543078cad1096))))) (q (q (q (q (w 0x30a229fc11f0a7e 0x47c1c088a3170e 0xe0629f83090d06 0xf9c1528bab1095) (w 0x215429b8309032e 0x65e29f83811056 0xe0619382a101b5 0x28d429fc1970fe9)) (q (w 0x13de27b865c8c37 0x26741ad468f89be 0x1f74647836b156a 0x7a404883fb09a2) (w 0x1bec4828a17022a 0x33743de868f0f76 0x1fac26f800b0fce 0x454187468f8fe6))) (q (q (w 0x1bec1a589050342 0xa9427b87bb0e1a 0x197c3f9868f0fbe 0x137c3f0846f0c36) (w 0x65c29f88ef0fd6 0x18043108dd2832f 0x7c1ac430f8bf2 0xdd41b883c30036)) (q (w 0xb6616c834689ef 0x283a0e8c11d03a1 0x14fe268862d088a 0x222430dc4d11815) (w 0x3342310c0df0016 0x18840cb468f823e 0x11141e1835a8c43 0xe341b68365088e)))) (q (q (q (w 0xe9c1d48467070a 0x2b740e4835c8d73 0xe6c30384470aaa 0x1ae4233846d006e) (w 0xfe468746b98c1e 0x10dc3038365116e 0x14fc35c898908da 0x288c3dd89bf09ae)) (q (w 0x37c48286f90df6 0x1344161811f0c1e 0x1afe0cb862111de 0x30b4361c9f7137d) (w 0x1afc364c4df120a 0xaf431046bf823e 0x47c36486bf0016 0x1c841fc8d74857b))) (q (q (w 0x1ae4303844506ca 0x23bc425898908da 0x37c005884709a2 0xaf615e8621032e) (w 0x284a35fc4cd1ae9 0x12ec35f46dd8c0e 0x19bc34c80f08d7f 0x11046a1466f800a)) (q (w 0x1c46064866e8d33 0x262423a802306b9 0x1ef4048866f07f6 0x337408a81230192) (w 0x1fcc30e83090d92 0x137c30787dd0fc2 0x1f9c31088ef0fd6 0xaf40cb80df0016)))))) (q (q (q (q (q (w 0x285a0cbc62102d2 0x4140cb43fb83d6 0xa9415487c28c43 0x186e310861a8e27) (w 0x6a052c0a5017d 0x2c4a05fc3d307f2 0x1b6c2d543d38246 0x2c30d88888b57)) (q (w 0x2c30d887f11de 0x188622284648c37 0x24411b47198976 0x1cc61838b5a8e43) (w 0x2a9c17d85f10195 0x98613085f50197 0x36fc6c889a5049d 0x17c62c286010c5e))) (q (q (w 0x7c4130c11f04c1 0x1cfe20a85188e77 0x2f023a1c4210a31 0x18046384757948a) (w 0x23d440c8971196e 0x17e465647738b0a 0x1e861e1835c8eff 0x1dfe261877f0c9d)) (q (w 0x1e3a3d7c2950695 0x2faa041c08300ee 0x348c233814f088e 0x4ac09383588f63) (w 0x134469187b108da 0xac412747b1820a 0x202634c866e8fcb 0x1d3a40cc3870749)))) (q (q (q (w 0x218e0d58b1515ce 0x1cda434c06f1125 0x41423648b780de 0x109420c8d7a9193) (w 0x241e303853291ff 0xea2129c2531a31 0x31da490c36b0126 0x12c52c49318242)) (q (w 0x1b7c6c28348926b 0x1ec60d487b09293 0x254e07380e10cf9 0xe8a0aec41902b9) (w 0x4e41d2497186d6 0x170c04980f906d6 0x27b209cc561038e 0xfd41cb801b0dba))) (q (q (w 0x24c4908719074a 0x541ae46dd86d6 0x71c0e689ea92f3 0x26560848b309323) (w 0x26761d4805b073d 0x269620b84230029 0x2a8a4d4c1b90fe1 0x34e24dac11d06fa)) (q (w 0x174611d829b0ba2 0x2b924e2c2a71a4d 0xbc24f1c6070bfa 0xa1411949e98a56) (w 0xaac33b86e0944f 0x259c32384668dc3 0x42c1828a2d0bfa 0xf046168be48c8f))))) (q (q (q (q (w 0x11fa1e0c4df023e 0x16b457b4a458886 0x297e27b846494a7 0x33fa531c0eb0279) (w 0x8fc1da84230b76 0xb24247863894eb 0x21460f5885094ef 0x19ba541c579178d)) (q (w 0x2a260028a590e96 0x2a364528665117d 0x1964548c5c1178d 0x1b9434389090f5a) (w 0x188c16182dd01b6 0x11b44ca84649527 0xe76278839c932b 0x73c54bc5250a5d))) (q (q (w 0x1b2c3b682190a86 0x153c03182049533 0x17ec5004a9f8aa2 0x12de25b8c6e9547) (w 0x18324e1c1b31385 0x2122552c1cb039a 0x11fa553c8470016 0xd7255cc4ed0706)) (q (w 0x13b45e54ad79752 0xd645a78d4695b3 0x6c00f8015170a 0x2d540058c9895cb) (w 0x2fec303847e95cf 0x2c4e01a8af38a62 0x5520b8c4ed02e1 0x17e442f4b15825a)))) (q (q (q (w 0x168432e464b8c96 0xa422f485f89c2 0x1d7435780e90286 0x3462599c7531272) (w 0x9409e457d8afa 0xdf413040258282 0xc9466f426183f2 0x9433e4b3d8656)) (q (w 0x1c1c46f86731586 0x2e42844b498e06 0x330c35387510282 0x24d40a040b9823e) (w 0x1abc56182fd004a 0xecc5c0875d0df6 0x29f436d80b909ba 0xd2c19583250532))) (q (q (w 0x2e608f843f0692 0x5045c0804b1a21 0x2b0c17e84dd004a 0x237c66186730eb2) (w 0x2e438187070e16 0x194a05cc11f087e 0xdc11945098cd6 0x2bda49ac1e10a62)) (q (w 0x23c3e24af78c1e 0x224093802096af 0x55c0a88bf7011e 0x184c1c28a5296cb) (w 0x124014833896d7 0x4f40a1845f08b2 0x2dc6088897e8093 0x11fa5bbc04b19f1)))))))) (q (q (q (q (q (q (w 0x11fa2ffc5ff0c16 0x28d25c1c35b06ba 0xca41a34b878cca 0x28ae0d18a2a9757) (w 0x73c2f78a830a69 0x2eb619482e105ba 0x15523abc2c30ead 0x184c1c481c9039a)) (q (w 0x68414b4bb1901e 0x277c4c988129777 0x188c16187bf13f2 0x33ac3c788290652) (w 0x742cd8761145a 0x264e30880190026 0x8ae0e381cb0455 0x286c3b281f11325))) (q (q (w 0x4c00e83070e9e 0x264e4be81cd0032 0x1e3c3b28af11a61 0xc1c182874f1436) (w 0x740e6862312fa 0x2f264c980190026 0x2084479855b1779 0x1bec3b687bb19d6)) (q (w 0x1d940f88d310dee 0x734182878f1436 0x4c30889c90e9e 0x20a44be801d0032) (w 0xafa4c9c9931792 0x9041188dcb011a 0x91c0e481c70032 0x90431a8b7c9793)))) (q (q (q (w 0x33da5bec1cd038e 0x2f2e02780c90056 0x28d2115c3050455 0x183c2a88bd18baa) (w 0x7340e3852f0392 0x34c40fc8d8297bb 0x1bec3438a1714ba 0xb0c31c87ad0e1a)) (q (w 0xca45ee87650c46 0x14bc2bc85851052 0x203c40281cd038e 0x2094115878f1326) (w 0x264e00e80130032 0x209429b83071791 0x1eec01d4bc99326 0x156c37b86fb0eda))) (q (q (w 0x2f243a781f11a62 0x64115878f0b36 0x264c410801d0026 0x19c2115c7dd104a) (w 0x8ac40b86718c1e 0x7340e488251326 0x139a115c7dd048e 0xe0c5ce44e79252)) (q (w 0x24a600c8013003a 0x264e0e681c71429 0xe0c49484490785 0x13d41e149299326) (w 0x24a424284810892 0x132464349299326 0x394076800c973b 0x704185400d8586))))) (q (q (q (q (w 0x39435141c182a2 0x7340e38a6a8d47 0x71c120852f0b2e 0x319c3ff4a6b839a) (w 0x71c0e580df01d6 0x150c5e185409793 0x7400988768a87 0x24415f4bc38032)) (q (w 0x2df215fc2350d1a 0x15b43fd468d8b7a 0x201c38286a91672 0x27ac298880b06c2) (w 0x39c0e681c9038e 0x1d4c2e88c8c8adb 0x1cd449c83e50f1a 0x10dc224845b0786))) (q (q (w 0x18fc2cd8aa51422 0x2ec430887650c2e 0x202c1b0800b0ec6 0x264c4f5852f0a62) (w 0x71c00c8013003a 0x20a440d8805039a 0x15b419183271786 0x15b6073868d034a)) (q (w 0x202c0058b050ec5 0x6944f245d193d6 0x1d3c0f8806f054a 0x2ec44be87650606) (w 0x27ac405800b0ec6 0x71c00c8013003a 0x2f0c3468829039a 0x1d3a2b6c56d0ffe)))) (q (q (q (w 0x4c30e830305ae 0x18fe5e18019003a 0x1a360e681c70a5d 0xafa39ac5bd14d5) (w 0x91c0e481c70482 0xafe0cb8bb08483 0x64009801d0ba1 0x820e6c1cd038e)) (q (w 0xa4c15482330122 0x71c00c8013003a 0x258440e41c98392 0x7243fd45d185f2) (w 0xb0c37f41c9854a 0x12c5e485d11586 0x19cc17e8c290282 0x2074381870711be))) (q (q (w 0x17460e481a5100a 0x183c15f863f1761 0x2e3215fc1371786 0x206c402882f0b36) (w 0x46c484878d0cfa 0x17443818709022e 0x7242b68805103a 0x7439a82bf0eca)) (q (w 0x72611580190026 0x184447281151251 0x11c455587631052 0xc0c3c789911016) (w 0x64009801d0482 0x16f45e1822b034a 0x205c15f8a6a8483 0x74120874f0ab6)))))) (q (q (q (q (w 0x16f411580190026 0x19840e641c98392 0x7260e488130e6a 0x292a0e6c4b50a39) (w 0x68c1a64241835a 0x68c67042bf8552 0x4c0e488768adb 0x2dc20e4c019003a)) (q (w 0x12c09f45d1898a 0x1cd62628a3a8c7f 0x11fa402c42f1495 0x15643b2480b8c22) (w 0x4b44d5455983d2 0xd6c40588769027 0x205e27781c906ba 0x7241ae835b0909))) (q (q (w 0x206c30888769037 0x343c0d28cbf1382 0xedc1dc83bf102e 0x18ea40bc46f0392) (w 0x2441d2481b8952 0x25de16189769253 0x15624c9c57b0c6d 0x2ba45478bf10b32)) (q (w 0x24240e4835b06be 0x2e0a2acc34b0e06 0xa942ac89ab89ae 0x29ae30888170392) (w 0x26ae30881c91355 0x156415489290041 0x1844535874f1356 0x205c0e4835b06b2)))) (q (q (w 0x4b4242402190ee 0x38c07486788ab3 0x153c14585b8902f 0x1c742a149298aaa) (w 0x202a4d5c7250e3b 0x16f4500480b89de 0xedc535c35906be 0x1d7a547c6350392)) (w 0xd641af8a8f15fa 0x2a960e4820b05aa 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,67),(4,9187325324955051303045),(5,16979255381),(6,767548819398301244209412349958),(8,127008694263955),(10,119860593524869),(11,8302021209458690121872),(13,119860593524871),(15,119860593524883),(16,968354193227153521),(18,1261025489527685125),(24,8117414157133347471493),(29,115465624150921100235956262),(32,7342691439533838475398),(36,56497869158019043824780075127055523860),(40,117661972979867),(42,1121523314164293729),(43,15089819494550180372486),(46,129671387903038291399876629),(50,115465624150921100235956265),(57,885524789128048197636),(58,1153060607929049248),(65,6641516997552507002932),(82,7674566190327542120583),(87,127254679916875366172639239),(89,67102983767830900373586054),(91,11843201526082977316871),(92,309517049934625056151176421393),(94,123709823770784),(95,1076480171736342663),(96,7674638250120938897544),(97,7674638256168252850309),(99,761166618121920597),(101,31435871731111196553953302),(103,89464680079540369936924708),(108,12081062043),(109,32988905996308),(119,62128917282833),(124,14295441555),(140,26296092093637178211598355),(154,1108007568553951367),(156,127007888580761),(164,101165338640529),(166,999919526551486614),(172,16174915621),(174,932341890627543176),(176,56631157473327),(178,5903647236803349586053),(180,139104932995303),(181,127008022667411),(182,7674768869354546274440),(183,463924093772152873),(184,9445746393866841620625),(185,16577273989),(186,1108003719927685270),(187,828761847977156758),(188,132504305672328),(190,1040433780048076967),(191,66800826099900788803485832),(192,1139511872942579848),(199,1121518367436087446),(200,1008890439170834528),(201,423371353878691860),(203,1139537711398584407),(204,936857587298918535),(205,999903581619511438),(206,495449291633590304),(222,12544348973408069525524),(223,7674633757517434462344),(224,9150395796464063398036),(225,1153045214430617760),(226,792359005287492328952507793468),(228,1335409),(230,9445746397715938058400),(232,10330568516987066195975),(234,1315075283132653572),(235,25703006230),(238,136904298635433),(243,810742502202318980),(246,810732055700734004),(249,1013431976714248337),(253,10847144907794660253702),(257,136904701239431),(258,95668787273862),(259,117112082825369),(260,126455716831366),(265,28137028738654647421836568972277260217357418250246),(267,1080956828496298008),(271,216195323780055057),(272,68725785681942),(274,1153060607593136290),(277,1335320),(286,1806001728584532012),(288,123709823836368),(289,7527131865269501272196),(290,262472608284849956897687650308),(293,68725785681945),(294,563012082741035061),(295,102266259734690),(297,51176616625321926943295184909249953798),(298,14020966716625668907040),(300,13288669317),(303,1121489226686472342),(304,468430991934038023),(307,16979878000),(309,999920074293977235),(311,8744603462786767601812),(316,170427658133519),(317,75566940541929766276989083),(318,15680227885003563122702),(320,7181320242),(321,1842034377115516977),(326,175928370339857),(331,1121528813467713696),(335,139104395755684),(349,2150190453584401461496005454520324),(350,9335092931777203462169),(351,1441214007192264721),(355,5192923324204900911046550241935412),(361,102266662445202),(363,508960090045620249),(364,1441181021038223381),(384,828761848916811924),(391,210023567122598),(393,56660493508314579588318321381830967302),(394,15385134029617613914138),(395,4169459613798282952752),(397,1076487318427402390),(398,131957435981998),(399,9298267022916855431323),(407,37480611392548597437677612),(409,32040297760945562395926534),(410,9445872508950059229346),(412,32039670540121858879045636),(416,76473745677183770099613864),(418,2213848006016092078100),(423,80273342496835),(425,262474421489161483201370275844),(426,8523395679381877997718),(427,26374619235),(428,887298196832829572),(429,896305396087570564),(430,950348591616016516),(431,124804368744580),(433,178125984538628),(447,1468220762757849094),(448,62125964107796),(459,1035945575865442438),(462,1013430876330262673),(470,463918595878305799),(471,9335047913926496157736),(472,1121518367436087431),(473,15053020595190753755202),(475,923326993851793540),(476,932334193106534532),(478,60479649800217),(479,986377388634980484),(480,56631359103001),(481,119860593524899),(484,136354543149262),(489,1396163716596441095),(494,108313439240333),(496,138554573168781),(499,139104932864184),(500,3763487110841554223108),(501,886471457437845056170932953120),(503,279807698175895012607363776544),(505,1261030437799796743),(509,170427859460137),(513,123709689569413),(541,27808430103891370167156756),(542,1387177410411536409),(543,4612122917624860639254),(551,342312608973602825),(565,1022438075987951764),(568,436896998315434009),(570,16980287635),(573,15680241429891399680048),(576,122060220711062),(579,123709488226454),(583,309519165997544756919495245870),(584,1589788262325731348),(588,14906410425567597207584),(591,124259579633797),(595,8276094665860639745236720700375072),(601,51177002013391246151768800441105793030),(603,1153060607929073883),(611,76473745582598280105369652),(627,262472306053458114634320543810),(635,119861063303365),(644,76473708756679523212951740),(648,1878068121400131637),(655,9445854488501685108760),(659,14905446626656480796713),(669,1139540463332327612),(671,139103120875733),(673,886463599641382996314285588558),(677,101165338640532),(678,84122707067025),(681,130857387475110),(683,99517144965267),(684,1108003719927611545),(688,15503892644),(690,1139547059999383758),(691,4612149935922680864816),(694,1261030437329993745),(696,36876406926329292692013126),(697,11474370266987869290534),(698,563012082740985904),(699,262463237744553761984097738756),(702,419248647526212502388084480795719975976966),(703,140754468741215),(704,1639371844329504812),(705,103370389533977742418829394),(708,132506319167657),(710,9445872508950931685538),(714,71637193663833783150116996),(715,1135039063399170220),(719,13208377720715449483311),(725,277332120402588641210264829996),(730,131957436235982),(731,131957436235950),(732,131957436039342),(733,131407076245678),(737,127007888580741),(744,123709488275637),(745,7305671852795540676743),(760,77380587638373575728373922),(763,13577312605488242360361),(767,122060220711091),(780,1139547611433148600),(781,1139537711398125655),(784,120960977641668),(789,810742502202318997),(792,9076816018191502762162),(793,26643054691),(799,10330352335408188260359),(803,9482766001495927595161),(805,77380587570808036982833302),(810,7859123705255805616180),(822,990909028627644563),(823,3099161102320341663748),(824,9187559539626686660774),(825,3449113),(826,2629913),(827,1751958533056086060),(828,1823994134176776196),(829,1445673074249875476),(830,1842008532686258180),(831,77682782190773638266167432),(832,15385147558008749203476),(833,16711999672),(834,16175087821),(835,3547445),(836,1139548161390158012),(837,117112081981461),(838,1933475),(839,1720563080654151705),(840,2150079032935904588249800676261892),(841,9482765988849933254824),(842,3350799),(843,1769972931565568044),(844,188022797295635),(845,3252501),(847,3318037),(848,3350805),(849,14647097636781151133702),(850,3318039),(853,10921215611965601529864),(854,3514649),(855,3547417),(856,1117001570380013670),(857,3219739),(858,16980222097),(860,9187519001181854236820),(861,136354543165644),(863,9335047913926496256052),(864,3252519),(865,1540402052927774742),(868,53332152852502),(869,3481897),(871,3547433),(872,15237506027234533883918),(873,14352044320389790793794),(874,124259109470341),(875,14499618272979467206722),(876,1540278906014556182),(877,1842030525603495980),(878,9335088446873368076441),(879,14942340130748496445506),(880,277330607474187983474303238160),(883,27917778976),(884,4612100396326377136148),(887,1787965337627713540),(888,3579091732649117876241),(890,3449143),(893,3547447),(894,9445868009745927864344),(895,25389877416323669033009156),(896,20804231206),(902,3547457),(903,1071978770998018193),(904,3099161103420054618116),(905,92368641335345),(906,4132561606656395673604),(908,139102919499972),(910,983032594112199574789814927438),(911,56494725384528361937416607972364173316),(912,828759099802173585),(913,1153060607123661005),(914,14610298737421724516418),(915,139100570427539),(916,1945622115810689074),(917,3252585),(920,1139547611097014425),(921,68725651243040),(922,15101255893),(923,10330415389651463372805),(925,3837386685926659661849),(927,1153045214564942031),(928,237502900961340),(929,1153045214564942029),(931,80273342496875),(932,16174915748),(933,119688268305299409180672066),(934,1112497972766515369),(935,756685010740740136),(938,1108003719927218271),(939,391846156487041044),(940,3514721),(941,954843394345042004),(943,1134987379439861884),(944,1080944183911415920),(945,963850593599782998),(946,1035908187637710950),(947,3383655),(949,3449191),(950,3481959),(951,115465624150921100235956294),(953,9445872513350387859624),(955,684627416702812184),(959,9445872513349314060476),(960,2271904730338006202848682145497134),(961,1008886589873487968),(962,1589788262325731336),(963,127008694296791),(964,170981642264670),(965,279807698323500495343442067494),(966,3481969),(967,810728206269186100),(969,8117414157133347430533),(970,37783101318059662709923844),(971,136354073264332),(972,13959757957),(973,132506251894917),(974,9445872513349314060436),(975,11843372695856515293204),(976,65894242622850078675615876),(978,32988704538646),(979,14610298740171107565634),(983,175925014896672),(984,139102516428953),(991,68725986730022),(992,1080990366486618164),(995,1013427027905642644),(996,51682885672982),(1005,13154451527),(1009,8892253978219376681096),(1010,8892168410377017901201),(1016,1013431976714305681),(1020,563003285439946772),(1022,10921089541962360733732),(1024,8302030241950336450612),(1025,117112082899092),(1026,1013430876867133585),(1027,15384967400829514850324),(1028,846779399838072836206316535812),(1029,1121520016703504582),(1030,139103322153170),(1032,114362498097297),(1033,123709488152729),(1034,1153054011731837073),(1035,14942245541958624911366),(1036,113812607926407),(1037,14020088513048997437500),(1038,175928370397209),(1039,10920981455571303841800),(1041,15053034108739421585474),(1043,136348636086288),(1047,25636380763),(1053,2292174757820739162940200808988716),(1058,123314603042287727034376258),(1064,262463237744544753136515039236),(1069,7822234720708013883476),(1071,210014305001551),(1073,7674638260566366494760),(1075,1441214007192395808),(1076,123615875086324775648419849),(1077,14430150749),(1078,14295908505),(1079,16980336855),(1081,14429888659),(1083,136349240836228),(1085,139104395993269),(1090,175929444237353),(1097,15089828501747556081668),(1103,1720443784716410974),(1108,175930249977901),(1113,1441220606745288729),(1115,10330415394599735599109),(1117,1400670067352027156),(1121,12618036870511105556559),(1122,1139548160517644476),(1123,1337622421817655328),(1124,120960574849177),(1125,25636610142),(1126,1540282755446382614),(1127,779213455983067284),(1128,114860497212369227316109380),(1129,3579091739247865233428),(1130,563012082741067817),(1131,270245118056103968),(1132,11363577188362316300313),(1133,1387155418501259289),(1134,3383639),(1135,3383607),(1136,18857902102),(1137,238708374114582548),(1138,382835107532316694),(1139,3416445),(1140,37783433305411993916112928),(1141,4612172460519766794272),(1142,990895282853150867),(1143,139104932913377),(1144,1261055726567235604),(1145,210014909112423),(1146,1153060609606951132),(1147,1017901486984839301),(1148,17115534653589217930028632218219462662),(1149,13960249415),(1150,1013432525396541492),(1151,981899629007347752),(1152,14765695186),(1153,138003474981012),(1154,20804182038),(1155,129756533653668),(1156,3383679),(1157,3137917),(1158,846776246486589580),(1159,954847243776589908),(1160,117112082432133),(1161,117112082702469),(1162,1067469668241768532),(1163,136905707921577),(1164,22541666254865),(1165,1013411081497002120),(1166,122060220711065),(1167,140754199847065),(1168,117111948386457),(1169,1153045214363574432),(1170,828746454008995976),(1171,3121473),(1172,9076879075184429613254),(1173,140754199945369),(1174,4501501003276764282912),(1175,508963939410493478),(1176,1787976885251268612),(1177,1391681012522254396),(1178,1017910284151734405),(1179,391859900852379673),(1180,3416405),(1181,29319919527918515347783700),(1182,139104396001476),(1183,29319919527919614859411478),(1184,963862685744357416),(1185,1108012517094514854),(1186,1445708812874547232),(1187,140752589545625),(1188,6490633543660572011995913267822624),(1189,1878030185027371028),(1190,127008023134358),(1191,3449173),(1192,563012082002665504),(1193,15089733919008555704326),(1194,123709354033357),(1195,101715093651496),(1196,123709487784071),(1197,140754199945385),(1198,119860593467557),(1199,101165338640520),(1200,2629943),(1201,27491012231200),(1202,855768601864618126),(1203,1112492474403037332),(1204,14295867540),(1205,999883789940473998),(1206,136904701288601),(1207,1387155418031357977),(1208,117111948624008),(1209,127007552766087),(1210,262470492037476332793191841836),(1211,68723033767958),(1212,65894242622850079749456006),(1213,968383332164452484),(1214,16711868600),(1215,120960709206164),(1216,1112492474403037348),(1217,1153060609606779061),(1218,279808000481105357465559973932),(1219,84122639433780),(1220,139102516822164),(1221,14295908500),(1222,13758939272),(1223,3416373),(1224,1745059),(1225,14020088513050473889869),(1226,8117526766917053120665),(1227,25692699239112873404039188),(1228,1153045214429700129),(1229,135254360342663),(1230,13960249479),(1231,3137857),(1232,25703088160),(1233,3514709),(1234,132505782591621),(1235,1153058410314768553),(1236,123709958094993),(1237,487302628465918862921509111511357606953026),(1238,132506654990502),(1239,720660063086346385),(1240,1116972981131706408),(1241,1819512527466643500),(1242,124825649627337670323806215),(1243,9187307310002356355124),(1244,617014041818374166),(1245,9445746390018014355616),(1246,563012082740887584),(1247,1720563080452825110),(1248,84122774044758),(1249,1153045214564941969),(1250,89464680084040120937947153),(1251,851279296895164548),(1252,136905707823257),(1253,15167496229),(1254,1108007568553975958),(1255,1135011022027194523),(1256,123314344747336099095494722),(1257,563017030879133756),(1258,563000534983131174),(1259,124258841370820),(1260,15168315597),(1261,9187433413538822389784),(1262,117112082473093),(1263,32988704587808),(1264,25568968736),(1265,127007754363015),(1266,3837138962656239288328),(1267,262474118076930293647676858374),(1268,8744644003431160627348),(1269,15168348324),(1270,139102516822221),(1271,15385147574503235821645),(1272,3449175),(1273,139102651064525),(1274,1724930340168548422),(1275,3137847),(1276,67076517937190),(1277,123708346867848),(1278,1711498158918287452),(1279,9335174033410109112488),(1280,1135039062660972740),(1281,76171182140342292813521032),(1282,3449129),(1283,999903580948422798),(1284,169328817643556),(1285,1540284404713799750),(1286,563003286044246048),(1287,1126021967399051474),(1288,53332421550112),(1289,16980394189),(1290,139103389196452),(1291,20804182054),(1292,139100905914530),(1293,1121523315976626344),(1294,84122572824711),(1295,549492487162134560),(1296,1013411082570768519),(1297,3514711),(1298,3468379744108309430294),(1299,8818331890087829471368),(1300,1121489226686472340),(1301,1441184868859060241),(1302,136905707921561),(1303,563003285574426694),(1304,9335160511064878760114),(1305,20737073190),(1306,17181909223),(1307,208915598639164),(1308,1387199404939059250),(1309,14765711573),(1310,436900847075950624),(1311,37783433354950489835978772),(1312,1540282755446382662),(1313,101167217918085),(1314,1108007568553976006),(1315,270245118056071188),(1316,26390829465622),(1317,1013430876867526816),(1318,1121523312889233560),(1319,563017030878855200),(1320,123709957996749),(1321,1108018014988132550),(1322,3468379744108309454855),(1323,68310359903299754909147156),(1324,1787965337157812228),(1325,68308921043734713537437716),(1326,20804460563),(1327,990911779084845262),(1328,13154230309),(1329,10330559516384881221654),(1330,1121523312083796021),(1331,124258572869796),(1332,563000536660877337),(1333,76169853636967124480065649),(1334,15385147574503101579341),(1335,21476286496),(1336,277331515939624790701357154348),(1337,1531305793096949828),(1338,1085493967792218277),(1339,63140865403075485482535979445863735342),(1340,9297848146914723266684),(1341,54407860551667615931891737),(1342,1783483730447679532),(1343,13209264933140643504166),(1344,103915996954786),(1345,1711498158918287413),(1346,15385147558010427047996),(1347,77380587498732848476881044),(1348,2535563671855190409825249164050436),(1349,11363577184513824161817),(1350,9482761497890326970464),(1351,657599221734547569),(1352,114852565098909483380678705),(1353,563012079855247380),(1354,18857984032),(1355,15839035491),(1356,1052320364074682623990981533734),(1357,171154379704025096),(1358,2292187139941215097370564656316460),(1359,9076870067985174610088),(1360,391858252255903769),(1361,1135042911891194052),(1362,5387052824448607887401),(1363,1139528367697461300),(1364,27808430166941764950343700),(1365,563003285439946777),(1366,1720442135448969310),(1367,136904701288617),(1368,74357793383910848532627591),(1369,1121528813870391480),(1370,136904701427878),(1371,9076811512392852299974),(1372,1108009217821393103),(1373,8117414164280978440340),(1374,33551491928950896100589612),(1375,1950110871292796966),(1376,135255904018598),(1377,20803952659),(1378,828754151395762311),(1379,6789217068524942598277),(1380,1153060607928934560),(1381,101165808427141),(1382,828750302635278469),(1383,136905372737720),(1384,136900540309654),(1385,1153054011731746992),(1386,9445818456959310471328),(1387,7785462856690447827078),(1388,1153045214095073440),(1389,1080990368634101844),(1390,1108012517093875847),(1391,135254628819094),(1392,1022420481855627428),(1393,1022418282630906004),(1394,68010121102126211715580016),(1395,9335034403677772824780),(1396,60479448154144),(1397,131951059410985),(1398,9298239956233342033961),(1399,132506252263560),(1400,20871856238),(1401,999917328065396900),(1402,113812809744520),(1403,136905171460294),(1404,959382179284066437),(1405,9113650940298956841093),(1407,25636610158),(1408,1585320401255964704),(1409,9445872506202152796324),(1410,17181909207),(1411,13208337187768711561257),(1412,1108007568822427798),(1413,936862535100989575),(1414,120960574963893),(1415,136354408882380),(1416,210027525054511),(1417,8191322751511731183749),(1418,968375085693083784),(1419,175929444007953),(1420,12987016787981436035104),(1421,14899929223),(1422,1017921280006226052),(1423,12987070831176964505632),(1424,208924121587772),(1425,120960574963733),(1426,208915598762076),(1427,118211393142934),(1428,208915598639163),(1429,1117007068609527953),(1430,136353871487108),(1431,210014908588079),(1432,950367285595668612),(1433,13023815693936053395461),(1434,132506252247176),(1435,170427591024662),(1436,10330559509787811454981),(1437,828755249295925287),(1438,309517049860838085356178350126),(1439,25636356155),(1440,130857387704535),(1441,1085476375001964680),(1442,14094897806459651350560),(1443,108312969494662),(1444,123624508162546323916242950),(1445,118207567093831),(1446,25636487227),(1447,8043748802220791185540),(1448,175930249535520),(1449,1819512527466668073),(1450,981902380337037398),(1451,810732054760554512),(1452,139104932864222),(1453,139104932995256),(1454,23690330206),(1455,139104865722574),(1456,9335115471767049961634),(1457,1117010918779699332),(1458,828750302635261968),(1459,127008023117960),(1460,136355616866513),(1461,132506655056079),(1462,1153060609002537147),(1463,139104932995260),(1465,14942340134597927993410),(1466,14610298741271156064322),(1467,2150098843603384418181424921780228),(1468,15168086149),(1469,27717918814),(1471,12987070831177568526368),(1472,12987070831176427241489),(1473,74357129229031411410845828),(1474,1080983771162443888),(1475,136905372786913),(1476,32988905996310),(1477,7859209291242790887558),(1479,118211795656837),(1480,114362967720069),(1481,13758505093),(1482,127008492937366),(1483,135254360342735),(1484,114362498031751),(1485,113812742217864),(1486,123709957972128),(1487,9076838540037124849798),(1488,680096876355780640),(1489,67077591679014),(1490,1139547609218089113),(1491,8855446084305950998664),(1492,13960265861),(1493,175930249486384),(1494,14020912712465017905172),(1495,959382182505652371),(1496,15503482966),(1497,609139345632452554493869236386),(1498,112713230590085),(1499,8523395679379461947524),(1500,14094852772111974023247),(1501,1121528813467713569),(1502,13208422760010325221414),(1503,131957436063918),(1504,170430141210649),(1506,170431214927919),(1507,1711436586065690677),(1509,252559716987521837670137520149),(1510,140752589545632),(1511,53332153114646),(1512,1121528814407360743),(1513,828750302635262097),(1514,1035950524204638342),(1515,828761847977156741),(1516,756688860172288040),(1517,9076838540037124710535),(1519,15680241429891131244592),(1520,132504910069924),(1521,1153054009718317232),(1523,6789217058628868120709),(1524,7342560826347343609896),(1525,7785255666367503343748),(1526,828750302635163783),(1528,210014305050718),(1529,55617266180320333491503144),(1530,14429511775),(1531,828750302635262087),(1533,16577495204),(1535,132506319233197),(1536,756688860038086696),(1538,15839584420),(1539,15839584452),(1540,815243901531111464),(1541,14765695124),(1542,7859128219301800099880),(1543,130305886814344),(1544,136905171460193),(1545,120960709206212),(1546,1153054011597529264),(1547,1445703314645237782),(1549,1139532215585407016),(1551,1540278906820018201),(1552,1126035162276708530),(1553,169328817643540),(1554,120960574963845),(1555,1108007568553951385),(1556,1261061223655587860),(1557,1134991228871409788),(1559,1121528813467279513),(1560,1153045214564941977),(1561,68727060586549),(1563,1153045214430232721),(1564,66498779337645340180627590),(1565,21460868448531279285133316),(1567,136904701567144),(1568,9076798001593970114695),(1569,1153054010859307228),(1570,14765695109),(1571,120960574963860),(1572,136905372737751),(1573,1013431976714698897),(1574,139104396001444),(1575,1108018014988288207),(1579,15973802199),(1580,139102516822169),(1582,139102651064473),(1583,114362498097285),(1584,1080995315497418888),(1585,1040449725517054102),(1586,9224385468831423414426),(1588,828755250437603476),(1590,127008023019656),(1593,210015110307927),(1594,10330568541177731350553),(1596,132505044287624),(1597,1153060607593439420),(1598,14430101639),(1599,720660063086346375),(1600,15101255815),(1601,15101239444),(1602,9297974257601169399932),(1604,9298239989223523713188),(1605,170430141087763),(1607,15503532165),(1608,14295400595),(1609,15503753380),(1611,123709354033300),(1613,1108007568822427783),(1614,14295892166),(1615,732948758678933967724783665156),(1616,1013431976714698905),(1617,7932928713543084351635),(1619,1126036811544150194),(1620,1135039063399170237),(1621,633901773564598946092073427106),(1622,139104933036257),(1623,1076486769141743812),(1624,1008890439305035872),(1625,1062973768954380456),(1626,9076879075184429351078),(1628,4612181467719021592608),(1629,9482747966750479745108),(1630,15385147560759206117436),(1631,981897982155882520),(1632,123709689569415),(1633,227055460081689),(1634,2793783),(1635,34714098371530974360876913147404806476809793323014),(1636,1950091627557437481),(1638,124809670992077),(1639,15385147558008279416877),(1641,111225344864159682556985361),(1644,3210030734989714432004),(1645,101165338624136),(1646,62128917299217),(1649,950360688592978068),(1650,1013411081496887319),(1651,11363577188362718978073),(1652,15089819494548301324294),(1653,139104932995287),(1654,139103388999853),(1655,14430150804),(1656,14295916708),(1657,68310360011387797246804053),(1658,136349710721158),(1660,262463237744553761983627837444),(1661,3136216737648679845913),(1662,16577691861),(1663,1085498366040055973),(1666,139104060399804),(1669,210014103674967),(1671,1008926177124515936),(1672,262470492037476332790507159556),(1674,67077121941551),(1675,1067474069577007252),(1676,6247145584145743035067464222392326),(1677,1040455773166313607),(1679,119687567288493311217205314),(1680,1067476821644779680),(1681,120960574496901),(1682,51681073348640),(1684,115461750888668854173417566),(1686,828750302635278483),(1687,828750302635253896),(1688,170431214952489),(1689,210015110439015),(1690,342311506039324676),(1698,2535563671855448907461402672087084),(1699,132506252263620),(1700,6896247072506069346554818867683349),(1701,1153054010859290777),(1702,53332152991766),(1703,60150036960040899428024454),(1704,76169005046208986663125116),(1706,1387137825308483604),(1707,1842030525804879918),(1708,2619671858843062804484),(1712,98967322140813),(1713,175925417607213),(1714,1035945575193837702),(1715,810742502202318983),(1716,13577312604388730732585),(1718,1135026966690889852),(1719,1135030815786934396),(1720,1035947774888738918),(1721,262469585601320995707930460180),(1722,981897982156111924),(1725,981897982156013608),(1726,1711436585126035509),(1728,114859316620739711664037924),(1730,1819512527668027438),(1731,8264952076524132671509),(1733,8855247886883912065045),(1737,27917778992),(1741,1067465824917815432),(1742,815235105438089240),(1743,8457975279314839592468633763332102),(1746,3911115110478942609412),(1747,210014909112367),(1748,1013411082570768534),(1750,11363685274753373192237),(1751,140752589652063),(1752,15839076485),(1757,76171181955672715442585733),(1758,636377350784403881446568411272),(1759,139103388934313),(1760,136349710737540),(1762,1117016417277452494),(1763,8892159402078050222216),(1765,8486331029157569429638),(1766,3023169),(1767,770030744179842629739735072788),(1768,1108012517094113391),(1769,14094420484831191548026),(1770,1157564207623282852),(1772,210027525554198),(1776,1072076023511010966559896256518),(1777,9298240001318218866852),(1778,123709890871443),(1780,53332153114649),(1782,6789217063576334811268),(1783,5050877119944173648022355875790900),(1784,1135039061654339780),(1785,136904701190297),(1787,3911101603527679975449),(1788,175929444540433),(1791,563003285909987388)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2588912 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7241ae835908c9 0xe94048843495fb 0xd6c1ac85bd073e 0x1d3c0e483b70772) (w 0x10d657e84c5154a 0x8421a8ae714d5 0x7241dc83b7077e 0x29ae3078b9e886b)) (q (w 0x1d7c573811108d1 0x841ae8359151e 0x7241db83b9077e 0x2aea21ac4350f1e) (w 0x14ce68b853304ca 0x2a3e30789c9032d 0x2802552c5ed08ed 0x41c3b149d793ae))) (q (q (w 0x21c3b1410781ee 0x2f0437f4abb80fa 0x10d237fc00514ba 0x2dc65c28afd802a) (w 0x2df62108cc1003e 0x262a5c6c07b0149 0x239c6c04bc39716 0x19041764bc9931e)) (q (w 0x191c4ad46418c0a 0x119c2fe861c8c8f 0x2f96257850a97bb 0xfc1b58b311201) (w 0x1ff41d24bef9816 0xdac50047fd8d96 0x262c1b58b3097f3 0x33e15280ce97fb)))) (q (q (q (w 0x2eaa601c32911ad 0x110c2344c19854a 0x30b62678464983b 0x121424983fd09ed) (w 0x30d63098443176e 0x184c2a7840108fd 0xffc2008480987b 0x2f6e5ed8b9e98a3)) (q (w 0x314e26784bd0029 0x2ade309838f156d 0x60a56ac4c115a9 0x2eba62ac0cd01a6) (w 0x6a41354baf888e 0x6144e7818c84d7 0x273e2748b08830b 0x351a62dc4f309ed))) (q (q (w 0x176c30b4c678712 0x31be2ed83a898d7 0x14c2638c4bd08cd 0x31de1b5898b0c0e) (w 0x280a643c4c50a35 0xdbc6d883a90842 0x111c07f8466991b 0x326646781e6992b)) (q (w 0x2262652c683115d 0xa5440e4cb789de 0x332e0948484852b 0x69c0d28b570fc1) (w 0x2d3c1c1801499a3 0x17c06b8ad6969f 0x24a46288c3d07f2 0x18446088529156a))))) (q (q (q (q (w 0x16f43ff805f8712 0x172457440d790aa 0x21bc5a74ad7833a 0x4c40108db10b22) (w 0x1ffc23f8483026a 0x2d3c5794cd5954e 0xd74509836f03c2 0x2c6c30384490896)) (q (w 0x69456b84d719aa 0x156c41589570fc2 0x212c06b884d0f82 0x184430e86170cc2) (w 0x16f43ff8aa710aa 0xfdc1ea8d7481af 0xdc43e34af38926 0x130c16384c68f8f))) (q (q (w 0x23f2163c1b10cc2 0x131e28e8523084e 0x131c213841b1001 0x132447e441b8362) (w 0x6c4263841b0a42 0x10a420e8d748837 0x215c1638aa6884f 0x235455f87ba858f)) (q (w 0x214c2ad8d33125e 0x247c41581f10836 0x18444248a35109a 0x185c30882c70c2e) (w 0x7c42ad8a7e858f 0x25545fc441b8b36 0x37ba263c5fd0bf6 0x8dc149834b0342)))) (q (q (q (w 0x24c4ab870d03d2 0x1ed43b5841b1056 0x215c69987bb0df6 0x200633288530cc2) (w 0x173c1278273091d 0x14bc154816703b6 0x280c3e2848b0942 0x144c20a842f1aea)) (q (w 0xe9c4c684070a1e 0xb242a4837706f2 0x210c3ff82ff0be6 0x33943db878d0b36) (w 0x1dac20d882b0126 0x34cc3dd86fb0f6a 0x2124400885310ae 0x17e42fd85fd0c22))) (q (q (w 0x1dac20d89570c3a 0x34cc3dd87b50df6 0x198442b866510a6 0x14cc0c24167858e) (w 0x280217fc09d06e6 0xbfa247c52906de 0xbfe294848f0992 0xf6c1f08ca918a9)) (q (w 0x34c64c8c930a5e 0x51403082ff0f1e 0x37cc307866517b6 0x213434181b70a52) (w 0xbfe163866102ce 0x123e56e839b173d 0x2a7c1d383f91251 0x3d43c78203071a)))))) (q (q (q (q (q (w 0x1994500848f029e 0x6dc2948df30c1e 0xb1c3308167109a 0x165460342c785fe) (w 0x14a46f982c706ce 0xbfc47b8167109a 0x59c4268529036e 0xb1e080814e82cf)) (q (w 0x286c18486070ab1 0xbfe30883890d06 0xbfc42687c100c9 0xd2c38187671212) (w 0x214c152820b01ae 0x114442b8aa719d6 0xa8414d832e80cb 0x1edc1a58349169a))) (q (q (w 0x213c3b8876d0e1a 0x13cc2248cd4891f 0x15042928a13169e 0x35c55387ff06ee) (w 0x112c010453388a2 0x45449a84850ba6 0x37e417c82930f8a 0x1eec38686fb0696)) (q (w 0x17ac29281e90cb2 0x18442a085470be6 0x17ac29e8ba28a8f 0xfac4d5453d8be6) (w 0x1c7453e43eb9632 0xd2c5a6885f0542 0x1d743a8870d1212 0x1526508859f07d6)))) (q (q (q (w 0x14cc2a4853d0a8d 0x210c42687c1091e 0x214c06b800b109e 0x1844032882b19d6) (w 0x17c42b8451154e 0x11445538ceb0ffe 0x135c497405f90ae 0x213401081f11636)) (q (w 0xbfc41580f50202 0x1f144e4812d135e 0x6840d281a70fc2 0x214c06b861100be) (w 0x215c2288aa719d6 0x17c656884a80bf 0x215c2288aa70c22 0x13cc5a7848480bf))) (q (q (w 0x19622189f3139a 0x17c42387ff0f61 0x24ba06bc30910ae 0x20ac17fc55b03e2) (w 0x212c26f8683109a 0xf9e42b80d707ce 0x214c1f3897d1091 0x35e42b80d716b6)) (q (w 0x4c435f8c250f1d 0x1ffc032899b172e 0x211c42b84430c22 0x1b743f0406580be) (w 0x33f430b43bd877a 0x215c1f3c6610986 0x1f82247c05f108e 0x2a3c42687310782))))) (q (q (q (q (w 0x35c42b80651092 0xef2299c48f1096 0x123c42585330f82 0x35c0328849151e) (w 0x17e42b805f108e 0x2edc09981311705 0x35e21b875480cb 0xef637d876b14fd)) (q (w 0x2132247c12d0611 0x89c6304533946a 0x25f455a8c5703fe 0x14f661f83890b7a) (w 0x21343da876b0835 0x34cc3dd86fb1056 0x21422a3c84d00be 0x13d462d45498592))) (q (q (w 0x3f43c783b10ab3 0x110c4bf8465184a 0x17c25184ad108e 0x1eec1de87b48b2b) (w 0x166456043bd8cb2 0x14418f459f83d2 0x120c24d860c80a3 0x1832068c0cd01a2)) (q (w 0x11a424a8c3501aa 0x184c22180d108ce 0x161c60340d18a52 0x1256248850a863f) (w 0x359224dc1310f1d 0xb46ac458786de 0x116422b8473119a 0x1d4c3a8893911ba)))) (q (q (q (w 0x11ce21c84df0a06 0x35d22e9c12d1611 0x10546ba460d8832 0x1afc25c884a8d7f) (w 0x2e235fc84b07aa 0x9dc5bb40b9834a 0x2b0c17e81410cb2 0x1bec35789090696)) (q (w 0x2c7c3ae87510e1a 0xcac19284bd108e 0x4c41df87330046 0x184464d8b09022a) (w 0x101c3ff884f1086 0x17c3118af30946 0xefe35f81a510aa 0x212438ec4df0495))) (q (q (w 0x215402f86bf077e 0x1cc6639805e877f 0x174a3aac7511212 0x11cc42445d38c22) (w 0x1f8425e88470ba6 0x2bcc2518407077e 0x18341dfc8550d7e 0x1d5435f447387aa)) (q (w 0x101c0d3850b10aa 0x1f12306c6bf0946 0x2912239c60d08e6 0x11cc424860d8c22) (w 0x1afc27c84d515e6 0xfd442a805f0c6a 0xefe1ea83bf1aea 0x37c2a6858316c9))))))) (q (q (q (q (q (q (w 0x27c422b845906c2 0x2d43d987b51272 0xdac6f840b58872 0x174c3f044739316) (w 0x17d453644d5834a 0x196417c8abd0b07 0xefc48046bf8c46 0x1dba3aac847088a)) (q (w 0x1dbe2cd87671212 0x193a400c4d71239 0x2d0430186510baa 0x17b432c48d58c0e) (w 0x13cc27a8d7491fb 0x26ae0168da4923b 0x27cc1b58b4f073d 0x29160988434939b))) (q (q (w 0x29fe22b89ab08b1 0x1552547c12d0a99 0x184c1c485290516 0x2faa2dac5b50b72) (w 0x2c041f54aa78112 0x2afe628870e87d7 0xf8a560c0ab1ae9 0x126a04ec369013a)) (q (w 0xda626b84811636 0x346a052c0770149 0xefc28e4af38a52 0xe546314b418a42) (w 0x111c07e8c4696ef 0x2041c389709707 0x10e426c8a7e92e3 0x24741b28c2c94ff)))) (q (q (q (w 0x4cc221838b0902 0x4260848af89747 0x195257cc4c51889 0x33bc5d18655821e) (w 0x63c066835a9747 0x126a066c60d0762 0x104250449b8266 0x13b46ba404188ca)) (q (w 0x3344bf4beb89d2 0x1e2a066c443184a 0x1e2e2cd83bd0bd6 0x36fa5fcc28f0b71) (w 0xc1c3fb4c2d8a52 0xe6c6494c359082 0x14a4113822d0aaa 0x10945c64c558c1e))) (q (q (w 0x17340f48dd0971b 0x131461b4c5b843a 0xe1c5e14c378372 0x2f0e30b8c9d0bfa) (w 0x116c22c83cd1a69 0x18c62268630879b 0x78c297826d05e1 0x14c436a835898c3)) (q (w 0x1d8621a87608dab 0x208236ac6d503ca 0x112451848218392 0x318e08680449463) (w 0x326641e8a2b0fa9 0x207e419881f1129 0x326e07d810d0ec1 0x33563f3800b0fd1))))) (q (q (q (q (w 0x335e418800b1065 0x337e444800b112d 0x338622284bd08c9 0x1ee41a38da71679) (w 0x1cf4511870d13de 0x35ea672c6230e8a 0xe9267bc4b50982 0xea267ec35b06b2)) (q (w 0xb3c21a44238846 0xbb617981e505da 0xbf20e4c1c904cd 0x1bbc52c80f30c7e) (w 0x95c31c42678d36 0x1e5a31fc32b068e 0x2a8234dc4b50982 0x18445164aa18872))) (q (q (w 0x174e27985d29a03 0x1e4a32ac1110ca9 0x13043a14793836a 0x1e76330879c8e87) (w 0x153a3bfc6610efd 0x6cc4024d038c1e 0x332e2258cca900b 0xcd2126cc330499)) (q (w 0x7242f843358392 0x17c61c78c3c8393 0x16aa032c61300c9 0x4e436e45ab8ad6) (w 0x19c629486708273 0x87a1e1c3c315c9 0x38408c421f8546 0x1b760458c8c8233)))) (q (q (q (w 0x321a8c3510965 0x24c1d3400d800a 0x1fdc07588568967 0x35f45308bc895cb) (w 0xca4473836108aa 0x614132818c88ab 0x345c0c24a619ac2 0xf740c24bc987c2)) (q (w 0x116459289aa830b 0xd9c18f43dd88ae 0x79404b8c62863f 0xf764f783dc9357) (w 0x2dc60b1815f16e1 0x2dac3c383670785 0x245a1e1c5bd18ce 0x123431d49178c22))) (q (q (w 0x46c6744c338c4a 0x318e0a18141187b 0x27e04f858f07c5 0xf8e0d2811f127d) (w 0xb466c83291479 0x24fc3a9893908ae 0x12b421c8b7f1276 0x24c323867e805b)) (q (w 0x22ba2c7c9c90bf6 0xd12323c32918b2 0x8d406f8293039e 0x4540f48c69046e) (w 0xb0c32387a51a4a 0x17f426f858f109a 0x18444478093060e 0x145448043459392)))))) (q (q (q (q (q (w 0x17f40d083451136 0x4ac3b243459392 0xd1412f8d2f15f6 0x147c18380931392) (w 0xdbc29843458fda 0x4a409787828a3f 0xc4618882f88b1f 0x191e30985291285)) (q (w 0x6c500839314a5 0x2ebc1ef844506ba 0xe4e294846d08d2 0x30c24a1c09b1719) (w 0x3a409f4a3d8972 0x18fc428406f80de 0x4fe16582c90bde 0x70c28e84eb1ae1))) (q (q (w 0x70e45686610996 0x1e740bdc17b0efd 0x22b433087230386 0x70e447800b1102) (w 0x19840e1817b0a45 0x2c44088ad0996 0x2204456879d111e 0x35c20bdc88f0016)) (q (w 0x6b4437851b082a 0x35c20e1c17b0996 0x5ec0e184ed09d2 0x5ee277817a8387) (w 0x70c0bd81ad1739 0xbe409f82fc82f7 0x11ac298413f800a 0x5320e1c1e106ea)))) (q (q (q (w 0x13ac0e6414d8352 0x1c8e5e08cb6839b 0x1b0a113c227074d 0x47c37c8a2309ae) (w 0x1b0e3fb88570e46 0x61c0c480390041 0x35b456f84b90262 0x6b458d8b9d16e2)) (q (w 0xc8430884ef117e 0x12e440240399892 0x4543d281a30fb2 0x33ec44547239612) (w 0x14c43ec8ccd0346 0xd9c1d4822d0122 0x112c04083b88eff 0x2d3c55c8ba9074e))) (q (q (w 0x1c8c6b7877f1ada 0xb5418482c31052 0x2c6c1dc4723826e 0x2ae420a8ba90896) (w 0x187439180390706 0xe627786111052 0x30d2391c4c91ad9 0x1b0c14b40398072)) (q (w 0x1e766d488408eff 0x22643ce811f0fed 0x215c5728d7295f7 0x210443c88b903ba) (w 0x222c3ce8b8d8fee 0x37623cecafb1132 0x1dc43b686fb0f6e 0x2b3c263861c95f7))))) (q (q (q (q (w 0x1d7a3cec79d1863 0x1b740db8d2f1442 0x131c44546dd8126 0x199430e86dd171a) (w 0x22643ce81150c3e 0x332263c97d1082 0xe442b46dd898a 0xe642084c70606)) (q (w 0x4f23cec1a3162d 0x10746b684451646 0x13140dc851b0852 0xc0c42b8c751116) (w 0xe444c8c35023e 0x1fc220ec841098e 0x1f6420e81a1098a 0x1ab446f87030f3a))) (q (q (w 0x1b0c42b8bc10df2 0xe444c83070606 0x107642084c7186a 0x10744458ae51b9d) (w 0xc1c43c88b91782 0x30d408f830310ae 0x210426380391132 0x22fc183877e883b)) (q (w 0xe444c81ad083a 0xe642084c70606 0x10766b784eb1479 0x148427584f10e45) (w 0x10760d8841d0a46 0x10840808b71030d 0x1d7c5c48321082a 0x199408a812b024e)))) (q (q (q (w 0xe427c8a8d054a 0x131e20e85170a26 0x25ac0c480ad0485 0x36c0b1814d0642) (w 0x5c3af8c7f01be 0x3c0b180b2815b 0x35bc210842f015a 0xe427c8a8d054a)) (q (w 0x107428b850f0a26 0x3542056c415098e 0x2ce0aa8151159a 0x29e20a6c05f060a) (w 0x534182812b17ae 0x107428b80ad00be 0x1d7c0448798815b 0x536056812b024e))) (q (q (w 0xa943c585791531 0x1bdc2ad859b03e2 0xb1a263cd310487 0xe343af42c78112) (w 0xb1c0a783a701ea 0x324c6f28a608a2f 0x1d7c535839b070a 0x23dc28b807f0296)) (q (w 0x82c307861d0a52 0xb540a680ad0072 0x131c45740ad836e 0x13e45468039015a) (w 0x106c65240ad883a 0xd2c38188df0ece 0xe454682a50342 0x13e4056805f060a)))))))) (q (q (q (q (q (q (q (w 0x17c18280b3083a 0x35ba056c14d015a 0x2ce35c8467088a 0x2cc0a6c2e90ac1) (w 0xe41058309098a 0x90c17e40b3815a 0x2cc457839b83e2 0x2b43fb8039023e)) (q (w 0x2cc2e888988167 0xe410580ad0612 0x12d46b640b39862 0x17f44aa8bc31202) (w 0x22fc5468617085a 0xc2427c88290166 0xe410580ad1862 0xe24303880a8167))) (q (q (w 0x106e01c820b1436 0xef42f7824305ed 0x90e0f8859b0ab6 0x2a4147819b0ebd) (w 0x15543388551071a 0x2a629481b30c1e 0x24a46818bdb0635 0x2a40f48aa106ee)) (q (w 0xe4105852916f2 0x2cc44580ad0fee 0x1f6426b81b30c1e 0x226408f821f0f92) (w 0x22bc341841b0612 0x2b43fb820b0486 0xe42de80b31116 0x135c5dd81408153)))) (q (q (q (w 0x288c1d388cd00ce 0x2a8437c83770d5a 0x22640f8811f05fa 0x28d4624842d115e) (w 0x13e405488bf151a 0x222c05687f70072 0x26ec59a40398166 0x2b65ce8b4e8153)) (q (w 0x2402059c16318c9 0xf320b1c445096a 0xe4460419b8052 0x237c698855c8637) (w 0x5842ae43cd8ef6 0x19e43bd82db1b0a 0xf3437280e501da 0x10e41618a5500ae))) (q (q (w 0x85416c441b89be 0x15c1e687030836 0x137c21c82c314aa 0xc6c45288791172) (w 0xb0c47c43cd90ae 0x324c0808a608837 0x116c2518361163a 0x22bc189852908b2)) (q (w 0x1fdc09081a90836 0x29541e68de90d92 0x21e445c88570586 0x229426f88410872) (w 0x25b43fb43138636 0x230418d88a51bd2 0xa340a487d8879b 0x14e432e87bb0e1a))))) (q (q (q (q (w 0xc141e688af02de 0x37a45e787f7022a 0xc6c45284df1182 0x28d20a4c8410626) (w 0x230418d816f8cd2 0x16f42ad88af0627 0xc4a0a4c8410292 0x86a189c8af0b7a)) (q (w 0x1b2c4d18c8b0336 0x1b9437586ed11be 0xeb40f8899705be 0x8620cdc4390586) (w 0x2bb40d38411118e 0x229408a854d0fb2 0x16f40a488410636 0x86415380728837))) (q (q (w 0x274420d40738436 0x237c46e82fb1186 0x39402b80730d8a 0x37c57280eb01da) (w 0x52443c88b90336 0xc4c1d6884103e2 0xc6c45288570586 0x1c0c16c40738872)) (q (w 0xbdc37988df1b3e 0x48443c82c3054a 0x10e416183ad03e2 0x137c512421b9082) (w 0xb0c0f8821b054f 0x210421c831b114a 0x1ce42b831300e6 0xc6c4528439054d)))) (q (q (q (w 0xeb447c421b83e2 0x21e410d81210872 0x31ac1cf421b8586 0x14942a28377054f) (w 0xd84298853517f6 0x288c46189d108ae 0x1bdc37c89390eda 0x86c02b8d310de6)) (q (w 0x230443c88b9039e 0x7c403988bf0292 0x215c16183ad1082 0x86e21c831b114a) (w 0x86407686790a4d 0x263c36582db05be 0x21e445c86f30dee 0xeb442081f10292))) (q (q (w 0x86c21c88570586 0xb6642b88411a62 0x86c16c80e50335 0x66e42b81491082) (w 0x1b9446e84df0d31 0xc6c45280e505be 0x137c452421b8586 0x175c51a42d98636)) (q (w 0x29041bb8553073e 0xb7c1b086e511ba 0x23041618439132e 0x342a189c8af05b2) (w 0x29041bb85530b32 0xc6c45288dd1212 0x361416d441b85b2 0xb0c45c841b0dca)))))) (q (q (q (q (q (w 0xc4c076867903d2 0x21e40f481ef03d6 0x7ae42b88af0436 0x1b2c16d85270431) (w 0xbdc37986f7131e 0x21e445c80ed0cf2 0x1543fe42198586 0xb7c18983610dd6)) (q (w 0x86c0f58219132e 0x10e452a88c10292 0x66c45782d90586 0x210442b8073117e) (w 0x301202ac31b114a 0x1540e78c1117a2 0x1cc45f819b115e 0x156460831b114a))) (q (q (w 0x2292039c8af079a 0x27920cdc31b1bd2 0x1f6403381a10546 0x40c2a6815302a2) (w 0x210403981f10292 0x23040cd87f7060a 0x22945e7811500aa 0x45412f40558636)) (q (w 0x230418d88a50d92 0x1fdc0d487f700aa 0xc6c23888a480e7 0x2abc02f407380e6) (w 0x52602a88c100e6 0x20a433f8a8115c1 0xc0c11c823504fe 0x1cc460805f03be)))) (q (q (q (w 0xf0437e415380aa 0x154460831b114a 0x37b20a4c149115e 0x54c04580811936) (w 0x1cc02f83030292 0x1fda0a4c8c100aa 0x15402f8de9190a 0xc6c45288c100e6)) (q (w 0x37a408187f682a7 0x2294460807300be 0x77c6e3419b8636 0x54c0cd83010606) (w 0x1cc02f83030292 0x2b1a02ac8c100aa 0x55c61581090c16 0x30e4315407382a2))) (q (q (w 0x366c2964149988e 0x42c039415386ce 0x1cc18288c080e7 0x42401a8ce280e7) (w 0x6a403941098216 0x2304182817680e7 0x222c02a8899025a 0xe9a039c1a900e6)) (q (w 0x135c4654177870e 0x4f443481428337 0xc944f08b2883d7 0xecc4228be48433) (w 0x86e25384dd09b2 0x2c7a13fc38d1731 0x232442342d9834a 0x1d82180c4a3095a))))) (q (q (q (q (w 0x5545658d2f00c2 0xc6e0f883bc8627 0x1a0c42687c10ab6 0x1c7442589b7159e) (w 0x4dc10583090c46 0x30ec55043cd80be 0x17a20dc11f1536 0x12c3c2441d8e3a)) (q (w 0x29f436d8a590436 0xc9416487a488e3 0x20741f48c16894f 0x11c414d81f703ea) (w 0x137407180e90836 0x10e40168aa912a2 0x69425380b9095a 0x2d2410d40b9823e))) (q (q (w 0x1c2c0fa841b8eb2 0x47c14d881d1492 0x106c38541f5834a 0x2e4133441b823e) (w 0x1bec3578a5d004a 0x29f436d821b0eba 0x69425383cd1152 0x210c02f81f5023e)) (q (w 0x2bc20d40b9909e 0x69405c87030e0e 0x47c02f8843109e 0x2de08f80b6815f) (w 0x12c0268aa101e5 0x1c08f8141027a 0x14c36c404b8002 0x237c46e82fd05f2)))) (q (q (q (w 0x8f434e804b0d4e 0x2dc454834b0536 0x7ea025c11f094e 0xa6c53e86c111e6) (w 0xbe4454834b0bde 0x237c484870b05fa 0x129c42786a70d5a 0xa6c348405380be)) (q (w 0x27bc38f40b98552 0xbe437f83ed0bde 0x237c661893914ba 0x2e41a587030e0a) (w 0x4f40a084a71086 0x213c0258053004a 0x17c195811f079a 0x237436c82f883eb))) (q (q (w 0x2e41a541fb91be 0x129c0fa81fb0e06 0x12c02980250282 0xcac08f83cd109e) (w 0x30cc1d9405380be 0x7ec473857b07da 0x1c145a48a4f1986 0x1e941a485ef0e06)) (q (w 0x210c427804b00a6 0x109a025c11f00be 0x1144262851b0eaa 0x11dc1bb89fa80a7) (w 0x14c423843919ca 0x213c03c824b09ae 0xf34415811f1086 0x684057884b00be))))))) (q (q (q (q (q (q (w 0x14e02581a30f8a 0x10e41258ce508ed 0x1ae45ea4079823e 0x211c2628655190e) (w 0x10bc1d3837700f2 0x11bc421884f0122 0x212c02f83cd1056 0x68c3e281a1015e)) (q (w 0x312029c0530096 0x146c14984b91582 0x2442178053173a 0x2bc42583cd1056) (w 0x12c0d187c50342 0x12e02f824b09ae 0x2cf42d08d451325 0x369c32c88cb064a))) (q (q (w 0x1ea43da88a9068e 0x1f82029c6230e0e 0x2d02025c1670096 0x17c12584d7035a) (w 0x214c33281670fc2 0xadc3f2404b8096 0x12c6248848815f 0x2e42a388528173)) (q (w 0x8f640b89b283eb 0x2fac225849b0905 0xe2c1b783670042 0x10bc04883a70752) (w 0x1eec386879d0f8a 0x14f43e081f50cb2 0x184405c88530c46 0x59c3f0804b1092)))) (q (q (q (w 0x22c1d4404b80be 0x19a430b40b986de 0x12c02f863502cf 0x2e420fac5bd0c22) (w 0x6945bf42678116 0x1d6456882b78fc2 0x120c26b865b0f72 0x188c5d1849b108e)) (q (w 0x184402f804b1096 0xf361c5878f0896 0x1ee43ac89c9056d 0x2e8c1b4865b108e) (w 0x12c42583cd0c46 0x11fa15bc61100be 0x26344d28449123a 0x287a1b4c6111752))) (q (q (w 0x211c256862309ae 0x12c425805f1746 0xfb63088c27079b 0x1d4437d89090d7d) (w 0x2e220dc75d0ea6 0xcac20d82d9080e 0x1f8439982191422 0x210c241811507da)) (q (w 0x2e8c42384ad0c22 0x2134025884b00be 0x22c1b483cd0712 0x2e615b81f510a6) (w 0x86600a89a504cd 0x112405c84f309a9 0x212c1b483830432 0x22c0fa88530096))))) (q (q (q (q (w 0x165442540b9856e 0xc244be41f58096 0x37c041814e8433 0x4b4242843708b2) (w 0x6ac0d287e11996 0x1d6414687c50a0a 0x1ecc3dc870d1272 0x2e8c46588470f76)) (q (w 0x184402f804b1096 0x135c05c882b03ea 0x2ab433485328107 0x12c31a85810b7a) (w 0x24741e2805f0c46 0xc943d786770efa 0x23a412e870d1212 0x2dfc475875d0ea2))) (q (q (w 0x212c42787e1034a 0x2e441581f50096 0x2e8c423862309ae 0x23c6a741f580be) (w 0x1c3414642678716 0x232c3e282b78f76 0x20c23e81f504ce 0x12c42587ff09ae)) (q (w 0x20e05c882b00be 0x1f1408a82670901 0x1c3437d828d05fa 0x212c3ff88cb0f76) (w 0x7c402f80830096 0x2e44158c3f109a 0x120c1b38b3083eb 0x6a40968b4f058e)))) (q (q (q (w 0x1ffc0fa88010ba6 0x20e04180b90c22 0x20e04180b90431 0x2e62328bef19e1) (w 0x181c598803513d5 0x12c20e884a83eb 0x272210cc0831092 0xefc4ca84650bfa)) (q (w 0x8643f0836b0752 0x7b4568436980ce 0x8643f089c902e6 0x27bc227845683db) (w 0x2f3c3d981211272 0x12b43118a2f18e6 0x12c425805f0872 0xda442380831092))) (q (q (w 0xefe4c3892486d3 0xf3631a85bd02dd 0x1f6a1f6c04b00be 0x14942858b0719a2) (w 0x1b143b3852d0602 0x35a42bc86cd0eb2 0x7c410e86cf0f22 0x21342ad8369054a)) (q (w 0x17c025884b07da 0xc0610c87e112ae 0x106e256843908ad 0x17c1b0836b108e) (w 0xea220ec04b1096 0xc04203841116ae 0x8743638939083a 0xfb4426855b03e2)))))) (q (q (q (q (q (w 0x2124025884b054a 0x1f844ab83690106 0x2d5c0bc43018432 0x24e4146841d0f8a) (w 0x31cc3dd87b30e1a 0x212402f804b1096 0x8643f089570106 0xade15b8c7282f3)) (q (w 0x5e6180817910a5 0xefc0da84ad0169 0x1cc415b87c516ae 0x212402f804b1096) (w 0x5e410c87e10106 0x12c0f6882a8097 0x1d4458c8a7e8097 0x137439e88dd1272))) (q (q (w 0x12e025885480bf 0x2d52041c10102c9 0x5961eb80b587ea 0x1d6564807516a9) (w 0x33ba0bcc0630749 0x14a45ff41ed8222 0x1a7c52e80f08433 0x3c601581d50d7a)) (q (w 0x29c2180c11f0d91 0xd1c5e383f10b82 0x1c143d688cb0cb2 0x1b944c786871212) (w 0xb2e165854886d3 0x1d821dfc07f17d9 0x222a1f6c3bf024e 0x1d8220ec89900aa)))) (q (q (q (w 0x2442213c10f01fa 0x188c4e9444f821e 0x27ac01f8b1c88e3 0x2dd223ec36b1316) (w 0x2f3465f449b8dde 0x145e55e85aa89ab 0x149e25684df1419 0x2ca299cc810ec1)) (q (w 0x2c4413e40b389d6 0x9e613c85a703ee 0x1c5213ec02b1011 0x1fc3b04539879e) (w 0xe7a29ec2c7029e 0x7b40254547870e 0x1484249852283db 0x1ce03987f68a93))) (q (q (w 0x9ba2c0c0eb1101 0x9b6467852f04da 0x324c17482e70319 0xf842cb83df07b6) (w 0xba41c98c0684df 0x183c2b0836b16f2 0x2f1a1c9c6830a52 0x32ca2cacbab124e)) (q (w 0x339a2d5c5b9047e 0x18c400f45c18646 0x115622a8a848ba3 0x221a315c44d194d) (w 0x18c63f988bf1556 0x5223ec44508f9 0x1984446437386e6 0xe44524655832e))))) (q (q (q (q (w 0x19c6005888c8cb7 0x126233dc67b1039 0x2e0c21a469196e6 0x10a42914699988a) (w 0x12140a38ba68d3b 0x286c1c4860708fe 0x4cc5bb41478c1e 0x1ae633e821a8d3f)) (q (w 0x5235ec4d112fd 0x2a235fc4c90972 0x15e40e240a9885a 0x1eb451b8bc70946) (w 0x10b44c786870e0a 0x30920e2c3290c46 0xe3c2a946c198a6 0x43442d45538b5a))) (q (q (w 0x22cc4cf88ca8b5b 0xe9c2eb8bbe8d87 0x29ac14580590d8f 0x152366c529156a) (w 0x1b1a36cc00b037a 0x1b1e3238c5503fe 0x3fe16780ff05e1 0x348c23681130611)) (q (w 0x181c56e835c8dd7 0x1bf609b8a4c8ddb 0x53c041807706b9 0x6fc27885b880ef) (w 0x308a041c1b30a36 0xaa437841bf8652 0x1bec15080f08de3 0x1a1c2be847081e3)))) (q (q (q (w 0xb0c19481230242 0x31cc02582210f76 0x143078669134e 0x82c31a85bd09f2) (w 0x48c13e412189be 0x27c448282db05ba 0x1eec3da86fb0d0e 0xca416184df18e6)) (q (w 0x32fa110c3030096 0x1ddc2798b83099e 0x1a7c2a986c100ca 0x1fa422187bf03d2) (w 0x12c3f387dd0442 0x5a461a42218606 0x10d2110c20b0442 0x1a7c35e8475021e))) (q (q (w 0x1f9c0cb87e90886 0x1fa43348b04832f 0x8843f9819709f2 0x30d40908303060e) (w 0x82c11087f3032e 0x374a090c3070606 0x27543d181e91212 0xb6a110c623146e)) (q (w 0x1c34343834701e2 0x15ec3d340f18586 0x1ca431c88cb0c66 0x10dc07887ad0f76) (w 0x188c16180050a6e 0x37c64b83291526 0x3c602583291526 0x25fc40184b5197d))))))))) (q (q (q (q (q (q (q (q (w 0x3c43f48443156e 0x196c1948a9301be 0x2e1c30b86610fe6 0x1f9c02581210fd6) (w 0x183c18383030fde 0x1fca078c6830416 0x183c1818a2d1566 0x1fa461788948243)) (q (w 0x13943d988ca84fb 0x8841ab874b0a22 0x157c29487750e56 0x1fbc06383290c46) (w 0x1430785371be6 0x48402582c30416 0x31e13e80f10872 0x183c06389c90fd5))) (q (q (w 0x4866f987ea818f 0x88c1cc80830aa1 0x14bc494826d030a 0x2f40288c55180e) (w 0x88425181ad1792 0x114430785290d06 0x37c19482c30c6a 0x16f454980f10096)) (q (w 0x31c090804b0652 0x37cc66a4051955e 0x3c422880510cb6 0xca422a86e880a3) (w 0x1a8c68f4083895a 0x4861948dfe818f 0x9b60788185895a 0x1bec1a58b3b142d)))) (q (q (q (w 0x9f6285875d0e1a 0xb7c006c04f0019 0x1bec3438905142e 0xc9c4c243578586) (w 0x2f3c6a481bc88ab 0x37fc3d983291272 0x12b421c800518e6 0x2abc136804a837b)) (q (w 0x37cc66a87f70fd2 0x14602880f108a2 0x27dc482426d922e 0x121426b81150cba) (w 0x13f432e447188fe 0x157e1ab87ba896b 0x154c2bec86f197d 0x32ac2c6858b03fe))) (q (q (w 0x154e028822b0cbe 0x6540e781a111ad 0x32fc098815f142a 0x16cc49a886f0eee) (w 0x7fc142828f0522 0x14a411583211432 0x157c187419595e6 0x164450a8651039e)) (q (w 0x16e40ff857d0a52 0x656161819508de 0x1c0c3dd84b50931 0x7a450b88df0df6) (w 0xf941c786df156a 0x1fcc6088599032a 0x12ac25287f70aa6 0x1440788005095a))))) (q (q (q (q (w 0x128c3f7826d0096 0x14445e48a96832b 0x285c4ef86f30342 0x188c16181e90446) (w 0xca43f98a9301be 0x2a4c22986470096 0x3c462486830fe6 0xca402888ef0946)) (q (w 0x1fac477865b0096 0x8820cac26d032a 0xca4161860f0a52 0x8860ca826d0096) (w 0x1eb437d800d1209 0xc3e19487bf146e 0xb0c17c800d05ed 0x3012229c6fb001b))) (q (q (w 0xb4465344b58af2 0x23f422b45118c5e 0x16641ab87390f76 0x112c288817d0aa2) (w 0x301c0e78361168e 0x11bc3078591142a 0x654078826d0096 0x30b40288af30a52)) (q (w 0x67a2a9c2210fee 0x197406c80d509ae 0xd5c65f87bb1462 0xa3c14885b30b32) (w 0x14440be824f0aa2 0x73c0f087770896 0x12c23780f10c1e 0x30b40288af30a52)))) (q (q (q (w 0x5f432340d98456 0x67e616844b0a22 0x5f41278a270aa1 0x166460887ea82fb) (w 0x17b450c86590d12 0x1bec49c87bb08ae 0x32d40f48a170de6 0xdc0be82490c5e)) (q (w 0x324c1b0819f0eee 0x2bcc616855301b2 0x8ac028860f0a52 0x654136804b01e2) (w 0xd5206cc2210fee 0x241450b811503d2 0x3662de80d881e3 0x1fdc06c8ceb0fe5))) (q (q (w 0x1466f980510442 0x1b3206cc67110fd 0x14a43078a9f063a 0x127428d417d946a) (w 0xd9c1cc8187197e 0x10d460383851bca 0x80c1378c9b173e 0x183c5bc817d047e)) (q (w 0x1a0c2de852900a2 0xc843f581ad032b 0x67e3fb83290096 0x6b425a82e70329) (w 0x221438288e70c72 0x67c34183090c46 0x1fac3fb80510fbe 0x1e0411d8a70832b)))))) (q (q (q (q (q (w 0x6545c387f2833f 0xb2c17e41958fd6 0x652110c00505f2 0x12a0cac7eb11de) (w 0xb0c664423b92da 0xf441f8819e84db 0x67e4658659091a 0x1eb43dd8a370c72)) (q (w 0x14dc516804b04da 0x22740ca80050c1e 0xf343118051106a 0xa3e516804a84df) (w 0x654307826f0652 0x8c376814e84df 0x414268866d18b2 0x241450b8851022a))) (q (q (w 0x28b40258323064e 0x183c0058a5d10fe 0xb2e190889d000a 0x14a4297857918b5) (w 0xb7c0e78211041e 0x29f462e887f0d46 0x241450b83fb009e 0x12c1618323064e)) (q (w 0x183c165888d1a02 0x1b3c37d889d000a 0x6843db878d0d0e 0x1eec38682a50696) (w 0x6a41654211906a 0x1dc0308bda8597 0x345c01e80a106ba 0x1c0c1a581a1031a)))) (q (q (q (w 0x23141ed82cb11be 0x316423686030c0e 0x21fc08284d11706 0xc8441a860f0016) (w 0x190c01b8c06807b 0xc60808031029e 0x1de04781471119 0x2ddc1ca86071561)) (q (w 0x2edc03b814f0322 0x28d430e848f0062 0x2234190860f145a 0x1c0c1a581a1007a) (w 0x5a445082a511be 0xb040044031906a 0x163c48282f90096 0x545db4009822a))) (q (q (w 0x32cc26b85911612 0xe3c2cc823f0cba 0x14a455a8551196a 0x28b40258a1703d2) (w 0xf444680310012 0xa9430783210422 0xc641a81691142 0xdcc6878591180d)) (q (w 0x241c78b09176e 0x185c025869301e2 0x26294860f1a02 0xf60f48dd10cb9) (w 0x1de3078a2d0c35 0x12c26b803d142d 0x1dc4468d010012 0x242446f860f0a52))))) (q (q (q (q (w 0x228415283470e06 0x196c41a803102d2 0x654115805104de 0xc638983468013) (w 0x28dc590819f178d 0x188c13687ad0f76 0x14dc01ec329000a 0x1de00488ef0cb6)) (q (w 0x2403b8b871079 0x1de0ca823b00a2 0x285c2d081ef198d 0x237c4c788cb0cb2) (w 0x1eb43dd80c90ad2 0x2e242ca87030e0a 0x141528c1904da 0xca454982c30c46))) (q (q (w 0x14bc0db8a608193 0x18ec2bc84a30a52 0x12c1948623178e 0x2f2a0a3c65b060a) (w 0x241450b82db1b4e 0x1e8c37d86871212 0x37c06481470f5a 0x12c16183291526)) (q (w 0x14dc3118683060a 0x23bc32d8077000a 0x2602881950012 0x1de31a84f902dd) (w 0x2992064c12d164d 0x6f43f3414780a2 0x240a3804b0726 0x51e3f486350456)))) (q (q (q (w 0x2920b7c44518e1 0x299c64940a5835e 0x65656e89728323 0x13e429785d50cd1) (w 0x28d40048c110a52 0x1b944848c72833f 0xca40cf81cf05b6 0x183c516804b0586)) (q (w 0x67e00481470c6a 0x220a3c96d028d 0x16f401e407780ee 0x12c03b86350a6e) (w 0x1440cf8833028e 0x2f9c5fb802080ef 0x861828ca30206 0x1de0288c3f00ed))) (q (q (w 0x284a01ec6350079 0x1dc3fb81478a52 0x30841728650833f 0x6be31684bb088a) (w 0x1fdc0288c3f19a9 0x13445b041ef80ee 0x33b40d78cbf0b66 0x14ac0f78451032e)) (q (w 0x1dc3fb822b0c1e 0x65e0048c110a52 0x65c61f89eb19a9 0x28d432f87f30a52) (w 0x67c02880770fee 0x33542228148832f 0x16e44948c3f0406 0x14a4115860f0776))))))) (q (q (q (q (q (q (w 0x2460880510cbe 0x164c51a86431926 0x1dc3fb8197180e 0x32d40cc8b9e8293) (w 0x32fc2d983ff07f2 0x197c0cf81970292 0x1fdc2948c11146a 0x1dc02880090c1e)) (q (w 0x28b40b485aa8293 0x2b9a0cbc5290c1e 0x19a20cccd6d0682 0xffc0cc8a13063e) (w 0x304461f8a350d9a 0x13e4028860f0a52 0x183c51680770012 0x3544b241998292))) (q (q (w 0x9ec5fc8ca705a6 0xa4412483bb0c5a 0x11f420e816902fa 0x183c0cc8529145a) (w 0x3044028814900ee 0x35840c540d58012 0x11341ae851f007e 0x1a4c13d864301aa)) (q (w 0x11f420e862d032e 0x28d43668a2d071a 0x1dc028822b0c1e 0x14a40cc83bb0292) (w 0x14461f80091822 0x86010804a8013 0x18aa028caaf187d 0x2b9c3b0862d059e)))) (q (q (q (w 0x5f450982030b66 0x2abc2948c1116f2 0x198402880d902d2 0x250c1db4077946a) (w 0x6c57e40d59726 0x1c740044149970a 0x16bc2e8824e8317 0xffc3348219063e)) (q (w 0x183c3b18a6b059e 0x65e2948b79101e 0x30440cb838d0d99 0x28d455784f90316) (w 0x62e0258077083a 0x23b20cbc6cd15ed 0xd2c44281a10642 0x4545034199854a))) (q (q (w 0x7a4144828705fa 0x196426b85990aa2 0x1c0c46f89091196 0x2de41ad8de50332) (w 0xe3464d852902fa 0x22543118197070a 0x203c4468833170e 0x10743078a35155e)) (q (w 0x167c32c417d80ee 0x1c0c46f890905fa 0xd6a0ccc623023e 0xeda0cfc6bf1bca) (w 0x2dc40af8421013a 0x67c0c6818707c2 0xd2c44281a10642 0xe141c68c9b0332))))) (q (q (q (q (w 0x2ea20ccc2a51042 0x6640cb41af8806 0x5f420e8aaf0012 0x28d430786690316) (w 0x29da0ccc04b00ee 0x242447382f91b4e 0xd1c381870511be 0x65a0f7c623000a)) (q (w 0x67c0cb4203870a 0x10bc13f851b0406 0x87c26b87d50366 0x2abc0cc88870f92) (w 0x240c5817d023e 0x1dc51a86691042 0x2b0c1f441998096 0x19cc37a8025016e))) (q (q (w 0x14c03c879d0346 0x146c21787130f86 0x2e741018d7b0972 0x1f2426b84e5035a) (w 0x66441c883d1062 0x2abc00285370cd2 0x47c03b841d146a 0x24025818b02fa)) (q (w 0x1bec037813e80a7 0x1d1438187a30d4e 0x10e408f8c1f03f6 0x1e41bb819680f3) (w 0x199443f889d106a 0x107451a8aaf00a6 0x12c0c5817d00ee 0x1bc11040538012)))) (q (q (q (w 0x12c028805280df 0x2084477839280a3 0x14e0258051170e 0x108420a8cc112f1) (w 0xe3456e83a480ef 0x4fe00a87a0816f 0x2dc5358385099e 0x181c222844708c2)) (q (w 0x353205bc60f155e 0x5f63c18763023e 0x5f20c5c377175e 0xdac0c5417d86ee) (w 0x244c0048389071a 0x2abc0cb40b7816e 0x14402980b7146a 0xdb437540b78096))) (q (q (w 0x111405f854e8317 0x534233846d0c0e 0x2fe64e860f0c3a 0x325405f835f14d5) (w 0x2abc307861d0316 0xe241c6817c817f 0x2dc64a818b017e 0x183c30e805100a6)) (q (w 0x1460258aaf0012 0x14e305846313d1 0x1eec38680311931 0xa940f740318cb2) (w 0x379425c8148816f 0x7c0a440bf8992 0x5360dc869c8293 0x53449181710291)))))) (q (q (q (q (q (w 0x10a4625414d8372 0x62e2d0819c82e3 0x34420cbcb750e4a 0x2ce41f981999632) (w 0x6462948190833f 0x17d42f68af105f1 0xfcc59c8cf883df 0x1abc5a887af1586)) (q (w 0x80e002870d0df6 0x237c22b85f505ed 0x84635486a71272 0x1c7a09fc01b027d) (w 0x26ca110c0e301d2 0x2d344ba423b852a 0x217c150829b0b8a 0x2c0458c850b0696))) (q (q (w 0x1d4c3828005034a 0x2d7428242498f66 0x263c356821284df 0x84e37986f912c6) (w 0x2ad41118d670409 0x14416a83ff0b66 0x12fc2698148840b 0x9fe662845a84f7)) (q (w 0x522143c323148d 0x13da144c4bb099a 0x170c609878301a2 0x17c4184828915e6) (w 0x195422185290d06 0x2409b8a350cc2 0x5a4410805105aa 0x1c646368b5481a3)))) (q (q (q (w 0xdac5098c55040a 0x14416a82bd0ac2 0x1a0c2948009026e 0x1a0c6088309185a) (w 0xb54004813701a2 0x16d443e40d180a2 0x14416a8169057a 0x21fc6088009026e)) (q (w 0x2ad2148c0d111de 0xa441c783f9044e 0x23bc43f83091822 0xaf4068887d0d06) (w 0x2409b805105aa 0xbec1b0827e81a3 0x10dc08a8c9303d2 0x17c46288205156a))) (q (q (w 0x34407582c3071e 0xb541848c2d0a52 0x2409b868300a2 0x5a460885b5040b) (w 0x279c1398cb4844f 0x285a139c53703d2 0x45c08d82730426 0xe0467d88e50646)) (q (w 0x89c4488895034a 0x14a434183090416 0xaf416180050c1e 0x3ac0b4813705aa) (w 0x84e00480d100a2 0x2402882d50df9 0x1b9426b8b7a844f 0x88c4b780650aa2))))) (q (q (q (q (w 0x19629481cf03c2 0x343c1c7820515ed 0x208430780650322 0x4dc32a886f02d2) (w 0x2402880d105aa 0x1a0c51a86610426 0x1b1c62b4065844e 0x28d43418389187e)) (q (w 0x28d4032866881a3 0x28d46378c0682d3 0x14416a830918aa 0x6463418009026e) (w 0x8161cc85d715ed 0x745d982d10ba1 0x8140ca83a702fa 0x315464785890322))) (q (q (w 0x5a418f8c4f0612 0x14a43418a3501a2 0x14416a81370c1e 0x2aac43e41698012) (w 0x188c578890482fb 0x221c3328ad28323 0x2e2407585990526 0x2408f87570322)) (q (w 0x14403280390652 0x236c33281c4840b 0x24102887d112a 0x5a401c80510652) (w 0x2a440c8420580ca 0x239c3818bab0c46 0x47c5e086f311be 0xe402880090427)))) (q (q (q (w 0x2a4a111c06502d2 0x88c43e822781d6 0x240288329040a 0x81603281690072) (w 0x2a4c06f87c708e5 0x5a401c8329170e 0x1d82111c05100ca 0x2e0c06f846713c6)) (q (w 0x22543ab84c515f2 0x2e1c18483290446 0x2409b82050d06 0x1940b4803905aa) (w 0x2c7a004c0d100a2 0xca454940518922 0x1c143d6863e80cb 0x12a44c7868706d2))) (q (q (w 0xca400288db0962 0x272c60140d18c46 0x18e20b4c329149e 0x12a102c32d1b5a) (w 0x77402542238606 0x10bc048816c84e7 0x13c427587d5170a 0xd2414981a10346)) (q (w 0x143c259416d868e 0xc1c48f81b70626 0x221a10bc7f3042e 0x259c08f8111119a) (w 0xc0c48b861d112a 0x5b419083290096 0x1eec3da870d13e2 0xe410b84d71196)))))))) (q (q (q (q (q (q (w 0x24c18984b282db 0xc1c48f81b70a1e 0x3ac6418880842f 0x93454987ed01be) (w 0x241398329042e 0x1d20b6c16d0072 0x1e743e681b309e2 0x166c32e87bb0e1a)) (q (w 0x135c44a87e9111e 0x85e3c48bc080eb 0x203444388810fce 0x17f430880750016) (w 0x256c48f86170096 0x135c004816d0cc2 0xd9c275801a80eb 0x5b603a8081166a))) (q (q (w 0x91c1ac84eb003d 0x2b4c60a85bb07b6 0x2bbc1cf8ba9045e 0x10b4004816d17aa) (w 0x1d43328c49159e 0x2bbc1178ad282db 0x2b3c0b683fd0802 0x12a03ac0750cca)) (q (w 0xd140b6c1dd049a 0x1cfc65f422f8012 0x130c25b891f0e86 0x13e4117865b0cc2) (w 0x184466a422f80ea 0x91e330891f0c2e 0xe4004816d0fd9 0xfb20b6c22f048e)))) (q (q (q (w 0x12c48d81b117ae 0x2b2c1f6825e845f 0x16f40b68307036e 0xfb401f8dca82db) (w 0x6c4514825f1442 0x241838c2f0126 0x9fe194873284bf 0x128c26282470072)) (q (w 0x256c0d085190096 0x1fcc3328297085a 0x5b603a816d04be 0x2e0a123c661096d) (w 0x4c4241425f898a 0xca411342918896 0x308c0688932844f 0x188c07582271162))) (q (q (w 0x296a113c16d0652 0x146417085fb0946 0x199421681c50c2e 0xe43118329044e) (w 0x2d640b680eb00ea 0x196a113c27300ea 0x13e4443821316b2 0x196a109c1dd0096)) (q (w 0x146408f89770996 0x199414b842d0342 0x13e40ee804b0426 0x84e126888683bb) (w 0x32b401c86170cca 0x21f430889170096 0x24113888103ba 0x13140b6c16d00ea))))) (q (q (q (q (w 0x89e1618a4683bb 0x22c0408b830ec1 0xea4223807684e7 0x9cc1b581631202) (w 0x7760b681dd1042 0x77433284c51885 0x5da03ac07502da 0x6720b6c1491982)) (q (w 0x5de2cd81611076 0x7765a784f5157d 0x9ce308844908e1 0x2ff2067c1f1019d) (w 0x2a9c5168d65001e 0xdac00484690bfa 0x1344622429581f2 0x12ec02084668597))) (q (q (w 0xc4419740418c5a 0xd24482829b0542 0xb4638686fb0696 0x123c03389ab0f85) (w 0x18741b781410f3a 0x1be446f86ad0e06 0x1eec32c85ef05f2 0x694098874f05a2)) (q (w 0x18408a86111072 0x20f42cd8661106a 0x210400488370cbe 0x18409687de80c3) (w 0xb4e67b8a5e80c3 0x12a172c6fb142d 0x156406643039256 0x16dc14280c28623)))) (q (q (q (w 0x1c3c055844b06ba 0x35ec5a784f5172e 0x24b2061c8ff0ff6 0x137428143138bda) (w 0x4144b4431d8812 0x239c49c83dc865b 0x101c431432f8872 0x7dc0fc823c8683)) (q (w 0x3261c180c8847b 0x1d3a1a2cc3d0765 0x26d441b43559636 0x18dc00485c70b7e) (w 0x2a9423c84fb107e 0x1aa435388e711ba 0x20dc004883e86af 0xf8a130c26106d3))) (q (q (w 0x10e4256847700be 0x1c0d2883901e6 0x2a9431c4007823a 0x1c0c38288dd11ce) (w 0xca4003405f869a 0x1a841ab813d00be 0x69408e843f108a 0x171c2e48839105a)) (q (w 0xda2003c04d107a 0x1c0a0835706fa 0x16f4000811d04c2 0x127c5f44001834a) (w 0x111c303839f0752 0x23ea003c36b08ca 0x188c6bd857106ce 0x13628d80bd09d6)))))) (q (q (q (w 0x12a02fc3750e9d 0x44619480f38222 0x28dc25183711825 0xb8208ec3290f5a) (w 0xca408e868702b2 0x110c40180df1082 0x29460089ae823b 0x69c3e1842b0136)) (q (w 0x1f7c399812d0342 0x47441884ad1556 0x1d3a052c8410652 0xd945c7899b175e) (w 0x2cdc524411d8886 0x8c3dd86ef0df6 0x2af43a781f70cb2 0xcac1928b1b12ea))) (q (q (w 0x135c5ba84e110e6 0x12b450687331422 0x20e4416811d1062 0x2441b8611078a) (w 0x34043ef81a50c46 0x29642080a50096 0x29430884f902cd 0x4760798968814b)) (w 0x566356870b1165 0x6944b480df11e2 0x4c3 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,3407754332579035440613137322287111),(2,67),(3,990909029969887272),(4,2040039),(5,16979255381),(6,11437368682000677011477),(8,127008694263955),(10,119860593524869),(11,8302021209458690121872),(13,119860593524871),(15,119860593524883),(16,75263565091622423983169588),(18,1261025489527685125),(22,37782510954693660796010528),(24,72541747931471940824825881),(28,138555177050236),(29,115465624150921100235956262),(30,563011532918005801),(32,626464763342024317485643481222),(36,56497869158019043824780075127055523860),(37,1474612),(38,2509133317880921260670437924070415563246682152),(40,309514329408777521576945041428),(41,8744716073670656098485),(42,138546787311701),(43,15089819494550180372486),(46,129671387903038291399876629),(47,7859200276895636701224),(48,636376443757952732354340421672),(50,68727060471828),(55,767607453075401368266445365270),(57,138550612819992),(58,16711950505),(59,8302016733900568805522),(60,37782842964560689657880601),(65,1878069770600489013),(78,1062970472298815621),(79,8892321549808993599661),(82,76171514082656976464781352),(84,9445818456957900816520),(86,68010268689594547740885152),(87,1085469776657268881),(89,137454054760658),(90,8043744301370278731862),(91,37783101232484671511928854),(92,990909029164679336),(94,123709823770784),(95,131956496638158),(96,7674638250120938897544),(97,334877730555571011208450183793491842220072),(99,17614238573116594265094239237217361926),(100,14430101657),(101,31435871731111196553953302),(102,9187478468785342161058),(103,1333127619021185060),(104,4612163451120884555801),(106,923326994791415953),(107,1108003715900235859),(108,1139533865390080096),(109,32988905996308),(119,62128917282833),(120,11438021779274065297461),(121,14295408692),(124,14295441555),(127,959370086870974611),(131,7896021699202881994838),(132,7859141737247776252037),(136,117107988602941),(140,3209972179399069605907),(142,14295867444),(144,563003285909987381),(154,1108007568553951367),(156,1139528367764480153),(159,981900731069595794),(163,16980435149),(164,131956026753228),(166,9445813953359683182737),(169,124258572877960),(172,1265580221277839385),(174,932341890627543176),(176,56631157473327),(177,15101288661),(178,8744738593318865789014),(179,1135044011805769952),(180,8338491338343905116192),(181,127008022667411),(182,8855450585157201887367),(183,14698586260),(184,1013431976714674321),(185,16577273989),(186,1108003719927685270),(187,153825244208536713577582187589123183050784),(188,107763347816583),(189,139103657795686),(190,64685353331873199203721241),(191,66800826099900788803485832),(192,1139511872942579848),(194,563003285574426677),(197,4169401061504629465120),(199,1121518367436087446),(200,68726859145238),(201,423371353878691860),(202,1108012517094457479),(203,8032114009535053277331163523334176),(204,3925084980185476497832361012339828235668865028),(205,25637412989),(206,495449291633590304),(207,32156158279432902574545803394912750924600711520274),(215,123709689479301),(222,68725987008597),(223,169333179719700),(224,9150395796464063398036),(225,990909027352477829),(226,11401240891563361411125),(228,9445872514449899380905),(230,1153045214363558048),(232,10330568516987066195975),(234,1315075283132653572),(235,25703006230),(238,65894390201306269053272209),(243,810742502202318980),(245,1012719580152844817852717539348),(246,14430150708),(247,7382654998),(249,1013431976714248337),(250,7859263342685864657033),(253,227054990180374),(257,1072093856864094849011110117401),(258,114859316620756203868667949),(259,117112082825369),(260,126455716831366),(264,1265562078530797606),(265,8855391987227976958005),(267,4169428083102863237145),(268,132506654777517),(269,8276094665860639745236720230613024),(271,22541666271249),(272,56494725384528361937416607972834058246),(273,136901614182452),(274,1153060607593136290),(275,32988905865236),(277,1335320),(279,8855450566462081663028),(285,1000352269719303057131539079193),(286,2150190459327278751536607739977749),(288,123709823836368),(289,7584145449),(290,262472608284849956897687650308),(291,1139547610023706843),(292,125732454681516985518039065),(293,68725785681945),(294,68727060881461),(295,102266259734690),(297,51176616625321926943295184909249953798),(298,14020966716625668907040),(300,13288669317),(303,15101239443),(304,64382863622552510043430937),(307,7932996257091664658577),(309,122060555886739),(310,238048294379561),(311,495449291633688608),(313,9187464955236539285557),(316,15681453008141989330991),(317,139104328851662),(318,455613016590849947041266049056),(319,68725651185696),(320,7181320242),(321,1842034377115516977),(323,265741518428700692),(324,1139542661952872654),(326,175928370339857),(327,136905707692084),(328,135254830145683),(330,75263528436833304293089428),(331,1121528813467713696),(335,139104395755684),(339,9187586566722747416772),(347,563003285574066193),(349,2150190453584401461496005454520324),(350,9335092931777203462169),(351,1441214007192264721),(355,87971199107205),(357,16980287621),(360,15975438876315786412054),(361,68010121093121211618361384),(363,508960090045620249),(364,12987070831176964505625),(370,29058572326),(374,6936804533561963102321),(383,62129319952425),(384,53332152852505),(385,140754199715892),(391,309514329667058989345580187669),(392,9187469458837174001826),(393,4058720597063177494560),(394,15385134029617613914138),(395,4169459613798282952752),(397,549499634658893865),(398,12987016787981905879119),(399,16175128781),(406,14295867545),(407,1032479776197290041062290268238),(409,32040297760945562395926534),(410,1153060609002692777),(412,32039670540121858879045636),(416,6494010598957240688680),(418,2150158272886700134584116373020693),(423,80273342496835),(424,6247192628587318973648626002313222),(425,262474421489161483201370275844),(426,8191322735015701282856),(428,887298196832829572),(429,896305396087570564),(430,950348591616016516),(431,124804368744580),(433,178125984538628),(436,11275124776),(441,119860593467525),(447,1468220762757849094),(448,62125964107796),(459,1035945575865442438),(461,62129319518230),(462,1013430876330262673),(470,463918595878305799),(471,9335047913926496157736),(472,1121518367436087431),(473,15053020595190753755202),(475,923326993851793540),(476,932334193106534532),(478,549499634658893862),(479,101165808427143),(480,56631359103001),(481,132506655138007),(484,136354543149262),(489,1396163716596441095),(496,138554573168781),(499,139104932864213),(501,32705024220259803067879527145844846429849164202016),(502,8855265905683220062340),(503,279807698175895012607363776544),(505,1261030437799796743),(509,170427859460137),(525,12544348973408069525572),(526,138552828133500),(529,132504910069896),(531,131955690741894),(541,27808430103891370167156756),(542,1387177410411536409),(543,4612122917624860639254),(551,14295908485),(553,15975267724133226709013),(554,2292187139941215088357867507892277),(565,1022438075987951764),(569,1135039061788557460),(570,16980287635),(573,15680241429891399680048),(576,122060220711062),(579,123709488226454),(583,968375636791197847),(586,29319845686869884097708052),(588,14906410425567597207584),(589,262472608284849956898157551620),(595,68723436421142),(611,62129319616553),(618,77379554472066316170887192),(627,262472306053458114634320543810),(644,76473708756679523212951740),(651,2271904725501417417617634327117868),(655,15167946885),(659,563003285574426656),(665,1080987620056645764),(668,504463086280081412),(669,1139540463332327612),(670,8855157815443671122066),(671,139103120875733),(673,886463599641382996314285588558),(675,114363102429319),(676,1153045214363517088),(677,101165338640532),(678,84122707067025),(683,99517144965267),(690,1139547059999383758),(691,4612149935922680864816),(694,1261030437329993745),(697,11474370266987869290534),(698,563012082740985904),(699,262463237744553761984097738756),(703,140754468741215),(704,8486457093106046279701),(705,15385147574503101538355),(707,1035945571167289477),(710,9445872508950931685538),(715,1135039063399170220),(726,954862636805177428),(730,131957436113102),(736,1387155418434150425),(745,136903896260761),(763,13577312605488242360361),(767,122060220711091),(774,1121518367436087494),(780,1139547611433148600),(784,120960977641668),(792,76171182027723709994508341),(800,9482766002593493065876),(803,15503909030),(805,77380587570808036982833302),(813,138555176222816),(823,3099161102320341663748),(825,3449113),(826,2629913),(827,1751958533056086060),(828,1823994134176776196),(829,3578884540675630743572),(830,1842008532686258180),(831,77682782190773638266167432),(832,15385147558008749203476),(834,16175087821),(835,3547445),(837,117112081981461),(838,1933475),(839,1720563080654151705),(840,6490650879657526347626970867998752),(842,3350799),(843,1769972931565568044),(844,120960574341233),(845,1117016417478811854),(849,14647097636781151133702),(850,3318039),(853,10921215611965601529864),(854,3514649),(855,3547417),(856,1117001570380013670),(857,3219739),(858,16980222097),(860,479138344104290253687573984152316280881156),(861,136354543165644),(865,563003286043926553),(868,53332152852502),(869,3481897),(871,3547433),(872,15237506027234533883918),(873,14352044320389790793794),(874,72543888064565304504762502),(875,14499618272979467206722),(876,1531277205459083284),(877,1842030525603495980),(878,9187491980683735900322),(879,14942340130748496445506),(880,277330607474187983474303238160),(883,27917778976),(884,4612100396326377136148),(887,1787965337627713540),(888,4169401061504629309457),(893,3547447),(896,20804231206),(902,3547457),(903,1071978770998018193),(904,3099161103420054618116),(905,92368641335345),(908,139102919499972),(910,68725987008537),(912,828759099802173585),(914,14610298737421724516418),(915,139100570427539),(921,68725651243040),(922,15101255893),(923,10330415389651463372805),(925,3837386685926659661849),(928,237502900961340),(931,80273342496875),(932,16174915748),(933,119688268305299409180672066),(934,1112497972766515369),(935,756685010740740136),(939,391846156487041044),(940,3514721),(941,954843394345042004),(943,1134987379439861884),(944,131951194325124),(945,963850593599782998),(946,1035908187637710950),(947,3383655),(949,3449191),(950,3481959),(951,1860048775491149894),(953,9445872513350387859624),(955,684627416702812184),(961,1008886589873487968),(963,127008694296791),(966,3481969),(969,990895282383364229),(970,37783101318059662709923844),(971,136354073264332),(973,132506251894917),(974,175929443950609),(975,11843372695856515293204),(978,32988704538646),(983,175925014896672),(984,139102516428953),(991,68725986730022),(1009,8892253978219376681096),(1020,563003285439946772),(1026,123709823836305),(1027,15384967400829514850324),(1032,114362498097297),(1033,123709488152729),(1034,1153054011731837073),(1035,14942245541958624911366),(1036,113812607926407),(1037,14020088513048997437500),(1038,175928370397209),(1039,732933046702085125956226564104),(1041,15053034108739421585474),(1043,136348636086288),(1047,25636380763),(1058,123314603042287727034376258),(1071,210014305001551),(1073,7674638260566366494760),(1075,1441214007192395808),(1077,14430150749),(1078,14295908505),(1079,16980336855),(1081,14429888659),(1083,136349240836228),(1085,139104395993269),(1097,15089828501747556081668),(1103,1720443784716410974),(1115,10330415394599735599109),(1117,1400670067352027156),(1122,1139548160517644476),(1125,25636610142),(1126,1540282755446382614),(1128,114860497212369227316109380),(1129,3579091739247865233428),(1130,76473450461721297935818940),(1132,11363577188362316300313),(1133,1387155418501259289),(1134,3383639),(1135,3383607),(1136,18857902102),(1137,238708374114582548),(1138,382835107532316694),(1139,3416445),(1144,1261055726567235604),(1145,210014909112423),(1146,1153060609606951132),(1151,981899629007347752),(1152,14765695186),(1153,138003474981012),(1154,20804182038),(1155,129756533653668),(1156,3383679),(1157,3137917),(1158,846776246486589580),(1159,954847243776589908),(1162,1067469668241768532),(1164,22541666254865),(1167,140754199847065),(1168,117111948386457),(1169,1153045214363574432),(1175,508963939410493478),(1176,1787976885251268612),(1177,1391681012522254396),(1179,391859900852379673),(1180,3416405),(1181,29319919527918515347783700),(1182,139104396001476),(1183,29319919527919614859411478),(1184,963862685744357416),(1185,112710680453255),(1186,1445708812874547232),(1187,140752589545625),(1188,6490633543660572011995913267822624),(1189,1878030185027371028),(1190,127008023134358),(1191,3449173),(1193,15089733919008555704326),(1195,101715093651496),(1196,123709487784071),(1198,119860593467557),(1199,101165338640520),(1200,2629943),(1201,27491012231200),(1204,14295867540),(1205,999883789940473998),(1207,1387155418031357977),(1208,959381083732123783),(1210,262470492037476332793191841836),(1211,68723033767958),(1213,968383332164452484),(1214,16711868600),(1215,120960709206164),(1216,1112492474403037348),(1217,1153060609606779061),(1219,84122639433780),(1220,139102516822164),(1221,14295908500),(1222,13758939272),(1223,3416373),(1224,1745059),(1228,1153045214429700129),(1229,135254360342663),(1230,13960249479),(1231,3137857),(1232,25703088160),(1233,3514709),(1234,132505782591621),(1236,123709958094993),(1238,132506654990502),(1240,1116972981131706408),(1244,617014041818374166),(1246,563012082740887584),(1247,1720563080452825110),(1248,84122774044758),(1249,1153045214564941969),(1250,89464680084040120937947153),(1251,851279296895164548),(1252,136905707823257),(1254,9335034404227595763874),(1255,1108009218089869462),(1256,123314344747336099095494722),(1258,563000534983131174),(1259,1135039062661013700),(1260,15168315597),(1261,9187433413538822389784),(1262,117112082473093),(1263,32988704587808),(1269,15168348324),(1270,139102516822221),(1271,15385147574503235821645),(1272,3449175),(1273,139102651064525),(1274,1724930340168548422),(1275,3137847),(1276,67076517937190),(1278,1711498158918287452),(1279,9335174033410109112488),(1280,1135039062660972740),(1281,76171182140342292813521032),(1282,3449129),(1284,169328817643556),(1285,1540284404713799750),(1286,563003286044246048),(1287,1126021967399051474),(1288,53332421550112),(1289,16980394189),(1291,20804182054),(1294,84122572824711),(1297,3514711),(1298,3468379744108309430294),(1300,1121489226686472340),(1301,1441184868859060241),(1303,563003285574426694),(1305,20737073190),(1307,208915598639164),(1308,1387199404939059250),(1309,14765711573),(1311,37783433354950489835978772),(1313,101167217918085),(1314,968356942006222961),(1316,26390829465622),(1317,1013430876867526816),(1320,123709957996749),(1321,1108018014988132550),(1322,3468379744108309454855),(1323,68310359903299754909147156),(1324,1787965337157812228),(1326,20804460563),(1327,990911779084845262),(1329,10330559516384881221654),(1332,563000536660877337),(1334,15385147574503101579341),(1335,21476286496),(1336,277331515939624790701357154348),(1337,1531305793096949828),(1338,1085493967792218277),(1341,54407860551667615931891737),(1342,1783483730447679532),(1344,103915996954786),(1345,1711498158918287413),(1346,15385147558010427047996),(1347,77380587498732848476881044),(1348,2535563671855190409825249164050436),(1349,11363577184513824161817),(1351,118207768854673),(1354,18857984032),(1357,171154379704025096),(1358,2292187139941215097370564656316460),(1360,391859901523345433),(1361,1135042911891194052),(1363,950348592085876873),(1364,27808430166941764950343700),(1365,563003285439946777),(1366,1720442135448969310),(1372,1108009217821393103),(1373,7895967656007152246870),(1374,33551491928950896100589612),(1377,20803952659),(1378,828754151395762311),(1381,101165808427141),(1383,136905372737720),(1384,136900540309654),(1386,9445818456958840709280),(1387,4169459614348240207904),(1388,1153045214095073440),(1389,1080990368634101844),(1391,135254628819094),(1392,1022420481855627428),(1393,1022418282630906004),(1394,9297969744653746610197),(1396,60479448154144),(1397,131951059410985),(1402,113812809744520),(1404,15101239429),(1405,24092983318),(1407,25636610158),(1408,1585320401255964704),(1409,9445872506202152796324),(1410,17181909207),(1412,1108007568822427798),(1413,936862535100989575),(1414,120960574963893),(1415,136354408882380),(1416,210027525054511),(1417,8191322751511731183749),(1418,968375085693083784),(1420,12987016787981436035104),(1421,14899929223),(1426,208915598762076),(1427,118211393142934),(1428,208915598639163),(1429,1117007068609527953),(1430,136353871487108),(1431,210014908588079),(1432,950367285595668612),(1433,13023815693936053395461),(1436,10330559509787811454981),(1438,309517049860838085356178350126),(1439,25636356155),(1441,1085476375001964680),(1442,14094897806459651350560),(1443,108312969494662),(1445,118207567093831),(1446,25636487227),(1447,981902929958592674),(1448,175930249535520),(1449,1819512527466668073),(1450,981902380337037398),(1453,139104932995256),(1455,139104865722574),(1456,9335115471767049961634),(1457,1117010918779699332),(1458,828750302635261968),(1459,127008023117960),(1460,136355616866513),(1461,132506655056079),(1462,1153060609002537147),(1463,139104932995260),(1465,14942340134597927993410),(1468,15168086149),(1470,1080987620258488526),(1472,12987070831176427241489),(1473,14765695123),(1476,32988905996310),(1477,7859209291242790887558),(1480,114362967720069),(1481,13758505093),(1482,127008492937366),(1483,135254360342735),(1485,113812742217864),(1486,123709957972128),(1487,9076838540037124849798),(1488,680096876355780640),(1490,1139547609218089113),(1492,13960265861),(1494,14020912712465017905172),(1495,117111143178387),(1496,15503482966),(1498,112713230590085),(1500,14094852772111974023247),(1502,13208422760010325221414),(1504,170430141210649),(1506,170431214927919),(1510,140752589545632),(1513,828750302635262097),(1514,1035950524204638342),(1515,828761847977156741),(1516,756688860172288040),(1518,1121517267790004372),(1519,15680241429891131244592),(1520,132504910069924),(1521,1153054009718317232),(1523,6789217058628868120709),(1528,210014305050718),(1529,55617266180320333491503144),(1530,14429511775),(1531,828750302635262087),(1533,16577495204),(1534,959365687951917188),(1535,132506319233197),(1540,815243901531111464),(1541,14765695124),(1542,7859128219301800099880),(1543,130305886814344),(1545,120960709206212),(1549,1139532215585407016),(1550,118211795779732),(1551,1540278906820018201),(1553,169328817643540),(1554,120960574963845),(1556,1261061223655587860),(1559,1121528813467279513),(1562,9298280511169976664088),(1563,140752589594769),(1568,9076798001593970114695),(1569,1153054010859307228),(1570,14765695109),(1571,120960574963860),(1572,136905372737751),(1574,139104396001444),(1579,15973802199),(1583,114362498097285),(1584,1017913033534840980),(1585,123622995615119364820508680),(1593,210015110307927),(1595,14295531668),(1596,132505044287624),(1597,1153060607593439420),(1598,14430101639),(1599,720660063086346375),(1600,15101255815),(1604,9298239989223523713188),(1608,14295400595),(1613,131953543258246),(1614,14295892166),(1615,732948758678933967724783665156),(1616,1013431976714698905),(1620,1135039063399170237),(1622,139104933036257),(1623,1076486769141743812),(1624,1008890439305035872),(1628,4612181467719021592608),(1629,9482747966750479745108),(1630,15385147560759206117436),(1632,123709689569415),(1639,15385147558008279416877),(1641,111225344864159682556985361),(1642,1139528367697231896),(1643,1139528367697362984),(1645,101165338624136),(1646,62128917299217),(1647,139104865665236),(1648,14698586308),(1653,139104932995287),(1655,14430150804),(1657,68310360011387797246804053),(1658,136349710721158),(1661,3136216737648679845913),(1662,729663413110751364),(1663,1085498366040055973),(1664,136903627546777),(1666,139104060399804),(1669,210014103674967),(1671,1008926177124515936),(1674,67077121941551),(1676,6247145584145743035067464222392326),(1679,119687567288493311217205314),(1680,1067476821644779680),(1684,115461750888668854173417566),(1686,828750302635278483),(1687,828750302635253896),(1688,170431214952489),(1689,210015110439015),(1690,342311506039324676),(1701,1153054010859290777),(1706,1387137825308483604),(1707,1842030525804879918),(1713,175925417607213),(1714,1035945575193837702),(1716,13577312604388730732585),(1720,1035947774888738918),(1725,981897982156013608),(1726,1711436585126035509),(1730,1819512527668027438),(1731,8264952076524132671509),(1733,8855247886883912065045),(1737,27917778992),(1741,1067465824917815432),(1742,815235105438089240),(1746,3911115110478942609412),(1751,140752589652063),(1757,76171181955672715442585733),(1758,636377350784403881446568411272),(1760,136349710737540),(1762,1117016417277452494),(1766,3023169),(1767,770030744179842629739735072788),(1770,1157564207623282852),(1776,1072076023511010966559896256518),(1777,9298240001318218866852),(1780,53332153114649),(1784,1135039061654339780),(1787,3911101603527679975449),(1788,175929444540433)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2588912 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x20cc130832d0fbd 0x4760528841023a 0xe5c5da8bd90a99 0x1f0c1da8009143a) (w 0x2fca130c0a5034e 0xcb602589570352 0xb0c01683ad018d 0xcb419486e90872)) (q (w 0x20dc1e28839105a 0x20c442084ad0012 0x9840528833023a 0x1a40008412805b) (w 0x1abc3a8814105b2 0x1b5c3a288dd0e5a 0x137468f8a5908ee 0x24fc07480e306a6))) (q (q (w 0x69408f8aa9087e 0x20e4416802d0fbe 0x10e40048837078a 0x4744188841095a) (w 0x23c2000c0a51066 0x1b6439c86af034a 0x40c025402d9066 0x31e19486e880d3)) (q (w 0x1f7c071c1030096 0x12b400080df005a 0x2104052811d1062 0x210425680e28003) (w 0x41441840a581be 0x13cc6bd40a5814a 0x3246bd40e382ea 0x4cc60441038ba6)))) (q (q (q (w 0x12041c88c08823b 0x47456f8d7b09ea 0x44208aab0096 0x5d630880a50fbe) (w 0x110c30880e3031d 0x30344bb804a81c7 0x69407181150266 0x5d441880010fbe)) (q (w 0x3ca071c841014a 0x37c016883102b2 0x69406f883311e2 0x210405287df01c6) (w 0x188c2c182f6805b 0x239c12a8b29047a 0x1d743a9870d0df6 0x2441b8839105a))) (q (q (w 0x1c3453740a5895a 0x18dc3d6887310c6 0x101c1e587c30c46 0x29ec05282d91702) (w 0x2d3c59340a5895a 0x38e3fd8adf1af6 0x45421d83c700a1 0x12b430880a501c6)) (q (w 0x29608187de80a3 0x146420800100a2 0x1962052c1a50149 0x1b6c55e81f703ae) (w 0x138439983b30656 0x129c3118a11141a 0x20e441680e3022a 0x2943088009106e))))) (q (q (q (q (w 0x21044188051095a 0x35ea028c001014a 0x17a052c49309ea 0x2940c783b10262) (w 0x1444bf8c1d0002 0xb3c0254001805a 0x128c0168c0a80a3 0x17e42084ad1062)) (q (w 0x210400088330242 0x5445f38bd8814b 0xb4052804b12ae 0x1f7c0d387c30342) (w 0x2504506402d834a 0x2104000805f005a 0x5440848bd8805b 0x17e025895702ae))) (q (q (w 0x8da052c4f11af5 0x12a071c23305d2 0x7640254109866e 0x4ce182804a8243) (w 0x12a0acc2eb0095 0x42c025417585de 0x63e178804a8217 0x12a0ebc2f30095)) (q (w 0x43402541d9921a 0x3ee07d804a821b 0x12a07bc0f70095 0xba402541138226) (w 0x956171804a847b 0x12a130c2cd0095 0x77c02542cd8662 0x78e0f1804a83bf)))) (q (q (q (w 0xc220f2c1e50095 0xb5418542cf85aa 0x79e16a81e685c7 0x12a174c2d5067d) (w 0xcec02542e785ce 0xbbe4c1804a85d7 0x12a178c2d514f5 0x2a0402542f38cfe)) (q (w 0xc26570804a860b 0x12a185cae30095 0x2a1c025432d90e6 0xcde5eb804a8663) (w 0x2cc219dca430095 0x155c025433f85aa 0xd5e43d804a86a7 0x12a1b2cb8b0095))) (q (q (w 0xb546c3436d9302 0xdd66ce804a86e3 0x12a1c2c2d51b15 0x1c9c02541818302) (w 0xe4616a89fe871f 0xaf21c9cb790095 0xb540e042bd85aa 0xe56680804a8383)) (q (w 0x271a1cbc2d5091d 0x1904025439985aa 0xed65d7804a8763 0x12a1ddc2d515c9) (w 0x318402543cd8daa 0xf765ff804a87a3 0x12a1f1cc9b0095 0xb5405c42ed85da)))))) (q (q (q (q (q (w 0x7d616a81f48173 0x12a039c0730095 0x3fc0254107820e 0xfa62d6804a81ff) (w 0x12a16ac2d517f9 0x14c02542198432 0xff6586804a80a7 0x12a08ec11d0095)) (q (w 0x17d4545404b81c6 0xa401380e388b6 0x222400488808053 0x55403f810687ff) (w 0x14a428f410782a2 0x232c1f884e68807 0x5221f8c6230cb2 0x262a209c4bd099e))) (q (q (w 0xa22214c9eb1472 0x11943a6822d15ea 0x17f42fd836b13d6 0x7dc14d89628857) (w 0x24e41a8845e886b 0x193c2518249131e 0x238c190811b022e 0x10ac43e80eb19f6)) (q (w 0x224430b861f0bf2 0x69410585bd0586 0x27445998b188493 0x19e40bb84e116e6) (w 0xe046c283231aae 0x3ac67d81170236 0x22321a8c8e51422 0x93444c80750492)))) (q (q (q (w 0x92426388328493 0x10ae38686908493 0x10ee1ff800b111d 0x2df221fc79f10cd) (w 0xb340c7444d882a 0xcb4299445784c2 0x248c6e2852288b7 0x262a230cad90792)) (q (w 0x16c1b283cd0c0e 0x16e1da839f0752 0x11423483e1120d 0xed443b81e50226) (w 0xd961858530808b 0x2b3a069c0d30941 0xe4465643cd8266 0xf344448c2f07c3))) (q (q (w 0x2c02a43cd9112 0x118e2d08a8880ab 0x11c603f812f029d 0xede08080f5076d) (w 0xb6c06f81cf18ed 0x1c144c782c3044e 0x1ec43f481a50692 0x21f403a888d101e)) (q (w 0x414514829488ef 0x36f223cc80f0342 0x248418380930272 0x7a40f88833123e) (w 0x13e4004888f13be 0x4e643e82c308f2 0x11a401f826903cd 0x17ec2fe8bfb0a5a))))) (q (q (q (q (w 0xca4268889888f3 0x10c46578cfe88fb 0x219c51588950f9a 0x79c170898f0e0a) (w 0x1512246c833039e 0xb841bb820d042a 0x176c1a68687193a 0x225438287690f5a)) (q (w 0x226421f86811afa 0x14d429285790c86 0xdac004888f13d6 0x83643e847d0946) (w 0x37c106803f0919 0x11e430b88330012 0x21f41b580b908fa 0x3c01a8d64807f))) (q (q (w 0x2401f82d518ee 0x3272007c87d06d6 0x6c2398417070e 0x14b43b1864307be) (w 0x181c22281e50c2e 0x262c63b846d0bfa 0x3cc43e836b076a 0x1a1c611403f90fa)) (q (w 0x226423e8d7d0f5a 0x15e423284a30c86 0x2fec29a86070c2e 0x83643e836b13d6) (w 0xe9467083d50169 0x2d630e822d0752 0x3c0d284c51119 0x144c446400f90fa)))) (q (q (q (w 0x1fa40a583a90272 0x185c23e80b5001e 0x83443e836b0c3a 0x594296413981be) (w 0x8b430383a9074a 0x4e405c862108ca 0xdac30e80df041a 0xa543f440b990fa)) (q (w 0x31dc23680b5001e 0x21f41b5880f0172 0x7c43df400f807e 0x199444c888d007f) (w 0x185c004888f0cbe 0xfc41940b59066 0x223c00488968173 0x14d205cc0b90273))) (q (q (w 0x26941d4414b83be 0x8363b68bbc82cb 0x285c2cd86f7077a 0xf8444a855b042b) (w 0x24447883303e2 0x27e42518998852b 0xca431189d513be 0x4cc16182951132)) (q (w 0x2444781f10c3e 0x166c18d42959066 0x225431182d58ab6 0xa5433086651132) (w 0x225c004888f1066 0xd4c55d82f2852b 0x19842fd8899049a 0xc1c44a861f0c3a))))))) (q (q (q (q (q (q (w 0x244478295185e 0xc3c0634295912e 0x270456842f3895a 0x5ce44b89c902e6) (w 0x85444a83910169 0x225c004888f03e2 0x2262187c1731066 0x223418780b98172)) (q (w 0x2e2187c173052a 0x156c44a80b50722 0x225c004888f061e 0x5cc4198295111a) (w 0x41c19b89c0816b 0x225c05a81330352 0x2e610686f6816b 0xea2083cbf705d9))) (q (q (w 0xdac07c8991154e 0xf5c1fa813e82e7 0x181c1b5852d074a 0x3e44c88aa7088a) (w 0x2c2c0a4417382e6 0xdac0b184c11982 0x3e43b0807f1202 0x2c2a07cc17313ba)) (q (w 0x5cc436420d8832 0x148405d85e682e7 0xcc0fa898a8177 0x6a019c36b0116) (w 0xd74342808118f2 0x2e0c3038445067e 0xdac4c88465188a 0xd7420b897083eb)))) (q (q (q (w 0x2644223813f067e 0x105c2a3429586d6 0x187c43b430f8036 0x10c42ed8095045a) (w 0xe941cf89eb0a5a 0x262c07e835b06be 0xc3c0b98991052a 0xdac0fa84cf097a)) (q (w 0x8b40198164845b 0xce1b581f5097a 0x4fc18783930771 0x25a44c5816f0c0e) (w 0xcc1da899101e6 0x111409f403386d6 0x9c449413f888e 0x52435a8666804f))) (q (q (w 0x58c2628c37073a 0x6940d188a30fae 0x6840b987f50066 0x97c4ce887682cb) (w 0x58c226836b15f2 0x32420fac0331146 0x1ec10640fd81fa 0x8b62688df0841b)) (q (w 0x13444608329087d 0x119406f89b10946 0x181c07e898b089e 0x59401988bd06d6) (w 0x133c2688a0084bf 0x79c10589b11706 0x27ac296803504d2 0x97e019836b04be))))) (q (q (q (q (w 0x11b44c589690459 0xcc1b5825f01e6 0x7b60f68896845b 0x130c34d83870089) (w 0xcc0b1844d0742 0x16a022c22d06d6 0x26440b1825f889a 0x11b20b1c03306d6)) (q (w 0x22f214ac36b01e6 0x58c451803305ae 0x58e0f681730fea 0x52c0c083df1405) (w 0xdac14a8163107e 0x21da0b1c22d0066 0x3fc025811302f2 0x165c6548263031e))) (q (q (w 0x206443b404b87be 0x15940c780ff0226 0x182402580ff8c92 0xdac0ef814b13d6) (w 0x63a025c22d0066 0xdac07f8ca901e6 0x3fe1ef822d0066 0x3fc0f184d10b2d)) (q (w 0x27aa07fc3df0066 0x104a089c60904aa 0x1b3c4e287d70832 0x128c203850b0eba) (w 0x22f445188ad0ab6 0xe8c1bb873a8297 0x33bc2ad88970296 0x14a40e7823d115a)))) (q (q (q (w 0x44c07f852d0a6a 0x1fd401988bd06d6 0x58c116816502e6 0x116025883f008a) (w 0x12e26f859b1971 0x254a022c0450529 0xe9207fc1eb03a2 0x12c44b81138706)) (q (w 0xdac5008529115a 0x7d41168165117a 0xcc20984a31182 0x3fc10d404b899e) (w 0x1d1446e86af0ea2 0x311c41f84371416 0x2e0c3b0810f0386 0x28040a98377071a))) (q (q (w 0x22d443a836b0a52 0xcc45e822d02ca 0x28ec44b80451182 0x5cc3fa81f50096) (w 0x263c4738bac81ff 0x11ac06f80451182 0x86a087c04b06d6 0x1d4c0a1813d004e)) (q (w 0x22d443a810f0d52 0xcc45e88c102ca 0x1fd40fa8a3b112e 0x27ac23580df02e6) (w 0x9e025836b039e 0x1ab43ac80250d71 0x9437c8904804b 0x252a012c11f0232)))))) (q (q (q (q (q (w 0xbec62386f301be 0x941d681f9086e 0x22f401382c3023e 0x59445a88750066) (w 0x1fd40fa80451182 0x225c07f88ad02e6 0x1592012c04b1476 0x8b41b58a3b0226)) (q (w 0xf040fa4027804a 0x9c44b82bd115a 0x940b987f5008a 0x83c15d82de804f) (w 0x12e0f1818e808b 0x13cc27a83af14bd 0x134406640ff8886 0x33641f87fb01fe))) (q (q (w 0x441a87fb0db9 0xb4a07fc0cd107e 0x110c07f84ed09d2 0x20fc0668001106a) (w 0x5c41ce813e819b 0x6b4167803107fa 0x16f4311861d098a 0x20fc00488370b36)) (q (w 0x13145ee40318fbe 0xc430a824d01e6 0x3fe41f8009106e 0x6c4126810b00bd) (w 0x17e41f8009106e 0x187c16784c507f9 0x17c01880ff0bfa 0x19946214031907e)))) (q (q (q (w 0x20f4262805f907e 0x1dc28d40318062 0x13145c181ad07fa 0xc4088832902de) (w 0x113428c40318ff6 0x1984261824700be 0xc641f80310072 0x1ec202fc65f0ee5)) (q (w 0xc441a802d0ff6 0xf043ef4077907e 0x20cc004883700ee 0x20fc0188835019a) (w 0x85c12f88348063 0x5cc38c87df0782 0x2441b87fb06d6 0xc426b80cd1066))) (q (q (w 0x178203bc83f0b7a 0x1dcc1d783f70802 0x20f432f80310b0a 0x20ca03bc83f00ee) (w 0x135c06680ff8496 0x42e03b88410062 0x7e437d8a5d1bc1 0xb0c46589f90f76)) (q (w 0x1f7c181810f8652 0x20dc41686230216 0x334419883f0012 0x1dc420803109ae) (w 0x14342878006819b 0x1dc0168835019a 0x132003c031107e 0x201421788330872))))) (q (q (q (q (w 0x1c3415f87c30366 0x28dc25688350f76 0x20c444f87b311ce 0x2f4c3894031800e) (w 0x9342ba895700d2 0x20d401887df036e 0x1ecc4738a37095a 0xc60038831113e)) (q (w 0x6dc4ab8069020d 0x26a4275816c809b 0x1e743e180d500f6 0xb441a85bd0ff6) (w 0x3ec2de83e30c6a 0x26c24e80a480ef 0x61c3ce87c31352 0x1f7c0d68077031a))) (q (q (w 0x20d41908329009a 0x18d441f802d0062 0xc644f87bb0e1a 0xa8416d825b0b99) (w 0xc8c16e4077864e 0xd1a052c5f301d6 0x33615085cd04ba 0x19443008a130205)) (q (w 0x20c402a88330af2 0x3561908841000e 0xe0c1b3848b1af5 0xe5440883a91292) (w 0x20e42068409011e 0x148a081c407105a 0x40c41a86610376 0x173420387130686)))) (q (q (q (w 0x20cc42080d50b96 0x356003883100aa 0x68401084531845 0x3541a383490e26) (w 0x20c402a88330fbe 0x863868687000e 0x5dc052832d0681 0x2c040ce83eb05ea)) (q (w 0x20b441c81a505a2 0x20c402a88330b36 0x1f0c4978687000e 0x532052c70d0f3a) (w 0x1e743e185bd0cc2 0x1e3449781f70042 0x166c419883f0f6e 0x21045f887bb0e1a))) (q (q (w 0xc4003883100aa 0x207414980a481ab 0x33401080d5106a 0x1e343ac892f03ee) (w 0x1edc3dc870d0ed6 0x166c5f887bb0f6a 0x2b5a010c031107e 0x32b441a859b034a)) (q (w 0x20cc420883f0c22 0x1c418803100aa 0x23fc40840218042 0x1f0c08a826704e6) (w 0x1c3437d8df9120a 0x1f7c1ca8bf10f76 0x184465688350042 0x1544208833107e)))))))) (q (q (q (q (q (q (q (w 0x20c43fd859b0062 0x43c0994021800e 0x20d46248acf1066 0x17c420802d0c46) (w 0x20fc010883d105a 0x441a40318fbe 0x210407f80019892 0x8441e883f00be)) (q (w 0x236417540218062 0x195c69485ef0642 0x8601083688063 0xf0c2268195173d) (w 0xe2430985290f0e 0xd840e780e2814b 0x336075852d0a5e 0x2006c0eb0019))) (q (q (w 0x1c6c2a1400180be 0x2d3432c86970bd6 0x356216824080bf 0x1844241806108fd) (w 0x38e5a3852e80c3 0x184303844b0a5a 0x135c31a86451636 0xb9a030c6110c2e)) (q (w 0x14b4297836f0732 0xb9c01a839881ff 0xd9c29884210752 0x348207fc0ff1952) (w 0x1132081cca9035a 0xd418c83a90942 0xb9c1cc826505d2 0x34c1af41078a6a)))) (q (q (q (w 0x41c1b3836f1af6 0x2ae424181350206 0x19a407f86010c0e 0x401084d700c2) (w 0x20fc308861712fa 0x120c098835e80c3 0x34e3088607026a 0x63a07fc39712f9)) (q (w 0x34c07f81e5023a 0x135c30486070906 0x18441f86110042 0x3fc1c98a4480c3) (w 0x8426b8483026a 0x20fc3088001107a 0x2c4c12c400180c2 0xd460740d386de))) (q (q (w 0x14b40698531169e 0x11245fa835d06de 0x1fec03080010896 0x26f2000c02109ae) (w 0x20f43e187130346 0x15426b82971352 0x2441b80071062 0x93441e4035835a)) (q (w 0xd43ef8297051e 0x20dc418805509ae 0xb441a81ad0012 0x20cc0038cd7107e) (w 0x113201ac0210002 0x17f4059851b052e 0x6b426b80350bf2 0x335c41f802d106a))))) (q (q (q (q (w 0x60108001000e 0x30a010c1e5031d 0x9bc3e18bf50356 0x12fc0d284a301de) (w 0x166c308800109a6 0x1c66b8ceb107a 0x20fc0048837005a 0xd60de8054805b)) (q (w 0x1a419684710e9d 0x18609681a9058e 0x1841798c1b1081 0xd441980010192) (w 0xb43ef80071062 0x186539818e805b 0x1343ef811f1199 0x27c451b83210652))) (q (q (w 0x2ab43d987b511ce 0x2441b80010946 0xb441a883f0c46 0x136003883100aa) (w 0x23ca061c32f00a9 0x425180c30f66 0x2441b80550c46 0x20fc02684e509c6)) (q (w 0x3782026c0071062 0x27543d680e503f2 0xb0c0e28a371846 0x6b414b40d38652) (w 0x1f7c12580ff89ae 0x2b3c33280d312ae 0x2441b804d107a 0x20c44168055107e)))) (q (q (q (w 0x20d400084a3000e 0x3124186404d805a 0x134419802d106a 0x112c03d835c81a7) (w 0x2b455c81af074e 0x1e743e184b9017e 0x145432c87bb0e1a 0x184430b850d0a26)) (q (w 0x34c41e859b107e 0x20dc00087fb0c46 0x20d40268833014a 0x32b2052c7df005a) (w 0x132c42040bf8c22 0xb441a8001014a 0x132425c8d7a814b 0x34e01688350002))) (q (q (w 0x134419813106a9 0x121c27685ff0676 0x132425c80d3169e 0x20cc00087fb014a) (w 0x2960168835009a 0x20c426582f11081 0x20d400084a3000e 0x1e05287df005a)) (q (w 0x121c0948c5f0e9d 0x12e40698b4f082a 0x20cc00389590992 0x40168835009a) (w 0x246b840018ff6 0x1ec466f40078f2e 0xea016c825025a 0xee2cd87671212)))))) (q (q (q (q (q (w 0x206a026c68b0c75 0x239c46840a58c4a 0xdcc5f040d39272 0xec3624103802a) (w 0x33e2ad80cf020f 0x73c0678b6f1129 0x1932067c0090876 0x161432f852f0c02)) (q (w 0x4ec57d410b85d6 0x2ef41a5881f021f 0xec18d87030d8a 0x22542ad82a50b36) (w 0x2d43f48009111e 0xb3c30f403b8416 0x44605a820b0cbe 0xbac067410b8216))) (q (q (w 0x223c08881f10066 0x2067c10b0012 0x2574296410b83be 0x180431681c9189a) (w 0x1862088c5850cbe 0x14b45f185fb0452 0x197c1ec83d5053e 0x12fc5aa41138b0a)) (q (w 0x44447a8113066a 0x33e06780010cbe 0x17dc1f7842b0f21 0x13ec5744111854a) (w 0xa942ad84ab0222 0x24ea088c59b034a 0x19cc02441138626 0x1a4438287071272)))) (q (q (q (w 0x1260d280eb0226 0x223c00081f10075 0x187201dc0cf0012 0xec11181df06da) (w 0x33ec23b411385d6 0x694089803b0586 0xc8408cc0b50fd2 0x47403a888c823b)) (q (w 0x924447411d8076 0x4d605a87e90012 0x37e414987210f99 0x17a09fc1a50696) (w 0x217c3b3879100ee 0x1c143868909131e 0x8540f4813f0e06 0xb0c21a859b1122))) (q (q (w 0x2744024405f834a 0x46443e8d571632 0x1c2c4c787590852 0x166c42e88910e0a) (w 0x22340d282c3086a 0x223c05a87e900ea 0x44c2fe85fb0012 0x12606788950076)) (q (w 0x194443e852b08c9 0x8e413e84a30956 0xa4c2e487cd0122 0x1241a58df90d22) (w 0x21744488ad709c2 0x17c0d2811d0b36 0xec0898075111a 0x2444780b50fd2))))) (q (q (q (q (w 0x17f42fc80cf112a 0x10d41a840498c3a 0x3c02fc1a50586 0x1d4446885d1122) (w 0x2444780b50fd2 0x44c09a80490c2a 0x3e06788950076 0x366a01dc2390001)) (q (w 0x1440ba404987b6 0x2ec467e407781ee 0x44e20d8054819f 0x208cc0271111) (w 0x2b2c1f6407d80fa 0x239c0268c22823b 0x8d4000404d931e 0x11bc0b580ce826b))) (q (q (w 0x13d42798d0e819f 0x27cc0208b4e827f 0xd22020c38b0886 0x1c420a5c7af1aae) (w 0x6943e7402b8056 0x69c3f5414d8f7a 0xe245cf41538346 0x38c49e41638c26)) (q (w 0x38e1af87610b0a 0x295c38288170475 0x34c1f9832b064a 0x69439986230422) (w 0x15e4019875b095a 0x7c43bb834f0e8e 0x1d841af81630eca 0xd84071875f0002)))) (q (q (q (w 0x58e1ac868d168e 0x1bec3dd80ff1195 0x243b281f105fa 0x1d843b1811f104a) (w 0x21da07fc3590002 0xd620b2c7611892 0x1d407f416d9322 0x1d6c412822b00aa)) (q (w 0xd640b2876302da 0x88c0b1876280eb 0x1ecc3d5817500ba 0x34c31b80df01d6) (w 0x14bc09b857914ae 0xd640e583610456 0x1e0c3ad84ad0c46 0x2d1c626875f00ea))) (q (q (w 0x5b443b876106be 0x1d6071875e80bb 0xfa2069c42d0899 0x13bc09f40e381e6) (w 0x4fe0a9814c81ff 0x250a0a6ca2f00a9 0x27bc02a41538356 0x596019847282c7)) (q (w 0x29c20b6c9911399 0x149c02a416f8ad2 0x5d620886f082e3 0x19ea05dc4330175) (w 0x3a40144177834a 0x5e618380008053 0xacc00041818c3e 0x63615a8000830f))))))) (q (q (q (q (q (q (w 0x2090c1210001 0xabc00041af8572 0x6ee15680008367 0x2046c08d0001) (w 0x24c00040918122 0x21e04380008127 0x2040c0810001 0x7fc00041bd83fa)) (q (w 0x72610080008387 0x20e5c1db0001 0x22c00041d183c2 0x76e11180008117) (w 0x20efc2310001 0x8cc00041e1846e 0x79e10581e68003 0x2520f5c20b0619))) (q (q (w 0x82c16740958416 0x7d610582e283db 0x21dc2968611054d 0xd6c3b0805d06be) (w 0x14c413481e683fb 0x5e430e41ff8a5a 0x7fc105c6110403 0x24c1d2420f872a)) (q (w 0x86e0488b428423 0x2b3a111c0330ec1 0xd6c108422982f2 0x8b609b822b00ba) (w 0xd7c02e81ff0265 0x7fa118c22d10ee 0x8b602e822d06be 0x8b41ca80350ec5)))) (q (q (q (w 0x19943c182070eb6 0x1743b082310c3e 0x4dc43b822b06ba 0x7f40e38530840f) (w 0x1d8a0e3c35f00ba 0x1d6c19481c7126e 0x1d410387770446 0x2545ea80ba83fb)) (q (w 0x76c1d48caf073e 0x81c02e8acf085a 0x1d84332800903fa 0x1ddc38e807480bb) (w 0x1743c14075840e 0x17643b846f00ea 0x17602e81c70ec5 0x318a03acb2f0dc1))) (q (q (w 0x2c3c2414095952a 0x14d429783670bf6 0x2ee29a836f165a 0x81e45a8009114d) (w 0x6360c681b3049d 0x49435b800303a9 0xc8c19386a50cee 0x7e416e82df1b0a)) (q (w 0xb0c17b800d05f2 0x35f2001c6870df6 0xdbc6dd4125895a 0x24c1d341d583a2) (w 0x6545d4805c8447 0x315c29485b507f2 0x21fa0cac3890c26 0x49c02e422b8066))))) (q (q (q (q (w 0x7b44be422d8256 0x22c040805c8463 0x12144c6844b0467 0x1c944988b88846b) (w 0x8e60f88a32846f 0x79a11dc16b0329 0xd9c211423d94ea 0x2fc45a5876e8483)) (q (w 0x74402e42479212 0x78401d8d2f158a 0x159c0b482930342 0x14ba0b4c6230586) (w 0x76a0f0c03b0bba 0x2124c61d0736 0xa4c12ac1e9039e 0xd2c50b8d311516))) (q (q (w 0xb0c38686fb0d0e 0x9764d0865884b7 0x7fa123c2470e05 0x41c10e41ff8c0e) (w 0x4d2083c2a50ab6 0x19a2104c03b0412 0xe942ef836b01b2 0xec1048063074e)) (q (w 0x24c0bc8009026a 0x5a402a40638302 0x5cc30e887f0bf6 0x2444d88610216) (w 0x11bc031809302f2 0x32c4095858680c7 0x4ae004846f12be 0x21fc2b380f70a95)))) (q (q (q (w 0x197c4528cb102e6 0xa8c08388a10c3e 0x2243e7805d03e2 0x4ac033807f011e) (w 0x18c004889b10c2 0x3b40728a8880ff 0x6fc51b8bb9075a 0x21fc02a84390652)) (q (w 0x239c51187bb02e6 0x1bcc37c86fb131e 0xb0c09b889d05ee 0x18c03f81f10266) (w 0x2d4a031c0091136 0x18c451407f8e02 0x3de2d38afe80c7 0x4ae1b581ff08c9))) (q (q (w 0xea09ac9a51721 0x6f402c824f0242 0x6c00f805c80b3 0x10c0f34015802a) (w 0x7e1b7805c8037 0x52021c05903bd 0x9c202cc1cd09e2 0x2660e58099030e)) (q (w 0x1f603e808703f9 0xeca090c0631119 0x45c52c41698506 0x72e0bd88ae837b) (w 0x520e6c37b0a81 0xb2418a41fd8156 0x1acc34b815b0c4e 0x1720adc2ab0dc6)))))) (q (q (q (q (q (w 0x4e00e80130032 0x26200cc2a919a5 0x1b40de401d8b26 0x1824030409994fa) (w 0x18629a852f06c2 0x294392857b0c79 0x16740e641bd8e96 0x15ec3ca85eb1a6a)) (q (w 0x32f4052863d0c76 0x1faa052c8e7095a 0xdbc06741218242 0x7241c480930422) (w 0x74420140cf8c8e 0x7fe4c68148839b 0x5440ab812700f9 0x8461308158824f))) (q (q (w 0x4c3b0897b1881 0x12e084804a843b 0x492084c3e305d9 0x364a092cccf0a72) (w 0x30a2041c0830652 0x1433c8817022e 0x986194826c84bf 0x2131c09d03cd)) (q (w 0x4c402e42658216 0x1f8c0fe80c48263 0x7f60d780c58356 0x1f8c062841f0029) (w 0x15ac32c4269835e 0x14ec626426f8ade 0x13f40a589d084e3 0xb14143427389c2)))) (q (q (q (w 0x62e270818a84fb 0x666fc8dcd0031 0x674574840902d1 0x5a45ef87088507) (w 0xa1e27084fb0d22 0x9f40c984550505 0x2340bc8b148507 0x24e401442958352)) (q (w 0x25438286ef131e 0x1c940b4849902ee 0x12ac25289d10dbe 0x2560d280eb04fa) (w 0x129413e82870505 0xbc6d241778956 0xa1e4c7880705c2 0x129404a84e10505))) (q (q (w 0x2560d280eb0956 0x1eec3e9809104b5 0x15ac103826f0032 0xa7e0d28005012a) (w 0x1a8c02b8845032d 0x8542cd81f902ee 0x129430e81790fda 0x65e30880090956)) (q (w 0xb720fcc2010fdd 0x1eec1a1868708a6 0x1fb42cd8bf1062e 0x140427e861d02f2) (w 0x184416181f9032e 0x65e002846f0012 0xa0c0bb84e11539 0x12ac252838104fa))))) (q (q (q (q (w 0x6454787d682ef 0x1e9402789de8033 0x16844e88d570cfa 0x39407680190b46) (w 0xb0c45a817701be 0x1e5c0a98cf48033 0x1f5c43780c9151e 0x65c3fa8019034e)) (q (w 0x1b8200cc005053e 0x6740b08ae90816 0xdfc2b9404f89c2 0x25d438d8bc503ee) (w 0x46c55e804f0dae 0x33ec472827d064e 0x5e41c287f3034a 0x24308861d1156))) (q (q (w 0x6445888bd0586 0x12ac252846f000a 0x5de4b0800c8033 0x180434241978692) (w 0xf943cb858b0ca2 0xc8443a88b512ea 0x7dc2b94201864e 0x2c3a10acabd178a)) (q (w 0x23543098489028e 0xdfc10a88ad0712 0x128c23786d70e36 0x21d445a84ab094a) (w 0x9d417241478586 0x16a432e8ae90f76 0x8040a3821589c2 0x46c190832710de)))) (q (q (q (w 0x239467d827d022a 0x6467580eb034a 0xb0c25184a50956 0x7dc05c8d14828f) (w 0x2e61618abd178a 0x1f5c046886f04d1 0x13a046c1a1034e 0x8d4587404f957a)) (q (w 0x8061c48613172a 0x2d9c10084071741 0x25d45b9804f115a 0x21d445a85bd1b0a) (w 0x80619380930586 0x1a1c50b825505bd 0x2ba43dd82930df6 0x2e46c28b730cba))) (q (q (w 0xc9c06788ad157a 0x21d445a822704fa 0x22b211ac0930586 0xc8c06782010172) (w 0x23411a8197064e 0x21d423781470fea 0x1294255801919d6 0x2e630286508033)) (q (w 0x2360d2808d0fe9 0x31641380c50fad 0x27446ab82870dcd 0x312067c4ab094a) (w 0x3165b482930532 0x355c0cb414790de 0x89a100c9d1019e 0x13c2b14197832e))))))))) (q (q (q (q (q (q (q (q (w 0x12946ab89750ef6 0x16f443a88b50956 0x65c19183270586 0x51c1a5404f88de) (w 0x158c5e288df0e06 0x13c10a86df0ef2 0x22d425584a50586 0x6404685bd10ea)) (q (w 0x102c19386e0809f 0x16940ce819315d2 0x23613e80cf09c2 0x2da441381fd0fad) (w 0x64e4708c28828f 0x355c4ba88450315 0xc8c19384ab094a 0x1c2427d847a8317))) (q (q (w 0xa6c2d1834b15d2 0xc8432985790316 0x21d445a84a3032e 0x22f427c846f0cd6) (w 0x3240ff418b809e 0x1fd4016826710de 0x69c0d288270fae 0xb6009804f0316)) (q (w 0x18042d889d90029 0x23d443785e90bc6 0x197c2c681b30b0a 0xa439b404f8026) (w 0x19f44c789390d5a 0x2f144e886f30df2 0x23408b811b042a 0x1fcc014c2c311ca)))) (q (q (q (w 0x1445888ab070a 0x1c0c46f8bc4811b 0x2b5c27086910402 0x7e42cd82c30956) (w 0xa0408a80d68317 0x62c02f88e515ae 0xb0c308846f0b36 0x229c04a87ec81af)) (q (w 0x18740bc800901ae 0x18740bc808d0c22 0x13c3088009000a 0x662518019005a) (w 0x2363f982950fa9 0x5845f880030f75 0x187416181790fda 0x69427e808d03f2))) (q (q (w 0x18440278019034e 0x128c237802d0012 0x33ac00cc1190007 0x1f2c14a87e6805b) (w 0x522027c1a7034a 0x2360098b4f1736 0x52415486b50f95 0x221c26b84f515d2)) (q (w 0x4c424140d790de 0x284c29a860703a2 0x2c6c30883670b22 0x71c04582588233) (w 0x4645a7847f0896 0x21bc06b81199636 0x1844004804f15b6 0xb4435804f8026))))) (q (q (q (q (w 0x2d8a001c0030032 0x27cc6128b0f0082 0x1b0c073849a8033 0x694194822712ee) (w 0x35e0128888805b 0x39e00188c1095a 0x4c0a4c3111825 0xffa0c5c4a302c3)) (q (w 0x62c256819d8426 0x30d44be41b381ce 0x60402f87f683f3 0x22e445788bf0cd2) (w 0x62c0d9888b10f2 0x39c004800309f2 0x2164441802c8367 0xb410587e6805b))) (q (q (w 0x128c25684af02c2 0x3ac014402d81ce 0x128c0d28a3b1116 0x22bc45c88790b7a) (w 0x6cc01681f90012 0x35a001c00301ce 0x13cc00a40298c6a 0x27e04f8262805b)) (q (w 0xffa06bc1050fd9 0x12b40148161007e 0x892014c0030946 0x315c323828b0cd6) (w 0xa446088ad09f2 0x52073c0130946 0x184c437831f14a6 0x57c02e41b38712)))) (q (q (q (w 0x26c0a9809d0312 0x21bc0d587970b16 0x341400a409b8862 0x22b204ec585063e) (w 0xa446080e70366 0x22d408888bc81cf 0x9c444800310ea 0x27c3a4411181ce)) (q (w 0x2af4018409f86ce 0x24244c78b3f1aaa 0x27440a587030e0a 0x161404f879707ca) (w 0x2da407581a50946 0x21d425284ab10de 0x9c44480e7116a 0x44400180291182))) (q (q (w 0x11405186d08063 0x2af45a9897500d6 0x355445b81430ada 0x263c33986950b82) (w 0x1c0c382870713a2 0xc413984e116e6 0x69443a88b50006 0x222407584ab094a)) (q (w 0x3372018c0e7004e 0xb1c02e404589ae 0x79c58140a388e2 0x8941b38591047e) (w 0x32433582c7002a 0x128c43781a9025a 0xa4460800309f2 0x39e00980310fea)))))) (q (q (q (q (q (w 0x2da400a858b013d 0xc251886f0192 0xc43fa80291182 0x114135403181ce) (w 0x4b4547853d0fa2 0x37c07587ed0352 0x11600484a31156 0x2443288a70129)) (q (w 0xfec42f80ce812b 0xd2c38188df1212 0x54c1db409f854a 0x27c0d387d1151e) (w 0x2543f680c9002a 0x28ec1ff804510de 0x229c00184a31156 0x244328029115e))) (q (q (w 0x14b2022c0130062 0x23d43008c4d0036 0x197c2c6823f0b0a 0xc25188af008a) (w 0x4c01880090052 0x1ad40ee80148037 0x221a022c01310de 0xc4001818b098e)) (q (w 0xa746b140958036 0x9cc59f865d157a 0x237c37d87030f76 0x22c404fc1f1142e) (w 0x1425584a5098e 0x25600d8003012a 0x4c25181491115 0xa4018809519d6)))) (q (q (q (w 0x12ac252809e819f 0x33c67588b9000a 0xa4018801b012a 0x5ec44d40038006) (w 0x58405f887e8037 0x21fa014c0030946 0x2560b080319892 0x67204fc0d30a35)) (q (w 0xa432d809502c2 0x2282014c0030946 0x33ac004801b098e 0x334190853a812b) (w 0x1ecc343893911b6 0x3fc5f885910f76 0x1844437811909ae 0x128c67588a10fd6))) (q (q (w 0x4c04a80090036 0x7619e801c819b 0xa406680950415 0x28aa04ac0bf0006) (w 0x196a066c56d0cea 0x2543f5889d01a2 0xfc2067c0030052 0x218444e8a1713ee)) (q (w 0x2444d846f03e2 0x12c425480cf0416 0xa400180950cb6 0x204c2e980ac8053) (w 0x25600981b709de 0x147a056c0290462 0x1124059860103a2 0xa4464080d3038e))))) (q (q (q (q (w 0x6b4277851b0c22 0xa62518029015a 0x13bc0d6886f013d 0x128c00188a3013f) (w 0x17b447940ad8052 0x34e2168a4a819f 0xc45184a301a9 0x6b423040d58052)) (q (w 0xc45180d50cce 0x2ca001c029015a 0xa622489cf0bf2 0x2b645f84ad110d) (w 0x6600984430031 0x1045b48ba916c5 0x27cc00c8b0f0976 0x24cc61140198026))) (q (q (w 0x3c421b88ba8083 0x135c30983890912 0x238c46988ad022a 0x21d445a800300be) (w 0x222407588bd034a 0x35645187f5004e 0xc13f80191181 0xf1c19c4019834a)) (q (w 0x116422f850b005e 0x263c49c875d12de 0xbe07586a90d5e 0x31420789451039) (w 0x1b43778a7d0e4a 0x13840a3802f0286 0x234c193886f0236 0x89c50888e504fa)))) (q (q (q (w 0x69443a88b50006 0x222455588c101d6 0x228c3fa80d50032 0x1b65af809a8033) (w 0x10dc54581cf0175 0x263c49c84590bea 0x298a04dc0eb0006 0x1aa43d78b390aee)) (q (w 0xc9c43a88b50e0a 0x3ac0d282270646 0x3142c2809a818b 0x9c4448aab1182) (w 0x6445187f501aa 0x121c01487968033 0x22e04581d48053 0xc1204dc013049d))) (q (q (w 0x4c5a740c58026 0x39e0098b6081ab 0x2ba078c013154d 0x4c13340af8026) (w 0x16e009805a81ff 0x632088c01312f5 0x4c02141198026 0x242406784588027)) (q (w 0x10e35486a71272 0x102067ca691111 0xc23380df0c46 0x6426284430652) (w 0x23043fa8003019e 0x27e265809e819f 0x8f200cc0cf0032 0x22612087490112))))))) (q (q (q (q (q (q (w 0x25345b480f116cd 0x5ac309812d15be 0x54407a807c819f 0x12432540f182aa) (w 0x2d7c3cb80f50222 0x324437814f058e 0x93446081a9025a 0x19ac26380190126)) (q (w 0x2d8a024c8ad117a 0xb1c07a8111131a 0x640d4812d0382 0x44207ac0190126) (w 0x6d469783a71596 0xa343eb808f0862 0x7d417b88df0e06 0x3d400c82c303e2))) (q (q (w 0x12645688a30092 0x4b42778b9d0051 0xa600c8049036e 0xa406780190476) (w 0x29a443f40198032 0xca413087408053 0x33e00481cb0093 0x183207ac2470695)) (q (w 0xa240b680d507ee 0x27b41b58a3b0e32 0x1143e841118886 0x220447280ef022a) (w 0x1fb40d280090222 0x51e00180190012 0x13a0a4c1150089 0x1eea027c0190222)))) (q (q (q (w 0x17c033826f04b6 0x69407580430286 0x1ad4046405f800a 0x25d20a7c0910297) (w 0x3422e85cf079e 0x242449c878d04f2 0x17b431484e111be 0x2ba438187050e12)) (q (w 0x37e4193832304ba 0x1ef40cb82a90822 0x1fbc437814f027e 0xc237804f00be) (w 0x51c2cd80050586 0x9f408d8098801b 0x1f3c21a88e50286 0x1fac00282c3027e))) (q (q (w 0x53c1b88381113a 0x21fc1b8804310de 0x24006889b0222 0x18440b380030032) (w 0x16043f6400d8032 0x196c021c24d00ca 0x3427c8735195a 0x3600c86110012)) (q (w 0x9fc45f81110031 0x912027c003034a 0x1d8406a8023078a 0x2b7c58d82910902) (w 0x45408d811709ae 0x221c1c288e511a6 0x21c43088003009e 0x22840d280191162))))) (q (q (q (q (w 0x102011c00d0fe6 0x221c1948623070a 0x13e439a8cad0cb6 0x1844001800d0046) (w 0x8c400c400d8032 0x11409f400d801a 0x10607f84848047 0x1e4c0c184970119)) (q (w 0x5140e380971726 0x6d40208129025e 0x2e4c10740418c22 0x181c224808d06ce) (w 0x106047897d0082 0x13e06d8177068d 0xf142408b0901a9 0x141c08a897509ae))) (q (q (w 0xfec482882f10be 0x1c2c46f89090eb2 0x69c14684110e06 0xc9c19180410fa2) (w 0x33c44d804f0642 0x229c4558881054a 0x82c002800908de 0x232020c61102e6)) (q (w 0x1f5404786b50ba6 0xbdc46f8703051a 0x2fc16181f11142 0x19a2027c4c7117e) (w 0x185c0278635012a 0x3410580410c22 0x1faa006c0030032 0x19c09a40419892)))) (q (q (q (w 0x12040a181c701aa 0x2b7c0178b1b0522 0x45408d84d709c2 0x22e41dd88e311a6) (w 0x33ac0d286111116 0xbc0d2827e805f 0xc65348030805f 0xc2017c033005d)) (q (w 0xc017865b0066 0xe00c800d19d6 0x11bc01982f30fcd 0xc0208ceb0fee) (w 0x22ba001c019001a 0x22400a402f807a 0x2410580c90ba6 0xe00c800d0006))) (q (q (w 0x148c28e89d90d75 0x23040138cde801b 0x21d46fb40198006 0x22240018897116a) (w 0x1fd400c8635004a 0x208c12b86da804b 0x18e407b8b51069a 0x239c484870b146e)) (q (w 0x188c35486a70d5a 0x384102815a804f 0x1d5c13b898f11ce 0x2f045c481910de6) (w 0x188c19482c3023e 0xb0c0f880ca8063 0x106080808a807b 0x1d4c3d5831d0379)))))) (q (q (q (q (q (w 0x12b40898cbd1346 0x17e4fa8656809f 0x6fc16d81230055 0x1eec01a86870d92) (w 0xb0c00c832918e6 0xc44b8025026e 0x22613087908033 0x6fc504802b0f49)) (q (w 0x1c1446f898f07a6 0xca416183490e06 0x239c0928a848117 0x12b406380ed0652) (w 0x9407c8888811b 0x192047c0191146 0x37040e0809581be 0x228c0db88bd0082))) (q (q (w 0x23c02a800b0032 0x1060018897004a 0xf24484819b1941 0x33d40df83870dca) (w 0x64451802501be 0x239c54185e4811f 0x64437982930b32 0x70408a82f91712)) (q (w 0x23041948623011e 0xb0c0d880a90cc6 0x104049842d0446 0x10600c88a3004a) (w 0x23e1a3899f15fd 0x2b2c67a8dc10381 0x6dc02081f5077e 0x6601280191146)))) (q (q (q (w 0x1fca012c1730fed 0x2d43f4404182e6 0x3e0078898812f 0xdac38c820d0029) (w 0x1344165812a8133 0x11d403e8cda8153 0xc043f680d702f2 0x1f6004889b115e)) (q (w 0x5204cc1530131 0xe9c4c680c98832 0x307c3ce83770f9e 0x237c29f8a230e06) (w 0x2f0426b81ef0df2 0xf042cd8217023e 0x3c26886990102 0x275a065c0190006))) (q (q (w 0xdac1d484650c0e 0x20634c8081019f 0x109c24a84071339 0x133c1b5816501be) (w 0x47c04080d78946 0x1f4065865b034a 0x20600c8003001e 0xb0c17c89f71a15)) (q (w 0x5e45d240cb8b36 0x37e404c87bc81b7 0x166c68587bb0e1a 0x1f4268869901b6) (w 0x2040908019001e 0x6a4093407d8006 0x1fdc61a81050133 0x1f600c808100fa))))) (q (q (q (q (w 0x311409540818152 0x47c0d280d701b7 0xc00c800f0102 0x2a432d40d780fa) (w 0x1f603e80d70032 0x9603e80810049 0x222c00483c10875 0xc00c800f00aa)) (q (w 0x3c02a802510fe 0x10ea03ec0030032 0x15444580090196 0x20600c8003001e) (w 0x20408a81a901e1 0x1544458cd502f2 0x131c00c8003001e 0x222c21d887f00fa))) (q (q (w 0x3c02a8009004a 0x22aa012c0030032 0x3c45080090782 0x10400c80250006) (w 0x3c02a8025110e 0xe2012c0030032 0x64012804187ce 0x132c6d7821680fb)) (q (w 0x198400484f90036 0x1f444380250072 0xc00c800f00aa 0x131c330818080fb) (w 0x1f4020888719aa 0x9427c80390036 0x24001800f00aa 0xe1c209401b8032)))) (q (q (q (w 0x8cc06783a51aca 0xc004836b01fa 0x9600d86350032 0x36c2678aa302cd) (w 0x6c012863506d6 0xac51240418032 0x36c012402b94aa 0xc2012c041098a)) (q (w 0x92c4bb84e30346 0x5f44464031823e 0x1dc405286f28083 0xb0c0f8826d05ee) (w 0x31c07680e50652 0x4dc021407d895a 0x9400c80438012 0x2b2c48740818036))) (q (q (w 0x2960d4817901e2 0x13fc2bd80891ad1 0x136426e808b046e 0x22615280050652) (w 0x19bc08a837d0079 0xac3e584410a9a 0xb0c3f3808902ea 0x6fc06f81f10ab6)) (q (w 0x220c11c8a0903a6 0x22043f380a50652 0x6c01280190012 0x602015c003012e) (w 0x20a01ec6350cd2 0x243f6803d054a 0x4843fc802a807b 0x20e00d80810006)))))))) (q (q (q (q (q (q (w 0x34640e782511911 0x6f43d686871412 0x18d41b183ab078a 0x1a8c16180ed01ca) (w 0x13c1b080570e2e 0xca416183ad0d46 0xf404184390036 0x25c01580190036)) (q (w 0x20400280030242 0x15e06f8098809f 0x15bc3f78a3f02f2 0x10e400c804f0ad2) (w 0x48404b802b095a 0x13e00d80810006 0xf4027855b00f9 0xc04081210056))) (q (q (w 0x31a015c01b0032 0x2b400c817900ae 0x18d44508631110e 0xf601580250036) (w 0x7c404686f305ed 0x221c01e804f8586 0x2401588ab1142 0xae012801b0032)) (q (w 0xf6004824d1101 0x5e4049809502ad 0x93400487ed036e 0x5e408e80f080af) (w 0x64021805680fb 0x10e00d802b004a 0xd9c0a98bd5073d 0x10bc4d484eb002a)))) (q (q (q (w 0x23c091846280af 0x1945c480e501da 0xca400488a70092 0xca401e8575054a) (w 0x10c0408097054a 0x9400d80190006 0x22544588030807b 0x10e01e801b0006)) (q (w 0x3343ea80bd00ad 0x1ba425181ad0086 0x221c19480eb0012 0xac01e8003004a) (w 0x1fca021c0190036 0x15e3f981b700fa 0x27e457584d703e5 0x1240f885670946))) (q (q (w 0x2445586230586 0x10c02b87f310e2 0x6c01e8025110e 0xcc00dc02b0032) (w 0xae001887d004b 0x10f201ecad500b1 0x1043328043838a 0xc00c800f0036)) (q (w 0x2b3a015c02b08a2 0xf428e404183da 0x8aa01ec1ad098a 0x1bec51187bb0d1e) (w 0xac00d8bc10df2 0x188c02686f280af 0x26fa026c3291782 0x1bec51187bb0afe))))) (q (q (q (q (w 0x6401c8bc10df2 0xe6015811f00ae 0xac30b85fd0099 0x47c4bb404d8032) (w 0x134441803080af 0xac00d85bd0072 0xc644e80308073 0x154555801b0b7a)) (q (w 0x10c00d404d8056 0xe4026802b00aa 0x10e180865a8073 0x6c01c865f00ae) (w 0xc2026c0190056 0x16f4021804d034a 0x6c01c86650cbe 0xba018c0190056))) (q (q (w 0x16f400c800916b6 0xf04015402f8036 0xc409b81ed005e 0xbe5ad865a8057) (w 0x227443f80d10051 0xac0178025159e 0x4dc00d801903da 0xde402f40298062)) (q (w 0xf2015c4e50b4a 0x2943f3402f8cca 0xc60148019004a 0x24543e585991029) (w 0x1c0c3dd828d0cba 0xbdc65d88df0df6 0x6c2de84df007e 0x7c41618003012e)))) (q (q (q (w 0x6400488810052 0x6a012c031004a 0xc0148121005e 0x6a017c0250032) (w 0x1462018c0190082 0x188c25189f909ae 0x196c21682c30092 0x1f9c11483cd03e2)) (q (w 0x484332802f1102 0x6c00c8009004a 0x44a012c0030052 0x1ea410d894f06c2) (w 0x5c451b8377027e 0xca409084ad029a 0x25c01280550036 0x94a017c0030052))) (q (q (w 0xb0c2b380e5075a 0x19940e281bf1412 0x1fb421c8005005e 0x6400d83290012) (w 0xa404b802500aa 0x13c090402f8006 0x243f6802f0062 0x15400c801b0b7a)) (q (w 0xc0148097004a 0x940c28054805f 0x18c0018029012e 0xc0148097005e) (w 0x965e680148007 0x6dc6a585490992 0xc014c665085a 0xe00c802f0036)))))) (q (q (q (q (w 0x32200cc1cb1135 0x2dac04e401b884a 0x460088194805f 0x3542408ba90261) (w 0x6b452880d30972 0xc621684ef1902 0x231201cc5fd0165 0x187201ec00305d6)) (q (w 0x11b201fc00303b6 0xbac4c4803d00a6 0x240c00184d101e6 0xf600184d101e6) (w 0x275c30380f308d1 0xcc001836b00b6 0x115c04d4033807a 0x1061e5816e807b))) (q (q (w 0x2d92021cca90a5d 0x21c10440498352 0xcb4051404d80ba 0xc09680690352) (w 0x22b2027c7f5112e 0x14e45e823b0486 0xc1ee86090095 0x7340e4805c8097)) (q (w 0xcc01a888880af 0x1ec060404f809e 0x5427a821c80b3 0xcc42fc8591021a) (w 0xbac177850918f6 0x16e001832d10de 0x5740bf82850079 0x35400d870f0156)))) (w 0x9ec269801d0356 0xc048810b10de 0x37 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,792724804889280552),(1,53),(2,67),(3,119860593524838),(4,2040039),(5,16979255381),(6,9445849982706793545888),(7,136903559970902),(8,131956899324119),(9,56221839806623085169639464),(10,14631420108),(11,8302021209458690121872),(12,126452159529056),(13,76473413527701303625654312),(15,13221642374),(16,846774596413726772),(17,9335061425821265870881),(18,1153045214296375456),(19,5699666615676275411149609673130016),(20,136905372737689),(21,549495785227173967),(22,122609976590540),(23,1139543212379791548),(24,16175079639),(25,213),(26,6510272597),(28,137455531204827),(29,828759099466383400),(31,16712122408),(32,33853944744786187493326892),(33,9298240001318688628900),(34,139102650548369),(36,101165338624016),(37,16174653588),(38,69520023768334763987877928),(39,16643792920),(40,12013690932),(41,1117024663412875305),(42,8322211925),(43,127004801384488),(44,7674638250120938897543),(45,633901773822871373674226311332),(46,9798992004),(48,102767402377213166832230452),(52,10268876852),(54,76473708761171576760008849),(55,767607453075401368266445365270),(57,138546787024920),(58,7748182559818357654923888069771280),(59,828752501658509364),(60,37782842964560689657880601),(63,14906365385719207501862),(72,9731907624),(73,10268778536),(75,14362001432),(77,12483674284),(79,16980386007),(87,132503634845841),(89,137454054760658),(90,14362550358),(91,37783101232484671511928854),(92,1139540462862303411),(93,1117022464390086820),(95,139104932864215),(97,126035018114759726174216270),(98,12685000756),(106,119861197504711),(108,1139533865390080096),(113,81922609545268),(115,1139540462862188716),(119,62128917282833),(122,64985297336472370416058400),(125,10000425012),(129,1085487370789486725),(131,508963385493471240),(132,8855283933274593697844),(133,11073388584),(134,10000310324),(135,1616852741580333065),(140,132503634845736),(144,123159664394264),(153,136901614051380),(156,14362132566),(159,123155504037921),(164,139102650507287),(165,9335133485068799058056),(172,846777896962129972),(177,1878068120661958733),(180,279806488733480985624857493553),(195,97318390079528),(199,846774597487591476),(201,436870056253767700),(204,3925084980185476497832361012339828235668865028),(207,32156158279432902574545803394912750924600711520274),(215,132503030603816),(221,97318524297256),(225,127005338427432),(235,846777896022474804),(236,846764700742025268),(237,136901613223976),(239,828759099600830504),(240,77682376258798134341206056),(241,11611185204),(242,11074052148),(245,136351858229289),(253,227054990180374),(257,1072093856864094849011110117401),(259,876646),(264,846779546632224820),(268,132506654711860),(271,22541666271249),(272,56494725384528361937416607972834058246),(278,10268893316),(279,8855450566462081663028),(289,7584145449),(292,9187586496345009455126),(293,68725785681945),(303,122414069849558376064794628),(306,792724803009544232),(311,3129451),(312,9335137998564366975140),(327,136905707692084),(331,1121528813467713696),(347,563003285574066193),(358,12685107252),(362,67077793439785),(364,12987070831176964505625),(373,16980090932),(383,62129319952425),(385,140754199715892),(388,1022420481855488052),(389,1022418281489924148),(399,16175128781),(406,14429610036),(409,32040297760945562395926534),(413,101167016222772),(418,2150158272886700134584116373020693),(427,139104395993140),(434,882806693041438772),(438,1112492474402897972),(442,684629065969598488),(455,139100570148916),(457,15167692852),(458,136903627317300),(472,9482766002593492795444),(479,101165808427143),(480,56631359103001),(484,136354543149262),(488,1017911383931650100),(497,131951395651636),(505,1261030437799796743),(511,14227914836),(526,138552828133500),(555,102815344263220),(557,1080987620056530996),(560,1153057859149947040),(618,77379554472066316170887192),(651,2271904725501417417617634327117868),(678,84122707067025),(715,1135039063399170220),(825,3449113),(834,16175087821),(853,10921215611965601529864),(855,3547417),(856,1117001570380013670),(858,16980222097),(861,136354543165644),(869,3481897),(873,14352044320389790793794),(875,14499618272979467206722),(893,3547447),(902,3547457),(910,68725987008537),(921,68725651243040),(940,3514721),(973,132506251894917),(974,175929443950609),(1043,136348636086288),(1071,210014305001551),(1079,16980336855),(1125,25636610142),(1135,3383607),(1139,3416445),(1145,210014909112423),(1156,3383679),(1157,3137917),(1164,22541666254865),(1180,3416405),(1187,140752589545625),(1195,101715093651496),(1196,123709487784071),(1201,27491012231200),(1205,999883789940473998),(1214,16711868600),(1219,84122639433780),(1229,135254360342663),(1236,123709958094993),(1238,132506654990502),(1244,617014041818374166),(1249,1153045214564941969),(1261,9187433413538822389784),(1278,1711498158918287452),(1282,3449129),(1286,563003286044246048),(1287,1126021967399051474),(1288,53332421550112),(1316,26390829465622),(1334,15385147574503101579341),(1357,171154379704025096),(1360,391859901523345433),(1364,27808430166941764950343700),(1377,20803952659),(1381,101165808427141),(1391,135254628819094),(1397,131951059410985),(1407,25636610158),(1410,17181909207),(1415,136354408882380),(1416,210027525054511),(1420,12987016787981436035104),(1421,14899929223),(1426,208915598762076),(1429,1117007068609527953),(1433,13023815693936053395461),(1436,10330559509787811454981),(1438,309517049860838085356178350126),(1442,14094897806459651350560),(1460,136355616866513),(1462,1153060609002537147),(1483,135254360342735),(1486,123709957972128),(1502,13208422760010325221414),(1533,16577495204),(1574,139104396001444),(1598,14430101639),(1599,720660063086346375),(1600,15101255815),(1615,732948758678933967724783665156),(1620,1135039063399170237),(1629,9482747966750479745108),(1647,139104865665236),(1653,139104932995287),(1657,68310360011387797246804053),(1666,139104060399804),(1686,828750302635278483),(1689,210015110439015),(1767,770030744179842629739735072788),(1770,1157564207623282852),(1777,9298240001318218866852),(1780,53332153114649)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2588912 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x141428584db0081 0x8402e401d968a 0x161417582708043 0x222425184ad1182) (w 0xf6001810b0066 0x24e447389fd00c1 0x103c28b40418006 0xb6432c8b1100ea)) (q (w 0x1bcc3a987b30696 0x284427080410e0a 0xc84192832b141a 0x188c08581a50e66) (w 0xc24679405f8006 0x17c444406383ae 0x22f401e88b50066 0x313430380ba807b))) (q (q (w 0x15446088970b0a 0xcc444810b007a 0x16201ec003117a 0x1f5c15880a716d2) (w 0x78c02e891901ce 0xec40ac833b01be 0x341432986510172 0x23042c282eb071e)) (q (w 0xcc44484a3095a 0x7431b40598006 0x80c3ae87ad0f76 0x69431187330656) (w 0x18e0018062803b 0x4dc0f580590039 0xf40198889116a 0x19645e8005009e)))) (q (q (q (w 0x103c10f83451231 0x2bc2ec8b6c80eb 0x2cac06a80ab080a 0x1d43eb86b500da) (w 0x141428584d709c2 0xcc4448a11116a 0x16146828b69034a 0x1fa036c00305d6)) (q (w 0x1abc1a583f304be 0x1d74599870d0df6 0xbc45681f100da 0xbac0d288b51112) (w 0x225c1c780030066 0x16403280551182 0x22f4019888903d6 0x13c09b8005007a))) (q (q (w 0x16c460402f8006 0x13e433584a3095a 0xcc4448de9112e 0x1ad4587801a807b) (w 0x6e001810b00b6 0x1d4c1a58b1902d1 0xc9427080410e0a 0x188c3998a0d0642)) (q (w 0x3bc3eb801b1182 0x19ac08588b5007a 0x37a444b84f90b7a 0x69401988891422) (w 0x14027802f0006 0x217c59c81988037 0x242433987591586 0x1c1c385804711be))))) (q (q (q (q (w 0xd2c50881090e06 0x140d282a503d6 0x16f445a80331112 0xc0278137005e) (w 0x6c46082eb005f 0xc84399403d8006 0x12b402781a5005e 0x6c01e80331112)) (q (w 0x1f9c65d83028037 0xe543f9402f8006 0xbc02a809719d6 0x6c00180730066) (w 0x42c04981e0805f 0x261c024403d8006 0x2d42fd803d056e 0x276c18183950c3a))) (q (q (w 0xc01987e7110e 0xd601a8096807b 0xc00d81db12fa 0x6a411681508083) (w 0xe4c001813300d2 0xc00d828f0bf6 0x2c6c63e802c808f 0xc342839300ba)) (q (w 0x266c1ba8020805b 0xcb401686090c0e 0x120a024c0030642 0xb408a84d70c0e) (w 0x242419682fd1196 0x18ec3d687a30df6 0x12b430886230092 0x243f681f1007a)))) (q (q (q (w 0x10402380350006 0xf6017801b007a 0xf43f986690605 0xbc31a801b09f2) (w 0xf04007402f8006 0xcc1ff8cbb160a 0x40c2798a0e807b 0x266c5cb805d03ca)) (q (w 0xcb401686010c0e 0xea2020c0030946 0x2b7c2ed81151372 0x7941b781030a6a) (w 0x181c4cd8b9700ba 0xcb4023c003005a 0x6940ed88af03e2 0x18444be8ceb160a))) (q (q (w 0x2401e8055001e 0xf6017801b0006 0x12600182cd0421 0x174086803706c9) (w 0x12408c80130076 0x4e001810b065a 0x181c4cd80e30041 0x1ccc01683210c12)) (q (w 0x21f43088041065a 0xc01981a50e3a 0x37a4448805e8043 0x840ed897d095a) (w 0x242c13740378006 0x76256801d164a 0x18a010c021006e 0x1401040378642)))))) (q (q (q (q (q (w 0x8601e801b005e 0xde31180370e65 0x24640c981490fa9 0x2814355818e807b) (w 0xd2c4b187070582 0x2a6c08a804515d6 0xc175897d03b6 0x1c40a587d48083)) (q (w 0x37c437804100ce 0x25f40ed81f1007a 0x221c45f8055001e 0x69400488ab0066) (w 0x378c1b2403d8006 0x2aa406f81d70616 0x25f444a811f0872 0xcc443810b03b6))) (q (q (w 0x18d4256801d0006 0xcc44381a5007a 0x6c002802f0042 0x42c6ea836c803b) (w 0x3c2fd84df05fe 0xc1818395051e 0x1f9c039803307fe 0x86001803313b6)) (q (w 0x13e4017c6690c3d 0x18d401989db0b7a 0xc00d801d0042 0xa9408a80f48043) (w 0x1fb40ed82490ab6 0x1844004839512fa 0x15404b801d0006 0xd201ec01b0042)))) (q (q (q (w 0x13e401ac669160a 0x8401e86350b7a 0x92201ec01b003a 0xe543f68023022a) (w 0x1cc02a80970c22 0xd2011c0030012 0x6c27c80230c6a 0xf4010801d0b7a)) (q (w 0xb542f789628043 0xffc011c1f1054a 0x25f40ed81a50066 0x8c0ed40358006) (w 0xf600181a512fa 0x1d64561885f033d 0x1c2c46f89090ce6 0xd2c50887030e0e))) (q (q (w 0xf410382a5034a 0xc4be81db006a 0xcc1e0887c806b 0x1400e8021006a) (w 0x12b401b403d8036 0xf40d28de9001e 0x8401a810b03b6 0xc002801b003a)) (q (w 0x3e02a800e806f 0xf603d808500b9 0x840d28023006d 0x37a44474037803a) (w 0xcc01a80371102 0x7400d8009000a 0xc196401b8042 0x86001818e803b))))) (q (q (q (q (w 0x14201ac00303b1 0xc0f240378006 0x11600180c48083 0xdb2027c00306ad) (w 0xc64f40518006 0x16e001839280b3 0x1ca02fc00307a1 0xc10c40638006)) (q (w 0x1b600180fa80cb 0x1a2038c0030265 0xc1f140698006 0x1d6001845680e7) (w 0x116a03dc0030729 0xc0ed407d8006 0x206001810a80ff 0x1da041c00312ad))) (q (q (w 0xc12440778006 0x21e001822e810b 0x992030c00300c1 0x256402640038006) (w 0x136040808300ee 0x1de332807f0c3d 0x48403dc07b1145 0x2c402240898036)) (q (w 0x1aec00a803512d6 0x37430386850142 0x17401b801702be 0x1a40258c7f0a9a) (w 0x1e6c1168029036e 0x6b426a40158112 0x17ec2fe86850166 0x1fd433286170bf2)))) (q (q (q (w 0x5600d80150fd6 0x17ec0288de317f5 0x8b4696805c802f 0x1c40d883bf1596) (w 0x22843f988bd0053 0x4a00ac01b002a 0x7c1d4401380fe 0x181c218803d1336)) (q (w 0x74023802d027e 0x4c0f88137160a 0x6c30880091136 0x5400d88a11146) (w 0x2a6c048813e8027 0xec0ef806703d2 0x20403f80490232 0x88200ec11f026e))) (q (q (w 0x1bcc6e7893914da 0x1e417e802b06fa 0x7c421c811f0c46 0x226c44e8005003a) (w 0xcc00d887f0012 0x228c009800f111a 0x6c019887f1142 0x760188013802a)) (q (w 0x7e019804f0839 0x1aa401381631679 0xa013c4e50c46 0x37c03380750232) (w 0x7dc013813d0282 0x92c08f808103d2 0x24e40b18220804f 0xbf41be86f31b9e))))))) (q (q (q (q (q (w 0xa016c11f1542 0x68c3eb8827035e 0x188c01681e9004e 0x222412584e5116a) (w 0x1b403a40038066 0x2040e180570136 0x26b41e4851a804f 0xc4568065004e)) (q (w 0x225c12584d7035a 0x7c002842d00ee 0xe00a8013003a 0x179c0d082931491) (w 0x2bfc26b8599052e 0xbf437d87bb1196 0x21f433281f1023e 0xc6216888907fe))) (q (q (w 0xe201ac1f10059 0x26b42aa80070bf2 0x1ac2ae8058800f 0x1b4c19987750d6e) (w 0x58c36580e90dae 0xbf437986f71b9e 0x14a418f800703d2 0x138c2728035115a)) (q (w 0x47c03c824b06ee 0x188c00288b5112e 0x7c01980030062 0xe00a8013003a) (w 0x19940d680b30049 0x17e42fd85fd0d0a 0x4c00186650c2e 0x182465480208007)))) (q (q (q (w 0x1041b7805b0a6a 0x6b403e8b9d00e6 0x2fc003c4ef1902 0x760018013117a) (w 0x14200fc611007d 0x1fc5ce85fb0086 0xd40d68081007e 0x22c4125802b09ae)) (q (w 0x2445584390016 0x221c02a8623117a 0xc00e88950066 0xe00280150026) (w 0x6c3f5801b00f5 0x6c00f88a28027 0x21409d8106802b 0x184444d81f10046))) (q (q (w 0x5400d88a30012 0x226a009c0030026 0x56451800905aa 0x1fc00185bd005d) (w 0x4c00d80d91146 0x107431180150066 0x6c019801301b2 0x7c3fa40138006)) (q (w 0x16f40088013009a 0x230200ac0130006 0x1e743eb401d813e 0x1eec230870d0372) (w 0x18d42de88f30cce 0xc456801d0c46 0x4400a8013003e 0x5600980030b7a))))) (q (q (q (q (w 0x16f405f80530fe9 0x18c00a80130006 0x41c0878bbc803b 0x166c2ad802305aa) (w 0xc00d801903e2 0x4a00ac01d002a 0x5400185bd0022 0x18d42de80068023)) (q (w 0x1e00980030022 0x460418093010d 0x2fec02886611bc5 0x1fc01f861f0bf6) (w 0x5604080331112 0xfa008c0110fe9 0x5e040807f002e 0x1c04b800b0022))) (q (q (w 0xc2de8013002a 0x10740078cde8017 0x196469986b0801f 0x24240fd83770c46) (w 0x1142cb80608023 0x6ec0c384a30992 0x209c3eb80011386 0x44381872f0f3a)) (q (w 0x16f431a86670102 0x3c08f824b09ae 0x17a000c8970066 0x15c01380df006e) (w 0xbf44568dcf0a52 0x139400081e9005a 0x225c45a811f0496 0x3c311800b000a)))) (q (q (q (w 0x4c00a8033000e 0x18d400b80030b7a 0x16f40198015001e 0x600380130006) (w 0x16019824307fd 0x6dc4a383c90019 0x1aa4037400b8fea 0x128c19580c30de6)) (q (w 0x1f5c4e1800d816e 0x87c26b84e309ca 0x14a4005811f0496 0x18d42de8667115a) (w 0x188c16a8139040e 0x40028033001e 0x2e0018013000e 0x13943e8800d1351))) (q (w 0x92c10f84d709c6 0x2401487ed023e 0xb5409c82070016 0x4002800f0c46) (w 0x1c00180330026 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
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
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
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
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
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
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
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
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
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
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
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
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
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
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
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
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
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
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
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
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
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
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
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
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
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
  intro h15 h27 h28 h32 h44 h58 h59 h63 h64 h78 h79 h96 h100 h108 h114 h116 h122 h127 h188
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u21 := Z1042
  have u85 := Z1043
  have u91 := (R u27 Z1341 27)
  have u31 := (R u63 (R u32 (R u27 Z1560 27) 32) 63)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2588912 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3989,(R u1 Z3 1),(R u1 Z3 1)⟩,Z972,(R u101 Z1998 101),(R u121 Z2939 121)⟩,⟨⟨(R u100 Z177 100),Z4117,(R u100 Z177 100),(R u100 Z177 100)⟩,(R u85 Z1157 85),(R Z2218 u108 108),Z3331⟩,⟨(R u78 Z496 78),Z1434,Z2450,Z3613⟩,⟨(R u78 Z716 78),(R Z1788 u36 36),(R Z2776 u50 50),Z3820⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4010,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1016,(R u100 Z2048 100),Z3105⟩,⟨⟨(R Z296 u69 69),Z4137,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u32 Z1197 32),Z2325,Z3420⟩,⟨(R u27 Z528 27),Z1500,(R Z2486 u108 108),Z3661⟩,⟨Z777,(R (R u100 Z1866 100) u108 108),(R u63 Z2814 63),Z3868⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4032,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1061 85),(R u57 Z2080 57),Z3188⟩,⟨⟨Z402,(R Z4165 u60 60),Z402,Z402⟩,Z1235,Z2366,Z3501⟩,⟨(R (R Z590 u28 28) u44 44),(R (R (R Z1601 u91 91) u96 96) u127 127),(R Z2615 u59 59),Z3721⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 Z1901 101),Z2863,Z3899⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4085,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1105 85),Z2148,Z3302⟩,⟨Z462,(R (R Z1314 u28 28) u58 58),(R u63 Z2390 63),Z3545⟩,⟨(R u79 (R u78 Z647 78) 79),Z1712,(R (R (R Z2671 u36 36) u50 50) u60 60),Z3769⟩,⟨(R u114 Z925 114),(R u101 Z1941 101),(R Z2906 u116 116),Z3923⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3995,(R u1 Z11 1),(R u1 Z11 1)⟩,(R Z988 u91 91),Z2019,(R u121 Z2943 121)⟩,⟨⟨(R u100 Z182 100),(R Z4121 u60 60),(R u100 Z182 100),(R u100 Z182 100)⟩,(R u85 Z1167 85),Z2222,Z3340⟩,⟨Z500,(R (R Z1441 u91 91) u96 96),(R (R Z2460 u44 44) u64 64),Z3617⟩,⟨(R u78 Z721 78),(R u100 Z1799 100),(R u114 Z2792 114),Z3827⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4014,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1026,Z2052,(R u63 (R u57 Z3117 57) 63)⟩,⟨⟨(R u79 Z334 79),Z4149,(R u79 Z334 79),(R u79 Z334 79)⟩,(R u32 Z1202 32),Z2335,Z3433⟩,⟨Z542,(R u32 Z1513 32),(R u121 (R u114 Z2516 114) 121),Z3668⟩,⟨(R u79 (R u78 Z804 78) 79),(R (R (R u100 Z1870 100) u108 108) u116 116),(R u63 Z2826 63),Z3876⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4040,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u85 Z1066 85),(R u121 Z2102 121),Z3204⟩,⟨(R u1 Z408 1),(R u57 (R u27 Z1248 27) 57),(R u78 Z2370 78),Z3510⟩,⟨Z603,(R (R u32 (R (R Z1629 u28 28) u31 31) 32) u64 64),(R Z2620 u59 59),Z3742⟩,⟨(R u85 (R u65 Z868 65) 85),(R u37 Z1907 37),Z2878,Z3905⟩⟩,⟨⟨⟨Z146,Z4091,Z146,Z146⟩,(R u85 Z1109 85),(R (R Z2167 u108 108) u122 122),(R (R Z3314 u96 96) u127 127)⟩,⟨Z474,Z1328,Z2409,Z3566⟩,⟨(R u79 Z657 79),(R u100 Z1751 100),(R u37 (R u21 Z2710 21) 37),Z3786⟩,⟨Z936,(R u37 Z1960 37),(R Z2911 u116 116),Z3930⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3999,(R u65 Z21 65),(R u65 Z21 65)⟩,Z993,Z2031,(R u121 Z3028 121)⟩,⟨⟨(R u100 Z186 100),Z4127,(R u100 Z186 100),(R u100 Z186 100)⟩,(R u85 Z1171 85),Z2299,Z3353⟩,⟨(R u78 Z504 78),(R u21 Z1452 21),Z2471,Z3632⟩,⟨(R u79 Z761 79),Z1809,(R u114 Z2796 114),Z3832⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4023,(R u65 Z62 65),(R u65 Z62 65)⟩,(R Z1037 u116 116),(R u100 Z2056 100),(R u121 Z3150 121)⟩,⟨⟨(R u79 Z346 79),Z4154,(R u79 Z346 79),(R u79 Z346 79)⟩,Z1218,Z2346,Z3441⟩,⟨(R u79 Z551 79),(R u78 Z1532 78),(R (R (R u114 Z2591 114) u116 116) u122 122),Z3708⟩,⟨(R u79 Z810 79),(R u37 Z1882 37),Z2842,Z3881⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4045,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1076,Z2117,(R Z3209 u122 122)⟩,⟨(R u65 Z440 65),(R u121 Z1280 121),(R u78 Z2374 78),Z3517⟩,⟨(R Z614 u108 108),(R u37 (R u1 Z1666 1) 37),(R Z2642 u116 116),Z3758⟩,⟨Z894,(R u37 Z1913 37),(R Z2884 u64 64),Z3911⟩⟩,⟨⟨⟨Z158,Z4095,Z158,Z158⟩,Z1128,Z2188,Z3319⟩,⟨(R Z481 u14 14),(R Z1339 u122 122),(R u79 Z2417 79),Z3572⟩,⟨(R u78 Z703 78),(R u114 Z1755 114),(R u101 (R u85 Z2736 85) 101),Z3792⟩,⟨(R u27 Z945 27),(R u37 Z1972 37),(R u57 Z2926 57),Z3935⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4006,(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z1011 u28 28),(R u100 Z2044 100),(R (R Z3100 u116 116) u122 122)⟩,⟨⟨(R u78 Z287 78),Z4131,(R u78 Z287 78),(R u78 Z287 78)⟩,(R u32 Z1190 32),(R u101 Z2313 101),Z3412⟩,⟨Z516,(R u85 Z1481 85),(R Z2482 u108 108),Z3642⟩,⟨(R u79 Z773 79),(R u100 Z1845 100),Z2806,Z3841⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4028,(R u65 Z66 65),(R u65 Z66 65)⟩,(R Z1041 u116 116),(R u57 Z2067 57),(R (R Z3180 u58 58) u64 64)⟩,⟨⟨Z372,Z4158,Z372,Z372⟩,Z1227,(R u78 Z2359 78),Z3489⟩,⟨Z566,Z1544,Z2600,Z3715⟩,⟨(R u78 Z818 78),(R u101 Z1894 101),(R Z2856 u127 127),Z3885⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4081,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u21 Z1081 21),(R (R Z2140 u44 44) u58 58),(R (R u63 (R (R Z3233 u31 31) u59 59) 63) u64 64)⟩,⟨(R u65 Z449 65),Z1305,Z2383,Z3524⟩,⟨(R (R (R Z639 u5 5) u14 14) u15 15),(R u101 (R u65 Z1692 65) 101),Z2646,Z3762⟩,⟨Z920,(R u101 Z1936 101),Z2894,Z3916⟩⟩,⟨⟨⟨Z173,Z4099,Z173,Z173⟩,(R u21 Z1141 21),(R (R Z2195 u44 44) u59 59),Z3325⟩,⟨Z489,(R (R (R (R u27 Z1364 27) u28 28) u31 31) u59 59),Z2435,Z3578⟩,⟨(R u78 Z708 78),Z1782,Z2753,Z3799⟩,⟨(R u27 Z956 27),(R u101 Z1987 101),(R u121 Z2935 121),Z3981⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3990,(R u1 Z5 1),(R u1 Z5 1)⟩,Z981,(R u101 Z2000 101),(R u121 Z2940 121)⟩,⟨⟨Z178,Z4118,Z178,Z178⟩,(R u85 Z1158 85),(R Z2219 u108 108),Z3333⟩,⟨(R u78 Z497 78),Z1435,(R (R Z2456 u44 44) u64 64),Z3614⟩,⟨(R u78 Z718 78),(R u100 Z1796 100),(R Z2778 u50 50),Z3823⟩⟩,⟨⟨⟨Z35,(R Z4011 u60 60),Z35,Z35⟩,Z1017,(R u100 Z2049 100),(R u63 (R u57 Z3106 57) 63)⟩,⟨⟨(R (R Z322 u5 5) u15 15),(R Z4138 u60 60),(R (R Z322 u5 5) u15 15),(R (R Z322 u5 5) u15 15)⟩,(R u32 Z1199 32),Z2329,Z3427⟩,⟨(R u27 Z532 27),(R u32 Z1501 32),(R Z2487 u108 108),Z3663⟩,⟨(R u32 Z794 32),(R (R u100 Z1867 100) u116 116),(R u63 Z2815 63),Z3873⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4036,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1062 85),(R u121 Z2093 121),Z3198⟩,⟨Z403,(R u57 (R u27 Z1239 27) 57),Z2367,Z3505⟩,⟨(R (R Z591 u28 28) u44 44),(R u32 Z1620 32),(R Z2616 u59 59),Z3722⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 (R Z1904 u69 69) 101),Z2866,Z3900⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4086,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1106 85),Z2152,Z3304⟩,⟨Z463,Z1316,(R u63 Z2394 63),Z3546⟩,⟨(R u79 (R u78 Z648 78) 79),(R (R Z1735 u36 36) u50 50),(R (R Z2672 u36 36) u60 60),Z3773⟩,⟨(R u114 Z927 114),Z1957,(R Z2907 u116 116),Z3926⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3996,(R u1 Z16 1),(R u1 Z16 1)⟩,Z989,Z2020,(R u121 Z2944 121)⟩,⟨⟨(R u100 Z183 100),Z4122,(R u100 Z183 100),(R u100 Z183 100)⟩,(R u85 Z1168 85),Z2276,Z3341⟩,⟨Z501,(R (R Z1442 u91 91) u96 96),(R (R Z2461 u44 44) u64 64),Z3618⟩,⟨(R u78 Z722 78),(R u100 Z1800 100),Z2793,Z3828⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4017,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1027,Z2053,(R u63 (R u57 Z3118 57) 63)⟩,⟨⟨(R u79 Z335 79),Z4150,(R u79 Z335 79),(R u79 Z335 79)⟩,Z1205,Z2340,Z3434⟩,⟨(R u79 Z543 79),(R u32 Z1515 32),(R u114 Z2586 114),Z3670⟩,⟨(R u79 (R u78 Z805 78) 79),(R u37 Z1873 37),Z2829,Z3878⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4041,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u85 Z1068 85),(R u121 Z2106 121),(R Z3205 u122 122)⟩,⟨Z429,(R u57 (R u27 Z1251 27) 57),(R u78 Z2371 78),Z3512⟩,⟨Z605,(R (R u32 (R (R Z1631 u28 28) u31 31) 32) u64 64),Z2636,Z3746⟩,⟨(R u85 (R u65 Z873 65) 85),(R u37 Z1908 37),(R Z2880 u64 64),Z3907⟩⟩,⟨⟨⟨Z149,Z4092,Z149,Z149⟩,(R u85 Z1110 85),(R Z2168 u122 122),(R (R Z3315 u96 96) u127 127)⟩,⟨Z475,(R Z1336 u122 122),(R u79 Z2412 79),Z3568⟩,⟨(R u78 Z698 78),(R u114 (R u100 Z1752 100) 114),(R u37 (R u21 Z2716 21) 37),Z3787⟩,⟨(R u27 Z941 27),(R u37 Z1961 37),(R u57 Z2923 57),Z3931⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4000,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1001,(R Z2034 u36 36),(R u121 Z3039 121)⟩,⟨⟨(R u100 Z187 100),Z4128,(R u100 Z187 100),(R u100 Z187 100)⟩,Z1182,(R u101 Z2304 101),Z3385⟩,⟨Z505,(R u21 Z1456 21),Z2475,Z3637⟩,⟨(R u79 Z763 79),Z1810,(R u114 Z2797 114),Z3833⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4024,(R u65 Z63 65),(R u65 Z63 65)⟩,(R Z1038 u116 116),Z2057,(R Z3155 u127 127)⟩,⟨⟨(R Z349 u69 69),Z4155,(R Z349 u69 69),(R Z349 u69 69)⟩,Z1220,(R Z2353 u14 14),Z3443⟩,⟨(R u79 Z556 79),Z1533,(R (R u114 Z2592 114) u122 122),Z3710⟩,⟨(R u79 Z812 79),(R u37 (R Z1888 u5 5) 37),Z2851,Z3882⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4046,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u21 Z1077 21),Z2124,(R Z3210 u122 122)⟩,⟨(R u65 Z443 65),(R Z1282 u91 91),(R u78 Z2375 78),Z3519⟩,⟨(R Z615 u108 108),(R u37 (R u1 Z1672 1) 37),(R Z2643 u116 116),Z3759⟩,⟨Z897,(R u101 Z1932 101),(R Z2885 u64 64),Z3912⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4096,(R Z163 u36 36),(R Z163 u36 36)⟩,Z1129,(R (R Z2191 u44 44) u59 59),Z3321⟩,⟨(R Z484 u14 14),(R Z1340 u122 122),(R u79 Z2421 79),Z3574⟩,⟨(R u78 Z704 78),(R u114 Z1757 114),(R u101 (R u85 Z2742 85) 101),Z3793⟩,⟨Z946,(R u37 Z1973 37),(R u57 Z2927 57),Z3936⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4007,(R u65 Z27 65),(R u65 Z27 65)⟩,(R Z1013 u28 28),Z2045,(R (R Z3101 u108 108) u122 122)⟩,⟨⟨(R u78 Z288 78),Z4134,(R u78 Z288 78),(R u78 Z288 78)⟩,(R u32 Z1191 32),(R u101 Z2316 101),Z3415⟩,⟨(R u27 Z520 27),(R u85 Z1487 85),(R Z2483 u108 108),Z3644⟩,⟨(R u79 Z774 79),(R u100 Z1848 100),(R u63 Z2811 63),Z3854⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4029,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u21 Z1044 21),(R u57 Z2070 57),(R (R Z3181 u58 58) u64 64)⟩,⟨⟨Z396,Z4159,Z396,Z396⟩,(R Z1229 u96 96),Z2361,Z3491⟩,⟨Z570,(R u78 Z1545 78),Z2604,Z3716⟩,⟨Z821,(R u101 Z1895 101),(R Z2858 u127 127),Z3886⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4082,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u21 Z1083 21),(R (R Z2141 u44 44) u58 58),(R (R u63 (R (R Z3234 u31 31) u59 59) 63) u64 64)⟩,⟨(R u65 Z450 65),(R (R Z1310 u28 28) u58 58),(R u63 Z2385 63),Z3525⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),(R u101 (R u65 Z1698 65) 101),Z2654,Z3763⟩,⟨(R u114 Z922 114),(R u101 Z1937 101),Z2899,Z3920⟩⟩,⟨⟨⟨(R u100 Z174 100),Z4100,(R u100 Z174 100),(R u100 Z174 100)⟩,(R u21 Z1142 21),(R Z2196 u59 59),Z3326⟩,⟨(R u78 Z491 78),(R (R (R u27 Z1365 27) u28 28) u59 59),Z2437,Z3579⟩,⟨(R u78 Z709 78),Z1784,Z2767,Z3800⟩,⟨Z959,(R u101 Z1988 101),(R u121 Z2936 121),Z3982⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3991,(R u1 Z7 1),(R u1 Z7 1)⟩,(R Z983 u91 91),Z2009,(R u121 Z2941 121)⟩,⟨⟨(R u100 Z180 100),Z4119,(R u100 Z180 100),(R u100 Z180 100)⟩,(R u85 Z1159 85),(R Z2220 u108 108),Z3337⟩,⟨(R u78 Z498 78),Z1436,(R (R Z2458 u44 44) u64 64),Z3615⟩,⟨(R u78 Z719 78),(R u100 Z1797 100),(R u114 Z2790 114),Z3825⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4012 u60 60),(R u1 Z37 1),(R u1 Z37 1)⟩,Z1020,(R u100 Z2050 100),(R u57 Z3111 57)⟩,⟨⟨(R u79 Z331 79),Z4139,(R u79 Z331 79),(R u79 Z331 79)⟩,(R u32 Z1200 32),Z2330,Z3428⟩,⟨(R Z534 u15 15),(R u32 Z1504 32),Z2488,Z3665⟩,⟨(R u32 Z796 32),(R (R (R u100 Z1868 100) u108 108) u116 116),(R u63 Z2823 63),Z3874⟩⟩,⟨⟨⟨Z87,Z4037,Z87,Z87⟩,(R u85 Z1064 85),(R u121 Z2096 121),Z3199⟩,⟨Z404,(R u57 Z1242 57),(R u78 Z2368 78),Z3508⟩,⟨Z594,(R u32 (R (R Z1627 u28 28) u31 31) 32),(R Z2618 u59 59),Z3724⟩,⟨(R u21 (R u1 Z849 1) 21),Z1905,Z2869,Z3901⟩⟩,⟨⟨⟨Z139,Z4089,Z139,Z139⟩,(R u85 Z1107 85),(R (R Z2164 u108 108) u122 122),Z3307⟩,⟨Z469,Z1319,(R u63 Z2399 63),Z3563⟩,⟨(R u78 Z651 78),(R u100 Z1749 100),(R (R (R Z2673 u36 36) u50 50) u60 60),Z3774⟩,⟨(R u114 Z929 114),Z1958,(R Z2908 u116 116),Z3927⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3997,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z990,Z2025,(R (R u121 Z2945 121) u122 122)⟩,⟨⟨Z184,Z4124,Z184,Z184⟩,(R u85 Z1169 85),(R u37 Z2278 37),Z3351⟩,⟨(R u78 Z502 78),(R (R Z1445 u91 91) u96 96),Z2464,Z3619⟩,⟨(R u78 Z723 78),(R u100 Z1801 100),Z2794,Z3829⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4020,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1029,(R u100 Z2054 100),(R u121 Z3137 121)⟩,⟨⟨(R u79 Z343 79),(R Z4151 u60 60),(R u79 Z343 79),(R u79 Z343 79)⟩,Z1214,Z2341,Z3437⟩,⟨(R u79 Z545 79),Z1518,(R (R (R u114 Z2588 114) u116 116) u122 122),Z3690⟩,⟨(R u79 (R u78 Z807 78) 79),(R u37 Z1875 37),Z2838,Z3879⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4043,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1073 85),(R u121 Z2109 121),(R Z3206 u122 122)⟩,⟨(R u65 Z434 65),(R u121 Z1268 121),Z2372,Z3514⟩,⟨Z612,(R (R u32 (R Z1632 u28 28) 32) u64 64),Z2639,Z3752⟩,⟨(R u85 (R u65 Z875 65) 85),(R u37 Z1910 37),(R Z2881 u64 64),Z3908⟩⟩,⟨⟨⟨Z152,Z4093,Z152,Z152⟩,(R u85 Z1111 85),(R (R Z2169 u108 108) u122 122),Z3317⟩,⟨Z479,(R Z1337 u122 122),Z2413,Z3569⟩,⟨(R u78 Z700 78),(R u100 Z1753 100),(R u37 (R u21 Z2719 21) 37),Z3789⟩,⟨Z943,(R u37 Z1969 37),(R u57 Z2924 57),Z3933⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4003,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1002,(R u100 Z2042 100),Z3085⟩,⟨⟨Z188,Z4129,Z188,Z188⟩,(R u32 Z1187 32),(R u101 Z2310 101),Z3390⟩,⟨Z512,(R Z1470 u31 31),Z2477,Z3639⟩,⟨(R u79 Z771 79),Z1811,(R u114 Z2798 114),Z3835⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4025,(R u65 Z64 65),(R u65 Z64 65)⟩,(R Z1039 u116 116),Z2061,Z3158⟩,⟨⟨Z353,(R Z4156 u60 60),Z353,Z353⟩,Z1221,Z2356,Z3445⟩,⟨(R Z562 u91 91),(R u78 Z1536 78),(R (R (R u114 Z2593 114) u116 116) u122 122),Z3712⟩,⟨(R u78 Z814 78),(R u101 Z1889 101),(R Z2853 u127 127),Z3883⟩⟩,⟨⟨⟨Z113,(R Z4047 u60 60),Z113,Z113⟩,(R u21 Z1078 21),Z2135,(R u63 Z3225 63)⟩,⟨(R u65 Z446 65),Z1288,Z2376,Z3521⟩,⟨(R Z616 u108 108),(R u37 (R u1 Z1677 1) 37),(R Z2644 u116 116),Z3760⟩,⟨(R Z906 u50 50),(R u101 Z1933 101),Z2887,Z3914⟩⟩,⟨⟨⟨(R Z164 u36 36),(R Z4097 u60 60),(R Z164 u36 36),(R Z164 u36 36)⟩,(R u21 Z1130 21),(R (R Z2193 u44 44) u59 59),Z3322⟩,⟨(R u78 Z486 78),(R u27 Z1355 27),(R u79 Z2426 79),Z3575⟩,⟨(R u78 Z705 78),(R u114 Z1758 114),(R u101 (R u85 Z2745 85) 101),Z3794⟩,⟨(R u27 Z953 27),(R u101 Z1985 101),(R u57 Z2928 57),(R Z3937 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4008,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z1014 u28 28),Z2046,(R (R (R Z3102 u108 108) u116 116) u122 122)⟩,⟨⟨(R u78 Z291 78),Z4135,(R u78 Z291 78),(R u78 Z291 78)⟩,(R u32 Z1193 32),(R u101 Z2317 101),Z3417⟩,⟨Z521,(R u85 Z1490 85),(R Z2484 u108 108),Z3645⟩,⟨(R u79 Z775 79),(R u100 Z1857 100),Z2812,Z3861⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4030,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u21 (R Z1059 u5 5) 21),(R u57 Z2074 57),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z400,(R Z4162 u60 60),Z400,Z400⟩,(R Z1230 u96 96),(R u78 Z2362 78),Z3495⟩,⟨(R (R Z588 u28 28) u44 44),(R u78 Z1546 78),Z2610,Z3718⟩,⟨Z830,(R u101 Z1896 101),Z2859,Z3895⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4083,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u21 Z1085 21),(R Z2142 u58 58),(R (R u63 (R (R Z3236 u31 31) u59 59) 63) u64 64)⟩,⟨Z455,(R (R Z1311 u28 28) u58 58),Z2387,Z3536⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),(R u101 (R u65 Z1703 65) 101),(R (R (R Z2668 u36 36) u50 50) u60 60),Z3764⟩,⟨Z923,(R u101 Z1938 101),Z2900,Z3921⟩⟩,⟨⟨⟨Z175,Z4114,Z175,Z175⟩,(R Z1154 u31 31),Z2214,Z3327⟩,⟨(R u78 Z492 78),(R (R (R (R u27 Z1366 27) u28 28) u31 31) u59 59),Z2439,Z3591⟩,⟨(R u78 Z713 78),Z1785,Z2768,Z3810⟩,⟨Z968,(R u101 Z1995 101),(R u121 Z2937 121),Z3983⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3992,(R u1 Z9 1),(R u1 Z9 1)⟩,(R Z984 u91 91),Z2011,(R u121 Z2942 121)⟩,⟨⟨Z181,Z4120,Z181,Z181⟩,(R u85 Z1166 85),(R Z2221 u108 108),Z3339⟩,⟨Z499,Z1440,(R Z2459 u64 64),Z3616⟩,⟨(R u78 Z720 78),(R u100 Z1798 100),(R u114 Z2791 114),Z3826⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4013,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1023,Z2051,(R u57 Z3112 57)⟩,⟨⟨Z332,Z4148,Z332,Z332⟩,Z1201,Z2332,Z3432⟩,⟨(R u79 Z539 79),(R u32 Z1511 32),(R Z2511 u50 50),Z3666⟩,⟨(R u32 Z797 32),(R (R (R u100 Z1869 100) u108 108) u116 116),(R u63 Z2824 63),Z3875⟩⟩,⟨⟨⟨Z88,Z4039,Z88,Z88⟩,(R u85 Z1065 85),(R u121 Z2100 121),Z3200⟩,⟨Z405,(R u57 Z1245 57),Z2369,Z3509⟩,⟨Z599,(R (R u32 (R (R Z1628 u28 28) u31 31) 32) u64 64),(R Z2619 u59 59),Z3735⟩,⟨(R u85 (R u65 Z862 65) 85),(R u37 Z1906 37),Z2871,Z3904⟩⟩,⟨⟨⟨Z141,Z4090,Z141,Z141⟩,(R u85 Z1108 85),(R (R Z2166 u108 108) u122 122),(R (R Z3312 u96 96) u127 127)⟩,⟨Z473,Z1325,(R Z2404 u15 15),Z3564⟩,⟨(R u78 Z654 78),(R u114 (R u100 Z1750 100) 114),Z2700,Z3784⟩,⟨Z930,(R u37 Z1959 37),(R Z2910 u116 116),Z3929⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3998,(R u65 Z19 65),(R u65 Z19 65)⟩,Z992,Z2026,(R u121 Z3027 121)⟩,⟨⟨(R u100 Z185 100),Z4126,(R u100 Z185 100),(R u100 Z185 100)⟩,(R u85 Z1170 85),(R u37 Z2287 37),Z3352⟩,⟨(R u78 Z503 78),Z1447,Z2469,Z3620⟩,⟨(R u79 Z751 79),Z1808,Z2795,Z3830⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4021,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1032,(R u100 Z2055 100),(R u121 Z3138 121)⟩,⟨⟨(R u79 Z344 79),Z4152,(R u79 Z344 79),(R u79 Z344 79)⟩,Z1215,Z2343,Z3439⟩,⟨Z547,(R Z1525 u14 14),(R (R (R u114 Z2589 114) u116 116) u122 122),Z3707⟩,⟨(R u79 Z808 79),(R u37 Z1878 37),Z2839,Z3880⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4044,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 (R Z1075 u69 69) 85),Z2112,(R Z3207 u122 122)⟩,⟨(R u65 Z437 65),(R u121 Z1271 121),(R u78 Z2373 78),Z3515⟩,⟨(R Z613 u108 108),Z1659,(R Z2641 u116 116),Z3756⟩,⟨Z883,(R u37 Z1911 37),(R Z2883 u64 64),Z3909⟩⟩,⟨⟨⟨Z155,Z4094,Z155,Z155⟩,(R u85 Z1112 85),Z2170,Z3318⟩,⟨(R Z480 u14 14),(R Z1338 u122 122),(R u79 Z2415 79),Z3570⟩,⟨(R u78 Z701 78),(R u114 (R u100 Z1754 100) 114),(R u37 (R u21 Z2720 21) 37),Z3791⟩,⟨(R u27 Z944 27),(R u37 Z1970 37),(R u57 Z2925 57),Z3934⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4004,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z1010 u28 28),(R u100 Z2043 100),(R (R (R Z3099 u108 108) u116 116) u122 122)⟩,⟨⟨(R u78 Z284 78),(R Z4130 u60 60),(R u78 Z284 78),(R u78 Z284 78)⟩,Z1188,(R u101 Z2311 101),Z3403⟩,⟨(R u27 Z515 27),(R u85 Z1475 85),Z2481,Z3641⟩,⟨(R u79 Z772 79),Z1817,Z2803,Z3840⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4027,(R u65 Z65 65),(R u65 Z65 65)⟩,(R Z1040 u116 116),Z2064,(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z358,(R Z4157 u60 60),Z358,Z358⟩,Z1224,Z2358,Z3488⟩,⟨Z565,(R u78 Z1543 78),Z2594,Z3713⟩,⟨(R u78 Z816 78),(R u101 Z1890 101),(R Z2854 u127 127),Z3884⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4048,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u21 Z1080 21),(R (R Z2138 u44 44) u58 58),(R (R u63 (R Z3232 u59 59) 63) u64 64)⟩,⟨(R u65 Z447 65),Z1294,Z2382,Z3522⟩,⟨(R Z617 u108 108),(R u37 (R u1 Z1678 1) 37),(R Z2645 u116 116),Z3761⟩,⟨(R Z908 u50 50),(R u101 Z1934 101),Z2893,(R Z3915 u60 60)⟩⟩,⟨⟨⟨Z172,(R Z4098 u60 60),Z172,Z172⟩,(R u21 Z1133 21),(R (R Z2194 u44 44) u59 59),Z3323⟩,⟨Z488,(R (R (R (R u27 Z1363 27) u28 28) u31 31) u59 59),(R Z2429 u127 127),Z3577⟩,⟨(R u78 Z707 78),Z1765,(R u101 (R u85 Z2746 85) 101),Z3795⟩,⟨(R u27 Z954 27),(R u101 Z1986 101),(R (R (R u57 Z2929 57) u58 58) u59 59),Z3938⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4009,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z1015 u28 28),Z2047,(R (R (R Z3104 u108 108) u116 116) u122 122)⟩,⟨⟨(R u78 Z293 78),Z4136,(R u78 Z293 78),(R u78 Z293 78)⟩,Z1194,(R u101 Z2320 101),Z3418⟩,⟨(R u27 Z522 27),(R u85 Z1493 85),Z2485,Z3651⟩,⟨(R u79 Z776 79),(R (R (R u100 Z1865 100) u108 108) u116 116),Z2813,Z3866⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4031 u60 60),(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1060 85),(R u57 Z2076 57),Z3186⟩,⟨⟨Z401,Z4163,Z401,Z401⟩,(R Z1232 u96 96),(R u78 Z2365 78),Z3500⟩,⟨(R (R Z589 u28 28) u44 44),(R Z1548 u96 96),Z2613,Z3719⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 Z1898 101),Z2862,Z3898⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4084,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1103 85),(R (R Z2143 u44 44) u58 58),Z3301⟩,⟨Z459,(R (R Z1312 u28 28) u58 58),(R u63 Z2388 63),Z3540⟩,⟨(R u79 (R u78 Z645 78) 79),(R u101 (R u65 Z1704 65) 101),(R (R Z2669 u50 50) u60 60),Z3767⟩,⟨(R u114 Z924 114),(R u101 Z1939 101),Z2905,Z3922⟩⟩,⟨⟨⟨(R u100 Z176 100),Z4115,(R u100 Z176 100),(R u100 Z176 100)⟩,(R u85 Z1156 85),(R Z2217 u108 108),Z3328⟩,⟨Z495,(R (R (R u27 Z1367 27) u31 31) u59 59),Z2444,Z3602⟩,⟨(R u78 Z715 78),(R Z1787 u36 36),Z2769,Z3816⟩,⟨Z969,(R u101 Z1996 101),(R u121 Z2938 121),Z3984⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
