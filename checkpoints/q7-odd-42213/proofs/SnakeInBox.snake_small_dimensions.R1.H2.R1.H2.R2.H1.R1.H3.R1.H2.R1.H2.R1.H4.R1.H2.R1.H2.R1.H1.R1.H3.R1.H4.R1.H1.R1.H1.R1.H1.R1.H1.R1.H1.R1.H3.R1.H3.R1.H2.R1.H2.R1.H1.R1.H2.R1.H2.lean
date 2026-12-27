import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def s2753348 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 14362001443) (lf 57349) (lf 57349)) (lf 8560118009301034123428) (lf 1695939) (lf 17114783975)) (node (node (lf 112710479126669) (lf 123159664394326) (lf 112710479126669) (lf 112710479126669)) (lf 11879702697) (lf 1540282755446358038) (lf 3227907)) (node (lf 12416458901) (lf 8254906427) (lf 1008928926708973774) (lf 3375425)) (node (lf 15100813469) (lf 8523341871) (lf 8389500973) (lf 3424627))) (node (node (node (lf 2483101701) (lf 105564391079976) (lf 2483101701) (lf 2483101701)) (lf 1417261) (lf 8707854109071898083468) (lf 9187586568371679461560)) (node (node (lf 7674638256168252850316) (lf 138553901154406) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 3959857203) (lf 15101272279) (lf 3244315)) (node (lf 1946378259) (lf 68723570860061) (lf 123709890961617) (lf 3244363)) (node (lf 1351717) (lf 1441187618913386528) (lf 16040714415) (lf 3506557))) (node (node (node (lf 4764917767) (lf 126455917625396) (lf 4764917767) (lf 4764917767)) (lf 12684992653) (lf 14966972559) (lf 68727732019261)) (node (lf 3556941843) (lf 103916265447589) (lf 139103053766813) (lf 3457321)) (node (lf 103914654638235) (lf 139101174472891) (lf 1892455) (lf 3391835)) (node (lf 1368103) (lf 811075) (lf 130857723101360) (lf 13087408144))) (node (node (node (lf 9740061023700435124228) (lf 14362001475) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 12819243183) (lf 712787) (lf 69827243663423)) (node (lf 188423) (lf 1396149972701069334) (lf 6510338135) (lf 3424565)) (node (lf 10551960982613844508694) (lf 9298023808194401632412) (lf 16712016103) (lf 3408231)) (node (lf 26940786663433) (lf 127008023044231) (lf 2023651) (lf 126454307012636)))) (node (node (node (node (lf 1106053) (lf 15435874339) (lf 1106053) (lf 1106053)) (lf 876589) (lf 1925339) (lf 2039929)) (node (node (lf 774704907479523460) (lf 136353804124246) (lf 774704907479523460) (lf 774704907479523460)) (lf 106114751766697) (lf 122610110881991) (lf 3350935)) (node (lf 14564139157) (lf 16845873339) (lf 53332689952801) (lf 3522881)) (node (lf 12953329809) (lf 140200686117039) (lf 15906480301) (lf 3424633))) (node (node (node (lf 10000343173) (lf 123156577386536) (lf 10000343173) (lf 10000343173)) (lf 7315267629) (lf 7449747535) (lf 8523849851)) (node (node (lf 3422724115) (lf 16912449643) (lf 3422724115) (lf 3422724115)) (lf 12550840499) (lf 1794139) (lf 3359007)) (node (lf 102814874558611) (lf 35738221912093) (lf 1013431976714764448) (lf 3375445)) (node (lf 3557105701) (lf 106115691389105) (lf 9372022478413690945710) (lf 3408255))) (node (node (node (lf 10134560903) (lf 138550545711156) (lf 10134560903) (lf 10134560903)) (lf 1433647) (lf 6510223437) (lf 1711436586065690684)) (node (lf 10182836931262867980292) (lf 6936804533563976614036) (lf 139103053652125) (lf 3195179)) (node (lf 8117288054694580748428) (lf 106115557138605) (lf 1612349146651181094) (lf 3440993)) (node (lf 6912548903) (lf 1859779) (lf 1007699) (lf 15771762704))) (node (node (node (lf 92918464454789) (lf 15435874371) (lf 92918464454789) (lf 92918464454789)) (lf 16040452263) (lf 5839151123) (lf 1720444884026638398)) (node (lf 14429642899) (lf 12416622761) (lf 69825364451415) (lf 3359031)) (node (lf 2214830097) (lf 4362592315) (lf 136355080093864) (lf 3539303)) (node (lf 1333088032240467976) (lf 22012362822) (lf 2056403) (lf 138548935098396)))) (node (node (node (node (lf 1204359) (lf 1925283) (lf 1204359) (lf 1204359)) (lf 1532077) (lf 7315496973) (lf 3080313)) (node (node (lf 5301739535) (lf 15033262176) (lf 5301739535) (lf 5301739535)) (lf 11879686289) (lf 122609976533143) (lf 3514795)) (node (lf 14564139145) (lf 16845856923) (lf 1585320401457250336) (lf 3375433)) (node (lf 303139) (lf 35738356260913) (lf 69826438291503) (lf 3539321))) (node (node (node (lf 11074183301) (lf 136350717116456) (lf 11074183301) (lf 11074183301)) (lf 7315234829) (lf 14027448519) (lf 8523833403)) (node (node (lf 10403094675) (lf 138555109113976) (lf 10403094675) (lf 10403094675)) (lf 29140480991253) (lf 16846135515) (lf 3309861)) (node (lf 119859250954395) (lf 68723570810925) (lf 1859683) (lf 3490133)) (node (lf 88253503491431971867082756) (lf 869299194305118384) (lf 16040927441) (lf 3539327))) (node (node (node (lf 11208417415) (lf 117660629778496) (lf 11208417415) (lf 11208417415)) (lf 7449485359) (lf 123709085573265) (lf 139104127525053)) (node (lf 10537312389) (lf 9002857884217955877012) (lf 1135028616763637916) (lf 3326251)) (node (lf 8117414157133615890572) (lf 139101174472877) (lf 128108608413863) (lf 3539297)) (node (lf 88859811084653856798556166) (lf 6912860231) (lf 679987) (lf 10940022812))) (node (node (node (lf 1155085) (lf 1597547) (lf 1155085) (lf 1155085)) (lf 1450033) (lf 2785362) (lf 1148555360443678910)) (node (lf 10134659209) (lf 136902151184553) (lf 8523604047) (lf 3506487)) (node (lf 6509830161) (lf 8523358271) (lf 876643) (lf 3342701)) (node (lf 101716705222823) (lf 180325276237832) (lf 1728691) (lf 12080021539)))) (node (node (node (node (lf 1597587) (lf 16912769148) (lf 1597587) (lf 1597587)) (lf 1925295) (lf 15906480325) (lf 136905641238713)) (node (node (lf 1187857) (lf 139653010145376) (lf 1187857) (lf 1187857)) (lf 12953460881) (lf 9076770979996205891734) (lf 3211529)) (node (lf 972878684649324680) (lf 35738222026781) (lf 123710025212113) (lf 3490121)) (node (lf 1351843) (lf 1441187619047702576) (lf 16040911055) (lf 3391869))) (node (node (node (lf 1543577607) (lf 12080144436) (lf 1543577607) (lf 1543577607)) (lf 15906250925) (lf 14966972615) (lf 17114816731)) (node (lf 14161240211) (lf 1387141674136125460) (lf 16846119067) (lf 3309863)) (node (lf 33537319477269) (lf 95509714830349899919622172) (lf 23891640418) (lf 3424599)) (node (lf 810742502202319010) (lf 869298094524989600) (lf 15638077617) (lf 92368640737296))) (node (node (node (lf 1140924423) (lf 15772155968) (lf 1140924423) (lf 1140924423)) (lf 4228243471) (lf 14027432081) (lf 1139548160517701820)) (node (lf 810733704834072708) (lf 170428463464486) (lf 69825498701915) (lf 3244337)) (node (lf 6375612439) (lf 139100905971869) (lf 8781695141208057757862) (lf 3457381)) (node (lf 1035923583015338118) (lf 56630687883271) (lf 2007267) (lf 10469531676))) (node (node (node (lf 86321394720901) (lf 16912449603) (lf 86321394720901) (lf 86321394720901)) (lf 35737416572945) (lf 2785300) (lf 9408965512754617893054)) (node (lf 12416458903) (lf 1531963) (lf 140202833862871) (lf 3178813)) (node (lf 53330676293661) (lf 516155) (lf 1925347) (lf 3342703)) (node (lf 128104447385737) (lf 1695949) (lf 16980549813) (lf 548899))))) (node (node (node (node (node (lf 155653) (lf 14362632278) (lf 155653) (lf 155653)) (lf 8560118005452542083208) (lf 1794255) (lf 17114783959)) (node (node (lf 112711552868493) (lf 126458199326806) (lf 112711552868493) (lf 112711552868493)) (lf 106114751783057) (lf 1540278906820018198) (lf 3252619)) (node (lf 14563942549) (lf 94905178124558541550665754) (lf 1144037465621479630) (lf 3408193)) (node (lf 106113677893777) (lf 1040447) (lf 13429788191944845393964) (lf 3252619))) (node (node (node (lf 2483134469) (lf 11274838056) (lf 2483134469) (lf 2483134469)) (lf 3288703013) (lf 1695823) (lf 1121531562716496056)) (node (node (lf 7674638256168252850312) (lf 139653412798566) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 3557187603) (lf 16711885015) (lf 3440925)) (node (lf 3959660571) (lf 35738221977645) (lf 123709890896033) (lf 3293515)) (node (lf 29140078370853) (lf 106115691421881) (lf 140203773452495) (lf 3539325))) (node (node (node (lf 4765048839) (lf 12080472116) (lf 4765048839) (lf 4765048839)) (lf 15906349229) (lf 8781650092566125265038) (lf 208915598884972)) (node (lf 1946329093) (lf 103916265447573) (lf 139103322218701) (lf 3506473)) (node (lf 121506840682651) (lf 103916399665309) (lf 61029808365607) (lf 3318163)) (node (lf 3154452519) (lf 1614019) (lf 130857454665904) (lf 117657408552976))) (node (node (node (lf 9731907719) (lf 14362894422) (lf 9731907719) (lf 9731907719)) (lf 16040468655) (lf 745555) (lf 1720444884832075870)) (node (lf 5838659591) (lf 106115288703145) (lf 69825498701903) (lf 3473717)) (node (lf 10551960982613844508686) (lf 9298010295745849426076) (lf 15638257833) (lf 3424615)) (node (lf 26940786647049) (lf 963883583311200390) (lf 2023635) (lf 10469859356)))) (node (node (node (node (lf 1204357) (lf 15436374118) (lf 1204357) (lf 1204357)) (lf 10994736881380318609442) (lf 1053962173398220994) (lf 3080313)) (node (node (lf 918828892453707908) (lf 138552827412566) (lf 918828892453707908) (lf 918828892453707908)) (lf 11879686313) (lf 122610110881943) (lf 3416479)) (node (lf 12416458889) (lf 12819325107) (lf 193520556818512) (lf 3547567)) (node (lf 15100813457) (lf 105565935583406) (lf 1135037413930401964) (lf 3449251))) (node (node (node (lf 11074084997) (lf 126455112319016) (lf 11074084997) (lf 11074084997)) (lf 4094009381) (lf 6375989319) (lf 8389615707)) (node (node (lf 5570207763) (lf 16913358972) (lf 5570207763) (lf 5570207763)) (lf 12148170899) (lf 12765696389844703002650) (lf 3490079)) (node (lf 120409073885339) (lf 68723839311917) (lf 1013431976714698912) (lf 3391829)) (node (lf 2751766533) (lf 106115691323553) (lf 16040960233) (lf 3441023))) (node (node (node (lf 11208302727) (lf 139650057355316) (lf 11208302727) (lf 11208302727)) (lf 3288719399) (lf 6510223377) (lf 208915598770236)) (node (lf 10537312403) (lf 9002857885867424759972) (lf 1135030266232520908) (lf 3244331)) (node (lf 8117414157133615939732) (lf 106115557138589) (lf 1612345298024710182) (lf 3473761)) (node (lf 56627600613383) (lf 13222035588) (lf 1007667) (lf 136349106503696))) (node (node (node (lf 11342520453) (lf 15436636262) (lf 11342520453) (lf 11342520453)) (lf 12819226767) (lf 14698602707) (lf 14093884496544365527102)) (node (lf 14429642887) (lf 136901614280873) (lf 8523604059) (lf 3408183)) (node (lf 4362346525) (lf 69823350956091) (lf 1925227) (lf 3178861)) (node (lf 1333091880732508168) (lf 180325276237832) (lf 2056371) (lf 139648446742556)))) (node (node (node (node (lf 1335431) (lf 16643981347) (lf 1335431) (lf 1335431)) (lf 1925293) (lf 14832771277) (lf 3080313)) (node (node (lf 113809185431687) (lf 15772418144) (lf 113809185431687) (lf 113809185431687)) (lf 106114751733905) (lf 9076798002144061571270) (lf 3547567)) (node (lf 828750302433935496) (lf 9224227824150620029082) (lf 1585320401457250336) (lf 3408201)) (node (lf 319523) (lf 35738356260897) (lf 13503516619794991923246) (lf 3187075))) (node (node (node (lf 13221798021) (lf 138549740404776) (lf 13221798021) (lf 13221798021)) (lf 11879686309) (lf 14966989007) (lf 17114833147)) (node (node (lf 14161191059) (lf 139654620758136) (lf 14161191059) (lf 14161191059)) (lf 33538661720085) (lf 14832853147) (lf 3326245)) (node (lf 981886983818403986) (lf 68723570810909) (lf 843875) (lf 3539285)) (node (lf 99517413531813) (lf 869299194305118368) (lf 16040927409) (lf 85771570872336))) (node (node (node (lf 13355901063) (lf 123158187999296) (lf 13355901063) (lf 13355901063)) (lf 4228243495) (lf 14027448465) (lf 1139548161054703836)) (node (lf 12147990677) (lf 9002857885867424645268) (lf 1135030266232406172) (lf 3440943)) (node (lf 2214813719) (lf 139101174472861) (lf 131407143297191) (lf 3375461)) (node (lf 127005338443943) (lf 6912925767) (lf 1666398938913718322) (lf 92369446043676))) (node (node (node (lf 24740957921293) (lf 1925315) (lf 24740957921293) (lf 24740957921293)) (lf 35737416622121) (lf 22817685524) (lf 1148555360443547838)) (node (lf 12416376981) (lf 16711688377) (lf 123710025195735) (lf 3522871)) (node (lf 6510092321) (lf 4362592303) (lf 1007723) (lf 3211631)) (node (lf 128104984289447) (lf 22012362760) (lf 9224480056518695862450) (lf 12080930868)))) (node (node (node (node (lf 873787397950718084) (lf 17046683683) (lf 873787397950718084) (lf 873787397950718084)) (lf 1532067) (lf 15906611405) (lf 1121531563521933528)) (node (node (lf 6493974569610265067656) (lf 15435915366) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 7084346957107568115856) (lf 9076798002144061472918) (lf 3178765)) (node (lf 972878685320429704) (lf 68723839311931) (lf 123710025212065) (lf 3539273)) (node (lf 1368227) (lf 1441187619047702560) (lf 16040911023) (lf 3416479))) (node (node (node (lf 2617319431) (lf 13087703092) (lf 2617319431) (lf 2617319431)) (lf 12684992677) (lf 16040714439) (lf 17114816699)) (node (lf 7748434236364146507923) (lf 1387137825643986964) (lf 9224371956933029675162) (lf 3375401)) (node (lf 10478020867438799962132) (lf 95509714816837451367415836) (lf 195720318304292) (lf 3473751)) (node (lf 774711505958748292) (lf 1597507) (lf 130857723298000) (lf 98965710602256))) (node (node (node (lf 2751537159) (lf 136352327729216) (lf 2751537159) (lf 2751537159)) (lf 7449600047) (lf 15101206673) (lf 9335178535360133824700)) (node (lf 1237015) (lf 170428463464470) (lf 6510338139) (lf 3309873)) (node (lf 6375858209) (lf 139100905906333) (lf 9076843046387410583718) (lf 3506533)) (node (lf 1384489) (lf 98531217821735768159698950) (lf 2007251) (lf 13087506460))) (node (node (node (lf 95117487743109) (lf 16913031292) (lf 95117487743109) (lf 95117487743109)) (lf 11215841098488869093392) (lf 1761367) (lf 3162371)) (node (lf 14563942551) (lf 4228358203) (lf 140202833862863) (lf 3277117)) (node (lf 53330676293649) (lf 8523341883) (lf 2056427) (lf 3482023)) (node (lf 128105521225897) (lf 1679555) (lf 17114800375) (lf 1597475))))) (node (node (node (node (node (lf 155655) (lf 15033172003) (lf 155655) (lf 155655)) (lf 8560118009301034123400) (lf 1925327) (lf 16577781975)) (node (node (lf 112710479093893) (lf 14362173526) (lf 112710479093893) (lf 112710479093893)) (lf 12953460911) (lf 1540282755446259734) (lf 3293443)) (node (lf 12416360585) (lf 12819341499) (lf 1144036915530088654) (lf 3440961)) (node (lf 123705863938193) (lf 8523341871) (lf 16980484301) (lf 3375481))) (node (node (node (lf 2483200005) (lf 13087604776) (lf 2483200005) (lf 2483200005)) (lf 4094042157) (lf 5436465223) (lf 1121530463204868280)) (node (node (lf 7674638256168252833928) (lf 16643981419) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 483379) (lf 16711950553) (lf 3490077)) (node (lf 6107144219) (lf 35738221977629) (lf 1013431976714764496) (lf 3342667)) (node (lf 3020234789) (lf 106115691421873) (lf 140203773452463) (lf 3359103))) (node (node (node (lf 79187223900077411688054791) (lf 15772057652) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 15906218125) (lf 1712209) (lf 1711436586065690684)) (node (lf 3557007381) (lf 134702591025301) (lf 123709890863261) (lf 3522857)) (node (lf 103914654638229) (lf 139100906021045) (lf 61029808136231) (lf 3375457)) (node (lf 56628003282983) (lf 1630403) (lf 129757943038128) (lf 123154966773776))) (node (node (node (lf 11342520455) (lf 15033172035) (lf 11342520455) (lf 11342520455)) (lf 12819226791) (lf 679955) (lf 1720444884832075838)) (node (lf 712727) (lf 12953526453) (lf 6510338127) (lf 3506485)) (node (lf 10551960982613844475918) (lf 1564735) (lf 136904835915945) (lf 3457383)) (node (lf 10920688686960707141640) (lf 1035941177349128326) (lf 2023603) (lf 15771861020)))) (node (node (node (node (lf 1335429) (lf 1925155) (lf 1335429) (lf 1335429)) (lf 1433773) (lf 1679437) (lf 3080313)) (node (node (lf 1140973575) (lf 139652339056726) (lf 1140973575) (lf 1140973575)) (lf 106114751766673) (lf 119311441649815) (lf 3449251)) (node (lf 14563942537) (lf 12819325083) (lf 1585320401457250336) (lf 3211591)) (node (lf 15101075617) (lf 139650796044462) (lf 1957999) (lf 3473785))) (node (node (node (lf 10000375941) (lf 11275165736) (lf 10000375941) (lf 10000375941)) (lf 7315234853) (lf 7449731143) (lf 8389615675)) (node (node (lf 3422740499) (lf 17046683755) (lf 3422740499) (lf 3422740499)) (lf 12550824083) (lf 14967087323) (lf 3522847)) (node (lf 102265051635858) (lf 68723839311901) (lf 1013431976446263456) (lf 3424597)) (node (lf 3557138469) (lf 106115557105825) (lf 16040960209) (lf 3473791))) (node (node (node (lf 13355786375) (lf 12885450816) (lf 13355786375) (lf 13355786375)) (lf 4228259887) (lf 12396644407632502292496) (lf 139105067180253)) (node (lf 12147925139) (lf 9002857885867424759956) (lf 1008927827197264028) (lf 3260715)) (node (lf 8117414157133615939724) (lf 139101174472885) (lf 1612349146650951718) (lf 3490145)) (node (lf 6912598055) (lf 1630279) (lf 811091) (lf 138548129792016))) (node (node (node (lf 11342585993) (lf 876611) (lf 11342585993) (lf 11342585993)) (lf 16040583343) (lf 14430134419) (lf 140203773386943)) (node (lf 117657878806662) (lf 16711622837) (lf 69825364418639) (lf 3424567)) (node (lf 6509830173) (lf 4362592303) (lf 893035) (lf 3244397)) (node (lf 1333091880732491784) (lf 180325276237832) (lf 1859795) (lf 11274616867)))) (node (node (node (node (lf 1597575) (lf 16644333688) (lf 1597575) (lf 1597575)) (lf 1433763) (lf 15906513101) (lf 136905775456473)) (node (node (lf 95667176464518) (lf 136354475212896) (lf 95667176464518) (lf 95667176464518)) (lf 12953460905) (lf 8191327264458147414166) (lf 3383707)) (node (lf 972865490509791368) (lf 1548349) (lf 193520556703776) (lf 3424585)) (node (lf 417827) (lf 35738221944865) (lf 13503584176538449985582) (lf 3219847))) (node (node (node (lf 7231862348606289805445) (lf 139649252048936) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 12685025453) (lf 16040730831) (lf 16980599003)) (node (node (lf 10403111059) (lf 139654889193596) (lf 10403111059) (lf 10403111059)) (lf 11363464594523139899412) (lf 14967070875) (lf 3211559)) (node (lf 119859250946194) (lf 68723570745373) (lf 1053968771877191842) (lf 3359063)) (node (lf 95119098552453) (lf 869299194305052832) (lf 15906709713) (lf 9663963152))) (node (node (node (lf 13356032135) (lf 126456722931776) (lf 13356032135) (lf 13356032135)) (lf 3154436111) (lf 15101206733) (lf 1139548161054703804)) (node (lf 12147925125) (lf 4228276247) (lf 1826911) (lf 3457327)) (node (lf 4228128795) (lf 103915996946589) (lf 9076870068535266394310) (lf 3391845)) (node (lf 127004935774343) (lf 5839052807) (lf 2023669) (lf 98966515908636))) (node (node (node (lf 42333143965709) (lf 16643981379) (lf 42333143965709) (lf 42333143965709)) (lf 35737416622097) (lf 22817685524) (lf 1148555359906676926)) (node (lf 14563860629) (lf 16711622825) (lf 140202833862875) (lf 3391803)) (node (lf 35736342732817) (lf 69823350956079) (lf 1941739) (lf 3244399)) (node (lf 97318121808009) (lf 647245) (lf 16980582645) (lf 12885426211)))) (node (node (node (node (lf 1089541) (lf 17046986878) (lf 1089541) (lf 1089541)) (lf 1925307) (lf 14832738445) (lf 1121531563521933496)) (node (node (lf 7674566190327676371080) (lf 15772467302) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 1466419) (lf 9076798001593970114710) (lf 3178773)) (node (lf 972878685320413320) (lf 33539064504349) (lf 123710025179297) (lf 3162443)) (node (lf 1466531) (lf 11806208975238779502624) (lf 17114718415) (lf 3441021))) (node (node (node (lf 4764803079) (lf 117659824472116) (lf 4764803079) (lf 4764803079)) (lf 11611185293) (lf 13893165199) (lf 16846119099)) (node (lf 1220629) (lf 11363464594523139899412) (lf 139103322218715) (lf 3408169)) (node (lf 10478020867438799912972) (lf 106115557187765) (lf 23891558436) (lf 3490135)) (node (lf 810740302977712260) (lf 581699) (lf 130857723297968) (lf 105562780467216))) (node (node (node (lf 2751537157) (lf 138551351017536) (lf 2751537157) (lf 2751537157)) (lf 91277957943850287122137102) (lf 1008921229322190992) (lf 1139544861982818492)) (node (lf 188435) (lf 170427658059798) (lf 53332690001999) (lf 3375413)) (node (lf 4228079639) (lf 7084401006900703232156) (lf 9076870068535266164902) (lf 3539301)) (node (lf 26940786663461) (lf 127008023109831) (lf 2007219) (lf 117658213859356))) (node (node (node (lf 112709673787525) (lf 17046683715) (lf 112709673787525) (lf 112709673787525)) (lf 11215908654132681342992) (lf 52232641372183) (lf 3187075)) (node (lf 14563860617) (lf 4094124083) (lf 140202699612375) (lf 3326269)) (node (lf 10805813393) (lf 8523341883) (lf 1941613) (lf 3359091)) (node (lf 128104984289417) (lf 1794253) (lf 16712130791) (lf 1335363))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 15033720928) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 8560118009301034107016) (lf 1794243) (lf 1144050661371723990)) (node (node (lf 112711552966797) (lf 15772336214) (lf 112711552966797) (lf 112711552966797)) (lf 11879702673) (lf 12617996332616565440534) (lf 3326211)) (node (lf 14563844233) (lf 12685107355) (lf 1843297) (lf 3506497)) (node (lf 123708011454621) (lf 140200686117051) (lf 16980484269) (lf 3408249))) (node (node (node (lf 9463472261) (lf 117659019165736) (lf 9463472261) (lf 9463472261)) (lf 3288702989) (lf 6376005711) (lf 2056315)) (node (node (lf 1543675923) (lf 16644923512) (lf 1543675923) (lf 1543675923)) (lf 417811) (lf 136354476007638) (lf 3522845)) (node (lf 10404369013426366930962) (lf 68723839311925) (lf 8302034753247350751392) (lf 3178833)) (node (lf 29139809902597) (lf 106115691421857) (lf 140203773255855) (lf 3383707))) (node (node (node (lf 9597689991) (lf 136351522422836) (lf 9597689991) (lf 9597689991)) (lf 8707709976289488437388) (lf 6510223439) (lf 208915598884924)) (node (lf 3556941829) (lf 103915996881045) (lf 139103322218653) (lf 3162411)) (node (lf 121506572181645) (lf 139100906021021) (lf 1612349146651181126) (lf 3408225)) (node (lf 2751782919) (lf 1728707) (lf 1007715) (lf 126453501706256))) (node (node (node (lf 9731907717) (lf 15033983072) (lf 9731907717) (lf 9731907717)) (lf 11745419407) (lf 6107619411) (lf 1720444884831944766)) (node (lf 5838659591) (lf 136902151184565) (lf 8523620447) (lf 3522869)) (node (lf 1318945) (lf 4362592315) (lf 16712016041) (lf 3506535)) (node (lf 1333091880732508196) (lf 5436399625) (lf 2056419) (lf 136349911810076)))) (node (node (node (node (lf 1597573) (lf 1335403) (lf 1597573) (lf 1597573)) (lf 1417379) (lf 7315529805) (lf 3080313)) (node (node (lf 3154255887) (lf 126458870415456) (lf 3154255887) (lf 3154255887)) (lf 12953460909) (lf 122609976631495) (lf 3482023)) (node (lf 14564139169) (lf 12550824091) (lf 193520556818464) (lf 3342663)) (node (lf 1335331) (lf 1581121) (lf 69826438291535) (lf 3506553))) (node (node (node (lf 11074117765) (lf 15771959336) (lf 11074117765) (lf 11074117765)) (lf 7315365933) (lf 7449862223) (lf 8523833435)) (node (node (lf 10134659219) (lf 17047576702) (lf 10134659219) (lf 10134659219)) (lf 1482805) (lf 14832853203) (lf 3178789)) (node (lf 119857237680274) (lf 33538661785629) (lf 1013430876934635680) (lf 3473749)) (node (lf 3557072901) (lf 7121298999747529801888) (lf 16040960177) (lf 3506559))) (node (node (node (lf 13355835527) (lf 13087801408) (lf 13355835527) (lf 13355835527)) (lf 3288719375) (lf 15101206735) (lf 139104664527069)) (node (lf 99516339626131) (lf 9002839869819446395028) (lf 1135030266232520860) (lf 3309867)) (node (lf 8117414155484147122316) (lf 106115557073053) (lf 131407277777095) (lf 3514795)) (node (lf 6912532487) (lf 5839118407) (lf 811059) (lf 139647641436176))) (node (node (node (lf 756683911430455428) (lf 1925187) (lf 756683911430455428) (lf 756683911430455428)) (lf 16040452239) (lf 14698569875) (lf 1148555360443678942)) (node (lf 10805764245) (lf 12953526441) (lf 8523604055) (lf 3473719)) (node (lf 4362346513) (lf 532543) (lf 909419) (lf 3309933)) (node (lf 97318121824421) (lf 22012280840) (lf 1859763) (lf 11275624488)))) (node (node (node (node (lf 1335443) (lf 16912449571) (lf 1335443) (lf 1335443)) (lf 1532079) (lf 14027432077) (lf 136905775456441)) (node (node (lf 113261375774854) (lf 138553498501216) (lf 113261375774854) (lf 113261375774854)) (lf 11879653521) (lf 9076798002144061571222) (lf 3522823)) (node (lf 972878685320429716) (lf 35738222026805) (lf 123710025212121) (lf 3457353)) (node (lf 811043) (lf 11806208975238779502624) (lf 17114718439) (lf 3375485))) (node (node (node (lf 1105927) (lf 105565196386356) (lf 1105927) (lf 1105927)) (lf 11879686285) (lf 14027448463) (lf 16980598971)) (node (lf 12013756563) (lf 1387141674136125476) (lf 14698569883) (lf 3227943)) (node (lf 1286173) (lf 95507501207548606221221916) (lf 7315677221) (lf 3408215)) (node (lf 99517145063557) (lf 869299194036617376) (lf 15906709681) (lf 10939924496))) (node (node (node (lf 1122313) (lf 12885778496) (lf 1122313) (lf 1122313)) (lf 7449468967) (lf 123709085556881) (lf 1139548161054572732)) (node (lf 99516339626117) (lf 4228177943) (lf 53332690034775) (lf 3178801)) (node (lf 4228128791) (lf 139100905971885) (lf 9076870068535266394278) (lf 3424613)) (node (lf 783718705347707014) (lf 6912794631) (lf 2056437) (lf 105563585773596))) (node (node (node (lf 9887797121270329483268) (lf 16644595832) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 35737416605737) (lf 22817685524) (lf 1148553160883421374)) (node (lf 10805764233) (lf 1116998273120764072) (lf 123710025162959) (lf 3506491)) (node (lf 53328528777233) (lf 8523358271) (lf 1958123) (lf 3285391)) (node (lf 128104984289445) (lf 12175328519692063703106) (lf 16712114357) (lf 12886237248)))) (node (node (node (node (lf 1409359877) (lf 98967321215016) (lf 1409359877) (lf 1409359877)) (lf 1053944579064430754) (lf 15906480269) (lf 1121531563521802424)) (node (node (lf 7674638247921714299016) (lf 136354877866086) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 434227) (lf 136904298930391) (lf 3326229)) (node (lf 1269787) (lf 68723570860085) (lf 123710025113761) (lf 3195211)) (node (lf 1859747) (lf 1441187619047604256) (lf 17114718383) (lf 3473789))) (node (node (node (lf 2617434119) (lf 123157382692916) (lf 2617434119) (lf 2617434119)) (lf 15906218149) (lf 16040845519) (lf 2072701)) (node (lf 1946329107) (lf 1387141674136010772) (lf 123709890977949) (lf 3424553)) (node (lf 88521223397525) (lf 106115557187741) (lf 23891640356) (lf 3539287)) (node (lf 810742502000967812) (lf 680003) (lf 1071986469257216176) (lf 9664225296))) (node (node (node (lf 2751602697) (lf 139650862661696) (lf 2751602697) (lf 2751602697)) (lf 11879702695) (lf 1728595) (lf 2089087)) (node (lf 5838659603) (lf 170428463366166) (lf 69825498701911) (lf 3391797)) (node (lf 6375858199) (lf 9298023808194401697964) (lf 9076870067985174806694) (lf 3359079)) (node (lf 22542605918217) (lf 118211393151111) (lf 2056439) (lf 123155772080156))) (node (node (node (lf 95118293082253) (lf 17047249022) (lf 95118293082253) (lf 95118293082253)) (lf 106114751783081) (lf 1540282755446358086) (lf 3195139)) (node (lf 10805747849) (lf 8254890043) (lf 140202699579599) (lf 3350935)) (node (lf 12953329821) (lf 516143) (lf 8389501005) (lf 3391859)) (node (lf 6789194545579406164104) (lf 1925325) (lf 16712130775) (lf 1597603))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x22de0b5836f0735 0xb4a45cc3d308fd 0x199a164c2c90bba 0x22f61c188bb8c52) (w 0x11c245fc4610901 0x230e32188c18b92 0x23161c38389043d 0x1d52463c5c90ccd)) (q (w 0x175c32c48c98f36 0xb9416646598cba 0x13fc249465d8696 0x1e9c39a48cb8c06) (w 0xb72467c711119b 0x1d94378854b0b9e 0x1cec39e868f0d22 0xf4c0e4868f890a))) (q (q (w 0x234e3d386e891a3 0x1e6246ac4e71179 0x23663a388d78f36 0x15fc46dc50f0c86) (w 0x178c2f4866e91bb 0x2386183813491bf 0xb6a471c14902a2 0x1bc4472c6670b96)) (q (w 0x1cf434686910f56 0x9e441848e78e72 0x23a603180650f96 0xb6a475c5d10901) (w 0x23be07288ed853e 0x11ca478c6330ca5 0x180c24b48f388c2 0x23de3d387a491eb)))) (q (q (q (w 0x13bc32386670f2e 0x39424148f98c52 0x120247ec46111f7 0x118407284ef11ce) (w 0x12542f1849a91ff 0x216c17a8820892b 0x23c62fa88f08937 0x240642388491096)) (q (w 0x240e2fb85f91161 0x194a482c2ed0c49 0xb9441049078bbe 0x14cc2a3490985d2) (w 0x1e943d387849217 0x18cc32b490d8c1e 0x1cd43d38728921f 0x1b843c586a29223))) (q (q (w 0xad615a813d1227 0x126a48ac79b0e05 0x1754311491785e6 0x246648b86258c4a) (w 0x20c248dc7950e3d 0x126e24d891705de 0x245e1a685f9121d 0x1e9448ec7a70e89)) (q (w 0x24864888474923f 0x1df634a877d0ba5 0x248e17482ed1061 0x1b72492c78b0dc1) (w 0x173429e492791a6 0x24ae3cd872a9253 0x247439a492d8e8e 0x11fa497c50d123b))))) (q (q (q (q (w 0x1a5436e4931923a 0x24d63a7874c9267 0x24e628989378e0e 0x144249dc9150dbd) (w 0x17d430f493d8e8e 0x25063c5872c927f 0x1eba4a1c5c90cc5 0x24b428649458d22)) (q (w 0x211a4a4c479128f 0x248e491881f05ea 0x199a4a5c6330ca9 0x1e9c380494d86e2) (w 0x25464698700929f 0xe5c3828925057d 0x25562f282cc92a7 0xb624abc289043d))) (q (q (w 0xee212ac25904aa 0x1ba416c4259852a 0x256e14f82ba92b3 0x25762fd85ff1119) (w 0x257e2fb85f51091 0x25862ee85eb0ca9 0x207a352c6910d49 0x258e484883705de)) (q (w 0x1d3430786910f1d 0x1b3c3a187228e9b 0x87a4b2c20b07ee 0x187a4b3c5770b3e) (w 0x17d442349698bfe 0xa541d8496b8bf2 0x1a34396847892db 0x1a2436846a38d46)))) (q (q (q (w 0x176c24c46d18416 0x1b7c3cd878692df 0x256c4b9c60f12e3 0x25de463847e92eb) (w 0x14f24bcc7470a29 0x17e432b497b8b9e 0xd941cf497d86b2 0x144448f88bc92ff)) (q (w 0x209c174883c8a23 0x260e119821e9303 0x6a4c2c79b0dbd 0x195a43bc81510ee) (w 0x161432c49878bb6 0x1b924c5c4c91313 0xaec4c6c7310e9e 0x1cba4c8c475131f))) (q (q (w 0x11d44c9c7590ef6 0x14524cbc53d132b 0x253c3d24999925a 0x11da4cdc39f129f) (w 0x267e15e899d8ba2 0x1cc24ccc99908f1 0x17ec30e49a18e9e 0x2696175861c9347)) (q (w 0x269e41f818d106d 0x26a6440818d10a1 0x214a4d5c295040d 0x80a4d6c18102fe) (w 0x1e224d7c1990336 0x18344d8c7050f16 0x1e1a4dac39f1367 0x8e410f49b79256)))))) (q (q (q (q (q (w 0x26ee3d3875e9373 0x18bc33349bd8ea6 0x270631a84ba937f 0x82a4e1c4c30a49) (w 0x17ec30f46cf8d9e 0x271e263897c938b 0x182a4e4c5dd0ca5 0x231c24049cb936e)) (q (w 0x5fc069811c939b 0x274611f85bc939f 0x274e0bf83530771 0x1e724eac9510735) (w 0xdbc16c4925924a 0x27663c5879c93af 0xae24edc9250c8d 0x234c3cb49dd9276))) (q (q (w 0x18a41b8864705b2 0x27861b7839893bf 0xb624f1c37105b1 0x1e624f2c37113aa) (w 0x279e1cd8915922a 0x1c124f4c0d10239 0x1cfa4f5c6bf0f16 0x27b637984870d26)) (q (w 0x143a31ec63d0be5 0x246c3b949ef82e6 0x27c62c9891b87ee 0x25da4f9c1a103cd) (w 0x1a3434887ab0e7a 0x137c16c86ed0de2 0x1e2c39c49f586e2 0x11fc4fcc7ab13ef)))) (q (q (q (w 0x27d42e585d1129a 0x17f430d49f589be 0x5cc1bb839e93f7 0x1c563c5871493fb) (w 0x7c42e149ff8e92 0x18cc3374a0183ae 0x1eac3c586ec9407 0x281633382d90ddb)) (q (w 0x1a02503c25f0b85 0x1c3658a098f06 0x283611f82069417 0x1afa507c357043d) (w 0xd1450746bf8f16 0x28461bb88ba941f 0xfdc0038a090e41 0x1a2c3cc86469413))) (q (q (w 0x236646c86469427 0x191250ac29f056d 0x171c29d4a178f32 0x286e26f847e9433) (w 0x2876395879b0e25 0x87a50fc29f05b1 0x14f21adc34706b6 0x247c3334a218352)) (q (w 0xddc27385131447 0x1a1e3448686944b 0x1c72344c2ab0175 0x1a6e1fb869b0f26) (w 0x1d5423885cd0a71 0x23523aac68b0e56 0x1e5c513c6950f4a 0x28ae0cd81d69453))))) (q (q (q (q (w 0x24d42854a2d80aa 0x28be46a84e70f5e 0x1cf2518c7470a1d 0x28d63788a338e9e) (w 0x189c3334a3788fe 0x28ee0d481e69473 0x143c32383931175 0x1a343a287970f56)) (q (w 0x11fc39a87390d2a 0x284239cc62908c2 0xdc450f4a3d89aa 0x290631a85f2947f) (w 0x16f2521c0c508e5 0x1ca42384a458afa 0x29263748695148f 0x2812525c6290c8d))) (q (q (w 0x293631484e70706 0x15f4527c1a90a7d 0x294e3cb864694a3 0x1e74346872d08e1) (w 0xe6a52bc64714ab 0x143a49bc50f126e 0x174423849319262 0x296e1e283e294b3)) (q (w 0x191a52ec46108fd 0x24ec1cd4a5f93ce 0x102a531c2b914c3 0x170c2de84310b12) (w 0x23642874a65878a 0x170c11c85ba91b3 0x29a648e850e94cf 0x162a535ca350909)))) (q (q (q (w 0x75a536c5bb14ce 0x87a537c25f03e2 0x66c5004a718c76 0x28061f18431140e) (w 0x170a503ca3505b9 0x29ce1e283e30862 0x1c6250bc68b142d 0xa7c5264a758e9e)) (q (w 0x26962fb89a494ef 0x11e44a0c9410f39 0x191c2e4847294f3 0x1a443ce873114f7) (w 0x1a4637086e50d1a 0x1a063418681000d 0x11ca341c69512b1 0x1e742e8868d0e5a))) (q (q (w 0x1a4432382b90d1b 0x11e450e83ea8d2b 0x1b8622e85ba87d7 0x28ba396c4450b75) (w 0x10542c54959888a 0x143a53ec5bd0b86 0x36c16f4a7f89ce 0x2a0e235863c9503)) (q (w 0xf2a542c74714fd 0x2f423c40338066 0x2a2622587ba950f 0x1bca362c6930d89) (w 0x74c10f46f38d26 0x1a4e34986e69517 0x190a373ca0b0415 0x27fc28a4a0b8afa))))))) (q (q (q (q (q (q (w 0x1a4634882b8951b 0x1b2c1054a8f8b96 0x2a462e782d88d97 0x190a549c94108e5) (w 0x1ca254ac4730b92 0x1c841fb4a97944e 0x2a6619e821e8e43 0xd0e1aa8343043d)) (q (w 0x1e6423885c90c8d 0xfa254dc68b0e56 0xe2a54ec51513fe 0x23243894a9f8422) (w 0x2a8e20985ba9543 0xb06160823b0371 0x1af2552ca7507d1 0x8ec1664aa79192))) (q (q (w 0x1c5e3bd87169553 0x2532555ca1d08e9 0x1cac23c4aad8b96 0x17f430e4aaf8d16) (w 0x2ace2e586669563 0x19ee33e867b000d 0x11ca33ec1a912bd 0x1b0255ac68b0e56)) (q (w 0x281c24146c18ef6 0x1ce626f8738956f 0xb7a538c57b14e1 0x29a450d4ab986de) (w 0x18cc3384a6989be 0x29be0cd8a6e9577 0xb7a55ec4611435 0xa7c16e4abf86ca)))) (q (q (q (w 0x2b0e2e884829583 0x2b16314837114bd 0x1a2e34587990c85 0x287a3ccc1a903d1) (w 0x135424b49d593aa 0x191a564c0db158f 0x2b3615c8acb8b96 0x2b3e41384df1069)) (q (w 0x2b463d086e51599 0x186c30e84a31401 0x154402a83c50bfa 0x2b4e4af8a018aa6) (w 0x44a56ac0670139 0x1e9c35d4ad781b6 0x28a374c6e915b3 0xe0c47f4adb80da))) (q (q (w 0x277606289dc91ff 0x70456ec0e5156d 0x2b4c445829f079a 0x28042fa888b08c2) (w 0x2b7e17a862495a7 0x29bc0eb820d14f9 0x2b4c251862505ea 0x154c2a880550336)) (q (w 0x280650085f51156 0x1a42569c0db05b9 0xb82348c333018a 0x15c1f84ae18de6) (w 0x2b961b78a1e95c7 0xada573c0bd08e5 0x5b446c4ae994c2 0x11242854aeb8666))))) (q (q (q (q (w 0x1cc43a78ad095db 0xd7e183835e95df 0x2bc61708a350905 0x2bce17685f70c41) (w 0xd8254cc3491531 0xa5c56d423b8476 0xfe42188a6c95b7 0x188c25183e3080a)) (q (w 0x17f40cd81d705ea 0x154c2a88055078a 0x29f20ebca010c7e 0x83410c825f0c7e) (w 0x28042a8855303ae 0xf8e49382b883af 0x15461cf895105bd 0x1b7c3cd86eb15c9))) (q (q (w 0x188e2528af28aa7 0x79a36fca550c95 0x1e9c3a94a018d8a 0x2bde277894c95eb) (w 0x2bc257cc3330d29 0x16f257dc38301ca 0x2a6257ec5c3082a 0x2bfe1db83b30506)) (q (w 0xecc1dc828d1189 0x25a624f89689603 0x19542f582330595 0xa141db4b038472) (w 0x2c1e14c83b6960b 0x2c26091812512c9 0x22ea585c78b0f55 0x158430e4945928a)))) (q (q (q (w 0x28741f94b0d8bfa 0x2c462fb8968961f 0x124a589c9d90ead 0x13cc2494b1589ee) (w 0x24a423a4b1788d6 0xee411982c89633 0x127428e84989637 0x2c7627788b28a3b)) (q (w 0x2a6258fc921117d 0x87a590c34d1156 0xee2591c33f069e 0x2a4c3234b25851e) (w 0xb2a593c6291527 0x2ca610882a90376 0x2592595c79b0ec1 0x152a596c58f0b22))) (q (q (w 0x15843124b2f8b9a 0x23cc48884829663 0xb3a599c46107a6 0x2cd606a811d0056) (w 0x121a59bc4ef1179 0x1bbc39d82e10ba2 0x152c3b2877b1673 0x39427783d30a66)) (q (w 0x1d9c2a54b3b8706 0x2cf639e85cf0e9e 0x267e0628333133d 0x2bc62418b3d15e1) (w 0x2ce2592c3491649 0x2ce61c180e509de 0x250623b89410c91 0x14ea3abc78b0ead)))))) (q (q (q (q (q (w 0x16040d286491626 0x264e4c98538967b 0x19523d2c9330f49 0x2c2c3b149338afa) (w 0x1d963bd87649617 0x2cf2395cb2b0e55 0x13dc2964b2b866a 0x13142974b3d889e)) (q (w 0x12fc2944b3f88aa 0x2b643af4b4189e6 0x23404786e68ebf 0x5840b281230242) (w 0x2444238408d82d2 0x2b661e6855e82cb 0x2d0e44584ef1169 0x2d1629f8b130c91))) (q (q (w 0x267e39786e3133d 0x1d625a3c98d08ed 0xa408b4b498ef6 0xc1411d4b4b8236) (w 0xb2211dc2cf059a 0x12945984b4d81a6 0x2d4612f83b6969f 0x6842f589330a7d)) (q (w 0xaf25a9c2d3059a 0x28843a785cf0dca 0x1dec23887590e62 0x1cc60d4899f018a) (w 0x191c3acc9d90f11 0x276631487898c16 0x12145aac8cd0f09 0x12025abc3d30c16)))) (q (q (q (w 0x11845aac60b16aa 0x2d6e4fc88be96b3 0xb225aec90d1175 0x11ca5afc0290056) (w 0x22aa4dbc60b136e 0x2bd439a4b618caa 0x14cc1e984830a7a 0x260e13089828e6b)) (q (w 0x3942778b5b166d 0x2d8e026855a95eb 0xb3416982a91305 0x1c641f842d38772) (w 0x179c33847198e9e 0x2c125b2c6010abe 0x165c3374b05918a 0x2da6302855e96cf))) (q (q (w 0x14ba5b5c2630ce1 0x107c0454b6d882a 0x1a1e343800696df 0x4ec09e80731611) (w 0x18042ab407382d2 0x2dce279849496e3 0xa141db826d0b81 0x2dde27c849496eb)) (q (w 0x2bc25bcc05f07e5 0xddc47c4b7b87a6 0x2df610b836091f3 0x2dfe1b2858d0ce1) (w 0x2e0623081650901 0x15225c1c57d0b81 0x11844db4b858a66 0x2aa655482ce970f))))) (q (q (q (q (w 0x3b25c4c4f911e9 0x121a5c5c00b0012 0xfba5c6c7af1466 0xcb447c4aab9556) (w 0x1c26385870891f3 0x152a5c7c45b0149 0x2e4e1e98b918a66 0x1cf25caca710ce1)) (q (w 0x1e2c3b1473d928a 0xd441a0821e8ec7 0x83410b8362928b 0x2c7e2308b1e972f) (w 0x1992356c70b0d59 0x18a457b4b998c52 0x2e761bb89b49737 0x19dc339859f14e1))) (q (q (w 0x2e6c1bb899a973f 0x17ac2ba86549743 0xd341d982cd05a6 0x19d42ef867685a7) (w 0xbc11e81ba8ceb 0x15dc2d446778332 0xf961e283e48b53 0xf2a29ac3c90a69)) (q (w 0x66c0ec43cb8786 0x162e2ba858a83b3 0x6f20ddc1990375 0x6640df41bd8332) (w 0x6e60cc81b8837f 0xca160c1990581 0x6644c140338786 0x1976069865c8787)))) (q (q (q (w 0x7422c1c56d0b05 0xef41ed41d18326 0x6c60c881b087b7 0x164a2cac56f0b29) (w 0xb944e745938ade 0x246630489189307 0x2c0a4e7c0e51571 0x17dc4824ab986ae)) (q (w 0x29961098a64920b 0x2ca257cc0c515f1 0x15bc5964b038436 0x2cb62fc8b529653) (w 0x1a342c685000d 0x1a5c02240078cfe 0x19fe363820a808b 0x82a34bc6c90415))) (q (q (w 0x1b5412e420b8d9a 0x976369825c8d8f 0xc0a364c6f50605 0x1c741fb43038dee) (w 0x1b4e38f83f68d9b 0xfda36ac72307ed 0x1d0425543f78e4a 0x1bd63bf85d28957)) (q (w 0x1aa22e9c7810ba5 0x1e6c36446a98f4e 0x12ae3cd84aa8d93 0x1b1a37ac79b0de9) (w 0x1e2c2e946c78ef6 0x1aae3a786aa8ba7 0x112353c70b0d4d 0x1e4c33f40458e16)))))))) (q (q (q (q (q (q (q (w 0x1b363c986cc8cff 0x1a5a003c795000d 0x1e5436946978f2a 0x1ade3c186b68da7) (w 0x1a12105c7770415 0x1d0c36a46858e86 0x1ace37f86b28dab 0x1bf234fc6ff0d3d)) (q (w 0x21cc00d46f78dfe 0x1006200801a8dfb 0x6a1e3c3c70035 0x21c400d46ff8ff6) (w 0xeee1dd801a8e17 0x6a1e2c3c50035 0xfec00d43c98792 0x101e203801a87f7))) (q (q (w 0x6a38ec8250035 0x21ec00d471f909e 0x1c9643f801a8e47 0x6a3a0c8630035) (w 0x219c00d474390d6 0x1dde41d801a8e9f 0x6a3bdc7c10035 0x64205401b8fb6)) (q (w 0x1dfe3ff840a8033 0x102a007c00f0815 0x20443bf4015802a 0x1bf640886fc8817) (w 0x1bfa29ac19f0a69 0x203c38546ff831e 0xeee3fe83ba8e17 0x1c721e4c19f0791)))) (q (q (q (w 0x1fdc38f471d8fde 0x1c8e40c87228e3f 0x1d02392c81d0e49 0x202c3a147419006) (w 0x1d3e403874e8e87 0x1dea3bbc7f30eed 0x1f4400d477b8f6e 0x1dfe2fc8ab88037)) (q (w 0x1cc23c0c1731449 0x26cc1d047318666 0x23bc4a883968f07 0x25ec15b478b86de) (w 0x290a3cac1a90f27 0x1fa23cdc0c515de 0x1b9a3d3c325064e 0x2cea151c2a30542))) (q (q (w 0xac0dd47b78392 0x1f6e1678aa90f83 0x1e564c288c90f29 0x3c00a801910ed) (w 0x39416d47fb914e 0x1bcc16d47ff86de 0xe0c59b87b1104b 0x6fa41dc0e5053e)) (q (w 0x23ba119c2030466 0xd84166484f8706 0x218e2f5863b1552 0x219e30689710571) (w 0x26c41cd486b853e 0x21ce1bb88718c1e 0xf4c420487b864a 0x158c2cb85bc90ff))))) (q (q (q (q (w 0x19cc136838a92f7 0x22da512c6331406 0x175c4314ab99366 0xc9c19687d490c7) (w 0x2cde227852495df 0xc943c54b3b89f6 0xa7c1f188ee8f17 0x239c45f43e386de)) (q (w 0x2e8e1968ab896a7 0x2e96130826b0135 0xaa45d3c0310595 0x98410f8b039606) (w 0xb4c1dc83b30efe 0xb2433b81509753 0x11942318a089757 0x2a3654683f29413))) (q (q (w 0xb245d6c1a10a79 0x11e423880bd0b9a 0x2ec649588c9175f 0xae25d9c4d50939) (w 0x2ed64c2892b133a 0x1b9a547ca8f0d29 0x19ca0e2c1c50396 0x17e45d441cb8c66)) (q (w 0x8fc0dd4ba9869a 0xb2c1668031176f 0x2ee632c86570bd6 0x2c0e1548b030599) (w 0xa361468283043d 0x12624dfc4d9137d 0x7245c24bbb8bd2 0x2efe26d850e977b)))) (q (q (q (w 0x2f062c684d50cdd 0x2f0e0c9819103cd 0x26fc48fc91f0a1d 0xa9c16d4bc589b2) (w 0x184c360878c978f 0x2f2e26c850e9793 0x11ca5e6c6030395 0x1d1449588f7118e)) (q (w 0x1fea5e7c50f0e8e 0x18dc32b4bd189fa 0xcec10586fa97a7 0x2f560e4854a8677) (w 0xe0c5ebc4e70cd1 0x5400c871e97b3 0x1e40524bdb801e 0x2f7e2e582d897bb))) (q (q (w 0x22bc00780150e49 0xdf61be866697c3 0x2f8e0c881970a75 0x23925f2c6ad02c1) (w 0x1d443a286f311ee 0xcde37c833691cb 0x190a5f3c3650769 0x18b43234be98ae6)) (q (w 0x19e25f6c32117d7 0x9443324bef8c06 0xefc2384bf1849a 0x934128866897e7) (w 0x11cc2e882d897eb 0x1b343b5858297ef 0x15b4114840f17f3 0x2fe62b68bf897f7)))))) (q (q (q (q (q (w 0x2f7c5f84bfd8452 0x1b5a5ffc24d0496 0x9f613e86d78cfe 0x160a393c6cd0e4d) (w 0x165c5014c018452 0x30162b8853a9807 0x66c2bb8269141d 0x30262e7854a980f)) (q (w 0x302e126824b05bd 0x2fa2606c24d05b1 0x6440f44be98ada 0x8943254c0f8326) (w 0x15fc3aa4c118b02 0x2fae18d8bea9827 0x2e1260ac0410a95 0x228260bc2510496))) (q (q (w 0x1e3260cc6750b2e 0x184429d8c1b9692 0x10bc2a34c1d8a66 0xd2c3f44c1f8856) (w 0xfc60a4c21869a 0x308e34086d8982b 0xb62612c40f1801 0x165c2e14c2786ca)) (q (w 0x30ae29985389853 0x14fa093c12702c5 0xd344a54c2d8356 0x17ac32b4c2f8bf2) (w 0x1b443b84c3185a2 0x198a619c56d1802 0x199a61ac5730ade 0x30c261bc36b0c62)))) (q (q (q (w 0x165c33a4c318bf2 0x30ee2998c149873 0x1912602c56d1809 0xe6a61ec581044a) (w 0xda41cd4c3f86d6 0x93c09343698636 0x93e50c8c3c824f 0x7a250cc5870375)) (q (w 0x165c33c4c3d804a 0xdce1b9839e9883 0x7aa621c4e716b9 0x29d43c74c459792) (w 0xd3440c8b20988f 0x53c00581349643 0x1252624c6770376 0x1e443094c4b89aa))) (q (q (w 0x2f6e42c8bda989b 0x312a627c40f0ea9 0x314606d8c4b879a 0x14e2629c2990f9d) (w 0x280a62ac56d0ae2 0x161c4a54c578b3a 0x316e2fc835718b3 0x164a62ec40f1185)) (q (w 0x15f42e24c5f8ef2 0x30fe18d8c3e98c3 0x318e13982770d9d 0x6400780150e81) (w 0x289c3c24c65910e 0x27fc1f94a278c26 0x23dc33349ff8a26 0x27ac0f54c678e02))))) (q (q (q (q (w 0x179c33c4c69873e 0x319e633839a98d7 0x1fea636c46308e1 0xb6a637c4c90982) (w 0x2ab646988f7155a 0x7aa638c8c5173d 0x88c1274c738ebe 0x23145ca424f8452)) (q (w 0xfba5cac28f050a 0x2a9c0f44c75879a 0x31de29981c90a7a 0x152a63cc75f03d1) (w 0x7242998bbd085a 0x36c1e6849498f7 0x1554134821e98fb 0x161c2f386370ab6))) (q (q (w 0x25a63fc6590cae 0x279c5254c818022 0x320e495847093cf 0x1c0a48fc91f1175) (w 0x139c45a4c859536 0x32262be8754990f 0x87c50785870ca9 0xcac2c08b449917)) (q (w 0x18a446c4b45834a 0x179c2ab4c8d89ce 0x323e2b085970cde 0x75c33785e70aa9) (w 0x323e2b08c8f0b2e 0xb64648c6f30ed1 0x297e1968a5e9927 0x136627184d90da9)))) (q (q (q (w 0x281631882a51409 0x30c24f5c9eb072d 0x2a9c29e4c9586b2 0x22bc00c8be0954f) (w 0x325e3d8866897c3 0x315264cc58d0cd1 0x31cc2a54c9b9192 0x252a639c5330392)) (q (w 0xa1410f4c9d9912 0x19bc4574c9f851e 0x6641654ca18af6 0x15dc6504ca3833a) (w 0x329622587c69943 0xb3a62dcc5b1189 0x327c1d84ca78bd6 0x32ae1e6849c9953))) (q (q (w 0x17b42ad4cad81b6 0xc5454d4caf893a 0xd2c1644cb19762 0x32d614c83b89967) (w 0xb6a65bc2990f91 0x172c65cc70111a6 0x32ee1968a5f0736 0x2ab265ec9150741)) (q (w 0x9a45154aad86e2 0x144a65fc55b0aaa 0x126426a80db11ca 0x24b423c4cc18926) (w 0x14d62bc85349987 0x11ca662c1c918d1 0x2e9c1664cc7925a 0x33260e481e6974f))))))) (q (q (q (q (q (q (w 0x1252665c9350a1d 0xdbc2a84ccd9502 0x24ce18a89328aa3 0x198a667c46d078d) (w 0x16745364cd18c52 0x3356040815099a7 0x186a66bc59f0ce1 0x2c0c6544cd98bf6)) (q (w 0x2e9c50c82ca9953 0x28662ef85e50caa 0x144a66dc38b0cf1 0x6c266ec3e90856) (w 0x111c66e4cdf8d66 0x9d613a837299bb 0x1452670c74d0a1d 0x305c1cf4ce38e9a))) (q (q (w 0x15fc29c4ce586da 0x111c272851299cf 0x307e60f851299d3 0x1d6c675c9a108e1) (w 0x1b5e36b827a99db 0x33be1b681cd05b1 0x151a678c1cf05b9 0x307c679c429084a)) (q (w 0x33d62ca8b84983f 0xfa267bc7730b29 0x165c2df4cf9877a 0x13f42494cfb8ac6) (w 0x33fe11681b099fb 0x2fca680c7870c1d 0x17243c44d039396 0x15540eb85569a0b)))) (q (q (q (w 0x1912683c5fb03af 0x10ec1f24d09864e 0x296a2a7c54f1a17 0x343602984390922) (w 0x187a687c0b50269 0x133a688c5ff0946 0x1e3a267c4d307fa 0x112c28944d3926a)) (q (w 0x34560bc850e9a27 0x1ea268bc0d30599 0x51c0454d198dea 0x28c11b802d083a) (w 0xd2458d409d813a 0x17e41694147918a 0xb4e26a8666846f 0x11fa58dcbb70ca9))) (q (q (w 0x1ba5dbc8cd09aa 0x45c08d80d90022 0x16d43294d1b9696 0x347e6588d009a3b) (w 0x2502690c7db0239 0x11da4a0c5c70b9a 0x17244ca4d239342 0x26564a086490a72)) (q (w 0x349630085971729 0xf92693c54f0cdd 0x126427b8d29809a 0x3c0374d2b892e) (w 0x34b622d8455002a 0x1ee25b1c04b16c5 0x24742404d2f8896 0x16bc4a5491d8a1e))))) (q (q (q (q (w 0x2aec2cf89450762 0x139c3148aea9a63 0x18a450987a895d7 0x34ce2c386589427) (w 0x34d606880670239 0x126424b843907c9 0xeca69bc5ff08da 0x22fa69ccb25118a)) (q (w 0x12408e4d3b81ca 0x2f042a34d3d822e 0x6ea5e0c3d31172 0x142a69fc2cf1552) (w 0x22e2269c60b09a6 0xc544ec4b2f965e 0x350e0728b1e9a83 0x19ba6a2c0c5163d))) (q (q (w 0x59445c4d478b56 0x352e3c2860a9a93 0xfda6a6c3d30e71 0x353e223869f8d3e) (w 0x17026a8cc5b1a61 0xf4c2424d53888a 0x355e511850e9aab 0x72a6acc22d17f1)) (q (w 0x14cc4cb4d5b8bf6 0x357e08f813a9abb 0x11d2585cb0b0cc9 0x30441d04d619326) (w 0x24343324d638656 0x65416c4d658c52 0x306c3054d678326 0x35a64e584709837)))) (q (q (q (w 0x2fca6b5c2e304b1 0x234c3c24d6d9256 0xb6c6b8c60f1adf 0xe7a6bac29f1ae7) (w 0x29d416f83ef03c2 0x1d743ad87090de6 0x21d417a88231442 0x5cc1e083bd1aea)) (q (w 0xa7c15c4d7786de 0x35dc29488649af3 0x17fc24b80f901b6 0x128c25984b5096e) (w 0x35dc179884c9aef 0x35ee17688389aef 0x279c43e4d779aee 0x35f61b7832d0ce6))) (q (q (w 0x35f26bfc18d0a51 0x4dc096830d02d6 0x14a26bec4b50972 0x35f43ec8d818302) (w 0x24fc43c8d7f109a 0x25e26bec4b3096a 0x1efc18a844b1536 0x474013806702a2)) (q (w 0x320c381402781a2 0x5f43df8279073e 0x1f62013c3bf004e 0x24fc43c80271976) (w 0x9e2ff836f02e6 0x1ec4356838302c1 0x18924bcc8d509ce 0x20e265dc5ff1a4e)))))) (q (q (q (q (q (w 0x1f6414f80671306 0x5c40b686f50f7e 0x235431489790f52 0x24fc43c8cbb10fa) (w 0x35f44328027109a 0x124c06d80b50776 0xf041df84a3092e 0x12d425b84b9023e)) (q (w 0x9e6bb85ff0966 0x124c312856507c9 0x12d425b84030946 0x9c4118d770bfe) (w 0x12ce64783e4804f 0x1ffa25bcd6d0e6d 0x239c24344b9853e 0x2f5441148e789de))) (q (q (w 0xef42b0856710d2 0x23ea4bcc7650782 0x23ea65dc3bf077a 0x23ee1df83bd096e) (w 0x9e0138d2790c2 0x3945cd84ef1719 0x34525c6c3bf077a 0x12946bf4d7789be)) (q (w 0x290c4c682b89afb 0x167c33a4d83818a 0x361e06a83ba9b0b 0x3626270816d1239) (w 0x340c43a4d8b81ca 0x279a013c0271b1b 0x59c0c087d9065a 0x36464668cba9b1f)))) (q (q (q (w 0x2d9a620c6011881 0x2f9439f4b678c02 0xc9c3be8a5297cb 0x294e1e083bf053e) (w 0x4ba042c08511c5 0xef44734d938302 0x121a473c0e5077e 0x2f961df83bd17ca)) (q (w 0x19d26cac1ef0aad 0x125a6cbc59d09f6 0x364e6c980b9016a 0x366600c800f0775) (w 0x21bc2098d9b889e 0x2d1e5a382b89b3b 0x4ba6cfc0c50571 0x311c3084da182fe))) (q (q (w 0x368e26a852a988f 0x274a6d2c3530cb1 0xef45ea4da7852a 0x11546cd4da98782) (w 0x361e0588d869b37 0x2a126d5c8250e7d 0x5cc1df84711256 0x25e43974a85909a)) (q (w 0x36be1e08a209b5b 0xefc238872f1692 0x187c17a88231b63 0x1ccc37987fe9b67) (w 0x36cc251847110c2 0x17ec2fa83bf053e 0x36d61768ba69b67 0x17d46d9883906b2))))) (q (q (q (q (w 0x4bc4268a8510fa 0x195c31b8134950b 0x21d454283ba9b67 0x36ca542c0271a06) (w 0x238647085f5098e 0x4ba6cecd9d0a59 0x9c542886511c2 0x4d2470cd0310ea)) (q (w 0x238601388e1061e 0x50c1d9830d0269 0xd4c2fa8db306a6 0x21d4470802705e6) (w 0x1a4c3ae41439a06 0xbcc6d083b2950b 0x50c0998307061a 0x340c43a802711c2))) (q (q (w 0x125c21c84988267 0xbcc0c683b28287 0x106c1868129099a 0x36860c6811691c3) (w 0x26e26d9c2f3094a 0x1ff41d983b904c2 0x5fc09849b990de 0x195447082f31372)) (q (w 0x195a470c5f50cae 0x128c0a149b98bea 0x2d405c886f0032 0x252c2814db78bfe) (w 0x125c4dc84c30836 0x2d405c85f50946 0x36de6db83f90bfe 0x252c0bc8a6910f9)))) (q (q (q (w 0x132420d88650fb2 0x17d41df83bd0986 0xbb416649b99372 0x19bc2d185349b73) (w 0x135443e85fb0be6 0xefc1de893114d2 0x2dc05c81730bea 0xae4489813a94d3)) (q (w 0x20e414f8325018a 0x131c3ec816b1b72 0x2dc08f8a6910ca 0x17d432b85f50162) (w 0x36dc43089b90032 0x238643788e1109a 0x244e3be86dd0571 0xefc14f8325018a))) (q (q (w 0x36e441c49b98782 0x14ba4dcc5f51372 0x5bc3df845b094a 0x3942778be502ce) (w 0x47c4dc87d9098e 0x26e61b880b1016e 0x13dc00c898b0261 0x26e4430849f092e)) (q (w 0x26e605a80b910de 0x125c24c84390a05 0x21f447388610946 0x2d405c83711372) (w 0xb9c16648e790fa 0x29a61798d109373 0x1bcc4774be58bea 0x13bc243873f1b6f))))))))) (q (q (q (q (q (q (q (q (w 0xe0c5f2886101ca 0x239c42689b91072 0x189c31b863310fa 0xefc1de88e10bbe) (w 0x2de05b80b10bea 0x238618383530261 0x360a473c06d0225 0x28cc65d4dbb877e)) (q (w 0x20e414f87ff0de2 0x2134183813106b2 0x186c2b08d369977 0x2d42ff84a30bea) (w 0x2dc4708cbb10c2 0x340c43a80270266 0x4ce14b8204816f 0x20e4313829f0ef9))) (q (q (w 0x36a441189a50cde 0x1ca439789bb12f2 0x10ec1ee8bf310d2 0xf041df84ff093a) (w 0x2a5c5f948e18bfe 0x21f2470c8e110fa 0x2a5e465897991aa 0x32ee68184a310e9)) (q (w 0x4d4188830d0cf1 0x340c43a85ff004e 0x343421d8979016a 0x1ca447b8cbb152e) (w 0x21e443288e117e6 0x23866818875016e 0x237a4bcccb90735 0x36d254bc4ff0b3a)))) (q (q (q (w 0xa7c3238839062a 0x1ca44d0877d0f42 0x2a5c43e862917e6 0x176c2f8846d078e) (w 0xf041df87fd11c2 0x2dc43c8d0310ea 0x12cc24e48e190c2 0xc3433940b98172)) (q (w 0x2a5e2ff84b38622 0x2a5c09a8d0f0171 0x21842ff88d510fa 0x21945f9872911ee) (w 0xbcc08b40b990f2 0x59c0b9884d0946 0x4d4687850f0162 0x2a5e5f9892b0e8e))) (q (q (w 0x16342cb854710d1 0x2a5c188830d0ce2 0x17fc1e083bd0a06 0x21945f987291376) (w 0x2e643080b909aa 0x36e2188c279073d 0xc9c4ea45038bee 0x9c47080b893ab)) (q (w 0x23ec05b8d0310ea 0x23864378d9a8173 0x4c4108830d173d 0x1ff4470852d0302) (w 0x13e469348fb894a 0xa7c68c48fb91f6 0x45c1768839117a 0xf041df80b1016a))))) (q (q (q (q (w 0x291a54bc629094a 0x291e41c829f0efa 0x34418783070a06 0xefc54b83bb026a) (w 0x2a5e0c086290782 0xccc3be8701116d 0x36cc41c884d053e 0xc1c05880b50a06)) (q (w 0x1f64098812f061e 0x18a41e083bf152e 0x21f254bc4d50163 0x2c643c88fb0162) (w 0x18a41768a531071 0x294e3148a529973 0x343c1dd830f1669 0x364c6c38117016a))) (q (q (w 0x20e42fb84ef10c2 0x2a5c2528cb914a6 0x187c2fb8a46861f 0x2c4187884d05e6) (w 0xefc47d887d0c52 0x2c625288790782 0x12940c68d9d1af9 0xc3c5c6884c861f)) (q (w 0x17fc43e8861152e 0x2c643c80b10bf6 0xc3e25282f30c49 0x21841b78a3711dd) (w 0x13541df83bd09f2 0x18a468c8a1091f7 0xefc26a88fb10fa 0x2c251bc29f0782)))) (q (q (q (w 0x2dc6818875004e 0xa7c37a40278172 0x2de2b0861a8163 0xcb456240b98bfa) (w 0x294e4de8da8948f 0x125a54bc56110d1 0x2fca59ac49300a6 0x36a454b4b8d9b5a)) (q (w 0xf7e1ef8494952f 0xdbc5f9c173073d 0x32ee251861a9973 0x1aac3784d198bfe) (w 0x20e45298dae9b0f 0x294e2ff84a315e6 0x46408d813f01b1 0x128c57982f500ca))) (q (q (w 0x44529882301d6 0x186a09fc5ff0012 0x364e2fa8a538bfe 0x4fe5c6813f004d) (w 0x294e25185d914a5 0x12646cdc5db0c35 0x156c02884a30bfe 0x4fc43483e114a6)) (q (w 0x9e2ff8027171a 0x323a09fc4550a5d 0x165c6834a538bfa 0x26e2647c5d9171b) (w 0x9c69349b98bee 0x341e0e489f4804f 0xae26cec5cb1ae5 0x17a44c34dad8666)))))) (q (q (q (q (q (w 0x9e0138d8c930f 0x28a6d7c5af0769 0x17a459a4db58312 0x361c16d4db98bbe) (w 0x2db432c416182c2 0x361e14f8dac96db 0x46c08a82e501b1 0x36f61c18b5c9b5b)) (q (w 0xd346b54dbf89aa 0x238600a88e09b83 0x334155846d0175 0x13e42924dc381d2) (w 0x366600a8d989b8b 0xa041008265076d 0x113c43788e09b8f 0x36664378d9891c3))) (q (q (w 0xf7a6e4c2610b81 0x372e27b83df81d6 0x4526e6c4f31381 0x13dc6cc4dcf80ae) (w 0xdc41cc4dd189e6 0x13d431c84ba9ba7 0x10cc21a86749bab 0x37661998dba9baf)) (q (w 0x27b44274ddb8fb2 0xe0c16d484f81ca 0x218447c884c93db 0x21f42968969031a) (w 0x21e42fb82ed138a 0x376614f8dd891f3 0x21e43ec88f91072 0x23e629284c3098a)))) (q (q (q (w 0x21e26eec5670c49 0x12dc23f4dd99bb2 0x17dc176896910c2 0x13143ec8dd91072) (w 0x13541df83bd0986 0x25a428244b791f2 0x17dc4e283fd07f2 0xe5a6efc8f905da)) (q (w 0xbd4411827913ba 0x21e428285f512d2 0xdbc1928a3711f6 0x60442687bf0fb2) (w 0x14bc0b3818d0316 0x12dc6ef8839053e 0x21d41fe83f911f2 0xdc416d44b79a06))) (q (q (w 0x23e625f8dda8f7f 0x149426a83830cd5 0x18a42e987ab11f2 0x16642cb8d9910fa) (w 0x21e4536829f0b1a 0x186c2fb85f51072 0xefc43785fd0ac2 0x213c43e45d38782)) (q (w 0xefc1de84f5109f 0x13ec42748fb89aa 0xefc1de88fb1b32 0x35ec6e8886109aa) (w 0x1f641928dba909f 0x21d41798181109a 0xbb441c829f1a06 0x21d425b884f0a5a))))) (q (q (q (q (w 0x2ce443e484f9a06 0x17dc4b489c510c2 0x1d944648a211072 0x208c6d481c90ec2) (w 0x21a442786250ace 0x21d41e083bd0ba6 0x2cd225bc4b71a06 0x1c4467c45d388d6)) (q (w 0x37646bd484f9b22 0x277625f87d90c3e 0x21f41b88d8f0a51 0x35f442680271baa) (w 0x218251bcd0310ea 0x277451b846b109e 0x12dc2228d0310ea 0x213e25b88e10c7e))) (q (q (w 0x21a46d48d6d0ec1 0x277668188750bfa 0x20e447cc29f11f1 0x175c2ed85f70976) (w 0x9c47089dd109e 0x213e25b8d0310ea 0x34724eec4bd11c1 0x186c4ee88e10c6a)) (q (w 0x213c43c85f5096e 0x238251bcd0310ea 0x178c4ee80270976 0x213c43c8a370bbe) (w 0x2a5c30d484f896e 0xb7c0e488690bfa 0x1cfc39d86f30eca 0x17dc0728383090e)))) (q (q (q (w 0x23ec27a883910fa 0x374421988611b32 0xefc1de884f09aa 0x121e25b8d0310ea) (w 0x377417588fb1071 0x23ee6e88861109f 0x20e425d88f910f1 0x26942eb85db0bea)) (q (w 0x21d401385670c36 0x159431048f99a06 0x21d447d88f88c43 0x238424388231a06) (w 0x18a457c48f9896e 0x21e43ec883911f7 0x189425e84bf05d6 0x9c47085670976))) (q (q (w 0x177c2438823096e 0x23e42fd887d0bc6 0x3662013cd0310ea 0x21840138433109e) (w 0x121c41188f90bfe 0x9e25b8d0310ea 0x121e1f687150e09 0x129425b8455004d)) (q (w 0x3442013cd0310ea 0xc9c15b44b785ea 0x213e3798c968bc7 0x218443e84df1171) (w 0x20e42fb8a69138a 0x1d9c4648a331442 0x208c4348a970ec2 0xbcc31285670ac2))))))) (q (q (q (q (q (q (w 0x9c43283c1077e 0x17ec4fa887c91c3 0xef4688861f10c2 0x2384426802710ca) (w 0x17dc2b088690392 0x2324510883905da 0x208c1e08a970ec2 0x36c441c40278ace)) (q (w 0x189417a882305da 0x128c6934027804e 0x2040524027804e 0xb9c30e43c188b2) (w 0x9c6c648698bee 0x21b43fc86d6804f 0x1fe605e886a8daf 0xe6a436c1db0ad1))) (q (q (w 0xf9424948e182f2 0x27766eb85c091f3 0xe6a51bc60319ad 0x11ac24b4a9782e6) (w 0x325e277847e9673 0x187267cc2b10de9 0x323c30e4d038bea 0x347647b8af6991f)) (q (w 0x349e1b282710731 0x21ea68ec6291a39 0x1584681487b82d6 0x35ee13c83969adb) (w 0x315a6c6c4f90cdd 0xc9c1cd4c5789f6 0xfe42278cd29b1f 0x364647582dc99a7)))) (q (q (q (w 0x125424b83e1199d 0x29c3734ccf8c0a 0xb6467782dd06ce 0x255e13f89569b33) (w 0x36a60e982810409 0xfba6d8c6010aa9 0x36ee5c983d303be 0x37462cb86010ab9)) (q (w 0x37561bd838112c9 0x375e103825f0405 0x376606080c70d0d 0x373625e846b1b99) (w 0x194c1218305043d 0xa40ff4ddb8cae 0xa8c15c4ddf8062 0x180c2358cfc8547))) (q (q (w 0x3786066823699fb 0x378e31483330c8d 0x191a6f2c6d118bd 0x5c42894de78662) (w 0x129c08b4de98896 0xadc116864a9bd7 0x37b646b89850662 0x27d26f7c4e1117d)) (q (w 0x206c40489f587a6 0x37c60c985fb0bfa 0x37c66f884a51009 0x178e0c881950bc5) (w 0x37ce3788a33117d 0x178a6fac8ef01ca 0x29863f8832714c2 0x37de2f18ccb0dc9))))) (q (q (q (q (w 0x13840b984611239 0x1cd623087349bf3 0x21a2347c3d30d1d 0xf4c2a54dfb8ac2) (w 0x27126fec1970326 0x64429e4dff894a 0xddc1cd4e01832e 0x33406a86fe9c07)) (q (w 0x19e426a8b549c0b 0x116c0c580a296ab 0x250e4a184809c0f 0x2c0a704c00f0dfd) (w 0x3ac6d6821f00ca 0x34c06a877f04c2 0xee46f083b31c0a 0xb941a6818d046e))) (q (q (w 0x1dfe2fc880d031e 0x252a6f0c6e913c5 0xd1400a8e058b0a 0x289450185d30876) (w 0x203430184f916ee 0x35c44f14e0b8bf2 0x383e0ca81931c1b 0x383c708cd111025)) (q (w 0x3ac2fc8e0b1036 0x206a709c77f0fea 0xbb44098e0f1c16 0x1dfc3fa80eb1c26) (w 0x10ec2368e089c17 0x38264068b771712 0x1bfc2968435001d 0x12f470480e901f2)))) (q (q (q (w 0x72c1368ddb0986 0x180c27c86331406 0x206a704c80d031e 0xbb44098e091c1a) (w 0x1fd42fc81950326 0x72a704ce0b0efe 0xd94705c60309f2 0x64c4f18d671036)) (q (w 0x1dfc3fa8d71032a 0x1dfe2fc8e091c22 0x1d84704c8c91c01 0x383e4048dfd1c1b) (w 0x1dfc400893f0bfa 0x384e2f882ce9c23 0x64c3088d6f05b9 0x200470ac0e5032a))) (q (q (w 0x1dfe70888130efe 0x3c00a80190dfd 0x14bc220841d095a 0x116c70380a50a5a) (w 0x9c413c87b50316 0x2f246078bc300ae 0x204c3f687f5101a 0x1dfc17682e905ca)) (q (w 0x1dfe70a88128dff 0x1bfc2508801094a 0x18746f888008dff 0x18723dac9690c4a) (w 0x281c2404bc98ace 0x1cec3b28b92940f 0x1d9c5198abc981f 0x200440483d31bfa)))))) (q (q (q (q (q (w 0x17ec2ff85fd1036 0x1bfc40282ed0c3a 0x37f440446ff8bf2 0x1bbc3b28e118ac2) (w 0x39416e46ff8dfe 0x6540c986ff1c2b 0x20042fc8d108dff 0x359a37fc2ed0dfe)) (q (w 0x180455d4e179ae2 0x359a70dc5971c33 0xb943fa8d7106de 0x32a270ec6ff1026) (w 0x63c1a683b1052a 0x63e70e85f9101a 0xd940c7836f0fe9 0x63e37f88131c2e))) (q (q (w 0x1bfe2fb82ed1a21 0x1272376c6ed0cc9 0x32a633c880d8bd2 0x9c470bc18d076d) (w 0x1b146b38bc306ca 0x37f43f687690de6 0x2c34404830f0ace 0x387637f88010bee)) (q (w 0x12944e289e31035 0x1fd42fb81950326 0x38443da4e1f9c3a 0x1fd470f86ef0eca) (w 0x1bfc40085f71c3a 0x65423086f48f6b 0xbb43da4197832e 0x6540c98e148f6b)))) (q (q (q (w 0x1bcc37f88011c23 0x15844048dfd0ed2 0x198a70ac6ff1002 0x297270ec62909be) (w 0x137c1e981970e6e 0x17f440d88090c52 0x205c173861d0bf6 0x201470a85f7031e)) (q (w 0x387e37f88010f6a 0x17f440d8d4d1011 0x20042fb861d0bf6 0x387c3fa8e150dfe) (w 0x63c40b87b5100a 0x38243c3418f85da 0x63c3dac8130c16 0x204e2258514831f))) (q (q (w 0x34e45928b051531 0x34e6464853c960b 0x296a48dc91b0b29 0x155a6a6c5570876) (w 0x38345c94e098bb2 0x38360c985611012 0x65415b864117c5 0x26140c787f10322)) (q (w 0x1bac0cb86eb1192 0x5fc1d941979c22 0x9c418a83b08c83 0x359c5e182b706ca) (w 0x65437986c50d26 0x2f8e0c787f10322 0x2bea706ce0d0efd 0x206c4048e1187a6))))) (q (q (q (q (w 0x383430e85fb0bfa 0x17d423081950326 0xbcc0cb88170efe 0xe4415b4e0d8efe) (w 0x1b143498d671786 0x6546fe87690de6 0x37f60c787f10322 0x28fc1b28e1b1035)) (q (w 0x63c3f881931ace 0x1fd46fe88091492 0x65c40b84611c1a 0x1dfc17a87ed1013) (w 0x37f62b28e0e9acf 0x37f430e8df10c49 0x17d46b388090fda 0x1fd40cb88170efe))) (q (q (w 0x131c32b41979c1a 0x20264b982b68eff 0x14ba4b9c59f1289 0x15846474d678866) (w 0x2e362b08b8c991f 0x2012530c18f14c1 0x19cc26a84f91bee 0x20042ff8a6106ca)) (q (w 0x63c3f885d7032e 0x2afa530c5f5102e 0x13e45c4867301b6 0x20042ff8193093e) (w 0x2afe2ed85d7032e 0x2afc402817314c1 0x1fc42f186dd11a6 0x20162fa8817031e)))) (q (q (q (w 0x178c36e88d3147d 0x206c0c787f10326 0x178e2fa8817100a 0x178c0cb84b71001) (w 0x1b8c5a48e008bc7 0x287c1c88bc2900b 0x38043ae86f30d8a 0x6540c98805056e)) (q (w 0x1fc42f187ed0322 0x1e8c323418f831e 0x128c31241918c52 0x20042b382f10327) (w 0x6560c787f5032e 0x2f8c0c782f30fe9 0x63c3fa8e010eba 0x24fa0c7c1950fda))) (q (q (w 0x35bc572419585e6 0x1ac08e41978c1a 0x7a22f1c2ef0723 0x35c450f47ed80ae) (w 0x63e0c787b48fe3 0x1ed62c284550b89 0x14b23fac4c316d9 0x262a400c18b08b6)) (q (w 0xc541dc480586a6 0x206e2fa894a902f 0x21a2530c5fb127d 0x18046474abf8bf6) (w 0x75e2fe81d696db 0x1e2a5e1c5631b51 0x18cc431478b82d6 0x2f8e0088d3690c7)))))))) (q (q (q (q (q (q (q (w 0x334a13ac16f04e9 0x5e452f4c8f880a 0x334e2278d2c94bf 0x2ee250cc5d51431) (w 0xccc3cd4bb98bf2 0x322e2fc8c8a8f37 0x15662ac85e10ab9 0x32722aec5f91aa1)) (q (w 0x6a44ba4c9d8bea 0x16c50484709a5b 0xfa41f78449088e 0x288269bc18f018e) (w 0x33e423a4d518a66 0xec5fc8a090c5e 0xfbc207822d0042 0x14e429e8b9107d2))) (q (q (w 0x24ac46489bb14ea 0x14cc3c387850f1e 0x13ec3374cf9831e 0x36a62eb85d50b46) (w 0xbec0538c150dcd 0x79c15d82b7049a 0x1b143498a1f05ba 0x63c0e4829f0de6)) (q (w 0x79c11282b68dcf 0xa7c36286930dce 0x14cc55346e78392 0x7c15d4aa78352) (w 0x9c14f86930dce 0x37c43ae853c9be3 0x72455381e91bef 0x2ef42b781a90a66)))) (q (q (q (w 0x2ef42b78df69bfb 0x37de29981c903d2 0xbec1c0822f1bc9 0x190c32383cf07a6) (w 0x11fc45d8663186a 0x268446688f70f42 0x63c23084710e52 0x38060d782ba9bcb)) (q (w 0x1184587cb0f08e1 0x11cc4c682be9c1b 0x383e32a8315131b 0x1f5a70ac1c905b9) (w 0x13044be4e1f898e 0x159c681497d8c6a 0x388637f88509a07 0x724479872b1725))) (q (q (w 0x36ee6dd853c8e57 0x1cbc4dd87171692 0x14cc23084710e52 0x159c4108e211c47) (w 0x3642710c56110aa 0x286a712c8d3119a 0x5961e9846102ca 0x129442a885f10a6)) (q (w 0x189442885fd0bf6 0x388417686ff0c3a 0x2a1429e4e218bea 0x2a4a713c2bb150b) (w 0x308a549c5cb0ba2 0x1b5e0c7827b0dae 0x308e17d82fd05b1 0x934548ca910a91))))) (q (q (q (q (w 0xf4c2a3425184a2 0x1962714c5330a8f 0x20021abc58706ae 0x345a715c4f90942) (w 0x3a43924d1785d2 0x2406c4e2d81d6 0xf4c2414e2f8022 0x180c235849c9c63)) (q (w 0x37c15382dc9c67 0x19ec34e80c89c6b 0x33408b469d831e 0x5dc6714e3781d2) (w 0x9a40ff4e398896 0x38f614a81fe9c77 0x38fe27384e11119 0x2732720c44b145d))) (q (q (w 0x273607284ef0706 0x390e0b681710f65 0x14f429c822d0b05 0x643bd4e458b9a) (w 0x391e3e48015001e 0x196a6b3cd670a51 0x13e424e4e49898e 0x13142954e4b8c06)) (q (w 0xcac3234e4d88aa 0x12402684949c9f 0xe0c07282de8093 0x394e6ce86649ca3) (w 0x63c27484ed12c9 0x183c552878e9cab 0x115c228800e9caf 0x396e3aa87869cb3)))) (q (q (q (w 0x2c22046c18f0119 0x63c0394b09831e 0x2ca60c78b2880e7 0x19ea0e2c18f0389) (w 0x63c003467b831e 0x28260c78a08800f 0x1a02343c18f0d0d 0x63c3424681831e)) (q (w 0x1b3e0c786ce8d0b 0x1b2a368c18f0da1 0x63c33f46cb831e 0x1a5e0c786968cff) (w 0x2592105c18f0415 0x63c6314965831e 0x9f60c7827c98c7 0x30ca19dc18f0675))) (q (q (w 0x63c6cc4c33831e 0x37560c78dd49b33 0x3762151c18f0545 0x12b4280418f831e) (w 0x32c06888769bb3 0x1a1435c81d09cbb 0x332e66587068d73 0x1dd272fc6850d9d)) (q (w 0x24da730c5930d02 0x398e273837702e6 0x1f32732c1a9104d 0x63c1fb4e678896) (w 0x1ac634286b09cd3 0x1a0436786a1024d 0x17ec50141278d0a 0x39ae24f893e8d43)))))) (q (q (q (q (q (w 0x39b62fd85fd1145 0x6400780150e9d 0x1a1c1fb4e6f9126 0x118464187a89ce3) (w 0xe841b38c629ce7 0xf3c1f44e758736 0x14dc4a04e77888e 0x1ca4349877d057a)) (q (w 0x15224a0c4770e66 0x1bcc4dd82dd0b9e 0x287a73cc7910f0a 0x7342c883810dda) (w 0x39ee0d482ba8ddb 0x11e43978b491aa1 0x25ce4b98aba9cfb 0x39fe102802b0401))) (q (q (w 0x14ba4e4c5eb1391 0x2a2a740c18d0942 0x3a0e2ac8a8b8336 0x3a1607580490229) (w 0x3a1e66783e50929 0x19c146807b0135 0x13b41e7847e80f7 0x83410b835c8137)) (q (w 0x3a26053869c851b 0x3a2e26e84d70e41 0x235c4c280c51599 0xb6c4a888b6959b) (w 0xc946cf495186de 0x2f843018ca09b3f 0x11842384e8d801e 0x2b660e08ad89d1f)))) (q (q (q (w 0x75a6fdc5fd1bf5 0x15e42bb8e918ac2 0x7b402f8cb69d27 0x31340d482710d8a) (w 0x3a5614a882e989b 0x313674988a7189a 0x157a74bca2b0abd 0x36dc3c84e998382)) (q (w 0x112c65b4db78c16 0x3a6e0268a5a996f 0x7b274ec0bd12b5 0x7dc6ca4e9f8352) (w 0x15526cac5790aee 0x15e42bb855700aa 0x3a8e6b882d89d43 0x2b9c1644ea58382))) (q (q (w 0xb640f385d10342 0x1e1c37986c51256 0x7cc41786110f22 0x229c42282710382) (w 0x2e1e05e8b869d4f 0x13402988870226 0x3a84753855f07c2 0x229c1b285790aee)) (q (w 0x17e468f88aa80a7 0x2cc37e4ea7914e 0x15ec5d382cd0be6 0xea475340b38af2) (w 0x2cc7498c4d108a 0xea41d283ab00a6 0x14e7498c4d108a 0x86402986010719))))) (q (q (q (q (w 0x197c1c64053843a 0x157a059c21d0432 0x15e42bb83e11d4a 0x3945ac4ea5914e) (w 0x328426a8ea5110e 0x3a4c45383650166 0x2ce02985e5053a 0x4746ca848d1d2d)) (q (w 0x15dc06a82c90226 0x12365af85790432 0x2cc37e83a50bca 0x313442280530556) (w 0x157a5acc3a90756 0xb246ca8a2b14b6 0x2cc37e8b5901aa 0x211402985e50556))) (q (q (w 0x101410c8577189a 0x14e1d283a90af2 0x2ce3068a010f21 0x28062ea85e5174d) (w 0x35416481a10e69 0x122c337838c96b3 0x36c5008b5918ca 0x2d7c06a8113023a)) (q (w 0x87410c85770af6 0x2806204840507fe 0x2d6645383a91a3d 0x15d42bd85f90ca9) (w 0x22ac2518b58974f 0x35725acc3a5174e 0x2f444384610342 0x31362f282cd0596)))) (q (q (q (w 0xb6274bc4d51a75 0x18a43be86650a86 0x3a5c6504ea591ee 0x1e1437988cd1d4a) (w 0x11841b2860b0f22 0x3a960728af09d2f 0x2e1c166829d1d2d 0x14c44e83a9189a)) (q (w 0x2e9c4558b59110e 0x7247514e97874a 0x3a5e74b88a69d47 0x18a4753c4df1bc9) (w 0x10142808ca09d53 0x1cf455e4eab8812 0x39bc1e98eab09be 0xffc6268e97094a))) (q (q (w 0xea41b28409080a 0x221c1d28ba71156 0x1cf6029889d16b2 0x6ec39a81f515ad) (w 0x229c5c382c90342 0x2d64443873d0bee 0x14c44e8a010426 0x1cf61d283a90756)) (q (w 0xb2408e81f50375 0x22745008213170e 0xeac1d2873d00a6 0x7dc0dd41f58752) (w 0x189430f85e50596 0x227450082130bee 0xea41d583a500a6 0x72462241f78e7a))))))) (q (q (q (q (q (q (w 0x15c032882f15af 0x38dc37e80eb0236 0x7dc45381f518ca 0xffc1388a010e7a) (w 0xeac1d48409080a 0x7d6029889d074a 0xd940fbc29f1d45 0x14c44e8e95074b)) (q (w 0x47239ec1f5108a 0x7aa057c11b015e 0x20bc0e48a1f0dd2 0x2806138805703fa) (w 0x221c0298b331139 0x36c05e86fd01d6 0x280408d811d015e 0x14c44e83ab06ca))) (q (q (w 0x229c31281f5108a 0x195239ec3a90e7a 0x1b0451d4a018bea 0x20bc0e482db0dde) (w 0x2d2c06d829f052a 0xea41b282710e7a 0x2114029889d0756 0x72450f43ab83ea)) (q (w 0x2d6659486648e7b 0xe9641783a51139 0x221c02f844b1c19 0x229c25284a31cde) (w 0xa54723882f074a 0x102420283ff0532 0xeac0fa884500a6 0x15d42bd8a0080a7)))) (q (q (q (w 0x22ec2758b2883eb 0x7240f543a58cca 0x280602f8ad68757 0xa64723882f04e2) (w 0x2b5e1ff8409080a 0x19c2626c4e70a15 0x2e1c1674e958bf6 0x6840d4884505ca)) (q (w 0x221c0e482710166 0x19c42ea85e50c06 0x14c74a88a7105e 0xb7a059c57b0aee) (w 0x3a5606d81c90706 0x7240d48aa703cd 0x20ba751c8451d2f 0x9c40d48cc9154e))) (q (q (w 0x1bfc6324aa7905e 0x33261ff84050812 0x229c6648aa71089 0x18a46f24ad795ae) (w 0x133426f86531156 0x10141ff857b1cde 0x14ba664c5750812 0xecc1a684d10b72)) (q (w 0xffc32e8cc9031a 0x17943128ad70812 0x22bc02985f70c3e 0x2c840fa4cc98166) (w 0x39ba0fac2191156 0x18a466484a51d4e 0x102420283ff03ea 0x7d656b80b3115e))))) (q (q (q (q (w 0x18343c886f31ca1 0x2b5c05988af0392 0x3a8c41781f5114e 0x2112059c82f04e2) (w 0x2ce0598aa705ca 0x8644558b21174d 0x2ce14a80b283eb 0x190a553c6010ce1)) (q (w 0x1b4462f4ad78c52 0x33267508a2a98bf 0x15dc3078e91114d 0x3796059889d0af2) (w 0x9c4728c05f1d3d 0xa5441782991c8e 0x1b141ff84050812 0x155a748cde50f22))) (q (q (w 0x19e44574cc99992 0x3a9e06f84809d3f 0x15ec4e68aa7115d 0x35437e4eab8aee) (w 0x23dc7554ead819a 0x221c6f28785119a 0x2cc44e805380a6 0x343426885289d57)) (q (w 0x12345a5834d0696 0x12840c68e37078a 0x181420483ff1022 0xb94059889d1d56) (w 0xfa2246ce91108a 0xf342468893196e 0x12366f2878f14ea 0x14a412c0db1049)))) (q (q (q (w 0x2cc44e848d07c2 0x123602f87c880a7 0x32de18a8a4b1641 0x118465b8ae70599) (w 0x180430288af110e 0xb9410c85d50bca 0x3aae5578786996f 0xb22757c0bd1bca)) (q (w 0x6847578113075a 0x144025882f03ce 0x15540e081f31456 0x24ac46b8cb70abe) (w 0x1e443c382e50d8a 0x15dc7488de5108a 0x227413885790432 0x2e72025c0530166))) (q (q (w 0x116c2dd405382d6 0x15e42bb81d68167 0x18144e68886996f 0x15dc05949cd915e) (w 0x84c14d80b38aea 0x3a460258de58432 0x184c3c8870913f9 0x3ac60b989b49d5f)) (q (w 0x9c4759ceaf115d 0x32dc4538e911126 0xf1265bc04b10b2 0x5f408a80d10196) (w 0x3ad619688aa9d23 0x15dc65b86011991 0x3a3a65bc2190af2 0x18343c38cc99256)))))) (q (q (q (q (q (w 0x22bc1b28aa69d6f 0x11c42e889e305b2 0x221c302855f0382 0x15e42bb857b1d6e) (w 0x24ac3c886f310b2 0x1584453860d0f0e 0x229a75cc04b196e 0x3aee65b85611ad2)) (q (w 0x224c4f18e2b115d 0x282429e844703be 0x21bc2b585d10b9a 0x221c75d805d00b6) (w 0xfbc1f48c4f1d1e 0x216414d8eb9079a 0x232449587910de6 0x18343c78a750f0e))) (q (q (w 0x84c65b8561114e 0x32de41782190096 0xa5c3e44eb98ac6 0x3acc4534ebb82f6) (w 0x15e42bb8eb903ae 0x12c42c889304e2 0x23dc55982d89d67 0x1e443c286f31d7b)) (q (w 0x1f92760c60f1d7f 0x21141648ec381a6 0xe7c50f831502f2 0x1e4438486f30732) (w 0xd940e081f10c1e 0x180433c8d950aae 0x3ae40eb88a71d66 0x15e42bb857b1126)))) (q (q (q (w 0x32dc025885904e2 0x35c06786fc9b2b 0xc5419682c90fca 0x19e445583650732) (w 0x15dc2bd86011406 0x754025885904e2 0x33e65b81ef03e2 0x3afc1cf815905bd)) (q (w 0x70406788af06e2 0x1c24025885904e2 0x2732067c7910de6 0x15dc06785570c02) (w 0x1e1447b88cd0af2 0x155c2ea8e48819f 0xc940e088ab0fca 0xe6450f8315064e))) (q (q (w 0x15e42ba85770af6 0x1c24025885904e2 0x180433c40d78de6 0x15ec1b28371115e) (w 0x35c42249cd8aee 0x365430780cf0f22 0x158c0258859139a 0x127c52d40cf996e)) (q (w 0x3a842aa81f11662 0x229c2fe85650aae 0x15e42028577019e 0x25da067cd95196e) (w 0x183c3c288cd11ee 0x17f445788a706e2 0x221c75c85570c02 0x15e42bb805507c2))))) (q (q (q (q (w 0x33c26a804b10b2 0xdbc75840d7879a 0x9c427c889312ef 0x27360258859019e) (w 0x22bc6cac3711d81 0x13540258859139a 0x15e42ab81c1019e 0x229a4e6c6050aee)) (q (w 0x155c0f889cd0c4a 0x32dc2bc85771d72 0x296c06784890c0a 0x156206bc40501ae) (w 0x229a0f8c5771d72 0x36c42fe88af1b2a 0x7c40e081f30aaa 0x12c42c85790aee))) (q (q (w 0x35c06784d5196e 0x35e1598478819f 0x25920f8c4c70cb1 0xddc42c41f386da) (w 0x19c445744898096 0x15dc2bd83650912 0x1f940f888aa8913 0xe6418a8325064e)) (q (w 0x1c2413885750912 0x12c42c860f0f22 0x273675d839e8913 0x183c3c8870904e2) (w 0x1224449804b10b2 0x12c5cd88588913 0x11f623e82de996f 0x15ec1c580e516a9)))) (q (q (q (w 0x12c10e82190aee 0x11844558cb7115e 0x1e1447b88450bf2 0x8bc29d4b558c16) (w 0x5bc3e44cb78456 0x9c41b789b5052e 0x1bf26cac04b10b2 0x3632750c0651c6e)) (q (w 0x36362bb857b0c06 0x15ec759c38b0ce1 0x12c10e82190aee 0x12944534eb98bf6) (w 0xa5c3704ebb9b2a 0x15d420283ff0aee 0xc5c19186d08dc3 0x1b8675d86e09d8b))) (q (q (w 0x80a49dc93b0731 0xd8275dc06b036e 0x3b1e16582cf01a6 0x365445386e115bd) (w 0x3a5c48288448dc3 0x20bc067889d04e2 0x27d444349058dc2 0x116c44981c90946)) (q (w 0x21642ba85770b76 0xa6c41780cf113a 0x241410c804b0426 0x2cd447c49058dc2) (w 0x72460489e293eb 0x1e144dd87910de6 0x1b846f2889295bf 0xcac4b24d958096)))))))))) (q (q (q (q (q (w 0x229c1388eae9bcb 0x36540258859120a 0x9c41b28bf2920b 0x2cba5f9c04b10b2) (w 0x1c2465c4b2f87a6 0x224c13889769b2b 0x84c370829b0166 0x3abe02588590432)) (q (w 0x1d445f9c70917e5 0x19bc26a86710a16 0x11142bb857b0bf6 0x229c2bb85750b76) (w 0x22bc05988931d5e 0x84c370829b120a 0x1e42059c04b0432 0x2cba370c61317e6))) (q (q (w 0x180c26a88870392 0x15dc2bd86710cea 0x1e1446689bb0dc2 0x227475c88a70c26) (w 0x5e476146e1819e 0x2fce1e98a5c920b 0x19d430184d5110e 0x22742bb857b0ce2)) (q (w 0x184c3c288cd019e 0x3abc1b289cc9d5f 0x9c430987910e12 0x1b84417804b10b2) (w 0x3abe06586fc939b 0x20bc4e68567114d 0x1f92370c0b30dc2 0x18ac32149cd865a)))) (q (q (q (w 0x3b0e0e482d89d73 0x1bcc4dd8c0905b1 0x363475b88869813 0x3aca370c6e11126) (w 0x15ec37088a70bf6 0x12c10e82190aee 0x3a5c17688448dc3 0x20bc067889d04e2)) (q (w 0x62c540811a9d67 0x15c3b486f3094a 0x7241b88c731726 0x22bc42c82711d66) (w 0xf4c14d882f0dc2 0x227410c804b0426 0x341c4494213819e 0x227442c83d30426))) (q (q (w 0x20bc37088af019e 0x1bfc75142138096 0x20bc067889d04e2 0x2cc2b38213110e) (w 0x3a8e0b3839e8427 0xb2a759cadf0c19 0x3b02764c5d50bca 0x35c416f4ec189aa)) (q (w 0x13540e48ebe9ae3 0xa5c250852d105e 0x5bc44987c90b72 0x1c241cf89fd02ce) (w 0x227405982710f22 0x1b844578371019e 0x229c309804b10b2 0xc9c5b045b98426))))) (q (q (q (w 0x2d862ba857b062a 0x3b2e24c8d290229 0xe6418a8b870599 0x216410988a704e2) (w 0x2d542dc88870096 0x12243c888450e12 0x229c05981fb0c1e 0x16e41098607110e)) (q (w 0x1b844578371019e 0x11f2059c04b10b2 0x1e4456f8ebf0de6 0x20bc30981c906e2) (w 0x33c44e80b303f7 0x12c42c8213114e 0x16e444386e1115e 0x33c0fd889c8167))) (q (w 0x12c42c8213114e 0x16e444386e1115e 0x9c40b7878283f7 0xa5c3e4804b10b2) (w 0x7ee10988a703f6 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,1769950938648330244),(7,1053962173398220933),(10,1053962173398220935),(12,1053962173398220947),(13,702641815212294172),(19,67),(25,1613989),(34,130868802688602808906743815),(36,999917878961578119),(37,15772164273),(41,572023677492002845),(57,47189743978924118719482548885188149265),(61,4746561748331088951190638287765637),(66,544759511306622050728527675525),(70,47522051017481406482645613344060481540),(77,1540300897388216399),(78,66800826099900788803485832),(87,972878685320405128),(88,1878068121400131637),(89,15772041393),(91,1121531563521925336),(92,136905574113496),(103,15772475569),(107,186921070796837),(147,214020291254243630300654520572190951057104303491694596),(153,8560118005452541927560),(159,1013430876934611104),(161,9076770979996205965462),(163,5172593863207279797479064707793044),(176,3468267136524231065622),(178,69825901371479),(199,1842008535035191302),(200,237503035449404),(201,136904768676024),(202,1139547611432943809),(203,66524815990822),(216,10773132750418941878276),(220,98967590600869),(221,94569275629700),(222,98967322140804),(223,98967590576260),(226,2150190453584585897409895756611588),(229,1148557009710989502),(232,10847144907794660253702),(235,1121527164670107874),(236,126455515504774),(248,1139540463197847709),(249,2150158270771006118245676999983148),(250,129205569757308),(251,544992183921844265),(253,15772033084),(261,1806001728584532012),(265,16712032433),(281,574459795457743817084587016324),(283,76471679362599595298521236),(285,5111771392894879038909064716451988),(295,1711563579859542061),(296,13209264929288661360678),(298,170427658133519),(300,869298094524932256),(302,126941269622481847775969294),(314,175926222905361),(318,32038895664264827462058000),(326,864795044384989340),(337,51177427936563469212387987540404125700),(346,148568824826192081376132628492),(352,103916265341093),(356,846777897163456660),(361,1720497661725851710),(385,129359563983575473029791770),(391,136904768757953),(392,11806208975237504303121),(411,117268165960611931365933084),(413,307041168527758110209454997532),(417,8633927506343123763357),(427,139102986346669),(429,9335106447525364908189),(431,9298023808193998979227),(436,1441220604597854240),(441,1441187618108071968),(446,1720444884831944763),(456,7969822195093433647237),(466,63473212974271282552515532387802103852),(469,1333122117772058632),(477,80273342496835),(480,7563957791726800871560),(481,1053947328648847525),(482,896305396087570564),(483,950348591616016516),(484,124804368744580),(485,1613956),(493,12027736550504854511622),(495,999917878962151559),(497,391848905736101908),(498,126457663250566),(501,43985162895368),(507,15053020595190753755202),(509,923326993851793540),(512,932334193106534532),(515,986377388634980484),(517,119860593524899),(579,176476985540616),(582,129202280275977),(586,999917878962077846),(589,101712879157288),(597,15385134048311459332122),(601,1148553159809392795),(603,136905573982377),(604,170430141308981),(615,138553499295900),(617,66526963810384),(620,122408425186410819356295234),(641,1121499673456427156),(648,4686035998008270258208),(654,74357239909522245437104278),(666,1884387),(675,1612349146651181143),(679,131407277514886),(680,292760366608547862),(681,169878909001766),(684,1071984270166769830),(686,631425893670486598186979205282),(705,1639378441399271468),(709,138554371571884),(713,1648378493358686254),(714,1648386740299874350),(724,1144045712428351662),(732,15772344497),(745,9076798003793396162695),(753,7969862727490079981701),(784,75264709168100248393285801),(785,1121531562716569781),(786,136904768684216),(798,74357940935341590908985522),(800,869299194305118365),(812,139104060407996),(814,1098984424098644125),(826,140203706269886),(827,11275640973),(829,1751936540138848260),(830,1121531005711491109),(831,1751958533056086060),(832,1787965337157812228),(833,227053312294950),(834,1823994134176776196),(835,1842008532686258180),(836,7748447747163028619411),(837,229256563998828),(838,25568894996),(839,463922444504449046),(840,68723033915421),(841,3547445),(842,563017027657572372),(843,1769972931565568044),(845,9924825742699498405954),(846,19949194611137382822494212),(847,10219973647878851231810),(848,1148557009912447198),(849,2334740),(850,3514653),(851,3547421),(852,3383583),(853,3514655),(854,3547423),(856,1319590975911280644),(857,3350821),(859,3252519),(860,252559716987521837668862312452),(863,3449129),(864,3481897),(866,3547433),(867,128452426897000134244352014),(868,126035017979635242799349786),(869,1783483730447679532),(870,14352044320389790793794),(871,1819512527466643500),(872,1842030525603495980),(873,14499618272979467206722),(874,14942340130748496445506),(875,1176501089039917271056484411686916),(879,68726725165116),(880,17114685617),(883,71951726636971100703145130395785527300),(884,2548009),(886,572024229797994543),(889,3547447),(890,1878068121400131634),(891,3350845),(894,129202415255684),(895,16711868597),(900,3547457),(901,80273342496875),(906,3449161),(907,3481929),(908,235850613440520),(910,756685010740740136),(911,864771401797632064),(912,14610298737421724516418),(913,1134987379439861884),(914,1143994578694602878),(915,12433582936723997425730),(917,56630687637524),(918,130857723297873),(920,562995036955156509),(922,56630687596566),(924,4686035998007800414273),(926,1396172513494868009),(928,963850593599782998),(929,1035908187637710950),(934,2891897),(935,1008886589873487968),(938,3416172),(939,3449189),(940,3121529),(943,2941225),(945,3449191),(946,3481959),(955,810728206269186100),(957,657604719426961424),(958,1860053722890649650),(959,9335178535359395365021),(960,572024229395562561),(961,544971293066657824),(964,68727665008700),(965,391848905266298909),(969,1603450796161540132),(970,229252201357353),(972,1333094629511577608),(973,68724980097053),(978,3137845),(979,1134992872366907445),(986,1139538264174731440),(987,69825901289513),(991,1396185707835703318),(992,94569275629705),(1005,73751264213560905136504969),(1014,1333140808999944228),(1016,66524614664230),(1018,9335065929974206136480),(1020,81921736933429),(1021,1117012568181407864),(1023,170430141308978),(1024,123709958062225),(1026,139101979811997),(1028,544968543817842724),(1030,9261373532570748764310),(1033,193520556310545),(1035,869295894964731965),(1037,1148557009912430780),(1042,238054401359922),(1053,69827377684533),(1063,1400689310483333182),(1073,77078282130749907755303060),(1075,544968543817842708),(1076,1121531562716307637),(1077,66524480446484),(1078,136355080093737),(1080,544971293200973856),(1081,572023677492101152),(1083,1116972980930379896),(1085,572023677492043805),(1087,1035926876180766772),(1115,175926223011869),(1116,1540287703718486098),(1117,1720444885033271358),(1118,210015244755038),(1119,188022797295638),(1120,2785403),(1121,208930027315308),(1122,9408893426020367302818),(1123,1720444882952806462),(1124,3416421),(1125,9408812373322977894598),(1126,3383639),(1127,2810185),(1128,463922444504473622),(1129,3383607),(1130,210015244755041),(1131,3416445),(1132,4612235510914549776416),(1133,4612235516962065334304),(1134,4612235510914549915680),(1135,140203706269907),(1136,11806353092076257116189),(1137,66498963579883003948712076),(1138,1589840493758890006),(1139,6789163015433138372753),(1140,9150202127933975830577),(1141,1540282755446104086),(1142,170428463489046),(1143,170430141284405),(1144,1148557009912430812),(1145,22817726484),(1146,9408839395470833500310),(1147,3383679),(1148,609136020754362200886062203014),(1149,69827377405981),(1150,22951944262),(1151,1040471),(1152,71334740735372763992096820),(1153,134702322122872),(1154,8670784948096169680929),(1155,1139546511787262172),(1156,101716972797992),(1157,196819964190790),(1158,3137657),(1159,1148557009576755388),(1160,2810197),(1161,36875853429412795251048468),(1162,3121473),(1163,1148557007965921461),(1164,1121523865060114472),(1165,311994441502525245713119985710),(1166,3579091736498884837398),(1167,4686035998008270110752),(1168,23019012116),(1169,101712879058984),(1170,3121461),(1171,2548021),(1172,23891435556),(1173,3416405),(1174,2892117),(1175,1544788004810915872),(1176,3579091736498885148704),(1177,1139548161053663293),(1178,3514721),(1179,3579091724402914983968),(1180,1445708813008764960),(1181,1391648023146627120),(1182,1873550777608962080),(1183,1139547611432943800),(1184,37783433237839305190555668),(1185,115465033918161135642271766),(1186,9335106449725394895010),(1187,1535780805556174880),(1188,436900846270414868),(1189,1148557009576886460),(1190,1720444884831944769),(1191,3137857),(1192,292766964483596310),(1193,160950945671151468505186172948),(1194,9113790554088039424148),(1195,8633945523490613698722),(1196,114907488952417),(1197,169328347742228),(1198,136905774579798),(1199,136905640345652),(1200,139104060145843),(1201,101709120962600),(1202,262470492037476332793191841836),(1203,1148549309102653602),(1204,1121530462735098040),(1205,139104663568436),(1206,869299194305118377),(1207,9076901584935490994326),(1208,3088693),(1209,631425893670486598187381924002),(1210,66524010545172),(1211,66526963572784),(1212,2398355985747843219478),(1213,1148547662855143593),(1214,139102919237789),(1215,1441256888481480736),(1216,963872030854643752),(1217,972883634532098184),(1218,3416373),(1219,139102986592444),(1220,139102986543292),(1221,139101979771037),(1222,369328158350278676),(1223,1535756613347213332),(1224,369324309858254868),(1225,22885007458),(1226,1711436585125773332),(1227,53881572982804),(1228,53331682918420),(1229,1724914395571945504),(1230,22817431572),(1231,1909594965038891037),(1232,3514709),(1233,1148554810553598136),(1234,1121531562716209321),(1235,810736450055700532),(1236,963858837386477632),(1237,8560158546095726952584),(1238,88521222914112),(1239,1044936279962443912),(1240,3088705),(1241,2629753),(1242,544971293200875552),(1243,8120844308),(1244,9187347846801680384148),(1245,3383655),(1246,2941285),(1247,1720444883154198590),(1248,9335052421375286984858),(1249,9335065933273479381197),(1250,1148554810553467064),(1251,1139548159779184797),(1252,139104060407987),(1253,2793593),(1254,1058431682728173629),(1255,170430141308966),(1256,1071984266475577509),(1257,1139516820946288797),(1258,4611978786491584528416),(1259,170428664791078),(1260,69827377963068),(1261,169882936098876),(1262,9408911464059450671280),(1263,4686035980413802266662),(1264,175926223011888),(1265,1396185707835703334),(1266,4685765761686709780512),(1267,4686035980413936566304),(1268,7969822190145429897349),(1269,10957658747848140128288),(1270,170432825540630),(1271,193520556818497),(1272,274854729019115366590001463342),(1273,1333156202632519718),(1274,74357424408491479600349390),(1275,3449175),(1276,3137879),(1277,1121530463204991192),(1278,1441221706257014832),(1279,436900846270414856),(1280,544992182982221841),(1281,1148557009711120606),(1282,572008833883791398),(1283,3468379744108309430294),(1284,32039596730626465721270276),(1285,208923115102330),(1286,71637414930176079903924360),(1287,9335106447525834768546),(1288,1720444885033271361),(1289,210565000568892),(1290,169328817643556),(1291,1878069772278399036),(1292,9335164993771436155048),(1293,12618144956902162448454),(1294,2793801),(1295,170428463489062),(1296,195719646847017),(1297,1589840495638200382),(1298,9408979023552426016954),(1299,69827377963105),(1300,209465488941153),(1301,95668787273862),(1302,109413085282471),(1303,69827377766480),(1304,228704928907296),(1305,3514711),(1306,2810167),(1307,1148555358362910895),(1308,1720513054888411198),(1309,1333094629981364262),(1310,1720497661725876289),(1311,1396185707835727910),(1312,76473634987712128990462130),(1313,186922480082973),(1314,130857454403693),(1315,572025876515127325),(1316,2547794),(1317,208915733127228),(1318,572025878662758438),(1319,195720317935657),(1320,195728974979113),(1321,140204444541150),(1322,3121234),(1323,68727664689212),(1324,2785331),(1325,117661570228358),(1326,188022797295686),(1327,4612235510912603635741),(1328,1148557009912266936),(1329,19647332235247982129446932),(1330,8781695134059420057773),(1331,130857454665901),(1332,136905573982401),(1333,1400671166997774358),(1334,9298230998519359602892),(1335,101716705206406),(1336,1148555905367113890),(1337,8781695131860396802182),(1338,3514697),(1339,572025878662783014),(1340,3121172),(1341,1711554783766609940),(1342,9298230998519359340716),(1343,193522570108960),(1344,170434436251686),(1345,74357940935341591244529842),(1346,20737441828),(1347,2785429),(1348,810727104274112564),(1349,8634116660276118233255),(1350,53331682918408),(1351,68723503702036),(1352,13209264933140576059430),(1353,68723503685652),(1354,1711554783767003156),(1355,1441205211435089980),(1356,8633945525140149616802),(1357,27985420348),(1358,53331683229728),(1359,105565935485101),(1360,2924873),(1361,1071986469257322701),(1362,28790358086),(1363,1148555359906750654),(1364,9002839869819446468756),(1365,45084674523144),(1366,1860056471401144342),(1367,3416084),(1368,1121530463204991160),(1369,1720444882952634419),(1370,27985068052),(1371,3210102802481169088534),(1372,66524816048157),(1373,1148557009711120574),(1374,1540300898059345990),(1375,1148554809747972277),(1376,170427859386390),(1377,1540278906014556182),(1378,572025876515356704),(1379,9076770979996205498463),(1380,9076770979996205047831),(1381,208915598377011),(1382,1878069768117198877),(1383,9371909852130196578344),(1384,1927609364018274324),(1385,170434436153382),(1386,7674566190327676371077),(1387,208915733127276),(1388,9076870067985173766183),(1389,936841641964216462),(1390,391858252256002086),(1391,13909417045359224954921),(1392,1950092726867640342),(1393,180329101525062),(1394,170428664815654),(1395,22818234450),(1396,19647332235247982129479712),(1397,572025878662783005),(1398,193520556818509),(1399,810733703222796349),(1400,31133049957879183223078934),(1401,1121531562716496053),(1402,8523849815),(1403,1720444884831887425),(1404,68727664451613),(1405,4685864852974482112550),(1406,130857454641328),(1407,579414276066945884368210755729),(1408,631420149317281386353048944785),(1409,9002857887516893552808),(1410,77077654945955001257967776),(1411,869299194036486289),(1412,262466865186185465618499870747),(1413,1616862093402554430),(1414,136905574113464),(1415,5503582216),(1416,1121520016703291573),(1417,3121509),(1418,74357239914028594649227462),(1419,9076811514592278274246),(1420,195735887052820),(1421,76473782561643824523026564),(1422,1144050652847792215),(1423,51682885156884),(1424,869298644079460476),(1425,8633945525139679756445),(1426,869295895300382880),(1427,572025877656207380),(1428,314470321470415540720478142508),(1429,4612235511461017100317),(1430,13135221294553368010900),(1431,13209409044479757443110),(1432,136904701575352),(1433,56630687481876),(1434,9076798002144061571207),(1435,1013431976714764495),(1436,9076798003793396162710),(1437,1148541614803321039),(1438,1013428677844263072),(1439,1013428677172789405),(1440,8302021240249377882269),(1441,1144052858179518559),(1442,563017027993051177),(1443,369328158350393364),(1444,3481957),(1445,972878685320429701),(1446,846777897163456669),(1447,136904701649080),(1448,7121298997547902492832),(1449,572008835561537558),(1451,544992186069606422),(1452,63473212966837899439544735333379162156),(1453,210562785665046),(1454,572025880273731646),(1455,846777897163235461),(1456,1099007506057240629),(1457,9076843046387410083975),(1458,9408911461310067622054),(1459,140204511650014),(1460,8781690634858913120422),(1461,9408965512751396298927),(1462,140204444541112),(1463,1067447680156934276),(1464,9408911461862038323366),(1465,8302021240249378193558),(1466,8707800057628622971040),(1467,9408852906269715513494),(1468,180325276000273),(1469,3800421137435886665750),(1470,9298023808193663434908),(1471,1148555360442638399),(1472,6308945942),(1473,130855843790957),(1474,196819964190758),(1476,9408852906269715611798),(1477,14362534021),(1478,140204444541154),(1479,8301827554674377588872),(1480,196819494158374),(1481,196819494297638),(1482,77078097870502242115002530),(1483,1135011022027219100),(1484,1720444885033402430),(1485,1720444885033214017),(1486,572023677492002848),(1487,9408947485158747242658),(1488,4686035992508765700128),(1489,68727597441053),(1490,7047444454062500708488),(1491,139103993036981),(1492,626468389160121849206078193824),(1493,544750443588306271554210341012),(1494,23892107362),(1495,1603468396938592437),(1496,229260792365237),(1497,9076766473646993752159),(1498,229252201357332),(1499,1860109247489654854),(1500,9335043396581497151656),(1501,9261373529272213880982),(1502,196819964190761),(1503,193520556793888),(1504,7261949466172414692292751384043602),(1505,1040432680737775752),(1506,572010485097414688),(1507,170428463235091),(1508,1121531563521540265),(1509,1585336894333083680),(1510,1148557008100319422),(1511,4685909895567288565780),(1512,77078171589914098054824056),(1513,1139544860908814523),(1514,1612345298024710185),(1515,1720444884026662974),(1516,210015244632161),(1517,981897982156210240),(1518,62870636594536924620849285),(1519,170432557203494),(1520,1144034165945630846),(1521,9187514495383337353363),(1522,139104932782273),(1523,869298093987987519),(1524,25502392427),(1525,208915598417979),(1526,208915598368797),(1527,9408965508355497582782),(1528,1720444884831576111),(1529,188023401332823),(1530,1720444882952527919),(1531,1531394301769334804),(1532,37480722203628425615786028),(1533,37480722203630075017445425),(1534,37480722203628425615786033),(1535,1720545490481061935),(1536,1639378441399271473),(1537,1148557009711063262),(1538,23891632164),(1539,1139542110049312935),(1540,15976740411108122673190),(1541,170427591024662),(1542,1396143375564267558),(1543,188573157089318),(1544,208915598286893),(1545,27985420365),(1546,1612345298024325127),(1547,196819493986351),(1548,9408974506756511072358),(1549,2924665),(1550,66527702081572),(1551,108211847827261846859669536),(1552,869298644079050780),(1553,170428396429350),(1554,1639378441399312433),(1555,170437120507942),(1556,1148545463832150192),(1557,23891640423),(1558,195720317837317),(1559,1148557009039663285),(1560,9335043396581295685780),(1561,37480722140567033904218156),(1562,210015244607582),(1563,1720444882952659003),(1564,140203236507838),(1565,196819493773319),(1566,10920657160112907026437),(1567,11806488233050628382752),(1568,1148555359436914878),(1569,572025880273756222),(1570,544961945942671368),(1571,2695289),(1572,4462669911486872404462748424183956),(1573,972895727079120967),(1574,193522570109008),(1575,27985059917),(1576,972895723387936791),(1577,1144020420103487504),(1578,2916459),(1579,1148557009711014095),(1580,1148557009576493229),(1581,77078356106882335416688802),(1582,1711554783766782029),(1583,33551602663459632861003820),(1584,127557308907629),(1585,14905446628855839596585),(1586,981902380337037398),(1587,38387896201692564689485856),(1588,19647332181198188725927944),(1589,9408947493957323702462),(1590,2785371),(1591,9335169515514481582200),(1592,77078097852481246535712930),(1593,463909247747694600),(1594,22013337608),(1595,56627600588808),(1596,1616814808764809224),(1597,196819494232105),(1598,999917878961037335),(1599,42041825443645932683549921937397874850),(1600,113261375807631),(1601,3416146),(1602,21542969404),(1603,1144052852139499615),(1604,3416301),(1605,76473782516606729610182818),(1606,572025878662840352),(1607,1148556459015676111),(1608,2941239),(1609,197366498344998),(1610,9335043392731864080532),(1611,1540300897388216390),(1612,1720506457818644542),(1613,3416171),(1614,1878141249326620860),(1615,1053948428160475298),(1616,135255702618238),(1617,1098981675520925859),(1618,1035907085978312785),(1619,9261364504478491115668),(1620,631423777755100336306609701014),(1621,9076798001593969721415),(1622,9076798001593969074199),(1623,609136625549340423124380074134),(1624,229260523905149),(1625,7121271974300132548756),(1626,869298094524858513),(1627,195719646912557),(1628,175928370536496),(1629,1121531563521933527),(1630,1715907196182986784),(1631,74357498236005667501834374),(1632,40878142403238244656329589621535522848),(1633,2891796),(1634,31132238211055851418157064),(1635,23690100756),(1636,3416151),(1637,176478126587936),(1638,93699942347398218380722214),(1639,69823657410009289765077124),(1640,1720444885033402462),(1641,8634089656273023074441),(1642,66498484090639526938181777),(1643,1148555360443285679),(1644,1148554810553598168),(1645,631424986976139917557063172270),(1646,1585447395251576864),(1647,15089670863666976956420),(1648,66526963810336),(1649,66526963695648),(1650,13209309965286008807456),(1651,195721459155021),(1652,193520556695584),(1653,3514450),(1654,2924626),(1655,1396172513696170031),(1656,1396172512689307655),(1657,1612345298024800335),(1658,110629920931005528656953382),(1659,1765480330611507246),(1660,7646782894827269818128716224020533),(1661,9408902454111483855017),(1662,1148538315999994054),(1663,10773389459995748507652),(1664,3407993),(1665,1139547611432681641),(1666,68727597588540),(1667,38387195238940657773453353),(1668,14020088513050138124341),(1669,131407076188294),(1670,14966907031),(1671,119859250946199),(1672,136905573982392),(1673,1585320401456857105),(1674,1585320401457127453),(1675,9002857884217955917981),(1676,136905574121687),(1677,534845714200571110942695407760),(1678,1860056473481699393),(1679,101167217483897),(1680,604180027954741832651686281364),(1681,28790374420),(1682,9408893446911222489250),(1683,1441256895997812796),(1684,126457663250569),(1685,609136020865042665328319053961),(1686,66524010586132),(1687,756683908745666600),(1688,5172640920948995331881740969377954),(1689,139102986404013),(1690,7969822190145429971077),(1691,6896831385947452357028633402220565),(1692,27985199140),(1693,22952001623),(1694,972878685320413319),(1695,73751264213560905136504964),(1696,103912372674681),(1697,6308945940),(1698,423386197285642262),(1699,9408965512754550874334),(1700,56631157776466),(1701,3375225),(1702,609136625549358436973200851078),(1703,83722024154955344087973954),(1704,195719982391337),(1705,130857722839121),(1706,1540287703718486038),(1707,4686022487209387999264),(1708,37480722203628425615786021),(1709,1148557009912316094),(1710,56630352052244),(1711,10478448724796764299284),(1712,59380205240340),(1713,14020966716623856967712),(1714,572025880273862718),(1715,1013430876934627488),(1716,991314),(1717,869298094323605664),(1718,1139547611433066680),(1719,3088695),(1720,66524614541334),(1721,66524614639638),(1722,66524614664214),(1723,12987079838376353341469),(1724,169328817643540),(1725,96716463925156081215733777),(1726,1121520017173348545),(1727,1013431976714764481),(1728,1013431976714764445),(1729,369328158350393373),(1730,140202632265903),(1731,1387177408263856148),(1732,436896998113910806),(1733,53332153090077),(1734,140203504967895),(1735,11806479192865823432736),(1736,12618969113984703447062),(1737,1139547610493419735),(1738,238050777505840),(1739,140202833731774),(1740,421967749342159461738097653846165642330116),(1741,1121531562716496083),(1742,67628085788694),(1743,1387144422915194909),(1744,8302007716804031594644),(1745,1013430876397371487),(1746,1139540462862344349),(1747,1139516820946231453),(1748,1148552610657870031),(1749,188570405322774),(1750,534848433545741432216198643844),(1751,8818611126460476784800),(1752,9408911461862038323398),(1753,1121520015226618004),(1754,7674714826158011170952),(1755,66526292459573),(1756,1130525566757953671),(1757,108211996414527101540687913),(1758,69827377963102),(1759,122604070346873),(1760,1139516820744904864),(1761,118209647952019),(1762,9408852908468806017232),(1763,70124818809619494066225312),(1764,1071986467646464175),(1765,1013428677844263047),(1766,1139534415481462938),(1767,972865490509791241),(1768,1148545463832068262),(1769,1441221704109490224),(1770,314468809833471633322033012780),(1771,8560118008751278293128),(1772,1008928926910300366),(1773,626473226745193404664540151970),(1774,136903694680233),(1775,6789194545579406041221),(1776,1337638912679886886),(1777,1711437685778194461),(1778,20771337592410081520240230993746149422),(1779,1711436586065240109),(1780,193520556818449),(1781,74961665921323516776595604),(1782,1878069767647412269),(1783,188022998622230),(1784,8783169755489636316294748169338889),(1785,170980367065110),(1786,51682885484597),(1787,13209201878894146560036),(1788,53332152950806),(1789,136904701386933),(1790,196819494019113),(1791,1148554810553540792),(1792,1387137825643855877),(1793,1441221704109490208),(1794,1148557009576632508),(1795,1013406682913554568),(1796,9076901597031260020902),(1797,1148557008301646014),(1798,5839126536),(1799,626473226745202335988230422548),(1800,4685936913318104416294),(1801,9002961468658854166676),(1802,1396172512689463318),(1803,1013416031782633648),(1804,1148557009174192318),(1805,140204712976574),(1806,14093884498193632993367),(1807,9335065932722111774748),(1808,1139547607808778304),(1809,6912925737),(1810,1860038328989302806),(1811,441381903896182804),(1812,196819964190807),(1813,140202833797265),(1814,1144032512986611838),(1815,98966516703367),(1816,1540287703248683030),(1817,9408839397120100843670),(1818,170430141087763),(1819,7969961814929628725395),(1820,66526963277841),(1821,72240106916522971331068040),(1822,7121271967703197057160),(1823,139652338819167),(1824,69827377766417),(1825,85771571437601),(1826,1639505985754783820),(1827,981897982155816976),(1828,76473782561670216627486877),(1829,9408852905719624155286),(1830,1013431975707672733),(1831,1711436586065338413),(1832,1333094629981364241),(1833,14093884495994609451030),(1834,2576128491667288936085707345477676),(1835,8120827974),(1836,8634089656273022886021),(1837,3088492),(1838,1116979029250982008),(1839,262463237744553761983627837444),(1840,274853519207743932435632537604),(1841,69825498456124),(1842,963862685005815845),(1843,1134986279256858705),(1844,262470492037476332792856092678),(1845,9335174032859279843512),(1846,136905774579814),(1847,1008926177124515936),(1848,262470492037476332790507159556),(1849,3137623),(1850,122113314174702019414401056),(1851,180326417227855),(1852,1697917539570728982),(1853,1387137825644027924),(1854,56628405936148),(1855,8560118009301034123397),(1856,1013430876867526849),(1857,589330189420618157237992784041),(1858,8191327264454791561351),(1859,549710667369995814319500083332),(1860,19949194611138482535448580),(1861,119687567288493311217205314),(1862,67103426737415239834312830),(1863,2785367),(1864,534850247008262334054359171206),(1865,16712032487),(1866,1396198906136420393),(1867,56628405993513),(1868,9076870067985174806567),(1869,117661570228361),(1870,169334790332452),(1871,75566940595984507348697214),(1872,4766901111941665855256255754477700),(1873,1441240395807178800),(1874,3800421137436423733286),(1875,1540282755446358035),(1876,69827377766487),(1877,3088404),(1878,129204764188806),(1879,1058432234095165572),(1880,544988885588361264),(1881,4686017986906684923945),(1882,1135036303076204573),(1883,991319),(1884,208915598770267),(1885,8560118012049813192837),(1886,15238406790593871593510),(1887,1697926884815781926),(1888,1004372544012664870),(1889,1396172513494843433),(1890,15089914069593136472110),(1891,5111771392894694571468327621066916),(1892,1112492474403037348),(1893,4990042280206309504228330138943636)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2753348,get4 s2753348 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2753348 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc6c6738e551421 0xc5465b86551156 0x14cc714859103f6 0x21bc2ba856b0af6) (w 0x16e444380cf113a 0x1e1c46480b30bba 0x184c3c288f71376 0x12c42c8213114e)) (q (w 0x2cba025c6e1115e 0x1912059c8cd1376 0x15dc2de40cf8c52 0x398a0fdc04b0aea) (w 0x26844794213864e 0x2af4457447d8dca 0x1ca446689bb1782 0x221c1e9846108e2))) (q (q (w 0x1226299857b14d2 0x22722dcc34b0fc9 0x1b9a244ce930912 0x1d743a980c71376) (w 0x20bc6a881a91cfa 0x7ec437856b0ace 0x3a4c303c89d0a66 0x122624485f7108a)) (q (w 0x7ec2b38e23105d 0x25a44438e93113a 0x31da370c4891126 0x6a43e486e780be) (w 0x159c2e0882f08b6 0x7ec02585750aee 0x17dc4228e93113a 0x122624488930dc2)))) (q (q (q (w 0x6243888ae30235 0x72446880b301b6 0xf4c417844508ba 0xffc2bb85670b82) (w 0x18540258575080a 0x141c2fe889d03f6 0x22bc2ff888709be 0x1d9a30ac4890bf6)) (q (w 0x1f242a5805f0e32 0x20bc222845b0392 0x15dc2b385c107a6 0x14cc0fd804b0aea) (w 0x227444386151126 0x122624485fd0bfe 0x1d8c45c85cd0a8d 0x137c70e87ab13ee))) (q (q (w 0x14e455083e88c2b 0x7ec2b3882e8dc3 0x17ec280866e8e33 0x102420285770af6) (w 0x341c45748d18a0e 0x1c64244885911a2 0x158444e888707a6 0x9e463948d183f6)) (q (w 0x224c22d87c900be 0x216444383d311a2 0x158444e87190912 0x15d42bb85c103f6) (w 0x181c42244898096 0x7ec24485610dfe 0x181e27388ae8913 0x15d42bd84c70ca5))))) (q (q (q (q (w 0x234652a86428e33 0x2a8638483150731 0xada55ec2f30911 0xa7c39e8ae3924e) (w 0x21140d48b61165f 0x227455e885905da 0x18642b38561105e 0x185c457867106ca)) (q (w 0x15dc2bd81fb0912 0x2d560d482b6957b 0xf925c3c3711989 0x6a45714bc1809e) (w 0x158444e873d15c7 0x2af41b882f5105e 0x21640fd861916c2 0xbb4422829f05e6))) (q (q (w 0x311c1f841fb8912 0x14f467f853887e3 0x2af615082b68913 0x198a5b0c2a505b1) (w 0x318a331c4e30b1e 0x9dc0f64c478d0a 0x1c9c2264cff834a 0x1c9e0d5853c889b)) (q (w 0x3922683c4490a29 0x15d42bd85f906b2 0x1b2c0e386809c93 0x1a02749c2dd1cab) (w 0x72444e4ecd88d2 0x3b4618a86589d9f 0xe6a769c6970d69 0x3b4c0e84ed586ca)))) (q (q (q (w 0xdd41b586ce9da7 0x1f240ba839a9daf 0x17045d3845b062a 0x15dc30987910e12) (w 0x7ec453804b0aea 0x21641bb8e490fca 0x21625d3c1f51156 0x2e9c30687851a3a)) (q (w 0xfba68ec1fb114e 0x3b6608a8e4980ae 0x227476dcccf01aa 0x1e3c53a881115be) (w 0x284426a8495079a 0x347444384a110b2 0x229c306878511ee 0x3a82408cba703f6))) (q (q (w 0x20bc174811b1696 0x347444384a11022 0x3a540e38e609023 0x95c16d82a710de) (w 0x741b880db05be 0x398607580e90dfa 0x398441782e90721 0x3ac0748ead0dfa)) (q (w 0x10bc3c886f31022 0x21641b886651422 0x18343c288f70c52 0x12840fd88a7174e) (w 0x380a1c8cd1d110e 0xe440b38181139a 0x18343c8870910b2 0xe460fd88a7174e)))))) (q (q (q (q (q (w 0x1bf2408c4d51179 0x273608d8b4b0092 0x634172838d076d 0x12c10e82190722) (w 0x9e472843918cbe 0x170422d87c9174f 0x347602585750aee 0x151c5c9854519f1)) (q (w 0x118444e85330136 0x34742de882f0ac6 0x21bc2ba856b0aee 0x23343c886c50096) (w 0x211430687851376 0x21640fd88a70722 0x2e9c417409b9126 0x3b2c18a87f8974f))) (q (q (w 0x158c32c85d50bb6 0x2e9c0c084c70e32 0x116c3e48d9f0fca 0xb6c06d85bd0b82) (w 0x221c250829f06e2 0x10142bb88ab0136 0x1b14379804b0aea 0x216430687910d26)) (q (w 0x229c4498391108a 0xc9c525409b83f6 0x1e1c46b809b0e33 0xe4442288590c1a) (w 0x26e0fd88a71126 0x229a3fcc4c71b49 0x211414f81fb10ce 0xe341da48678722)))) (q (q (q (w 0x1f940628867062a 0x15d410e82190ff2 0xe44422865f0096 0x2ffc0f64867831a) (w 0x45434280570d9e 0x2f415980c1018e 0x1b14379886f0ad6 0x18343c288f70f22)) (q (w 0x22aa5d3c1fb114e 0xe4442288671076 0x33e606d89ec9077 0x2e9c08a81c70fd9) (w 0x1e4436280bd0566 0x256c0fd88a70c1a 0x33e425086930352 0x18343c886f3053e))) (q (q (w 0x7ec4538391108a 0x45c06589cc8fdb 0x1f943f6882f05de 0x191c198831f0666) (w 0x221c250881119f2 0x235c47b829f1076 0x1e443c387850de6 0x219c45586290c1a)) (q (w 0xe44422809b031a 0x26e0fd88a71126 0x15dc02b8d5307e5 0x229a1c8c04b0aea) (w 0x221a3f6c1fb1d6e 0x26c45787ed1b1a 0x112c3e4409b9126 0x20ee2e385489023))))) (q (q (q (q (w 0x138407288eb0ffd 0x7fc2b181d890cf 0x23344334893840e 0x77450f48678de6) (w 0x96c2a4495b8732 0x5cc04d49cd84a6 0x5cc4384ba790e2 0x229c1b78ba699f3)) (q (w 0xeba5d3c85903f6 0x12c0b381770b72 0x144a2dcc2e50136 0x15dc2dc8d1d9aa6) (w 0x16e604d804b0aea 0x1f946a9c16d0a1d 0x1f240c483af0696 0x184c3c789350b72))) (q (q (w 0x26c0fd88a70096 0x3a4a6c6c2e50b73 0x3041bc837f02ae 0x1bcc14f886f0ad6) (w 0x7ec453860b0f22 0x1702728c845105e 0x111402585750aee 0x24d404d8e510a26)) (q (w 0x7ec453860b0f1e 0x69c0d183651b1a 0x18343c88693056e 0x3634422829f10d6) (w 0x2e9c1b281fb114e 0xd942dc4e51905e 0x16e65d38e5105de 0x37a60368de90f91)))) (q (q (q (w 0x26c0b38e618226 0x6244734e93817a 0x3a4c289844b0f92 0x144e05e82ef0136) (w 0x1bf40e0806b03fd 0x36c07580e905ba 0xadc0d085130096 0x1e3c3798693126a)) (q (w 0xa7c435860d0f22 0x394417787ed110e 0x229c2dc8845174e 0x36345d3451383f6) (w 0x181463a855e8b73 0x15dc0e081c9113a 0x239e3f688870af2 0xb642e5864703e9))) (q (q (w 0x1e1c46b87910de6 0x62475681129b1b 0x18142af87c907c2 0x239c44e805700be) (w 0x15dc6c681c10392 0x29d417285130af2 0x7ec45386130f1e 0x1f263f68887174e)) (q (w 0x1a1432285810d9d 0x70c0e381f5003a 0xb7c37e82a5054e 0x1bcc46b82db1b3a) (w 0x1e1c06d80eb01d2 0x15ac30987c90f22 0x144c3f6888710de 0x20bc0fd8ba7114e))))))) (q (q (q (q (q (q (w 0x26c0b3850e8f93 0xe4454381129b1b 0x19ba728cd8d05ca 0x180c035811d0916) (w 0x3a41c68ead0dfa 0x24d46c68e5101d6 0x1e1c3c7892b14ea 0xb942dc87c90c16)) (q (w 0x87410c85770af6 0x1fb444381fb114e 0x1a4c5aa448b974e 0xa7c2dcc60d0f22) (w 0x20bc0fd88a70f93 0x7fa728c48b108a 0x7046f4c1a11bd2 0x24d414f8a1f056e))) (q (q (w 0x1e443c786f30d26 0x2114289809b0096 0x2e9c72882ef0916 0x122e0fd88a70c16) (w 0x144e0e081a103fd 0x26c0b9850f0135 0x229c309878f126a 0x7a25d3c85903f6)) (q (w 0x347c0fa4e5191ce 0x7d60fd88a705ca 0x12c5f34e93974e 0x24d46c6848b062a) (w 0x7ec453860b0f1e 0xf3469b4be7974e 0x77c302855f12ea 0x1cf40e088e7113a)))) (q (q (q (w 0x15ac2bb8be7143e 0x1fb4443886f0af2 0x1e1c49587910de6 0x26c305878f14ea) (w 0x3a4c42281fb114e 0x14cc6f881e897cf 0x2f9c4174d378352 0x2f46f4897497cf)) (q (w 0x26c0fd88a70096 0xd9450f81c11cc2 0xbbc0258d8d075e 0x1e3c37989350136) (w 0x122c18a860b0f22 0x7ec4538e93108a 0xeba6f4cba717ce 0x24d416d83651b1a))) (q (q (w 0x182c3c8878f0de6 0xbbc24583150096 0x229c06d8ba717ce 0x21146f4829f03f6) (w 0x196c75a43af9d26 0xb143f284cd10e2 0x15ec06989050586 0x141c2ba840907fe)) (q (w 0xb0e04d81fb114e 0xaac2f986030c0d 0x26c2bc857b08da 0xb161d787ed110e) (w 0xb6401f8e8908f1 0x122e437829d05b6 0x684482c92908e1 0x4dc00e848b05a2))))) (q (q (q (q (w 0x21142fc865b099a 0x10241ff857b0aea 0xb62245c09b0a0e 0x127414e83e11d9e) (w 0x221c2bc857b0be6 0x196e1d784d50fda 0xb625d3c45f08e1 0x36360e48be794b2)) (q (w 0x2e9c32d8605113a 0xb1424586fd0cb7 0x1e1c464892b0bf2 0x229c30987910de6) (w 0x221c1b782c303f6 0x3a7a245c8450fda 0xb141c585d509ce 0x87410c85770af6))) (q (q (w 0xb161d784d50136 0xfbc232805b0d39 0x12741e6847108f2 0x221c43785d50bb6) (w 0x24ac1d784d50fda 0x37a63c78a750f0e 0xb6403c848d11cd 0x17cc087829d02a2)) (q (w 0x221c2bc857b092e 0x12361d784d50fda 0x123430285690b79 0x15dc00e8de9174e) (w 0x1e1c495804b0aea 0x1e44379878f14ea 0x221c1b782c30c26 0xffc20484cb0fda)))) (q (q (q (w 0x229c422848b0a0e 0x26c417885903f6 0x6ac728404b826e 0x1e443628de900ba) (w 0x1bf432d878f14ea 0x24ac09b82c50096 0x1fb4443836f0f0e 0x211430987910de6)) (q (w 0x20bc42c81fb114e 0xcb40bc88708097 0x122c455804b0fca 0x7ec453809b105e) (w 0x11c2025c85906de 0x1f941ac88ab1a0a 0x24ac18a887102f2 0x211404d86130f0e))) (q (q (w 0xb0e1b781fb114e 0x15c0f08ea30225 0x1e3c53a870911ce 0x229c309879106de) (w 0x17462342c583f6 0x79c15282a700b6 0x68416282d903d2 0x1b14437856b0592)) (q (w 0x184c3c886f306de 0x12c54381fb114e 0x24ac41788450586 0x229c42c86130f0e) (w 0x344757404b83f6 0x122e0bd83108587 0x12366cf85d11485 0xb0c30283e10abd)))))) (q (q (q (q (q (w 0x1cf40e082c5113a 0x1f9417b836f143e 0x24ac02582af091a 0x1e443c386f30d26) (w 0x15e42bb88590c26 0x229c41787ed110e 0x2044671404b83f6 0x7ec45381670312)) (q (w 0x15ec5f742c38136 0x13543f688870aee 0x26c30382c5875e 0x7d402542f7875e) (w 0x18142738ca08097 0x221c1b2873d113a 0x1bcc1d784d50fda 0x229c04d860b0f22))) (q (q (w 0x211441782f703f6 0xe2c162404b8096 0x87410c84e7115e 0x2a1a0fac09b075e) (w 0x86630587871256 0x44a10ec1fb114e 0x29d410e82c30722 0x7ec453860b0f1e)) (q (w 0x12e02581f505de 0x3a320faceab0c15 0x3ac07486fd09aa 0x139c20483ff080a) (w 0x221c025809b075e 0x31c340404b8fda 0x7ee07386868137 0x334210ec4c71929)))) (q (q (q (w 0x313c67142c3885a 0x12fc2628bda858b 0xe460e08cf485ef 0x19121d7c04303d1) (w 0xdc433243ff8c5a 0x15cc6848856880b 0x82c37d44098ada 0x6b415f420b8672)) (q (w 0xd2c5d5456b8646 0x15622bac2e501a6 0xc6c1ff45779932 0x15e61a683b887ff) (w 0x30f22bac17f0ae9 0x940f6457b803e 0x11341f94607803e 0xb940c685788cb7))) (q (q (w 0xdf6318837c8af3 0x14fc3ca822f0671 0x18bc39046fb9192 0x18c417d86668c5f) (w 0x1f9670f88528dfb 0x1df23f6c31f1579 0x190a180c2d90602 0xb9416448118b96)) (q (w 0x211631a8be0905f 0x38c241803d075d 0x38e0718482875f 0x2a9a42cc05703d5) (w 0x131c447486f8b2e 0x175430086570fc2 0x1532443c6330ce6 0xf54071489d8392))))) (q (q (q (q (w 0x18042d28a0281c7 0x22ae06f8bc6914f 0xb940c681470765 0x180460148af8096) (w 0x231602588c491cf 0x29f210fc04b043d 0x12c1ad4a7d8096 0xd0e025834286b7)) (q (w 0x2c8a54cc04b1531 0x12c5364abd8096 0xf0e02583c294db 0x283a4a2c04b1289) (w 0x12c57f4a0f8096 0x3e025800e95ff 0x2c02591c04b1751 0x12c00a4b018096))) (q (q (w 0x660258018802b 0x2e525d4c04b18fd 0x12c6454b958096 0x2f1e0258c709757) (w 0x334a0a3c04b028d 0x12c2ae4c038096 0x30f60258d308abb 0x2c12638c04b193d)) (q (w 0x12c62d4b058096 0x31fe0258d2498b7 0x255a645c04b1bb5 0x12c72c49578096) (w 0x32660258e82992b 0x2a2a03dc04b00f5 0x12c4b94a8b8096 0x25ce152877c8097)))) (q (q (q (w 0x22a2180c2a50601 0x18b44b94c9f97d2 0x5fc0c687de92e7 0x334e00787769943) (w 0xcda684c36d0d9d 0x328c59143378cfe 0x34c61a685f91a4b 0x1d0a6edc0190e45)) (q (w 0x37a60078019002a 0x37c6215842707d1 0x231270fc92b15cd 0x39461db83b90692) (w 0xa2454c88c50765 0x2312728ce5104fe 0x39661db83b9069e 0x24447184e61852a))) (q (q (w 0x3a362be897a9d07 0x64669c01519a5 0xee414488c49d27 0x3146504e958766) (w 0x762750c9a71d3f 0x316c4b64ea380ca 0x25b62fc834d1946 0x3ab600780190e39)) (q (w 0xd044628957076d 0x14ea757ce9506a2 0xaa45124eb58a66 0x17e41668ecb8bca) (w 0x17542d68a029d9f 0x14ac31986570cb2 0x25562ea89549dbb 0x17ac15489670cf1)))))))) (q (q (q (q (q (q (q (w 0x259e05f86868cf3 0x376e00780151bb5 0x3b7e18b83230d9d 0xb3a770c32d0fa5) (w 0x14f2771c19d0332 0xc5455c4ee58a66 0x3ba62c686749dcf 0x3aba76ec35b1db9)) (q (w 0x6043eb4eeb85de 0x24d44f74eed831a 0x3bc621d866e9ddf 0x6a779c4c117b5) (w 0x3bd60078019002a 0x12aa77bc06d0229 0x9c44bf44ab8c56 0xc8c0d682b692ff))) (q (q (w 0x229e4538edc9df3 0x158c2cb828b0b79 0x229e26388a69dbb 0x742756c0151d59) (w 0x6fc0ff425384a6 0x3bf6227852a9df7 0x3bfe06080c71cbd 0xed235bc6b70e41)) (q (w 0x7e408e4f0198e2 0x303e6078e309e07 0x15942adcd4d0ab5 0x3c160b9891c9a9b) (w 0x331e2308cc71aed 0x189c2778b5b15ed 0x2d6e2b28ab095ef 0x1baa52aca551495)))) (q (q (q (w 0x166c2ab4cc99992 0x3c2625f87fa9e0f 0x1cec0ff87171c91 0x303c71881a10382) (w 0x158c44f83d30e6a 0x11842cf828114fa 0xd0c1aa8f0b9d6e 0xd5631f8eb7102a)) (q (w 0x2d9c0f78d0d0ab1 0x165c2b18a7114fa 0x1cd444f88151e16 0x6cc75b80db0342) (w 0x18fc06983550592 0x2bd475b80db1166 0x3c2c094821e83df 0xb242ed81b30d12))) (q (q (w 0x39415583551a2e 0x44c035806510ee 0x205431f80d30302 0x7bc75b88b31d6e) (w 0x5ec40941ef95ea 0x204e0728dee86ab 0x2252686c4e11e09 0x345e06d8eb71bf2)) (q (w 0x345c42d817f1609 0x343268bceb7102a 0x37e62308def81ca 0x247405e81671bd5) (w 0x345c07284e1163e 0x11ec23081ef112a 0x7be75b8af51166 0x38c4138897b113d))))) (q (q (q (q (w 0x15f43818737073a 0x3adc23086df1962 0xcb4072836f02d6 0x247675b87e71166) (w 0x247442d818d1ca1 0x7bc57a88b3102a 0x362c44a491d9d6e 0x11840f787e7123a)) (q (w 0x116c29741ef9d6e 0x1cd42898c0e923b 0xa042308bc3113e 0x166c5398c988a27) (w 0x6840fc8735113e 0x21dc15580cd059e 0xa04289806b00ca 0x205423d8a0f068a))) (q (q (w 0x16862d085c08a27 0x29ce50786510502 0x35dc68bcc830e8d 0x195c57b88b29aef) (w 0x144e1ab8513121e 0x2f457bcb33113d 0x13bc4598ecf11ce 0x113c5398b8109aa)) (q (w 0x144c25e84c30ff6 0x3941c78eb7102a 0x239e74184708a27 0x144c44a4a7388c2) (w 0x343475b88b11206 0x2e02289c46101ca 0x3944b688b309de 0x7bc28988b110b6)))) (q (q (q (w 0xd645a641ef9d6e 0x25b60c68dc08a27 0x7bc5a6c4a51bb9 0x375e2b38dd69a1b) (w 0x22646f5c5fb1791 0x3b3e7368bc89d07 0x2f22782c53d0a66 0x17dc52b83151d92)) (q (w 0xfbc1e98ece9e17 0x160435981b10042 0x14e4673853d07ee 0x76c78585c70c56) (w 0x2d240f785f7004e 0x39dc23084710e5e 0x3c12767ccb10e26 0x1cbc5a48ecf0342))) (q (q (w 0x17dc2308e8308e2 0x3a0e6868af503de 0x3b3e03580650e45 0x34ee3d589f71a75) (w 0x22d2782cb5b1141 0x22e47824f0b9bd6 0x2334785846109be 0x3a0c44b84710e52)) (q (w 0x7bc2fb84611a1a 0x3a0e252893e9a1b 0x17dc16785e51a05 0x26bc6eb8a0e9e0b) (w 0x3b242b38625020e 0xfa26ebcf051a06 0x33b45964f0587a6 0x3c2e676853c965b)))))) (q (q (q (q (q (w 0x3432786c4610a66 0x223a787c1ef1a06 0x21543f08b4d1aee 0x6842308f0d1cda) (w 0xd641a681ef0bfa 0x375c7878d0d12aa 0x223a6bbc1ef1a1a 0x11846ae87e11b16)) (q (w 0x34c5a68d030bfa 0x375c0d08d77017a 0x80a0f7c1ef1a1a 0x16343964d0d8382) (w 0x1cb61e98e2907d2 0x2bc2310c5fd0c41 0x340a578c3d9039e 0x6cc10f4d778bfa))) (q (q (w 0xd0c16682c90552 0x2d666ea8b589baf 0x3adc4238b4d107d 0x3adc2b388469e1f) (w 0x97c5c681d89e23 0x2102789c203040e 0x3adc4238f0d171a 0x7545c988409e1b)) (q (w 0x80e1018f130382 0x15c0368a891c19 0x3c340d082029513 0x3aa44258eb7108e) (w 0x11c43948f111376 0x80e0f78a8908c2 0x17ec10185d91791 0x211c7878ea91096)))) (q (q (q (w 0x3432101c1ef1d6e 0x118439a8c0f0342 0x12fc26280188e6b 0x7bc10188489513) (w 0x264e4c984708407 0x211a119c2330409 0x2f2675b81ef169a 0x2102686c4611a91)) (q (w 0x80c26f8d0d1aee 0x2f2441f8eb7108e 0x37ac4254bc983de 0x211c10185f51792) (w 0x268a0f7c1ef1d6e 0x95c33242038bea 0x11c448880e29793 0x76c491491188c2))) (q (q (w 0x322a0f7ceb703de 0x356c6a4ca0304da 0x206a6bbc5fb0c66 0x26ec4854f0d8b0e) (w 0x1cb42be89929e1f 0x1c5c39489bb0a66 0x1cb623084710e5e 0x1354788cb67113d)) (q (w 0x3c4e3198b8114e6 0x1fea784c4c51e11 0x2d9a78ac4f509f6 0x12b42664f1789aa) (w 0xf4c72487349e33 0x1184718873b0e2e 0x12fc5448cd28e6b 0x12f42618e929513))))) (q (q (q (q (w 0x28444fc8a5c99a7 0x35824fcc4ed079e 0xc9c54d4f1b817a 0x3c7e5858b849e3b) (w 0x248623089211171 0x3c86270836f1be9 0x3c1639787171e09 0x23ba791cf21112d)) (q (w 0x3c96230836f1492 0x3c9e75b81ef10b6 0x3a6a794c4550ff5 0x2f0c64c85c3089e) (w 0x19ac2a1889f0ac6 0x1bcc37a87af05c2 0x22fc39f87371466 0xa7c072820d04da))) (q (q (w 0x22cc31484ef071a 0xc1475b846108f6 0xa541db83650772 0x31476e8af69787) (w 0x23143f3824301ca 0xee41db8bc31cc2 0x76c24d8815031a 0x2bde14a8eb7071e)) (q (w 0x1f2c521844b128d 0x59c0bf81890fce 0x3946a287e6928f 0xee41db8389157a) (w 0x3aa445984e1128e 0x20542308af7112a 0x3adc1c781db0936 0x3adc45881ef052a)))) (q (q (q (w 0xbd45a64af79e4e 0x2e325e1caf7169b 0x2ad43754c998a62 0x3b764c28d9e9d37) (w 0x1ffa793c5650c49 0x7ba47ec8fd146a 0x6bc3404a359e4a 0x339c78580df1d16)) (q (w 0x24442998a731a1a 0x1184238872f1692 0x38745c6885e9223 0x2d6c2ec81d70b1a) (w 0x23dc48888550aca 0x7bc23084710e52 0x126c5e18853004e 0x28d457b8eb703b6))) (q (q (w 0x21745e18f229223 0x223a488c91103de 0xccc4a04bc3969a 0x3a2e0c38e609283) (w 0x29f2791c565061d 0xd3c55e8f2b84da 0x1f7c796c3b70772 0xe3c15780c51d42)) (q (w 0x26b47964ea1900e 0x25043ef49ad871e 0x201c14a8ea1135a 0xa7c17884610c52) (w 0x25045b688989283 0x2f0c17885651e46 0x2f402b8aaa9283 0x12940c68db30236))))))) (q (q (q (q (q (q (w 0x3a860728a72935b 0x2bdc48881ef1282 0x5fc55e83b89283 0x1ca446688129e47) (w 0x2504796c46108e2 0x3cae1068f2a9283 0x3cbe0cc819b0401 0x1cd26a6c5fd1a99)) (q (w 0x3146a1473581ca 0x75c2cd8f230fd2 0x1cd44508b5b0bb2 0x20641788567052a) (w 0x7bc5a6889709be 0x1cd64a08af71222 0x2282730c17f1cc1 0xbc42b38b6d0e5a))) (q (q (w 0x2bdc4888735116a 0x17645c6472d9282 0x244601083ee8e6b 0x1ffa4a0cedd0dd5) (w 0x3a6c16d4af79be6 0x36ae6d588be9be7 0x22cc45388e7113d 0x135440a872d08c2)) (q (w 0x229e75b87e7112a 0x229c1b88a4905b5 0x3143f38181053e 0x3adc44a81ef08c2) (w 0x11841b88df2914f 0xd9444348e7853e 0x1bcc46682db1c62 0x2d1c3998729062a)))) (q (q (q (w 0xa7c230813708ea 0x1f9c1928950910f 0xa7c47388b3110e 0x135439681ef114e) (w 0x130c3fd48879d6e 0x3abc58e48a7897a 0x76c42d849b031a 0x39444348e7902a)) (q (w 0x3adc396889511ce 0x73c1ec8ab6910f 0x221e270888687b3 0x2bda3dfc29f0f7d) (w 0x239e44381ef053e 0x11d40628da70fcd 0x126c45f87371256 0x76c23088e710b6))) (q (q (w 0x3adc443872d03de 0x161c10f472d81ca 0x239e1b38d08910f 0x254606284e11a85) (w 0xfca524c22b0415 0x12942964af780c2 0x2d1e06287ea963b 0x38a426a858d1405)) (q (w 0x320c39b876114ba 0x34261e985fb08c2 0x44a6a1c3d311f9 0x320c06d87131c92) (w 0x37ce1e9846114e6 0x1f82718c4c91de5 0x1cdc4958a431b4e 0x215407284e10902))))) (q (q (q (q (w 0x2d6c0f784611d42 0x17d430481db0936 0x2d6c7508bc29b4f 0x17d430481db0936) (w 0x26ec6fb4bc39b4e 0x7ac374873c9b4f 0x3945034e9b86ca 0xf6607383d89d5f)) (q (w 0x118453980db1359 0x2bea4d6c82907a6 0xf4c0b289ad0392 0x59614f8bc308c2) (w 0x20ac41485fd1d05 0x29ce0d48990935b 0x26b457dc29f08c2 0x1f841a9877e935b))) (q (q (w 0x17d474185df0bfa 0x3b74586888e9dbb 0x26b64d680c50bea 0x39476ec3831b55) (w 0x2f0c4d684df1de7 0x3bca0b2c165053e 0x5924d6c4df053e 0xf5455b416585e6)) (q (w 0xf3455b43d5838e 0x3bce2ab85550382 0x14aa798c29f14e5 0x1bea799c4390862) (w 0x19ec1bd87370df2 0x11841ea8dab117e 0x30406380c5053e 0x129405b46f98352)))) (q (q (q (w 0x21542fe89ad10a6 0x72470840b78bea 0xa7c0b28821016e 0x357205bcbc308c2) (w 0x345c28541658352 0x26b62258b788df7 0x1d743a986c51b4d 0x14ee29981a90a76)) (q (w 0x369e1b284d51be9 0x18cc708c6711406 0x2e562d98b949e6b 0x5fc2b08df31145) (w 0x187406280bd0fd6 0x293a6f9c2f30bea 0x252c676c57d19da 0x23142d286709e6f))) (q (q (w 0x1f843e88f39928a 0x3cee319835106a6 0x3cdc1798b6d1055 0x274a79bcf3b0bea) (w 0x342479b4f3b8b6e 0x2f0c06284611be6 0x2b760e48adc9be7 0x20d41e98f3d853e)) (q (w 0x37cc79fc5fb1cda 0x351a6f9cbc308c2 0x381448784cd095a 0x133631985f51296) (w 0x228a6a3c8c51879 0x118441a856102ca 0x59617985f50c3a 0x3ce24c6c1a91319)))))) (q (q (q (q (q (w 0xd444c6882b0fde 0x3cdc09b84cd062a 0x3a0c2fa861d08c2 0x133279bc63305e6) (w 0x17d430e894b1e76 0x2632266c2f31d06 0x2636266831508c2 0x290c0e58bb70e51)) (q (w 0x26343f787d3118a 0xf4c266835106a6 0x37cc23081651e6e 0x2f0c2308f3f1786) (w 0x234c1804165816e 0x17ec2ce8f348397 0x195c06287d71c62 0x3842180c6330bea))) (q (q (w 0x2b724c6c6330b4a 0xa7c4c6885507a6 0x11845e188210bf6 0x3143eb830106b6) (w 0x208442f8afb0fee 0x2de5e180b702ca 0x5962b08b2d1081 0x232438b87651b75)) (q (w 0x286c29987370e76 0xf4c230881f107e 0x11840b28b2d0603 0xbcc74185f50c3a) (w 0x594596884a82cb 0x21020b2c2f308c2 0x263642583010ac2 0x3a0c0b28add869a)))) (q (q (q (w 0x59617985f50c3a 0x210257dc0db1b65 0x36ce40f8bb79c46 0x5942fe82f312aa) (w 0xc0457d8c0e9b77 0x212c42081c908c2 0x17f46dd834d103e 0x34944c6416582ca)) (q (w 0x2b742fa861d0bea 0x65430e8e830206 0x36ca4c6c2f30bea 0x26342fe82f31432) (w 0x207c395884095bb 0x26342fe8add069a 0x2dc5e18165017a 0x13362fd84cc82cb))) (q (q (w 0xd441a687f31a8d 0x5942fd82f3099a 0x20da0b2c0b70bea 0x2de05b81651c42) (w 0x596062898f1485 0x3b724c6c5cf132d 0x158444d498f89de 0x22fc39d87650a8e)) (q (w 0x151e2b8856f09be 0x252c1d982391189 0x8e61a9817f13a6 0x2ccc44d8b5b1e6d) (w 0xbcc11c87e3018a 0x2dc2fa880f10ae 0x210c1a684cc8e77 0x151c456873b099b))))) (q (q (q (q (w 0x215c2fa82f30c3a 0xac40f64547816e 0x1ec43d486c50dea 0x15c0fe866b105a) (w 0xecc089827106ca 0x1f8c1a9817f13a6 0x15bc2b980bd018a 0xbcc30e8d610ae2)) (q (w 0x15c42b685f508c2 0x36c05b885709be 0x3c6c59641fd8a8e 0xd342b8856d08c2) (w 0x215c0fe884305ce 0x3146b041fd816e 0x118417982390fc6 0x15c4407856d0bea))) (q (q (w 0x22b426680b710ae 0x7f605b885703fa 0x7f444884a50329 0x19aa0fec0b710ae) (w 0x1ea4240854905ae 0x140a11cc7370ec2 0xd3449585e515ce 0x15cc2b880b11086)) (q (w 0x118426f823908c2 0x22b42b8856f0ae6 0xac62fe889b0bf6 0x118405884ef0471) (w 0x2c62b8856f0ae6 0x17d40c6896d1a49 0x210c11cc34d05ce 0x226c15888910162)))) (q (q (q (w 0x7f42fd85fd115a 0x2312058c0b710ae 0x3945c040b78b0e 0x1202158c4df03fb) (w 0x16bc77942d781ca 0x32dc31b85310caa 0x1a1415b8c710d9e 0x30434988c9076a)) (q (w 0xdec1c081c7018e 0x2c7c39f873706ca 0x137c45f8dab140e 0x13360d4829f08c2) (w 0x151e70d80b71295 0x16be1f788cf14b9 0x1fec29885990aa9 0xf345d484c11e16))) (q (q (w 0x36c08a80570b5e 0x141c26f84cd094e 0x5fc05e81a908f6 0xd4c2a388b3100a) (w 0x20c479880c50fce 0xb9442384610e5a 0x1fea266ceb7102a 0x195c5d486351e66)) (q (w 0x20142668895098e 0x3143f3835302fe 0x205401384611e62 0xb94423872d1062) (w 0xd946d744cd9d6e 0x137c2608dab1b4a 0x165c2cc88b30ff6 0x20141a984611de6))))))))) (q (q (q (q (q (q (q (q (w 0xfbc50e84708b5f 0x15c5b18cbf079a 0x16bc25380db022a 0x2f414f847b0a0e) (w 0x3cc406287e702fe 0x211c230872d1062 0x368a2d7ceb705ca 0x39477984810b5a)) (q (w 0x15f45278753119a 0x16bc44a84c70ff2 0x3cc406287e702fe 0xa7c23084cd0bb2) (w 0x1cb441882e5108e 0x300452744cd9d6e 0x11243628b4903da 0x11c470687330e5e))) (q (q (w 0x4540c780570ee2 0x129c37c80db01ce 0x6a423d850709be 0x1cb44188f31017a) (w 0x14aa2d6c4611d6e 0x16dc2da83b51b4e 0x14ae1a984c70ff2 0x18cc70d8da716cd)) (q (w 0x14ac44a85ad1166 0x3cc406287e702fe 0x9c31f8461099a 0xb94423872d1062) (w 0x3adc44f80b11d6e 0x3944c744cd8162 0x14aa2d6c8b30a57 0x18042d645af853e)))) (q (q (q (w 0x211c14f889f099a 0x13360588eb705ca 0x36c0f686e905b5 0x45c138836500ae) (w 0x5fc4e983b3023a 0x59405e87e706a6 0x3adc230829f14e6 0x6a423d8507094e)) (q (w 0x59675b872d1062 0x1cbc3e587171359 0x211c59184710312 0x20c440a846102ca) (w 0x13340588eb70e5a 0x52c1868c7082cb 0xd4c4e984c70766 0x3cc405e80c50fce))) (q (q (w 0x22540c68b23108e 0x20c440a846102ca 0x13340588eb70e5a 0x112c49788be82cb) (w 0x16f2253c7cb01ca 0x31fc2cb8e1b016e 0x26bc4ab8204816f 0x16b62d28e18899b)) (q (w 0x22922dbc7470a15 0x59605881651d6e 0x1bbc36087651bed 0x1d403946e98352) (w 0x118479e4073827a 0x13844a3407587a6 0x1be6230818d112a 0x1d4418849b04b1))))) (q (q (q (q (w 0x1be605881650df2 0x1be471181ef1061 0x1be605888a502ca 0x20c239dc075108d) (w 0x1be41a6873b0e5a 0x3adc05888a502ca 0xd4446285ac82cb 0x3adc42d45ad928a)) (q (w 0x16f2058c0b102ca 0x12ea0b2c587046a 0x1be62ed85d70256 0xdc4396c6e90e79) (w 0x1f8e493873c8e77 0x1b8c2be8b491d69 0x233e0d482bf1c1e 0x1b8c13b86c103cd))) (q (q (w 0x31c1ec82b71b32 0x233c14f81c90dd2 0x186c66c85df115a 0x9c05885f508c2) (w 0x253c55943d98352 0x233e1b889e50736 0xf8e062832507c5 0x1f82493cf210161)) (q (w 0x1a4c50a492f9c46 0x264c64c8840928f 0x15f439b84e11172 0x255e230881b193a) (w 0x278c2c681c10ab1 0x286c5598669079a 0x1ca437988cd11ee 0x11c41b884df0e66)))) (q (q (q (w 0xc04420856112db 0x2c423089571096 0xf3437043018a0e 0x3744370c4450afa) (w 0x98413285c30b7a 0x14c40b28305043e 0x15845c685971c36 0x5944b6884a82cb)) (q (w 0x1fcc1808bb70ac2 0xc060588461124e 0x21124abcced1035 0x6043bf898b1ace) (w 0x22643f584a5098e 0x3144ab85af0bea 0x24ba422c4611e62 0x594447492f898e))) (q (q (w 0x59640388991a12 0x33644fd83d91145 0x228a1ecc5f5094a 0x3b524abc1a91bee) (w 0x16ac2978abb02ce 0x18cc2fd86530b6a 0x158449784a512ae 0x3142fa816507b2)) (q (w 0x1e543b086bd0e06 0x3cc41808845062a 0x5962d784610162 0xf662b084a513f5) (w 0xc040b2883f176e 0x138445c41658bea 0x1d9a180c729119a 0x350c41545ab954a)))))) (q (q (q (q (q (w 0xa7c493882907b2 0x59440f85f50162 0x21162308cea82cb 0x1b2c63181c31475) (w 0x23341d786810d0a 0x30406384710e52 0x3be436184611e62 0x28842e782b7062e)) (q (w 0x21d442286e50eb6 0xebe05881a9114a 0x20c2361c3d3192d 0x5960b28847075e) (w 0x14ba1d7c6851dbd 0xd72422c4a50302 0xa7c6cf435d860a 0x24be0d182b6924f))) (q (q (w 0xae209ac4b50269 0x1c0c47b89851566 0x7aa4abc3990e02 0x39c1ea496d80b6) (w 0x263e2fa8e0487ab 0x39aa4d7c4fd1c65 0xba475d49fb8bfe 0x1dfe2fa877e940f)) (q (w 0x30ca504c3bf1411 0x9c34e4a1b8452 0x28763028cae8d3b 0x3942521c0271d11) (w 0x3b8c6eb4a5d85c6 0x2a961778e6094e7 0x19e203dc00d00f5 0x39c57846798bca)))) (q (q (q (w 0x9460e6825095bb 0x1ea578c1a91bed 0xccc566407b8312 0x19e60ce8678959b) (w 0xbb457dc5fd1ad9 0x2cce1768b6c9647 0x20d25b1cb2302c9 0x1ca25d4c8a30e56)) (q (w 0x118423a873310ce 0xbb46ff888f0162 0xdbc75248678bea 0x118443381c907a6) (w 0x2fe2433cba90162 0x8b426e84d70892 0x35744908f051ac2 0x20a423084750a66))) (q (q (w 0x219c41582ed1bfe 0x18fc5b180271752 0x472433c1650bea 0x331c3f0492182fa) (w 0x34c5964b63911e 0x2cb6176846106b2 0x2bec596872b16c5 0x278a395c0b105da)) (q (w 0x358429f85cf03be 0x17434383f7081e 0x1ccc3798aab07d2 0x11d43978b490e2e) (w 0x15842fe8622965b 0x2d8e1cc80b08c47 0x200459683d30f8d 0xb5c26a84e909da))))) (q (q (q (q (w 0x38c62a8b6304f2 0x1bcc4668b491156 0x1ccc394872f0e12 0x2c41b8846108ea) (w 0x3a0c2528a19062a 0x1cac311802705da 0x22ac35881b085af 0x846b086f3045a)) (q (w 0x35742998aab0e66 0x118456e83d308ea 0x208c1b88b231056 0x594157886705ae) (w 0x18dc44342d78162 0x188e1ad86570cb2 0x28d42b685711ac1 0x28d22b8c0b108c2))) (q (q (w 0x15c416b46b1915a 0x15c635880b085af 0x1b064dd86c115e1 0x22ca395c701072d) (w 0x2aae16b886791fe 0x2b763998c090e51 0x3c4a596cc910a95 0xb5c5558b6381ca)) (q (w 0x2aae72e811685af 0xbb457d8e23111d 0x234c75e4ba99052 0x17e41a28b029787) (w 0x30066fc80b0868b 0x5946008ba91129 0x18dc11f8c489753 0xd644be86591862)))) (q (q (q (w 0x6ea4e3c4c7138e 0xb3c55481191716 0x129449f85e50fb6 0x2f423d85f505da) (w 0x5960b28ba905ae 0x212a16bc1c916f5 0x3143f04b7b968e 0x3006182838a9753)) (q (w 0x594433816516c5 0x6341728d3082cb 0x16444278cee9813 0x210c0f7484f86e2) (w 0x28d4684889a981f 0x2c42fa8b5b0ae2 0x303c2d7816505ea 0x326c3b0457182ca))) (q (q (w 0x28d42b7889b1c52 0xbac2fa80b116b6 0x19a2058c1650ae2 0x2c4433416586e2) (w 0x374a058c0b116c6 0x3adc058457184e2 0x30c606383ae96c7 0x87a539c0d314e5)) (q (w 0x2f4e2fc8a0f17a6 0x67c40e859716e1 0xc947314b718336 0xafc0d782a29867) (w 0x9cc4b242a38ad6 0x39fc11f81be8ad7 0x98410f4c498402 0x32661788b5a992f))))))) (q (q (q (q (q (q (w 0x326e2f3819f1915 0x1b3a151cedf0545 0x1b3a64ec3190652 0x31c2197c31d065e) (w 0x16b42a343418682 0x16b620689648a8f 0x39c16e80430909 0xef41df847e81cf)) (q (w 0xfe41fe8500877b 0x32be233848088ff 0x11a475344e989d2 0xe040e18a1e88d3) (w 0x3945568d4a998f 0xbd43104ceb89de 0x24ee49d8b548c43 0x2d52676c5f507b1))) (q (q (w 0x2b8c4774d09853e 0x34c64de8dfc9a4b 0xedc1dc82651289 0x351e179885e9a87) (w 0x352e17982ed106d 0x14026aec4330b81 0xbbc1d849dd93ba 0x31242de4d61852a)) (q (w 0x2a2e2b18a8b05de 0x23ba5f9c8cd17e5 0x29ae1c180e514d6 0xfda624ce790c21) (w 0x8441c64d6d88ce 0x23140254d99841a 0x3c34462404b86a2 0xb5a6d1c5fb0096)))) (q (q (q (w 0x8d42e04da581ca 0x83454f4da78b0e 0x14ec4998b54953f 0x17345964933853e) (w 0x202a596cab705ba 0x2ef26d5c19f171a 0x2d9a6d7c2df1922 0x7245c94db389ea)) (q (w 0x29ae2778a6a9b77 0x3ba26ebc4550a49 0x9c442c4df386ca 0x1e2e13c878a90b3) (w 0x37de13c8703072d 0x3492706c40b078d 0xd5c5e94d25853e 0x1b140e48d3686af))) (q (q (w 0x34961b78d2497a7 0x39d23f1c7e31265 0x9cc1cf4d37993a 0x34dc708c36d1c1f) (w 0xe0c0728b529a6f 0x3ad40ee8b8496a7 0xdd61ba8e0e9c33 0x1faa707c16d19c1)) (q (w 0xd945114e3382da 0x87a511c3b10a1e 0x328c3f94287850e 0x31260e48c489947) (w 0x7ee1de846903f5 0xe821decc351159 0x2512728c32904ee 0x28c1dc83b704d6))))) (q (q (q (q (w 0xbbc149806d0312 0x2e745fa8c9c8527 0x226a5facc351c06 0x33da61ac56f1c52) (w 0x38a45c986d304ae 0xd9c34b4c35986a 0x33de0c58526993b 0x30ac1f4840f17f1)) (q (w 0x13bc0728aac9cc3 0x155c02a8a5a9cd7 0xc644384a5b8aaa 0x1943a74e7586d6) (w 0x30f66d18c3c9cf3 0xada741c3711069 0x1ad40d78697062e 0x3a2677c81d10d72))) (q (q (w 0x1cd639a856119b1 0x6a471385d1132d 0x1d663ac860c932f 0x2982752c5f51a21) (w 0x176c2494ea78946 0xec41898c709d77 0x39560e18e549d7b 0x3c7a03bc41100ed)) (q (w 0x1552208c381039a 0x1922516c557145a 0xccc06282b9124a 0x3b7619e8c709dab) (w 0x2642522ca450c91 0x9945a84ee3834e 0xc1c0a0812c96a3 0x441f24ef3816a)))) (q (q (q (w 0xc1c779812d092a 0x3c2e59a83e49e0b 0x3c1432b85d513e9 0x124c1e68e5693eb) (w 0x37344fa8f058c0a 0x14a40c0844508d6 0x12f431a84030a4a 0x314192886a9e1b)) (q (w 0x306e60d8c2a9e27 0x194c2be8b671106 0x21cc4464f1b8bf2 0x17e432b83151e36) (w 0x21443ee8f13107a 0x18d46bf81811e1a 0x2d8c25e852902ce 0x1894176883c9e1b))) (q (q (w 0x220c2be85b50a76 0x2d3405c8653104e 0x1efa789c8890bea 0x1f9c459829f1282) (w 0x195c598896b10b6 0x2ce406d8ef301f2 0x37344fa860516ce 0x35fc0c08f1308d6)) (q (w 0x18d42018b631e1a 0x18d625e85250a52 0x25ae0ce819f0be5 0x20f24fac3511a65) (w 0x2c44444d3396c6 0x3bce5b188028163 0x319277ec4f71df9 0x1bc08e4f0d96c6)))))) (q (q (q (q (q (w 0x17b42af4f1381b2 0x280a78dc6050926 0x2cf40074f1f8c06 0x346c07580e91e26) (w 0x131c26184a1031a 0x31473e4d1b897a 0x1ddc00d87431e27 0x3c8607480eb0e3a)) (q (w 0x3cc6218801507c9 0x7243c8838315c1 0x3ab46f4860d053e 0x130c4538cd317c2) (w 0x2cf4570c0db097a 0x14b4798849505e6 0x128426184bd031a 0xe8c2ed8c589e67))) (q (q (w 0x180c5e68493118a 0x6342968f311e66 0x346c25e84c30942 0x2b840378dac8747) (w 0x13e400a8019001e 0x12840c683a309ee 0xbcc25e84c70986 0x27b45f043a39a36)) (q (w 0x1e4406d84f90de6 0xa7c3058dad0926 0x3c03783c5078e 0x229c66980150032) (w 0x131c26184a1031a 0x181468d82f3097a 0x12840c68b3d0746 0x3145aa87d28747)))) (q (q (q (w 0xc541a9829f1af2 0x3ab45bc8e4693db 0x1a4c53a89ed0fea 0x359c30587910f1e) (w 0x3a045f28f29088a 0x128429484f31ace 0x115474949ed831a 0x359c27989ed17c3)) (q (w 0x6341d18e810a52 0x3a4c22b83a38942 0x13cc6b38e810fe6 0x3ca60c684a10a52) (w 0x634794891d13d9 0x181457049ed8942 0xf1c74384930c06 0x5400c840b078a))) (q (q (w 0x12842288519192a 0x34b2228c4bd0986 0x3ab477a8ae1818a 0x63429684f7114e) (w 0x131c2618be50942 0x3c6c7994e87897a 0x102c21884351e3e 0x11441d18d1b0336)) (q (w 0x130c5f284a10a32 0x334a1d1c9ed097a 0xe8c2968e8709ee 0x3024250818d13da) (w 0xf945b980188747 0x2a2c71780d901e2 0x8346e084a11df6 0x9b44e98b51042e))))) (q (q (q (q (w 0xe8c177827f076e 0x175448340f1831a 0x241e22a8e8088a3 0x3c607889ed8986) (w 0xb6c37580c51769 0x3a400d8777053e 0x3c408b8d3d01b6 0xc544e98dc10942)) (q (w 0x9fc1db83650772 0x3c60c683a305de 0x2d440788ddf0bc5 0xbbc250818d04fe) (w 0x13cc31a40f18746 0x102c4a282589517 0xbbc54580f113da 0x3c625083a3031a))) (q (q (w 0x3c212cc5d51d75 0x3c6250818d167a 0x194a1d1c5df1775 0xe8e1d1845112de) (w 0x11462d183dd1b61 0x210c4f6c1ef1079 0x2eee6a5884696a3 0x125a497c331125d)) (q (w 0x177c2f4862705a6 0x2a6c5f58de485a7 0x35bc6054c0991ae 0x2ffa605c9b50c1e) (w 0x17c42494bff921a 0xf1c2494d1b8bca 0x19943924d6f878a 0x19926d8c58d0b2e)))) (q (q (q (w 0xdc40d482b70f4a 0xc9c17a871d053e 0x18a43bb82f30e3e 0x155c39185f70b1a) (w 0x15846c980b91662 0xf2624f86050792 0x21423d2cab90e3d 0x27ac0f64d939d6e)) (q (w 0xeca0f6c27900be 0x39e24f5c187157a 0xc9c4044ddf80d6 0x26ae2b389aa9013) (w 0x22d26f2c2e31c79 0x13f47494e7994a6 0x12fc2054e8189fe 0x3aee4fd8ef29d0f))) (q (q (w 0x3cba779c5671e5d 0x72c34b4ef5852a 0x3ad411481e68d2f 0x23243c886c5034a) (w 0x66c5b44eb58f0e 0x17dc7634b69833e 0x86c0cc819d041e 0x6a45428b54841f)) (q (w 0x36ac38e8a858a66 0x4c00680171bba 0x20643bb829f064e 0x128c38f8a61041e) (w 0x3b1e00b8013001a 0x17d477dc36f0fc5 0xbd438e871f0c66 0x3476382ed0eee)))))))) (q (q (q (q (q (q (w 0x3ca66d580170026 0x20641938ae315c9 0xa7c6d581c91e52 0xbd4176871d0eee) (w 0x3400b871f1d8e 0x1cec38e4ae38026 0x17fc5798777169a 0x5c00680130946)) (q (w 0x36ac1e4880a9b57 0x20740cd8e63100e 0x2bcc3bb832715c6 0x5c38f84a30bfe) (w 0x2cba1e4c013001a 0x159c38e81a906e2 0xc9c009800d002e 0x2cbc2b0880a965f))) (q (q (w 0x1fcc176820e965f 0x1c7c31f83c9165e 0x2074009800d002e 0xbb449f420f95c6) (w 0x1d0a1e4c4a30bfe 0xbd438e80b90e5a 0x17d41e487771d4a 0x20741b8820f1032)) (q (w 0x5c38f84a315c6 0x36ea107c013001a 0x388c38e43c99922 0x4c4078a3515c7) (w 0x200c38f8017001a 0x5c0068013041e 0x17f42b0855a965f 0x67c0cd8b2f1016)))) (q (q (q (w 0x83e0098815041e 0x24ac47b88c11b61 0xdc430687870f0a 0x1d043028557103a) (w 0x5c006881916c6 0x23060cd819f0026 0x2302597c4a10a59 0x1d0430285570b2e)) (q (w 0x67c0cd881916c6 0x230600b8013001a 0x3a1a6d5c37116e1 0x35945b84db1898a) (w 0x67c30285570b1a 0x202c4608dab0336 0x66c009855a9183 0x33ac40e419f833e))) (q (q (w 0x2304401819f0c02 0x4c006880b0e3e 0x158c3f7419f802e 0x203c3fe86d518c6) (w 0x230675b88028ab7 0x4c006836f0e3d 0x39142384ceb802e 0x111c62786d50ede)) (q (w 0x203c3fe89bf07d2 0x23dc3c388c91256 0x183c3c78a750f0a 0x6046d885289b57) (w 0x1f44763c4a11d0f 0x23545d184d5100e 0x3400b871f16ba 0x131c2944f298026))))) (q (q (q (q (w 0x16b42054f2f8302 0x373473a8bff044a 0x4b40b580531572 0x13c42758f2f0036) (w 0x4c006801709aa 0xf7440787fd0436 0x128430787910de6 0x1a1406184748b5b)) (q (w 0x1e44384816b17ea 0x1e1447b87871256 0x28847444bf58c1e 0x123c4b585f90eee) (w 0x3745fa87d11e5e 0x189c2e38257007e 0x231c5598ebf155a 0x12842d686670cd2))) (q (q (w 0x3ca440c8dab100e 0x1e1434988c911ee 0x1ff430787910f0e 0xf741e6871f101e) (w 0x2304405860516d2 0x33ac00b8013001a 0x16b627c8f1e891f 0x27bc40384f91d8d)) (q (w 0xf74309878f126a 0xcb44384bf596d2 0x16b467088069b57 0x6c0b58dab1032) (w 0x4c006801717ea 0x3a263028a0297eb 0xe7c28a8c5d0ab5 0x5cc26d84e517d6)))) (q (q (q (w 0x36ac74387d08ab7 0x102c31c8cda9b57 0x1dec6d8852708ae 0x59c0b5816f0fa2) (w 0x156c40384a11b56 0x1c2449588d7126a 0x184c3c887870f1e 0x2fd426a8e891032)) (q (w 0xf74675848f0e4a 0x854460860516d2 0x34405871f0436 0x8560cf80170026) (w 0x394a0b2c4d502c9 0x59424a80db06e2 0x2f5c40341658942 0x184c3c288f702ca))) (q (q (w 0x16340cf854f103a 0x3400b871f042a 0x1c7c40e83710026 0x59600b8013001a) (w 0x14b429484130815 0x8542cb8164833f 0x2e6c40e41659016 0x18443c288f70b2e)) (q (w 0x5944018b631032 0x3400b871f042a 0x83a0b2c80b0026 0xf441f442159d6e) (w 0x2ae400d421b99e6 0x5c009800d0e3e 0x172c4eb448f862a 0x1e4437981c90f12)))))) (q (q (q (q (q (w 0x123c1ac88190c1a 0xb3c18a82e90e3a 0x5940cc819d05a2 0x343f9820f0e3e) (w 0x26da0cec0170026 0x180c319896b08be 0x6c5d188190e82 0x4c00680170e3e)) (q (w 0x18346258ebe8ab7 0x25ae0e483711d66 0x3cc4b5855b0e49 0x5942478ca30212) (w 0x4c006871f0e82 0x1fcc06980bd002e 0x3400b87a481e7 0xba465183150026))) (q (q (w 0x34c00d80f30fde 0x3400b80130fe6 0x17e45d1881881e7 0x1c7c06980f30036) (w 0x5c009800d0fe6 0x123e68f881881e7 0x239c23a80a905b1 0x1c8436a8a090d02)) (q (w 0x1ff46368ce707ae 0x1e443798533101e 0x2e443c388c91256 0x3ad430687851376) (w 0x1c740e4872718f6 0x23244dd848f05d2 0x14cc30687870f0a 0x3cc0ce85f91032)))) (q (q (q (w 0x4c00680170e3e 0x83c0b287f3042a 0x13f427f840a8153 0x1c740e4819681e7) (w 0x4c006871f02ca 0x262c3e84197802e 0xc5419383251032 0x262c40c419d90d6)) (q (w 0xb72247c315064e 0x1b2c34081cf1876 0x9ea2adc80f0ffa 0x1e960b786d98db2) (w 0x287c1cd81cf0d02 0x1ff4111855b06ce 0x2854384819703b6 0x31c6cf87d1091e))) (q (q (w 0xa7c677819d0182 0x1a4c37987851376 0x1c7c0b2860d0f22 0x4c006820f0152) (w 0x1f4424789e1002e 0x1e4438486931b3e 0x83c14f871f0c1a 0x2a400b8013001a)) (q (w 0x102c1f289ae832f 0x36c77b419d8026 0x1bcc39e82db0fde 0x182c4358791017a) (w 0x5bc403877b0942 0xdbc1cd816702e6 0xa7c38f874102ca 0x4c006820f042a))))) (q (q (q (q (w 0x83c4d980a9002e 0x1284545840a891f 0x102e26381811dfa 0x320c62785c90f01) (w 0x1ff41b889bf12ca 0xc8c3c288f70f0e 0x1e443798cef062e 0x1f4420588070c1e)) (q (w 0x5941938819064a 0x65c247880f053e 0x1c7c10782150e82 0x2a4009800d002e) (w 0x26e060809a92d7 0x20744b5858f17b1 0xdbc6ba80db033a 0x183c3c288f70a82))) (q (q (w 0xc943e8840b100e 0x2a424783271032 0x8543a0819702ca 0x4c00680170e3e) (w 0x11244b2419d841e 0x5cc5df896b8a2a 0x674211880f0ffa 0x1e3c379893519de)) (q (w 0x102c403860f0f22 0xc5c19188190fa2 0x65c2478327064a 0x8543a080a9053e) (w 0x5c38f820f02ca 0x1532054c013001a 0x11ca0cbc1cf07ae 0x73e060819d88ca)))) (q (w 0x173423189cd12c9 0x8ac239880f0ffa 0xa7c6bc82bb05f6 0x1e1c49587910d26) (w 0x85630887851376 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,1769950938648330244),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,702641815212294172),(19,67),(25,1613989),(34,130868802688602808906743815),(36,999917878961578119),(37,9408979023550479835298),(41,572023677492002845),(57,47189743978921096183509525336372183057),(58,56630687735849),(59,9887945740058032709636),(61,7121280977100065587333),(66,544759511306622050728527675525),(70,47522051017481406482645613344060481540),(77,1787965339506745350),(78,66800826099900788803485832),(84,1573027),(87,972878685320405128),(88,139104865665144),(89,1860043277261791270),(91,9408979015856448610466),(92,136905574113496),(103,1711437685778645052),(107,186921070796837),(113,188022327492615),(115,12618969113984703545351),(120,139103322169537),(121,1148540514956050595),(147,214020291254243630300654520572190951057104303491694596),(153,8560118005452541927560),(154,122608030015634),(159,1013430876934611104),(161,9076770979996205965462),(163,631407757753825344061393076372),(176,3468267136524231065622),(178,105564056002662),(199,1842008535035191302),(200,237503035449404),(201,136904768676024),(202,1139547611432943809),(203,196819964190727),(206,22817177619),(207,68010268689595097966469280),(216,10773132750418941878276),(220,98967590600869),(221,94569275629700),(222,98967322140804),(223,98967590576260),(226,2150190453584585897409895756611588),(229,1860040527677186086),(231,22817447955),(232,10847144907794660253702),(235,1121527164670107874),(236,126455515504774),(246,19647332235241384120156177),(247,92915846799412),(248,1139540463197847709),(249,2150158270771006118245676999983148),(250,991252),(251,544992183921844265),(253,15090976935049859096580),(254,770135),(257,1148557009912398008),(261,307041168638452088749129302044),(263,12886237304),(265,572025878662881333),(266,403605026613457913890422038548),(268,1220729),(269,1612468993418608719),(270,9335065910730000933012),(271,102266259734690),(281,70124486750208470048374916),(283,76471679362599595298521236),(284,1139547610023469237),(285,5111771392894879038909064716451988),(295,1711563579859542061),(296,1612459097813557295),(297,10847144917140509089798),(298,170427658133519),(300,1103503968993730758),(302,126941269622481847775969294),(314,175926222905361),(318,32038895664264827462058000),(323,837766849014022289),(326,864795044384989340),(329,9334989356133740986513),(337,8194856082978444128292546094989318),(344,8523620439),(346,148568824826192081376132628492),(352,103916265341093),(353,14093884498192559104071),(354,1878067571577167904),(356,846777897163456660),(361,115461677011617815458734142),(363,3800421137435886690326),(379,8302030241949530955840),(384,1535784104292442194),(385,129359563983575473029791770),(391,136904768757953),(392,11806208975237504303121),(407,14905446626656480772125),(411,262462633392378466706752110620),(413,307041168527758110209454997532),(416,1139516821281841314),(417,851279847053607069),(418,1139513522411446440),(426,193520556580881),(427,1139531664151920802),(429,1139514621251829917),(430,7084410015749225414812),(431,9298023808193998979227),(436,1441220604597854240),(441,1441187618108071968),(442,11806488200064071442464),(446,210015244501051),(456,110629921115665759440846894),(465,76473265944738765915865238),(466,63473212974271282552515532387802103852),(469,1333122117772058632),(471,2150098845719558045365482201071620),(477,80273342496835),(478,210023767433310),(480,7563957791726800871560),(481,105015844151461),(482,896305396087570564),(483,950348591616016516),(484,170980971044905),(485,1613956),(490,391858250913751047),(492,136905574113505),(493,12027736550504854511622),(495,999917878962151559),(497,47833118318621),(498,126457663250566),(501,43985162895368),(504,66525822763016),(507,15053020595190753755202),(509,923326993851793540),(511,1711436585125814331),(512,932334193106534532),(514,1720444884832075841),(515,986377388634980484),(516,1711473419906539573),(520,572024230268166191),(550,262472305868950137102397882384),(552,9408884439714182652111),(564,188022797295635),(574,20737351700),(575,123160269340877),(579,176476985540616),(580,13135396885451952685060),(581,11806353092076256960529),(582,1531393202459156509),(586,999917878962077846),(589,101712879157288),(595,74958714018885525090000928),(597,15385147559110341443610),(601,1148553159809392795),(603,136905573982377),(604,170430141308981),(614,70124818818631641123307656),(615,138553499295900),(617,66526963810384),(620,122408425186410819356295234),(628,1540300897656692758),(641,1121499673456427156),(648,4686035998008270258208),(649,1139511872942538909),(654,74357239909522245437104278),(661,8523538482),(666,1884387),(669,59380540547113),(675,9408979022453518377122),(679,131407277514886),(680,292760366608547862),(681,169878909001766),(684,1071984270166769830),(685,59489240761951702117213353737204154372),(686,77078356160925530475372706),(693,17614096554156082120668583234478899241),(696,1441249196060975164),(698,990898033041670301),(699,945856316234855744563084771390),(700,1139534413736353968),(701,1333088032240345093),(705,1639378441399271468),(709,138554371571884),(713,1648378493358686254),(714,1648386740299874350),(720,1062963875161702575),(724,1144045712428351662),(725,24092737606),(726,1148557009174143191),(727,8523538485),(731,228704928907344),(732,544968543817842729),(745,9076798003793396162695),(753,7969862727490079981701),(771,1333091880732368901),(778,4686036005155699957847),(784,1121530463137759401),(785,9335151500564068843677),(786,136904768684216),(791,119688342168844044039979074),(794,1139534415682822360),(798,74357940935341590908985522),(800,869299194305118365),(812,139104060407996),(813,6652892822303616835679901754458120),(814,1098984424098644125),(817,14093884496543895789647),(826,140203706269886),(827,11275640973),(828,9408839381174900383916),(829,1751936540138848260),(830,1121531005711491109),(831,1751958533056086060),(832,1787965337157812228),(833,227053312294950),(834,1823994134176776196),(835,1842008532686258180),(836,7748447747163028619411),(837,229256563998828),(838,25568894996),(839,463922444504449046),(840,68723033915421),(841,3547445),(842,563017027657572372),(843,1022657253322652385856062849062),(845,9924825742699498405954),(846,1918587496001439842308),(847,10219973647878851231810),(848,1148557009912447198),(849,2334740),(850,3514653),(851,3547421),(852,3383583),(853,3514655),(854,3547423),(856,1144007222541082689),(857,3350821),(859,10884056434532395089986),(860,252559716987521837668862312452),(863,3449129),(864,1914256897696243753),(865,1540300898461999186),(866,3547433),(867,128452426897000134244352014),(868,126035017979635242799349786),(869,1783483730447679532),(870,14352044320389790793794),(871,1819512527466643500),(872,1842030525603495980),(873,14499618272979467206722),(874,14942340130748496445506),(875,1176501089039917271056484411686916),(876,14610042008051426590736),(879,68726725165116),(880,130306155274338),(883,56627600588817),(884,170980970766377),(886,572024229797994543),(889,3547447),(890,1878068121400131634),(891,3350845),(892,9039904516195933970589),(893,53332622852176),(894,1720444882952626235),(895,16711868597),(900,3547457),(901,80273342496875),(906,3449161),(907,3481929),(908,1711437685778292789),(910,756685010740740136),(911,864771401797632064),(912,14610298737421724516418),(913,1134987379439861884),(914,1143994578694602878),(915,195719646748677),(917,15200409884801336999968),(918,56629010014249),(920,562995036955156509),(922,140204444541144),(924,4686035998007800414273),(925,572013781887393833),(926,1396172513494868009),(928,963850593599782998),(929,1035908187637710950),(934,2891897),(935,1008886589873487968),(938,3416172),(939,3449189),(940,3121273),(943,2941225),(945,3449191),(946,3481959),(955,810728206269186100),(957,657604719426961424),(958,1860053722890649650),(959,9335178538108174434461),(960,572024229395562561),(961,544971293066657824),(964,68727665008700),(965,3210026231941050900497),(969,1603450796161540132),(970,229252201357353),(972,1333094629511577608),(973,68724980097053),(978,119686054439279543999332385),(979,1134992872366907445),(986,1139538264174731440),(987,69825901289513),(991,1396185707835727894),(992,94569275629705),(996,66524480446505),(1005,73751264213560905136504969),(1009,76473782561597088164388905),(1010,9335047902374241239068),(1014,1387177408666705956),(1016,66524614664230),(1018,9335065929974206136480),(1020,1139540463197888669),(1021,1117012568181407864),(1023,170430141308978),(1024,123709958062225),(1026,139101979811997),(1028,4612230989719984816164),(1030,9261373532570748764310),(1032,208915598770227),(1033,22952026199),(1035,869295894964731965),(1037,1148557009912430780),(1042,238054401359922),(1047,869298094323564692),(1053,1612356293946564646),(1058,1121520017039032477),(1063,4685936917165254262831),(1068,1333162805674975270),(1073,77078282130749907755303060),(1075,139654620708951),(1076,1121531562716307637),(1077,66524480446484),(1078,136355080093737),(1079,140204511649982),(1080,544971293200973856),(1081,572023677492101152),(1083,1116972980930379896),(1085,572023677492043805),(1087,1035926876180766772),(1091,1139541010336301218),(1097,55617081739906142700634246),(1102,1612349146650951721),(1107,9335169517714511872120),(1109,170430141284371),(1111,77077322904563873509294228),(1115,175926223011869),(1116,1540287703718486098),(1117,1720444885033271358),(1118,210015244755038),(1119,188022797295638),(1120,14362632313),(1121,208930027315308),(1122,1148524020670759074),(1123,1720444882952806462),(1124,3416421),(1125,9408812373322977894598),(1126,3383639),(1127,4685896368825353682976),(1128,68727664902226),(1129,3383607),(1130,210015244755041),(1131,3416445),(1132,4612235510914549776416),(1133,4612235516962065334304),(1134,4612235510914549915680),(1135,140203706269907),(1136,11806353092076257116189),(1137,66498963579883003948712076),(1138,1589840493758890006),(1139,1819512527936544812),(1140,9150202127933975830577),(1141,1540282755446104086),(1142,170428463489046),(1143,170430141284405),(1144,1148557009912430812),(1145,22817726484),(1146,9408839395470833500310),(1147,3383679),(1148,609136020754362200886062203014),(1149,69827377405981),(1150,47833453961266),(1151,1040471),(1152,71334740735372763992096820),(1153,134702322122872),(1154,23893540900),(1155,1013430876867502273),(1156,101716972797992),(1157,196819964190790),(1158,3137657),(1159,1148557009576755388),(1160,180324604878853),(1161,36875853429412795251048468),(1162,3121473),(1163,1148557007965921461),(1164,1121523865060114472),(1165,311994441502525245713119985710),(1166,1013430876934242449),(1167,4686035998008270110752),(1168,7969822188495558549640),(1169,101712879058984),(1170,3121461),(1171,169329153187869),(1172,23891435556),(1173,3416405),(1174,2892117),(1175,11363757328498919055401),(1176,3579091736498885148704),(1177,93096623288861797659353129),(1178,3514721),(1179,3579091724402914983968),(1180,1445708813008764960),(1181,19647332235247982129578025),(1182,1873550777608962080),(1183,1139547611432943800),(1184,1400655221797306397),(1185,115465033918161135642271766),(1186,1139516821281816738),(1187,238048294379556),(1188,436900846270414868),(1189,1148557009576886460),(1190,1720444884831944769),(1191,3137857),(1192,53332152852509),(1193,160950945671151468505186172948),(1194,1112492474403037332),(1195,314465182133603519358027825172),(1196,114907488952417),(1197,792375319292019495444523851813),(1198,136905774579798),(1199,136905640345652),(1200,139104060145843),(1201,101709120962600),(1202,262470492037476332793191841836),(1203,15089733905814147612676),(1204,1121530462735098040),(1205,58488181990141856815126896510853546016),(1206,1333091880732508167),(1207,9076901584935490994326),(1208,3088693),(1209,1860055372158091323),(1210,66524010545172),(1211,66526963572784),(1212,2398355985747843219478),(1213,1148547662855143593),(1214,139102919237789),(1215,1441256895997812768),(1216,963872030854643752),(1217,972883634532098184),(1218,3416373),(1219,139102986592444),(1220,139102986543292),(1221,139101979771037),(1222,45083399585812),(1223,1148557009912176828),(1224,369324309858254868),(1225,7248560210),(1226,1711436585125773332),(1227,53879626866708),(1228,53331682918420),(1229,1724914395571945504),(1230,22817431572),(1231,1909594965038891037),(1232,3514709),(1233,1148554810553598136),(1234,1121531562716209321),(1235,810736450055700532),(1236,963858837386477632),(1237,9187347844601851707528),(1238,180326416850961),(1239,1148538315932745878),(1240,3088705),(1241,2629753),(1242,544971293200875552),(1244,9187347846801680384148),(1245,3383655),(1246,2941285),(1247,1720444883154198590),(1248,9335052421375286984858),(1249,9335065933273479381197),(1250,1148554810553467064),(1251,9335065910730269368468),(1252,139104060407987),(1253,2793593),(1254,1612345298024652847),(1255,170430141308966),(1256,1071984266475577509),(1257,1139516820946288797),(1258,4611978786491584528416),(1260,69827377963068),(1261,169882936098876),(1262,5172603779724764302148122281754800),(1263,4686035980413802266662),(1265,1396185707835703334),(1266,4685765761686709780512),(1267,4686035980413936566304),(1268,7969822190145429897349),(1269,68009198652320438912565405),(1270,963869287646052404),(1271,193520556818497),(1272,274854729019115366590001463342),(1273,1333156202632519718),(1274,139102986444973),(1275,3449175),(1276,572025877991907393),(1277,1139547610023649464),(1278,1441221706257014832),(1279,436900846270414856),(1280,544992182982221841),(1281,1148557009711120606),(1282,572008833883791398),(1283,1044934630695026821),(1284,3911083585281550499844),(1285,208923115102330),(1286,71637414930176079903924360),(1287,1139514621721690274),(1288,1720444885033271361),(1289,210565000568892),(1290,169328817643556),(1291,1878069772278399036),(1292,9335164993771436155048),(1293,4575283464424686755886),(1294,70126220933327874010955926),(1295,170428463489062),(1296,195719646847017),(1297,3914970574576625223016298763239456),(1298,9408979023552426016954),(1299,69827377963105),(1300,209465488941153),(1301,95668787273862),(1302,74357719601440902301991080),(1303,69827377766480),(1304,228704928907296),(1305,3514711),(1306,92915846799425),(1307,1148555358362910895),(1308,1720513054888411198),(1309,1333094629981364262),(1310,1720497661725876289),(1311,1396185707835727910),(1312,76473634987712128990462130),(1313,1918587497101152796676),(1314,114856734558500736306462780),(1315,572025876515127325),(1316,307041168638452088749129244700),(1317,208915733127228),(1318,572025878662758438),(1319,195720317935657),(1320,195728974979113),(1321,140204444541150),(1322,69827377643580),(1323,68727664689212),(1324,2785331),(1325,74357719601440902302318798),(1326,9408708771837098868896),(1327,4612235510912603635741),(1328,1148557009912266936),(1329,19647332235247982129446932),(1330,8781695134059420057773),(1331,130857454665901),(1332,136905573982401),(1333,69824827408437),(1334,1135037963552030924),(1335,101716705206406),(1336,1148555905367113890),(1337,9002839869819178000541),(1338,3514697),(1339,572025878662783014),(1340,3121172),(1341,1711554783766609940),(1342,1135037963551768748),(1343,193522570108960),(1344,170434436251686),(1345,74357940935341591244529842),(1346,463903750525173801),(1347,2785429),(1348,68010231742057156204273716),(1349,1139534415481471191),(1350,53331682918408),(1351,68723503702036),(1352,13209264933140576059430),(1353,68723503685652),(1354,1711554783767003156),(1355,1441205211435089980),(1356,869298644079460514),(1357,27985420348),(1358,53331683229728),(1359,12886466733),(1360,1950162546862833712),(1361,1071986469257322701),(1362,1148524019194282141),(1363,1148555359906750654),(1364,9002839869819446468756),(1365,614083548268930287712624230520),(1366,1860056471401144342),(1367,3416084),(1368,1121530463204991160),(1369,1720444882952634419),(1370,27985068052),(1371,3210102802481169088534),(1372,66524816048157),(1373,1148557009711120574),(1374,869298643609600157),(1375,1148554809747972277),(1376,170427859386390),(1377,1540278906014556182),(1378,572025876515356704),(1379,9076770979996205498463),(1380,9076770979996205047831),(1381,208915598377011),(1382,229256563433501),(1383,9371909852130196578344),(1384,1927609364018274324),(1385,170434436153382),(1386,7674566190327676371077),(1387,208915733127276),(1388,9076870067985173766183),(1389,936841641964216462),(1390,1535784102480298022),(1391,13909417045359224954921),(1392,66524010586141),(1393,6198763607988143710295),(1394,170428664815654),(1395,22818234450),(1396,19647332235247982129479712),(1397,572025878662783005),(1398,193520556818509),(1399,810733703222796349),(1400,1612451401232195625),(1401,1121531562716496053),(1402,8523849815),(1403,99141657449580472465145860),(1404,68727664451613),(1405,139104932913336),(1406,130857454641328),(1407,58337681387915715420618897),(1408,77076142290422957662797969),(1409,9002857887516893552808),(1410,9408708773487171616928),(1411,869299194036486289),(1412,262466865186185465618499870747),(1413,1616862093402554430),(1414,136905574113464),(1415,5503582216),(1416,1121520016703291573),(1417,3121509),(1418,74357239914028594649227462),(1419,9076811514592278274246),(1420,195735887052820),(1421,76473782561643824523026564),(1422,1121520017173250208),(1423,51682885156884),(1424,869298644079460476),(1425,139104932913333),(1426,869295895300382880),(1427,572025877656207380),(1428,314470321470415540720478142508),(1429,4612235511461017100317),(1430,3800421130838011592726),(1431,1013431976379154592),(1432,136904701575352),(1433,140204444541109),(1434,9076798002144061571207),(1435,1013431976714764495),(1436,9076798003793396162710),(1437,1148541614803321039),(1438,1013428677844263072),(1439,1013428677172789405),(1440,8302021240249377882269),(1441,1144052858179518559),(1442,563017027993051177),(1443,1144000075715223573),(1444,3481957),(1445,972878685320429701),(1446,16711950505),(1447,136904701649080),(1448,117659825152052),(1449,8523595863),(1450,1387141674136125481),(1451,544992186069606422),(1452,519972560624343503778511660765192823193644),(1453,1121530463137497257),(1454,572025880273731646),(1455,846777897163235461),(1456,170428463538214),(1457,2072663),(1458,9408911461310067622054),(1459,140204511650014),(1460,1071983719337214115),(1461,9408965512751396298927),(1462,140204444541112),(1463,1067447680156934276),(1464,127558852305022),(1465,8302021240249378193558),(1466,8707800057628622971040),(1467,9408852906269715513494),(1468,180325276000273),(1469,1144013271868620821),(1470,9298023808193663434908),(1471,1148555360442638399),(1472,6308945942),(1473,130855843790957),(1474,196819964190758),(1475,38387195094804027274428424),(1476,9408852906269715611798),(1477,14362534021),(1478,140204444541154),(1479,8301827554674377588872),(1481,196819494297638),(1482,9408947491206262562978),(1483,1135011022027219100),(1484,1720444885033402430),(1486,572023677492002848),(1487,9408947485158747242658),(1488,4686035992508765700128),(1489,68727597441053),(1490,7047444454062500708488),(1491,2785491),(1492,1035913683047718933),(1493,9335178503470605254818),(1494,23892107362),(1495,1603468396938592437),(1496,229260792365237),(1497,9076766473646993752159),(1498,229252201357332),(1499,1035926876180611113),(1500,9335043396581497151656),(1501,833264895163629620),(1502,196819964190761),(1503,193520556793888),(1504,126457663250575),(1505,1860056471401119782),(1506,572010485097414688),(1507,9408947485158948569250),(1508,14093884496541143916583),(1509,1585336894333083680),(1510,1148557008100319422),(1511,4685909895567288565780),(1512,77078171589914098054824056),(1513,15976492714780099256361),(1514,1612345298024710185),(1517,981897982156210240),(1518,62870636594536924620849285),(1519,170432557203494),(1520,8302016732800855998516),(1521,9187514495383337353363),(1522,139104932782273),(1523,186937780977702),(1524,25502392427),(1525,208915598417979),(1526,208915598368797),(1527,9408965508355497582782),(1528,1720444884831576111),(1529,227056064118871),(1531,1531394301769334804),(1532,37480722203628425615786028),(1533,37480722203630075017445425),(1534,37480722203628425615786033),(1535,1396185711593791535),(1536,105565935607982),(1537,1013429776952918153),(1538,23891632164),(1539,1139542110049312935),(1540,8458074321772422896898226222800942),(1541,4464404833901505413142),(1542,1396143375564267558),(1543,98967388610612),(1544,208915598286893),(1545,27985420365),(1546,1612345298024325127),(1547,196819493986351),(1548,9408974506756511072358),(1549,8121057383),(1550,66527702081572),(1551,108211847827261846859669536),(1552,869298644079050780),(1553,170428396429350),(1554,1639378441399312433),(1555,170437120507942),(1556,1148545463832150192),(1557,23891640423),(1558,195720317837317),(1559,1148557009039663285),(1560,2150098845719558045365482402496518),(1561,572010483352510493),(1562,7261672128610333039211373182681154),(1563,1720444882952659003),(1564,140203236507838),(1566,631425893781221133862915473570),(1567,11806488233050628382752),(1568,1148555359436914878),(1569,572025880273756222),(1570,544961945942671368),(1571,2150098845719447346883892655210500),(1572,544996034963906582),(1574,193522570109008),(1575,27985059917),(1576,972895723387936791),(1577,1144020420103487504),(1578,2916459),(1579,1148557009711014095),(1580,1148557009576493229),(1581,9408978994413287415970),(1582,1711554783766782029),(1583,33551602663459632861003820),(1584,127557308907629),(1585,14905446628855839596585),(1586,981902380337037398),(1587,38387896201692564689485856),(1588,19647332181198188725927944),(1589,9408947493957323702462),(1590,2785371),(1591,9335169515514481582200),(1592,106115355779234),(1593,463909247747694600),(1594,22013337608),(1595,56627600588808),(1596,1616814808764809224),(1597,196819494232105),(1598,999917878961037335),(1599,1148544911525945506),(1600,113261375807631),(1601,3416146),(1602,21542969404),(1603,1144052852139499615),(1604,3416301),(1605,76473782561661418252648610),(1606,572025878662840352),(1607,1148556459015676111),(1608,2941239),(1609,197366498344998),(1610,1013429776952729733),(1611,860289795288826018),(1612,1121530463137570985),(1613,9335151504415446786222),(1614,14499618259234564980780),(1615,25503432811),(1616,106113677393948),(1617,1098981675520778292),(1618,1035907085978312785),(1619,9261364504478491115668),(1620,631423777755100336306609701014),(1621,9076798001593969721415),(1622,9076798001593969074199),(1623,1540282755714834454),(1624,229260523905149),(1625,7121271974300132548756),(1626,869298094524858513),(1627,195719646912557),(1628,175928370536496),(1629,1121531563521933527),(1630,1715907196182986784),(1631,74357498236005667501834374),(1632,40878142403238244656329589621535522848),(1633,2891796),(1634,31132238211055851418157064),(1635,1396185707030372393),(1636,2547799),(1637,176478126587936),(1638,93699942347398218380722214),(1639,69823657410009289765077124),(1640,1720444885033402462),(1641,9335065932723052249140),(1642,66498484090639526938181777),(1643,1148555360443285679),(1644,1148554810553598168),(1646,1585447395251576864),(1647,15089670863666976956420),(1648,66526963810336),(1649,66526963695648),(1650,13209309965286008807456),(1651,195721459155021),(1652,193520556695584),(1654,139104932913377),(1655,1396172513696170031),(1656,1396172512689307655),(1658,110629920931005528656953382),(1659,8302034753247350751377),(1660,544988885588361276),(1661,9408902454111483855017),(1662,1148538315999994054),(1663,1333101226849804296),(1664,3407993),(1665,1139547611432681641),(1666,68727597588540),(1667,193520556679200),(1668,169328817643561),(1669,131407076188294),(1670,6912983127),(1671,119859250946199),(1672,136905573982392),(1673,1585320401456857105),(1674,1585320401457127453),(1675,2891858),(1676,136905574121687),(1677,999917878962077875),(1678,106394253839212728713723936),(1679,101167217483897),(1680,604180027954741832651686281364),(1681,28790374420),(1682,391848905736101929),(1683,1441256895997812796),(1684,126457663250569),(1685,609136020865042665328319053961),(1686,66524010586132),(1687,756683908745666600),(1688,196269738205225),(1689,139102583685172),(1690,7969822190145429971077),(1691,122113314174702018139258909),(1692,27985199140),(1693,25703465047),(1694,972878685320413319),(1695,73751264213560905136504964),(1696,103912372674681),(1697,76471679362596846855012512),(1698,423386197285642262),(1699,1144051206965936192),(1700,5172640922157994983524606187921570),(1701,136901613322292),(1702,75264155684703894810968198),(1703,83722024154955344087973954),(1704,195719982391337),(1705,193520556818461),(1706,1540287703718486038),(1707,4686022487209387999264),(1708,37480722203628425615786021),(1709,1148557009912316094),(1710,1071986468653228208),(1711,10478448724796764299284),(1712,106115624304809),(1713,14020966716623856967712),(1714,572025880273862718),(1715,1013430876934627488),(1716,991314),(1717,869298094323605664),(1718,123314344702294604793872450),(1719,609133602681357510002217107588),(1720,66524614541334),(1721,66524614639638),(1723,77078356174464369454448802),(1724,169328817643540),(1725,96716463925156081215733777),(1726,1121520017173348545),(1727,1013431976714764481),(1728,1013431976714764445),(1729,369328158350393373),(1730,140202632265903),(1731,1387177408263856148),(1732,436896998113910806),(1733,53332153090077),(1734,1531394304520994857),(1735,11806479192865823432736),(1736,12618969113984703447062),(1737,117660630065216),(1738,238050777505840),(1739,140202833731774),(1740,17047216301),(1741,1121531562716496083),(1742,67628085788694),(1743,1387144422915194909),(1744,8302007716804031594644),(1745,9408979025199747293346),(1746,463918595878404137),(1747,1139541561568633005),(1748,1148552610657870031),(1750,534848433545741432216198643844),(1751,4058747601065332752406),(1753,1148555359436939483),(1754,7674714826158011170952),(1755,66526292459573),(1756,1130525566757953671),(1757,196819494297641),(1758,69827377963102),(1759,122604070346873),(1760,1139516820744904864),(1761,118209647952019),(1762,9408852908468806017232),(1763,70124818809619494066225312),(1764,1071986467646464175),(1765,1013428677844263047),(1766,1139534415481462938),(1767,972865490509791241),(1768,1148545463832068262),(1769,1441221704109490224),(1770,314468809833471633322033012780),(1771,1013431976714764493),(1772,1008928926910300366),(1773,1135026966690889852),(1774,136903694680233),(1775,1008899235062554720),(1776,1337638912679886886),(1777,1711437685778194461),(1778,7121258456904314945672),(1779,1711436586065240109),(1780,1035947774888738918),(1781,1148554810553204905),(1782,1878069767647412269),(1783,53332153090113),(1784,22012485711),(1785,140202631618623),(1786,51682885484597),(1787,125730683595907181408682001),(1788,6510272577),(1789,136904701386933),(1790,196819494019113),(1791,1148554810553540792),(1792,1387137825643855877),(1793,1441221704109490208),(1794,1148557009576632508),(1795,1013406682913554568),(1796,9076901597031260020902),(1797,1148557008301646014),(1798,65894242622850078675615876),(1799,66526963810333),(1800,1441187618040913952),(1801,9002961468658854166676),(1802,1396172512689463318),(1803,1013416031782633648),(1804,108211995432745131888222249),(1805,140204712976574),(1806,14093884498193632993367),(1807,27985616978),(1808,1139547607808778304),(1809,6912925737),(1810,1860038328989302806),(1811,441381903896182804),(1812,196819964190807),(1813,140202833797265),(1814,1144032512986611838),(1815,98966516703367),(1816,9335047910077265846336),(1817,1144000075715584033),(1818,170430141087763),(1819,7969961814929628725395),(1820,66526963277841),(1821,72240106916522971331068040),(1822,7121271967703197057160),(1823,139652338819167),(1824,69827377766417),(1825,85771571437601),(1826,1639505985754783820),(1827,981897982155816976),(1828,22012829766),(1829,9408852905719624155286),(1830,1013431975707672733),(1831,1711436586065338413),(1832,11806208965891655467037),(1833,14093884495994609451030),(1834,262463237744544753136515039236),(1835,8120827974),(1836,77076142272404161106804893),(1837,3088492),(1838,1116979029250982008),(1839,262463237744553761983627837444),(1840,7221349945046266723085095981826092),(1841,69825498456124),(1842,963862685005815845),(1843,1134986279256858705),(1844,262470492037476332792856092678),(1845,227057674674241),(1846,136905774579814),(1847,1008926177124515936),(1848,262470492037476332790507159556),(1849,3137623),(1850,4686017966015225528349),(1851,180326417227855),(1852,9298280536465321476220),(1853,1387137825644027924),(1854,56628405936148),(1855,8560118009301034123397),(1856,9408843898519966613556),(1857,1144006668691431464),(1858,8191327264454791561351),(1861,77077322904561673680732317),(1862,1148544910385029229),(1863,2785367),(1864,534850247008262334054359171206),(1865,981897982156111924),(1866,77076142290422958132576416),(1867,56628405993513),(1868,9076870067985174806567),(1869,57730008154594898541330440),(1870,169334790332452),(1871,869283245211426837),(1872,843863),(1873,1035923583149596809),(1874,139104932782264),(1875,1148557009912258744),(1876,69827377766487),(1877,3088404),(1878,981897982156013608),(1879,423386199231971366),(1880,544988885588361264),(1883,991319),(1884,208915598770267),(1885,1139547610023395491),(1886,619028357324096069213833412762),(1887,1697926884815781926),(1888,1004372544012664870),(1889,1396172513494843433),(1890,15089914069593136472110),(1892,1112492474403037348),(1893,9408979010356273127603),(1894,14647106653327127003140),(1895,1135000024628928636),(1896,139104060407869),(1897,262474118076930293647676858374),(1898,4612235516959112183837),(1899,14905541226988472623148),(1900,12102036977843975651398),(1901,54503033613510661694807245616028237894),(1902,869298644079485090),(1903,14905446628856040955950),(1904,6198808639032118452264),(1905,3025504746359159422981),(1906,23891599396),(1907,103911969529885),(1908,140202632265839),(1909,9408978994411810865312),(1910,123705863176220),(1911,235851754487873),(1912,9408965512753544028359),(1913,1121497474097553571),(1914,1044941228771451043),(1916,1387144422915194925),(1917,76473782561597088365715497),(1919,262463237744585288282276012038),(1920,7121298999747663904928),(1921,70427898814747243195924628),(1922,69823657410009292986064976),(1923,9076843046387410395302),(1924,9150598491985956544632),(1925,609136020754362200886062203079),(1926,1139530566855147724),(1927,227056533954630),(1928,9408965513853054943334),(1929,56628405936157),(1930,9408956494009484279928),(1931,140204511649887),(1932,1008928926910218396),(1933,71939609662750368669941926),(1934,229256563531829),(1935,1148557009174118615),(1936,69521167538533175026442372),(1937,7121271971552024608925),(1938,5839003701),(1939,1121523315305283753),(1941,1135034662265421999),(1942,794711),(1944,1035947775090065607)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2753348 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2a2205c2951de5 0x2ada247c5671dea 0x724230829f07a6 0x3400b871d0a9b) (w 0xbcc072848f0026 0xbcc6ee448f8152 0x1d0425180a9136f 0x4c00b800d091e)) (q (w 0x275e6988d50891f 0x3400b848f0e3a 0x66471e448f8026 0x56c67149e18336) (w 0xf9424e415b8a16 0x19cc33a85e90b3a 0x12ac40c4ab78c06 0x1f4450483f7100a))) (q (q (w 0x85406280c7031e 0x57c55b80f3081a 0x1ff406d80e102ba 0x18443c38541101e) (w 0x5c1c1872506ca 0x6a079c00d0026 0xc540bf8d79018a 0xbbc14a8d61076e)) (q (w 0x3cc16e81c90fde 0x1d0414f80a906ca 0x1e4434986f31d6e 0x3424788770c22) (w 0x160a079c013002e 0x1a14504876f12e6 0x103c0d681af0ab6 0x14cc615853d07e6)))) (q (q (q (w 0xbbc14a81ff00ae 0x1fbc06e80e1039a 0x3cc39e82db143e 0x203c3fe819b0332) (w 0x1e44379829f0152 0x1e144dd87871192 0x21dc308878f14ea 0x4c00b800d091e)) (q (w 0x57621883e481e7 0x2a410ac2e51a3d 0x11ca247c8190fe6 0x3cc247455b9a0a) (w 0xd342fc8ca28fa3 0x7bc57147fd8fe6 0x3400b86ff1006 0x1f4440a880f0026))) (q (q (w 0x1fcc05482e50ffa 0x139428540f381e6 0x31ec4de8d508fa3 0x1fba55bc0f3137b) (w 0x102e0548ab70816 0x1dec1b28189160d 0x278438e805f0e7a 0xfc43c880570de6)) (q (w 0x5c20588770c16 0xf442238013001a 0x200a1f8c0a901e6 0x123c40a86ff1c46) (w 0xfc43f980a90ffa 0x1bfc0f788028817 0x21da4f0c7f3101e 0x102c3f789e1091e))))) (q (q (q (q (w 0x3400b83f10ffa 0x1dea1f8c0a90026 0xa640e481eb00be 0x2d341db871d04e2) (w 0x1b143d6866b06ca 0x3400b87690eca 0x163c054818d0026 0x3aec40c862901e6)) (q (w 0xf4448583f1100e 0x102e07984f10b1e 0x1ddc4de8b4d0fdd 0x102c3928dff0bee) (w 0x3cc009800d002e 0x67a205c3f1100e 0x230425084f919fa 0x2a41f88807031a))) (q (q (w 0x5c006840b10ee 0x4c079842307ca 0x2434668419f8a82 0x2d8c276848f9032) (w 0x3c4278848e89db 0x20742c784ed0e82 0x201c2058877033e 0x4c006801707e2)) (q (w 0x31ea0cfc0f30152 0x1c7430587851376 0x67c17982ef10ee 0x4c006801701e6) (w 0x13e459740f38152 0xfc6661850a833f 0x1e1c49588d71529 0x1b04371440b8c1e)))) (q (q (q (w 0x34c659448f8dba 0x13b60cc80a905ca 0x1b062ff849f0925 0x25e238ec2f51d4d) (w 0xee23fec29f064e 0x1b021e1c3b30786 0x1adc0e8490d89f2 0x13cc59a41d1879e)) (q (w 0x1ade0b78ba0879f 0xc14106838906c1 0x17242e38992937b 0x1d024f0c6431327) (w 0x1d0254ac0cd01aa 0x123255bc06700c6 0x2822571c92b130a 0xfcc1f78c4f07ae))) (q (q (w 0x6c40ef8cf4965f 0x19fc31487790d5e 0xbfc001833b0da2 0x15243b1825c8007) (w 0x97646b864a83bf 0x2b2c5aa42ff8e06 0x360a2a4c98511ae 0x14cc60f46d18666)) (q (w 0x24ac46489049597 0x2e6e0e48ac09723 0x2cb2574c32715d1 0x2c72596c1c907a6) (w 0x10fc24a4ba1889e 0xf7458a443b8876 0xc7c72a4b158c0a 0x202614f880897af)))))) (q (q (q (q (q (w 0xd7e0a4835f02a1 0xe825eccb0318e1 0x2ce20bac32d02ea 0x128c5794bf589e6) (w 0x2a1614f8a849877 0xdca188c16f0621 0xdce36a896518c6 0x3a4a625cc5d19c5)) (q (w 0x328e25684330826 0x352c5778a131421 0x20dc5f28d329427 0x3a946994cb39092) (w 0x10c424a4cc39092 0x13dc6b3852501f2 0x33ae02f8b8699b7 0x2161fe84c50109))) (q (q (w 0x1114188805f090d 0x12444008b1d0f76 0xdbc65f80ed079a 0x2d345a7881f01f2) (w 0x20dc004800b094a 0xf642ec85fd061e 0x2844563883c81db 0x284a1fec8f71cd6)) (q (w 0x200403384d51d22 0xff438083110f76 0x207c425836f197e 0x1fcc5a68b4f171a) (w 0xc3c41b8009094a 0x257c2ed85d90bfa 0x273a076c0ed07b2 0x21040e4883d0792)))) (q (q (q (w 0xf661f2890c8793 0xf22137c26f012d 0x176c4918c8f07b2 0x12943048cd90c4a) (w 0x3b418788370012 0x110413743c98c7e 0x20040338e070b86 0x9c413c87bb08b6)) (q (w 0x2c2c5de426f8012 0xd6080803487b3 0x106420d841f0a5e 0x29b453385bb0372) (w 0x1eec0b78cea8373 0x42c29743fd88b6 0x29b42dd81b90836 0x18fc252826f07fa))) (q (q (w 0xdc41ec858d05ea 0xc3c41b86091246 0x21041e4884b0c52 0x3b6252862501da) (w 0x257c30d85ff1a65 0x3b625280ed1092 0x1054297810b0069 0x194c1608419083e)) (q (w 0x15841f240358cae 0x2429780f90a3a 0xd42f480ed0c2e 0x34cc66d8a8b1d26) (w 0x21242528cc305ea 0x2a2c749845512be 0x12946618d3319b6 0x31cc42040359092))))) (q (q (q (q (w 0x9e402f83cd07ba 0x62c07c87bb092a 0x34cc085cb3d09ee 0x32cc491803519a6) (w 0x129430488491986 0x248c252810a806b 0x2e82085cd4b0c12 0xd435b884b09f6)) (q (w 0x6e6085883d1a96 0x45458e84410139 0x100c2528067192a 0x1eec13c81b8813b) (w 0x352c3048923013a 0x210204ec10b1716 0x1c044dd80b91b76 0x1eec5778279072e))) (q (q (w 0x2740b3818b0302 0x248c252810b107a 0x3b41b786190c12 0x210204ecd4b006a) (w 0x1afc05c81eb0392 0x9e402f83970e0a 0x62c0c087bb15de 0x182449184a502ce)) (q (w 0xd4076836f0c32 0x3314420410b9a96 0x9e402f816f0ac2 0x21454441b986de) (w 0x20f2137c00b01a2 0x26ec71588411b76 0x12941cb87010172 0x5ac01a8aef06de)))) (q (q (q (w 0x107474942c18faa 0x200422d84f5014a 0x279c42582c104e2 0x9bc3ea8aef02d6) (w 0x42c0dc87bb00ce 0x352c30c836f013a 0x3b425286091246 0xb4052409d806a)) (q (w 0x62c033845b023a 0x2d3440f82790f76 0x30aa085c271094a 0x20f2160c79d0eae) (w 0x19bc711854f04b2 0x12942fd8dff0bae 0x2d3440f80ed0012 0x212a1e4cb4f1082))) (q (q (w 0x146c57783c9158a 0x27401a81670302 0x5bc57789e687fb 0x200422787bb04de) (w 0xddc01a84a5163a 0x1eec69a8aee8833 0x1ec438483110732 0xddc20c84d50cce)) (q (w 0x207c01a84a50c52 0x388c41e4419969a 0xf261e484f90883 0x21041fe84191096) (w 0x42c5a68b4f103e 0xf2440f410b813a 0xf265a78841169a 0x1aac56a808d0f75))))))) (q (q (q (q (q (q (w 0x2cac5ba86f1012e 0x1f5420e841b05be 0x9bc74981c90706 0x24421883909ee) (w 0x269c5a580db003a 0x207c41b84a50a0e 0x2d3c4208533169a 0x42c1e4884b0c52)) (q (w 0x328c26a8035013a 0x176c47c426f895a 0x17fc6888b3d04de 0x2d2c0048b4f1716) (w 0x1294283810b134e 0xc141c6409d813a 0x59c52389a68217 0x1154422852f0faa))) (q (q (w 0x20f427b84f31d26 0xd4252850711fe 0x6e43dd4035813a 0x35f440088370373) (w 0x3b404e84a5006a 0x19ba01acb4d103e 0x11542d88e930c72 0x6e2137cb3b0a4a)) (q (w 0x115429789a70316 0x2cec13784f51d26 0x207c01a884b0bf6 0x141c076809d169a) (w 0x17c6394035894a 0x207c2b0884110fe 0x15845db409d969a 0x13e40fe883c81db)))) (q (q (q (w 0x207a0dcc4d51096 0x210c0f780ed81da 0x135469d8a1083fb 0x7f418788370372) (w 0x9be699884883fb 0x46a0fec47b03fa 0x2d342b08f211a56 0x146c01a85ff094a)) (q (w 0x284c30f85db0c4a 0x334c42484d50372 0x12b427b8e93098a 0x7f441e85ff094a) (w 0xe360c5891c83fb 0x21021e4c2790d6d 0xf245dd8b4f0f6e 0x115474984f3107a))) (q (q (w 0x6e4304852f1ace 0xe343dd8b4d103e 0xc421e4c4a503fa 0xf244d38a11129e) (w 0x6e426a85070706 0xe343dd8b4d103e 0x2220dcc4a503fa 0x108442286590482)) (q (w 0x3a4c1e584550b0a 0xd46998a8b09ee 0x7f40dc8849071a 0x3a43bb4089894a) (w 0x176c24b8b350373 0xd425285ff1a22 0x2d3c42084410112 0x36ba01acb4d103e))))) (q (q (q (q (w 0x19bc420858d0392 0x27466c85d716ce 0x20043dd82790bf6 0x2d3440f84a50112) (w 0xd40728d4b06de 0x212c35b826e813b 0x352c13c847b013a 0x22440087bb006a)) (q (w 0x2765a6881f094a 0x1aec24a88d31501 0x7f663981eb079a 0x2e442081c900be) (w 0x382405c426f92be 0x2e1c0e088410ac2 0x207c13c805f18d2 0x1c0447b86650b1a))) (q (q (w 0x207c13c8629073e 0x2cd464783e48793 0x176c30c825916ce 0x7f21fec5ff0bae) (w 0xff405c88410392 0x18fc1e4884b00be 0x27441e85ff04de 0x352c0b7827906de)) (q (w 0x200440f87bb006a 0xd604484a5169a 0x2aea044c0eb0371 0x87a04ec5fb1802) (w 0x2bf474041b984da 0x212438e8d3283fb 0x19b404e898e84df 0x24ac5f3409d9d02)))) (q (q (q (w 0x2ef43b487610de6 0x21042c681c90793 0x32ec04e85610d42 0x9bc40f83650bf6) (w 0x2764248d3312be 0xa3426485851201 0x85c5128e81131e 0x17ec32f8609013a)) (q (w 0x368a04ec8491a66 0x276424809d0fe6 0x263c2fd87f30095 0x34cc04e8d5b1d02) (w 0xdbc1e442179092 0x386c42089230392 0x17ec55d858d0c12 0x212404e8217106e))) (q (q (w 0x24d43ad409d9986 0x7245ef83d8842f 0x9be5de87690de6 0x1c021e4c8ff1079) (w 0x2d8c42443d9955a 0x20f44af84b687fb 0x231c238441987fa 0x24ac47b83710883)) (q (w 0x121e28787470e8a 0x20dc0bc809d1096 0x17fc42484a3032a 0x6563ea83fd107a) (w 0x274248c4e71095 0x257c68c4195832a 0x14761fe883d0ac2 0x2fe20c1c1831969)))))) (q (q (q (q (q (w 0x31b46158acb1a0e 0x23244dd874b19fe 0x1c4438b86c51256 0x31b230bc71b0e26) (w 0x128c41e461b925a 0x1d4a355c3fd0caf 0x28244b285390396 0x6ac2248bfb07ae)) (q (w 0x31dc11183f307de 0x7242998c690c2e 0x14f465b80028c2f 0x1bbc46486f50eca) (w 0xa9c4f189e50dd6 0x1a744cc40038a66 0xf9c660845f0006 0xe1b88843079a))) (q (q (w 0x29d41cd8cb71cc1 0x1d843b387091192 0x16c001854b0ed2 0x20e45e2861700ba) (w 0x16440e485331086 0x5cc1b8826f0b1e 0x2744258195026e 0x14744208419103e)) (q (w 0xff441e85ff0d56 0x17fc355893f1776 0x212430483fd107a 0x334c09f8e928007) (w 0x2f8204eca8b167a 0xd441f4195889e 0x14a2001c00307cf 0xff659e8e4d1512)))) (q (q (q (w 0x6e220cc2f11e4d 0xc142e285c30486 0x1eec02f83aa8373 0x16f42be8c2a8a3b) (w 0x11c04b46178b1a 0x170405080a50b3a 0x23141c482430482 0xa640c483b9076e)) (q (w 0x1eec53a8b788487 0x16c45de82430ece 0x335a355c7f30b1a 0xa9472a46b78712) (w 0x31fc2b081fc8deb 0x7f63f9859714a6 0x3772388c17f1cb1 0x19ba38ec8470946))) (q (q (w 0x90c22c85b11d02 0x1bcc61347578fe6 0x2c3c38d86710ba2 0x112c02f89ad0d56) (w 0x175c0e487570f76 0x21042518d110c4a 0x1c7440f85fb03fa 0xbcc4238035107e)) (q (w 0x2db45db41fd908e 0xe3c5dd8c0f103e 0x7f60fe883d108e 0x3b63128ddd01d9) (w 0x3752355c2f3108d 0x308c5ac471b8b02 0x190c32385810afe 0x1d9437988d70f5a))))) (q (q (q (q (w 0x1c7631487690ec2 0x24ac3d68c6d0cc6 0x20e45c287610eca 0x211c00186291086) (w 0x198e0e481fd1096 0x1d8438e892b18d9 0xa9c3938e5e8e3b 0x1df40e58b490b02)) (q (w 0x118c394872f11a2 0x1c6c61541cb98da 0x1bcc5a482df19ce 0x1c6e29987330e5e) (w 0x304c3abc7271411 0x174416e86eb1192 0x36c0e5871b08e2 0x152c1e683d70932))) (q (q (w 0x17fc30f85db0e3a 0x72431488431072 0x35b20e5c5330006 0x1c9c67388b903f6) (w 0x1a3c3b387531466 0x20f426f8dbb0166 0x163c2c885330396 0x210c41c81c90cc6)) (q (w 0x212c35588470006 0x2cc442040b383fa 0x2ce35588470166 0x207a0e5c16d0fa9) (w 0x211c35580b31bba 0x7ee2cd8a7c8167 0x212c0018ea90cad 0x2ce42380b303fa)))) (q (q (q (w 0x15542ab805514dd 0x211c05983e683fb 0x67a32bceb70167 0x198e1c7883f134e) (w 0x31fc14c851d1081 0x320228ec7f304e2 0x2242e08dad0b3e 0x28c040807d083e)) (q (w 0x1eec0c48459014a 0x195c41e805700be 0xde416c407d87f2 0x26b413e468f854a) (w 0x7a412882230d1e 0xe3c42181c90756 0x26ec3c886c50de6 0x18443c78a750f0a))) (q (q (w 0x32242e043ab8166 0x21042cb83f3088a 0x1e3c53a87870756 0x1e44362851d00fa) (w 0x198a03ec0b30c22 0x14521d5c83f08aa 0x11643dd868f82e2 0x165c2b446ab888a)) (q (w 0x29420f85c10b8a 0x1eec0c482430222 0xeac03e86ab135a 0x195c41e81db0fe6) (w 0x14743c7893514ea 0x182430887910d8a 0x2ef203ec84b0166 0x76c42085690c2e)))))))) (q (q (q (q (q (q (q (w 0x114c5c189e08487 0x280c31c88491d26 0x1eec121859716ce 0x6521d5c609135a) (w 0x2d9c41f86630c72 0x1f474082430756 0x235c4dd8a750a3a 0x1e143c786c51192)) (q (w 0x182430887910f0e 0x20f442586030166 0xab405d407d8cae 0x33f42e983e48487) (w 0xeae3ac8ad6855b 0x128428eceb71079 0x10d46518a028c2f 0x1e3c49a850b0922))) (q (q (w 0x124641f84450c26 0x34cc29085230139 0x111427384d28caf 0x1242269c657107e) (w 0x195c269884b0c06 0x5b467144919a66 0x3a4c26087d5088a 0x1244669883f0826)) (q (w 0x20fc4ac88488923 0x395416e44d38922 0x20f232bc5d108ca 0x6542578eb71e0a) (w 0x12be65184450a42 0x134a331cb671095 0x132c2588663095e 0x328c2488413095e)))) (q (q (q (w 0x134e5778ab8895f 0x258a288c4e70a21 0x139c425871100fa 0x198e14c838f0fe6) (w 0x198c355c173106d 0x1e3c49a850b0396 0x72e2228ce30c16 0x338c0e581710f75)) (q (w 0x38bc74241cb888a 0xcd46098b288cc7 0x18a44ec83830cca 0x198c0ae8cfd1096) (w 0x12a43c288f71072 0xff43ea8bed032a 0x20fc2918ca30a42 0x182c3c388d70396))) (q (q (w 0x124442484af1082 0xcd646f88ca8397 0x211a0e5c1cb0a39 0xcd21f3c1cb07ce) (w 0x5721fec4350862 0x328c2e98cfd0e6a 0x10c60e588470bf6 0x21047118a35103d)) (q (w 0x72c05988371086 0x20f40e588470e6a 0x37e441e44318862 0x20dc21884358946) (w 0xf9c0e588470166 0xf9c22287808863 0x212c31480b3106e 0x72c42380030862))))) (q (q (q (q (w 0x104c1f385070996 0x72c42380030c7e 0x10c62e88c8287cf 0x12be1b8849185b6) (w 0x33c2290c9cb0ab5 0x26ec5ea455b982a 0x1c6e76888728cc7 0x188c32c86f9110d)) (q (w 0xd6c4c58e930982 0x313c62646238fe6 0x167427f8f1e8e3b 0x1d9e223850a8eb3) (w 0x20e45fc877d89c6 0x14e4116871d0c7e 0x1e3c49a88c90a7a 0x182c3c3892b18da))) (q (q (w 0x1e7631f8003108e 0x1e743d6c5cd08e1 0x211c30587871256 0x1c6a3cec63f0006) (w 0x20dc74981670b0a 0x3c46698a8b013a 0x34cc3ce883f0c2e 0x1c6e31f8003108e)) (q (w 0x13e431a81950a49 0x211c699861719a6 0x33e23dbc63f0006 0x12c41b887f86de) (w 0x221e2c28659062a 0x11242238bf90ea9 0x5e43058ce30f0e 0x161c32c804b106e)))) (q (q (q (w 0x2704259821f0442 0x176c30188390952 0x167c3f98bcd1916 0x211c3198d331e3e) (w 0x2fea465c63f0006 0x24ac3aa839d18da 0x1e443c384470e12 0x20dc0bc860b19c6)) (q (w 0x161432c83150096 0x188c3ea88cb1d26 0x3c7c5e6859f06ca 0x34cc30187f31072) (w 0x232e31f8003108e 0x1fcc46588871d01 0x1edc41f8d330c06 0xc423871b1096))) (q (q (w 0x383c3ea48878c7e 0x34cc26a8e810992 0x18fc00188471096 0x127407d84929197) (w 0xf342d5890a81f7 0x176c3dd844b01f6 0x258c62c82931d2a 0x1f40258bc7103e)) (q (w 0x163430187f3106e 0x2d9c4208d331e3e 0x3562149c84b0c66 0x24ac3aa8b9118da) (w 0x338c21387870892 0xa4c0bc8ce10c16 0x3c7c2cf86230faa 0x20fc44381cb1196)))))) (q (q (q (q (q (w 0x20e438d884b0f6e 0x18fc00188471a66 0xfcc01e83da8397 0x1a45ee429387d2) (w 0x1fcc14a8f2280d3 0x112c67145ab85de 0x212238dc0b30c47 0xedc4e983651886)) (q (w 0x2a942d5884b04fe 0x5fc17780b30fe6 0x2245a845ab8faa 0x16ac41f86170236) (w 0x2405987d502fe 0x44a2d5c06505de 0x2400880eb01b2 0x14b41f3852881b3))) (q (q (w 0x210c06c89ec910f 0x16ac09b806505de 0x62438d87ba81b3 0xe3c06c8167134e) (w 0x16ae3018bc681b3 0x180c2d5804b18b1 0x22e476687208e37 0x1f52465c4df0b1e)) (q (w 0x136c4b2490189a6 0x62414c80a49217 0x8ae115853e921b 0x24b627984f71d25) (w 0x19ba49fc225073d 0x3524339494f8bae 0x9ac04b49cb8c66 0x27861b8848a939f)))) (q (q (q (w 0x60400580d10109 0x279e17a8832810b 0x27b61828235192d 0x50e0a18d290931) (w 0x1ea2509c5411869 0x232a519c5331a72 0x339c01f84671222 0x2e4c45c8e29090a)) (q (w 0x232426f83d31466 0x1d8c38a89f70f52 0x4ca3b1c5330f56 0x8ca099c06d05ea) (w 0x17646a6800900ca 0x128c2fe8ab1134a 0x173471342338aca 0x22e623a85d10f57))) (q (q (w 0x2902237c46f0c79 0x2d8c413463d88d6 0x24460b787c49197 0x269634880c51525) (w 0x27de44586910fb9 0x211a368c4610da1 0x396c309451d8a3a 0x12ae23184aa9467)) (q (w 0x1c663c388d70e31 0x25920bac27902e9 0xe6c325824d081e 0x29066b18beb0742) (w 0x1e3c49a8e7512d5 0xe0c6b8496b8c26 0x1dec14c8db494db 0xfa402b805f088a))))) (q (q (q (q (w 0x18343c78a7507de 0xf341ee87ef012e 0x2dc42cb8b690ac6 0x5c32f80f31016) (w 0x23041c48013001a 0x94c16e48c1918a 0x11b43bb425385b6 0xe6411486448eef)) (q (w 0x103c1f442298656 0x29d43c388d715ae 0x3342322c60b0f1e 0x14b2537c8bb04b6) (w 0x292a540c4a109e6 0x5941074915922a 0x83e2fa80b082cb 0x2e2544c5f51931))) (q (q (w 0x8c403b4a938bea 0x8c62ff8c3a80ef 0x1ea556c2e71621 0x176464d407b8422) (w 0x67e0c6819e9563 0xf3a4d5c2f11355 0x13fc1fe43cf88d6 0x4ce2b3813287fb)) (q (w 0x336a563c19b1a85 0x27b40dc4acb8942 0xcd627f83348373 0x317a4d2c3331349) (w 0x17d461e4ad58ade 0x2c3e1b68c0a9617 0x1ca588c0c71dc5 0xefc32b407382d2)))) (q (q (q (w 0x195e5f48a40877f 0x36ca520c5af1091 0x2a6c3c34b518c72 0x2da61fc84d096b3) (w 0x179c538825f0aad 0x113c221425f8c02 0x2dc647f88b48887 0xcc4067822d1429)) (q (w 0x1e1c46b87910d26 0x2df61068b7c819f 0x191a5c1c56710d1 0xf647014b938c56) (w 0x2e866c9885a87b3 0x2b525ddcc0d03cd 0x142c594825b0852 0xb6a5efcb5d19a2))) (q (q (w 0x360217ec2fd05f6 0x13e459a4be1897e 0x61448e4b358c06 0x2d8c44184a1098e) (w 0x2fb65b1888297d3 0x13dc2928f310d81 0x19642f485851bd2 0x2a2c26381450efe)) (q (w 0x37a20a2cbed093e 0x5142978d6708aa 0x2fb424f8a8b098e 0x52405a8be2828b) (w 0x2d624f851f11c6 0x2d46dc83e50d81 0x105420b86530bd2 0x127c54585f5098e))))))) (q (q (q (q (q (q (w 0x131c42240b587f2 0x1b0627b8b368293 0x52405a877f9bd2 0x2fb424f8a8b098e) (w 0x5bc43940b5828a 0x262c18a835310aa 0x2fa43e384f91146 0x375c05a889f17da)) (q (w 0x131c545877f098e 0x12845f640b597da 0x10ac16140b5816a 0x10a42138cd0828b) (w 0x33e067860e8293 0xb0e193816f10e1 0x222a214c2fb15a9 0x21723bfc4a11d6e))) (q (q (w 0x187a471c2f31b3e 0xc4af8b3785da 0x2f8e22a8dda92bf 0x39525f4c44f1bb5) (w 0x254c16f8121044e 0x234c352813b056a 0x1b943d3816b05f2 0x6a442e838b0dba)) (q (w 0x22a44f382f311c6 0x1fa4062829f10f2 0x153c312422786ca 0x101c136801d044e) (w 0x36c074866f0ce6 0x2ce458b85d30c72 0x104c1fe8ddb17c2 0x17ec40c8529163a)))) (q (q (q (w 0x20ca113c49f09f2 0xe5c13c82b5969a 0x238e6cf89850e06 0x21743e687a706de) (w 0x6040c6818b0fd2 0x257c14f822702ce 0x14b2113c49f0bfe 0x1f324a9c5290826)) (q (w 0x62c14f87a711c6 0x22d42ff837112be 0x14b40b387e9044e 0x63442e48e3893e) (w 0x238e24f852d11c6 0x1ec24f3cf0b04b1 0x117c2028499104a 0x20961b885d10b92))) (q (q (w 0x129417689c516e1 0x290652086091206 0x17ec25284b912bd 0x12e66648a41116a) (w 0x14bc2628d450fd1 0x257c06d82271116 0x13d46ed84d50bf6 0x21725b8c4a509f6)) (q (w 0x6343f487cd0f16 0x2dc23c5c1810316 0x13d46ed878b08aa 0x17ec4af82b509f6) (w 0x2dc6113888b094a 0x19bc31285b11639 0x17ec25289c50bae 0x17ec4af82b50f16))))) (q (q (q (q (w 0x1e2e113888b094a 0x12e617984b910b9 0x2dc4113888b0f16 0x1fa41f1885c8f17) (w 0x89c4458181031a 0xf8e25285fb12be 0x11f614f847d0575 0x17ec4af82271116)) (q (w 0x2f415a89c50cfa 0x1e2c25283e3022e 0x89e113888b0972 0x14121f1c5611141) (w 0x2c7429784ad16d2 0x173469144b9894a 0x222c5a18b528a0b 0xe0c39683e28cfb))) (q (q (w 0x22d415a85ff12be 0x19f42528625044e 0x222a1f1c227116a 0x19f611388b51482) (w 0x19f40c0851b11c5 0x9c42b085c48a37 0x1c0c39e83971142 0x5ac36e898511a6)) (q (w 0x106c3f487a71b3e 0x2a0427b8ddb098a 0x217415a851b163a 0x89c45a838305e6) (w 0xbb4424867d053e 0x26146fb451b87c6 0x59c0c58d9f0f9a 0x211429787e90f4e)))) (q (q (q (w 0x217425282b50a36 0x89c45a838305e6 0xf8c1768849053e 0x3e45fa8be2856b) (w 0x14a42798be28a37 0xf8c2528acb0a36 0x146e15a867d0bfe 0x36c3f4894105b5)) (q (w 0x2fa414f8b391682 0x146c28c84130a46 0xe0c33e85ff056a 0xbcc176885d1092) (w 0x129411388b507c6 0x24ac4648b18844f 0xf8e4c68990856b 0x17543388b9d1169))) (q (q (w 0xaa418482cf0b66 0x9c411a89ed06c2 0xb2440c8a0703fe 0x8d61c780d5036e) (w 0xe5c1388563040d 0xb7c0ec88d30e02 0xb240e0831516fa 0x35400481b7046a)) (q (w 0xe5a0ecc85d06de 0xdbc16483151366 0x2ef43af81e6846b 0x19bc450858d0392) (w 0x218c30184f916ce 0x8d40d08053116a 0x222c0ec883304f2 0x1f340b380db1d6e)))))) (q (q (q (q (q (w 0x1fa40c6885d0316 0x1dfc06a811d0302 0x18344d8848a83b3 0x1bcc384895a846b) (w 0xd8675b88b08613 0xbbc1db4519844e 0x334391451b852a 0x394596452381aa)) (q (w 0x16ce424829f1066 0x137c1e68dd11169 0x38d423484830382 0xaec36e88d3119a) (w 0x225c23080df0182 0xd842b0829f0a32 0x135426f8e7881bf 0x11a61b08519112e))) (q (q (w 0x3b7c42e82f30c81 0xb6c15b8365062a 0x22fc39f86f30d26 0x31c3f4868501ca) (w 0x71c0e1847d018a 0xa7c1b088791152 0x212445080df08d2 0x11a414f84611d5e)) (q (w 0x20cc42485b31142 0x37e41988490352 0x37c48182ed1619 0x37e45083610c12) (w 0x37a1b0c27918d1 0x225a06fc8331c46 0x3682234c5191e5a 0x18c391447d8efe)))) (q (q (q (w 0x3a4391451980ce 0x26cc18845b381d6 0x183c5d887868c83 0x5cc1b7839b062a) (w 0x19f630787910e12 0x2e423afc1670f05 0x19f442e477f8342 0x1e0e112833a8cfb)) (q (w 0x1c24379839b05fa 0x183c4da8b0f0f22 0x395217ec36f02e6 0x1bcc16f82db054e) (w 0x2ae43c88e510632 0x22a4419860d1366 0x1e2e0b5836f10f2 0x19f2422cc871a29))) (q (q (w 0x175c653486385d2 0x222c301867091c7 0xe9c52e494188d2 0x19bc27c889710c6) (w 0x222c30188191282 0x176c709495b88d2 0x2c841d68e3a930b 0x4740ec889710c6)) (q (w 0x256c76787230232 0x256e17482c911c6 0x5044c6c4b50261 0x1a2471b88f5060e) (w 0x11a4445895b01d2 0x256e17489850592 0x5042ea898d092d 0xaac34482cf060e))))) (q (q (q (q (w 0x11a444581191d9e 0x50617489850592 0x76444b8c8719c1 0x59c0a085b301ee) (w 0x50617484691116 0x50408e8e371d9d 0xba4234888b12b6 0x22d452e867c8283)) (q (w 0x3082183c2e91032 0x24d464388631aa6 0xc1c32f86110f1e 0x59c643850e860f) (w 0x1a2471d89408d13 0x218c59083a7075a 0xba4164830711c6 0xc1c086874d075b))) (q (q (w 0xb240a084a1112e 0x50617484691116 0x6843058b910f0d 0xeb20a0c141060f) (w 0x1e1c3c789350efe 0x19408c84a1112e 0x222c174814101d6 0x24f20a0c60b08d2)) (q (w 0x159c11843ad9722 0x222c0a088b10d13 0x1a24445414188d2 0x13544a4468988d2) (w 0x1a2410c88b090c7 0x2c1433e41418282 0x321c28546899032 0x2f408985191cce)))) (q (q (q (w 0x1e3c495893508f2 0x3ac00886110f0e 0x45a49ec4691116 0x24f444b84a10432) (w 0x866234888b01d6 0xdc43c3892b0881 0x24f6273878511ee 0xb9442e860d112e)) (q (w 0x4524a0c8b50432 0x14644a084a1150e 0x4441986410f9a 0xdc4234888b01d6) (w 0x18343c3892b10ba 0x86445a814105ca 0x2b7c76d88a08023 0x222c40c8495079a))) (q (q (w 0x29d40a0883308d2 0x17b424c42198f1e 0x45472483cd0abe 0x7242c688a10c0a) (w 0x135475f86690382 0x148c234888b0432 0x29d43c288f70022 0x504419860d0f1e)) (q (w 0x25aa10cc8b506e2 0x5e427183751ca2 0x24d43c887091a2a 0x27f2271c60d0f1e) (w 0x1e44384887f0f06 0x30dc75f81c30c1a 0x225c4df84e3190e 0x21e445482190942))))))))) (q (q (q (q (q (q (q (q (w 0x23dc234888b055e 0x504419860d0f0a 0x11ca10cc8b506e2 0xa9c0e3878b0d3a) (w 0xb6c16f801d0ba2 0x86406d85b309c7 0x11a444582af06e2 0x1e1c49587910de6)) (q (w 0x50441988b50c1a 0x146652c82da8433 0x225c23e80db0706 0x1bcc0088523190e) (w 0x18343c3892b0f22 0x86442e82e5116a 0x24ac1c184408023 0x18343c288f70f0e))) (q (q (w 0x1a24008c8b50022 0x9cc50d8a328433 0x2384683839f0632 0x24d43c8870902f2) (w 0x1e3a23ec60b0f1e 0x1272291c60b1dde 0x282422f805d18ea 0x38426a8d6909ca)) (q (w 0x5cc17e85231a0e 0x11a444586031152 0x182c3c7893514ea 0x864172885d08fa) (w 0xabc0a088330022 0xbf61728b048433 0x36c28c452390ba 0x1e4437982190a33)))) (q (q (q (w 0x86630587871256 0x4440c836f0a45 0x138a10cc8970432 0xbf4419885d06de) (w 0x1e443c386f31256 0x206406d85b30c22 0x222c0088141055e 0xf3476c44e388d2)) (q (w 0x128400884e316ee 0x2b9c10c84691116 0x1e1c3c7892b14ea 0x442718b8908be) (w 0x864234888b0942 0x1bfc45840118c26 0x11a444580110433 0x11a410c888a8023))) (q (q (w 0x16cc07b81d88433 0x86400884691116 0x333c50088a083b3 0x17c4339823b01aa) (w 0x1f345c482790bd2 0x62c27c818103b2 0x217400888331032 0x222c30182190282)) (q (w 0x19f444b44e388d2 0x1fa2271c21909c6 0x62c0be8897108a 0x9e43c787cd126a) (w 0x59c45a8b9d0c1a 0xb4436289f28a47 0x72444e83050ed2 0x22842c6859f0716))))) (q (q (q (q (w 0x9e45b388df0ce6 0x1f342f485f1079a 0x62c27c8b8916ee 0x20cc00885230c06) (w 0x864234888b0282 0x11f43f445b390ba 0xdbc11a87cd02fa 0x50442e80111066)) (q (w 0xdbc32042358432 0x4407c81d888fb 0x16cc08084e283b3 0x12840ec8b890bb6) (w 0x225c29184691116 0x4410c885d046a 0x20ca080c1411066 0x6243e68141135a))) (q (q (w 0x44080818d112e 0x864308878f14ea 0x4064d084788023 0x1d5a0a0cc710771) (w 0x339a0ecc5cd19ce 0x17c54642358f5a 0xe82271c17b0896 0x9dc195858105fe)) (q (w 0x91420f858a85ff 0x107e31386468743 0x6ac2988e9903d1 0x2b0c16d45238e4e) (w 0xa1a2d9c8d3119a 0x176c4f342878522 0x190627289648bdb 0xdc40b984e71aad)))) (q (q (q (w 0x3772344c6290cfb 0x1a24425475785ea 0x38439386848ed3 0xb6416f85cf015a) (w 0x318c39a88410392 0x1c2437988c9073e 0x24dc3a887470636 0xc41c884313de)) (q (w 0x20fc0b98757103e 0x2cc41b836f006a 0x1eba056c4d50c12 0x2b44258a111dde) (w 0x20dc0018035107e 0x2b626a86090166 0x36c0e481730aa1 0x2cc41b8035107e))) (q (q (w 0x86c59745518c12 0x1c5c3b2847103c6 0x1bac377892b1722 0x740e4836f05be) (w 0x210c06d80890aa2 0x14cc30480b3106e 0x11c433187288aa3 0x125c24a845f079a)) (q (w 0x158442085330aa2 0x2b43ab881f0bfe 0x17fc6cd84968cc7 0x1da2331c663015a) (w 0x198c2a8884114a6 0x182405988370006 0x20fc0568757103e 0x32f472740ad806a)))))) (q (q (q (q (q (w 0x20f22a8c32b04ee 0x248a076c0ad01da 0x212c0768735176e 0x20fc00186091d52) (w 0x10d4056883d006a 0x2cc41b8035107e 0x1d1c68340038c12 0xf4454e40359826)) (q (w 0x119c49840ad888e 0x119406440b389ae 0xf4602e83ee81db 0xf4402e83cd0a45) (w 0x1f632f807c87a3 0x13e421ac9ef107d 0x72c424446789aa 0x13e442584f7147a))) (q (q (w 0x72e3ac81ca8a47 0xda46b18ce512c9 0x1d5e0bd8d128cc7 0xcb432bc6570a29) (w 0x1e4438486628ecb 0x1e144dd878711ae 0x103c32146638c26 0x1e74425440f8a16)) (q (w 0x211a3b4c81f00fa 0x21223c1c003144e 0x1e1447b876911aa 0x207c03e884b0c1e) (w 0x1f60018847107e 0x152a28ec0030a39 0x117c2e682dd195a 0x1bcc0e484710ba2)))) (q (q (q (w 0x1e144dd892b0f22 0xc423860f0f0e 0xc6b488468ed3 0xe4c66e89648f17) (w 0xf4472a82d906da 0x11946828e4f1826 0x1e2c2e885c908c6 0x119c3b488410b2e)) (q (w 0x20e4421884b0c06 0x23243c886c50de6 0x14743c7893514ea 0x183c3c388d717d6) (w 0x20dc0018847103e 0x1e7442443938f06 0x119e0e5884a87a3 0x14741c9884907a2))) (q (q (w 0x20fa03ec83f00fa 0xe4e0018847144e 0xe4e1c983d1107d 0xfbc224801f1411) (w 0x3a3446d43d187d2 0x5b45ab85c91082 0x1f5407284e11b12 0x1f43f98295154a)) (q (w 0x34cc42483931096 0x20fc001884708f6 0x14746fc88368a3b 0x5e43b2451d907e) (w 0x1e3c49a84348ed3 0x10d600188470c16 0x20dc5528d530fa9 0x212c03e87f3086a))))) (q (q (q (q (w 0x182c3c789350726 0x10d60018847107e 0x1e0e0b68aa50fa9 0x147441e839308cd) (w 0x2a923c5c84908cf 0xe4c425807d0fe6 0x24c3bb849c8f3b 0xe4c4258603087a)) (q (w 0x20f4044843509aa 0x92404b40938a3a 0x12a44d78965009e 0x22404080931d26) (w 0xa5c56d8069014a 0x112c3dd806d02fa 0x312c28a8445084e 0x119c4248beb1ac6))) (q (q (w 0x1c2449588d7126a 0x183c3c887870f1e 0x210c3ea879d106e 0x212c03e883f1072) (w 0x147441e84350726 0x2dba034c003108e 0x2f044d74245848a 0x20f41c9884b1d26)) (q (w 0x2e8c42447778a3a 0x20c2d581cb106e 0x24c1228cfb0eee 0x212c00188470fe6) (w 0x4dc21a84d50726 0x2b6c28e883d00d2 0x1f40368297014a 0x145421387648107)))) (q (q (q (w 0x1c2446b89351726 0x1e443c3878f065a 0x24e233860f1092 0x1f40ed883912c6) (w 0x1a40018847086a 0xb408941cb907e 0x1b40e580a50106 0x1e2a016c07d052e)) (q (w 0xb40c488371746 0xb60348003108e 0x211c21a88390125 0x1a641f80690006) (w 0x20e14a85631851 0x211c01686230f75 0x338a016c83f0006 0xc423802d088a))) (q (q (w 0x6d4449402d907e 0x834016808900d6 0x20dc06c82950b56 0x1f43f981cb00d2) (w 0x147441e83931096 0x1e0a016c43509aa 0x212c03e883f0fe6 0xb4355802d0726)) (q (w 0x1284443402d907e 0x211c75b883d09f2 0x1eda034c02d0006 0x24044248d330eb2) (w 0xc42380690302 0x15f4519407d805a 0x22600188470b82 0x163421d80db1ca5))))))) (q (q (q (q (q (q (w 0x6542928cd30112 0x21243c2863511ee 0x2e74269860d04e2 0x211c3ea8371005a) (w 0x23dc29140898006 0x128430680890f0a 0x211c41b807d1096 0xb40c081670006)) (q (w 0x212457783d88113 0x20f469980e509de 0xb40b381810112 0x22641b807d1096) (w 0x211c03e88731095 0x1f540b58aef0006 0x34cc250809c8127 0x13ac331409d805a))) (q (q (w 0x1eec5ae864502de 0x10f41ee8adb1082 0x20e44218495079a 0x212c001884706e2) (w 0x108c49683e700fa 0xb426284bf1d26 0x24e04e88490126 0x1e443c386f3095d)) (q (w 0x24c06d80d98c1e 0x1f44258003108e 0x19141e68b728127 0x36461f896501b6) (w 0x235c114816f04ea 0x1e4438486290f0e 0x1e1447b88bb085e 0x12a41b88d650c1e)))) (q (q (q (w 0x149c22d81950f76 0x183c3c288f7147a 0x212401688391086 0x212c0018847013a) (w 0x212c1e4809300fa 0x1f641b808900fa 0xb40018617108d 0x148c40087ba8113)) (q (w 0x18343c288f708fa 0x211c75b883d0112 0x1f440f802d0006 0x28b203ec8370112) (w 0xb7a049cad50492 0xdc40e48adf18fa 0x221a06cc7910de6 0x27442480891b7e))) (q (q (w 0x1a44258003108e 0x141c03e838f134e 0x31423c4003805a 0x22a034c9a1005b) (w 0x1f65d280a3082e 0x2a641a489ed04d6 0x834141807c8113 0x2241728cb480fb)) (q (w 0x200c0c480cd156e 0x62457f80d301aa 0xeda044c2e51006 0x2f62045c3b31dba) (w 0x17e41a685791b82 0x2f6204ec18d05ca 0x28e14a834d0bf2 0x1d1449588f70881))))) (q (q (q (q (w 0x59c1b2850f0e8e 0x22041dc8e3f111a 0x28c1d88c5b013a 0x27640182e5069a) (w 0x65604e82150021 0x2e0c4ae844b0a21 0x26a43e181951112 0xe3c6b581670312)) (q (w 0xeda0cac09d0022 0x9a413684cd021a 0xb942b3862514fa 0x347c44441b5852a) (w 0xcf454c8349036a 0x441728803032a 0x7c1f94195813a 0x1b3c23c8c5d0d0a))) (q (q (w 0x30fc5ce8bf112ca 0x24ac06e80e102b2 0x1c24114878f14ea 0x1e1c46b86290f22) (w 0x23dc45d84eb09e2 0x12441bb860f0f0a 0x183c3c387910de6 0x1b145dd41b586ee)) (q (w 0x35e20e5c1c30de6 0xbf40014215818a 0x9160628d868453 0x1f72134ca990005) (w 0xd4c435826d818a 0x29443fc4275862a 0x1a4c4648e7b04da 0x209c30687910f0e)))) (q (q (q (w 0xbbc1dc426d853e 0x9b61368275052a 0x2d9c3278d5d1bb1 0x18cc2a3859718fe) (w 0x12f42618c6484eb 0xcf61a680028507 0xe4e27a84fb18c9 0x18c4152837b0d91)) (q (w 0x1a4c1848a1486f7 0xf2627f8bd08613 0x2a12153c2a70de9 0xf6674b8271102e) (w 0xee21f3c4691115 0x379a051c34d0146 0x1b1a20bc92f124a 0x9542c881cd04a2))) (q (q (w 0x18b43c442518702 0x2ce221dc31f086b 0x276a21ec60309fa 0x106c2c544678666) (w 0x12be75b888c8923 0x319225fceb70fb9 0x3adc44144cd9d6e 0x13d6199852089a7)) (q (w 0x103c5ef81550955 0x139c5ae86fd0a1e 0x24d43c288f70c52 0x235c56b822f0f1e) (w 0xa27dc60b0f0e 0x2d8c44045119756 0x11be23780188a3b 0x225a290c49f1515)))))) (q (q (q (q (q (w 0x115c2974227844e 0x6040698d2088af 0x149e1bb89568a47 0x422a3cb630fb9) (w 0xd3618a834d191a 0x26843718b491209 0x24e44fe45798dca 0xdac49d461789ce)) (q (w 0xf8a150c2a1062e 0x16da1b5c9970b9a 0x141451043e39722 0x267c15f8b490dca) (w 0xafe0d48333018a 0x2e342cb85e7154d 0x118426f86fa8a0b 0x188e4e88a7c8b6f))) (q (q (w 0x191a1b5c1a906d5 0x22ec70e8a6f0852 0x1ca44d088f70f42 0x111c46884710b02) (w 0x18a426f85b708c2 0x17dc1758b5a8853 0x2ec0bb8d5e85d7 0x41c03687250f9e)) (q (w 0x6844d580fd00d6 0x1fac5bd8333057a 0xc40e82951e46 0x28d442f40fd85ea) (w 0x1ccc34986a701fa 0x7542ed85dd08e2 0x22b41198b5b03a6 0xa7c5b1846908c2)))) (q (q (q (w 0xbd400184a51132 0x217a07ec88d05d6 0x3f444684190d62 0x41e2fb80b881fb) (w 0xdca119cdf91131 0x2fac0138d071ac6 0x41c2528232857b 0x37ec42f4233911a)) (q (w 0xdac41a42338466 0xbae119800301fa 0x1ccc49781cb0d95 0x6a423885790fda) (w 0xdce1ea809b053e 0x2d8c23488ad004e 0xa7c07e883508c2 0x223417582330006))) (q (q (w 0x8ce6a38b3081fb 0x72c4b9892f0d9d 0x14f43ae87530d26 0x8ca175c1a9053e) (w 0x128c2bc8b55064e 0x8ce14f80fd0352 0x8cc45a84a31525 0x128c598423381fa)) (q (w 0x248220cc0fd05e2 0x1d1c1aa87cf00da 0x2a3c54d87eb017a 0x2bec45a83270d22) (w 0x106442f82f50946 0x8cc41a829f01fa 0x40608086e48833 0x20d420c8b4d1131))))) (q (q (q (q (w 0x158411842338466 0x3f6119800301fa 0x32ba119cb930ec9 0x8340fd441989ae) (w 0xc9c6bc41fb8ac2 0x18b61788b6c8b6f 0x1012322ce6301f9 0x70447b85570b1a)) (q (w 0x18a452589df0f2e 0x198e5b680fc8aaf 0x1f72348ca791bc5 0xc0fd8f2311f6) (w 0x3f47548869052a 0x2a241f385fd0c5a 0x7ee2b282f11dea 0x3f2316c30f1101))) (q (q (w 0x7ec31686ab91fe 0x7ee1788b6d0aca 0x3f2178c2f5169d 0x220417a8b6d15ea) (w 0x129431042f185e2 0x89c2fa8b631102 0x3aa433142f185e2 0x3f2310c2f105ea)) (q (w 0x2144316cb6d0d12 0xbd417881fb0c42 0xbc657d83e683f7 0x3f20fdc2f503f6) (w 0x176405c46218e6a 0x2a5a2abc0fd0aae 0x38461846638e12 0x1a4c3df82b70576)))) (q (q (q (w 0xaee14f80270de6 0xfc415986630ea1 0x28721f8c3e30a16 0x1efc51f80db0382) (w 0x159417a81928d63 0x128c48c419383f6 0xb8456488bc83f7 0x15961c186eb0f52)) (q (w 0x128c363c2f31661 0xc2d780fc8d93 0x17f42b0886916da 0x1b2444085af85e6) (w 0x1b8c25286c68dc7 0xb6c15382de8d8f 0x11545ed42a7804e 0x1b961c180fc8dc7))) (q (q (w 0x141237ac5f7166d 0x20a2282c6e506ca 0xbaa372c29f16aa 0x22ac3428b8d0a62) (w 0xf5437286dd11a6 0x2244013829f1622 0x2d8c11384611052 0x2ccc00142eb9102)) (q (w 0x1b92175c2eb0dcb 0x2d8c11382eb064e 0x141439a84a31102 0xbae0c986c710a6) (w 0x3f42518af51101 0xc240c846e585d6 0x1b9457980030323 0x64c41485050bfa)))))))) (q (q (q (q (q (q (w 0xbac07e86c710a6 0x163404946e58ac2 0x39cc20240938a82 0x140c4fc85ef0126) (w 0x1f7c11880d31102 0xcb4195831b0006 0x15843728315064e 0x1b1c42985fd0c52)) (q (w 0x24e17580fd0326 0xbae54984a30a39 0x3bfa1f6c3cd07d9 0xbac11346e5838e) (w 0xc9c0c840938126 0x158439a85568323 0x12942fe829f064e 0xbae0498ced044e))) (q (q (w 0x129417581070005 0x83453e41078126 0x1b920fec1fd145a 0x287c73d892f0fda) (w 0x9c3798693198e 0x14a2175c1a9053e 0xbde3eb8eed05ee 0x36c24b86d110a1)) (q (w 0x2d5436e88d305b6 0x19ac26a82f70666 0x16342cc82eb0f62 0x3f42ec85db03fa) (w 0x15845a787350172 0x215c25285050bfa 0x41c410829f0c7e 0x2e636380930326)))) (q (q (q (w 0x129405c86290c41 0x352c59840b98126 0x41c04984a50172 0x2e4549885c8173) (w 0x1b1c04984a5020e 0x9c1988bd68127 0x9f2083c2b70173 0x1bac35e8a3b198e)) (q (w 0x2e4420b87ed1caa 0x18a42bc80c1018e 0x1cd442e80fd06d6 0x215c01384a31526) (w 0x7f60d4829f0132 0xa7c013837306d5 0x2d8c06f82eb88c2 0x215c41081fd10a2))) (q (q (w 0x10a407e40df8326 0x8c45b6801110a2 0x15040018d4b1c42 0x37c2b0809303fb) (w 0x26b45c8871281bf 0x24c06f87bd06e7 0x7f40c988210352 0xa06fc5610126)) (q (w 0x5b46ab41fd975e 0xbc2214c4e70706 0xbc606f86c905e6 0x2db405c8a4d01f9) (w 0xdac68480c1018e 0xc14f8e650af2 0x64c41388851bf6 0x155e36482f30126))))) (q (q (q (q (w 0x155a2fecb6d0d55 0x37e06f82f10b5e 0x331c4d6827d1475 0x1bac35e87130172) (w 0x105c5c88d090fda 0x6a414f86290af2 0xbc61b580c70182 0x105e06080c70171)) (q (w 0xa0c8c3710321 0xbb42fe45038a06 0x155e07287fd0006 0x37c04982ed0c59) (w 0x17f60d48ae88b5f 0x5cc2d78003053e 0x64c413809306de 0x155c06f462181be))) (q (q (w 0xe622abc5050c42 0x5cc2ab46218496 0x27ba2abc0df0126 0x128c39a462d89aa) (w 0xc19386450aae 0x155e06f80930b5e 0xaea2d7c1730c2d 0x1d7406081cb8396)) (q (w 0xa7c454853d06d6 0x191629886178352 0x30433281cb0f61 0x22a430b836b0b8e) (w 0x75c2c681a9053e 0x1cd407e85610c8a 0x64c419850501be 0x182410c80030aae)))) (q (q (q (w 0x132447841cb8aae 0x72e54981ca83af 0xaec399875d1209 0x3040d485af04e6) (w 0x15f43ae8a4e8433 0x9c413985c50576 0x378451d45af8352 0xa8449d83231caa)) (q (w 0x31c10c84450b5e 0xc14f836b0182 0x22142b08afb05da 0x128c1f388cb004e) (w 0xdc40c985570396 0x24e47f809301be 0x72c2518b6307cd 0x395416c42198aae))) (q (q (w 0x342477c83170543 0x14f43ae86f30d26 0x9c2828b8d0a62 0x31c0d4829f01be) (w 0x24c07e836b0182 0x155c1f388cb110a 0x72c25182190326 0x24c59180028127)) (q (w 0x155c0e584a307ce 0x37e4c9867c8127 0x20ca07ec00f1c19 0x72e41081939dc2) (w 0x866428832d0fb9 0x214222bc18508ad 0x13fc501450596c6 0xf345b245578b46)))))) (q (q (q (w 0x11bc00a80fc8ac3 0x11be1258ed281fb 0x26422d1c3171da5 0xb722d7c1af0f56) (w 0xa7c3798693020e 0x185e1b787fc820f 0x175c12c8ef10bd9 0x1342355c4f90c8b)) (q (w 0xfe4292852d0302 0xdc453145258806 0x17fc58b46c7853e 0x1b4653588348d93) (w 0x246424d8b950e21 0x1fbc2fd88fd1042 0x20ac1e984a50c12 0xf4c368829f0126))) (q (q (w 0x148a368c0931056 0x248c2fb86f50bca 0x129430486d10006 0x1f4c3cd80028da3) (w 0x118425286d10dea 0x1b962838b63044e 0xa22bc4c508ad 0x13f4756434b8696)) (q (w 0x12c38d898f0dfb 0x17ec3f785f50eb2 0x1c444d287d28e6b 0x17ec3f78b950c32) (w 0x17dc00187351066 0xfdc38f03f6 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,1474612),(3,1769950938648330244),(7,119860593524869),(8,16912916604),(10,119860593524871),(12,119860593524883),(13,702641815212294172),(19,67),(22,22817447965),(25,1613989),(26,68725986926624),(34,130868802688602808906743815),(36,999917878961578119),(37,9408979023550479835298),(41,572023677492002845),(52,28790136861),(57,5760466794301891623963564903137297),(58,56630687735849),(59,1207024624592855044),(61,869289845570257029),(62,3914977999496187675971710406951044),(65,1148544912532709545),(66,123708816728197),(68,7896075757791573319766),(69,7121298997548305105056),(70,47522051017481406482645613344060481540),(73,2040039),(77,1787965339506745350),(78,1139528366422401110),(81,9334921797192333410464),(84,1573027),(86,56631359037472),(87,972878685320405128),(88,139104865665144),(89,436899197473046560),(90,1139537164662710374),(91,9408979015856448610466),(92,309517048606306346713332465668),(103,572025880273395757),(107,186921070796837),(108,933473892974127122781447921705),(111,69826236915777),(113,188022327492615),(115,12618969113984703545351),(118,10182976556045925785604),(120,139103322169537),(121,1335399),(125,9076798001593970114721),(126,4990076945549834728880645088960690),(128,2531348),(131,8782592875429484397964748338118660),(133,139650796069038),(147,214020291254243630300654520572190951057104303491694596),(153,136900540416145),(154,122608030015634),(159,1013430876934611104),(160,7121289991448763318432),(161,74357424381469331744276617),(162,1720444885033148487),(163,631407757753825344061393076372),(164,1720444885033164879),(173,1585333595798110271),(174,126457864577158),(176,3468267136524231065622),(178,12886237286),(186,11806479192864413949969),(193,869298094524833937),(199,1842008535035191302),(200,572025876515299369),(201,9297915703653281800232),(202,963876435277455446),(203,196819964190727),(206,22817177619),(207,1148541614467711169),(216,10773132750418941878276),(218,4686036011203214983233),(220,1044949475578585250),(221,94569275629700),(222,98967322140804),(223,98967590576260),(226,2150190453584585897409895756611588),(229,9298023796647515365416),(231,22817447955),(232,144296673057056455053546659013461293719558),(235,9408979025202633089181),(236,107599010109147619405406214),(239,272377942098479825194458595342),(246,19647332235241384120156177),(247,92915846799412),(248,1139540463197847709),(249,2150158270771006118245676999983148),(250,991252),(251,544992183921844265),(253,77078208582481436403367976),(254,1603468396938592308),(257,1148557009912398008),(261,307041168638452088749129302044),(263,139104664338552),(265,572025878662881333),(266,169328817643549),(267,2924897),(268,7896071240446439505981),(269,1612468993418608719),(270,9335065910730000933012),(271,102266259734690),(275,138555176222816),(276,1148524018724503604),(277,195720318001197),(280,136904768676021),(281,517287690242321588260422166542354946981917),(282,195735887781965),(283,76471679362599595298521236),(284,1139547610023469237),(285,5111771392894879038909064716451988),(289,7748474768760792842387),(290,169333179719709),(295,1711563579859542061),(296,128461577598996836237328431),(297,93702598165043754723098630),(298,170427658133519),(300,1103503968993730758),(302,229256563884092),(303,631425288912419899384035377314),(308,869298643609600052),(310,626465669851831488234855776309),(311,572017632728301609),(314,631425893117039255374595104930),(318,32038895664264827462058000),(321,9335065932723589333078),(323,102266460979345),(326,864795044384989340),(329,12102532341912853676110),(336,51509734935510302828009201757075947524),(337,8194856082978444128292546094989318),(339,93695662009124756369096708),(342,631423777459952433327488295118),(344,8523620439),(346,27984691220),(349,1072094461326914589281287962642),(350,517287690242321590981206345043609771122720),(351,68723033841693),(352,25569362023),(353,4612230989720588820497),(354,1878067571577167904),(356,846777897163456660),(361,115461677011617815458734142),(363,3800421137435886690326),(373,563008233376489513),(376,38388006936217794795446313),(379,68010268680582400213254172),(382,1148524019999588512),(383,562985690569449504),(384,1535784104292442194),(385,129359563983575473029791770),(387,1351801),(388,15975173135897138208809),(391,136904768757953),(392,1441187619047546897),(407,14905446626656480772125),(410,9408911453064871403718),(411,262462633392378466706752110620),(413,307041168527758110209454997532),(414,139101174472756),(416,1139516821281841314),(417,851279847053607069),(418,1139513522411446440),(421,106115556941876),(422,7121294492295785881632),(426,193520556580881),(427,1139531664151920802),(429,1139514621251829917),(430,7084410015749225414812),(431,5111711971772587458231506138464396),(432,19647332149671341664116744),(436,1441220604597854240),(437,3557105684),(441,53329065705489),(442,11806488200064071442464),(445,1878070867628875802),(446,210015244501051),(454,123709823844497),(456,110629921115665759440846894),(457,9408852910117939150934),(464,16913375373),(465,76473265944738765915865238),(466,63473212974271282552515532387802103852),(469,69827377963116),(470,436900846270447648),(471,2150098845719558045365482201071620),(477,80273342496835),(478,210023767433310),(479,767554863953576307316767244292),(480,7563957791726800871560),(481,7121289991448763343008),(482,896305396087570564),(483,950348591616016516),(484,9408956492909435781240),(485,1613956),(487,9076811514592278274183),(488,812120705884471439961331245062),(490,391858250913751047),(492,7121271962751165964329),(493,12027736550504854511622),(495,999917878962151559),(497,53332622835748),(498,126457663250566),(499,16913186940),(501,43985162895368),(502,180333262274568),(504,3579091732649453535285),(507,15053020595190753755202),(509,923326993851793540),(510,1148536666665394383),(511,1711436585125814331),(512,932334193106534532),(514,1720444884832075841),(515,986377388634980484),(516,1711473419906539573),(517,68727597793300),(519,114860939934234693262360653),(520,572024230268166191),(523,37782842847449505214029845),(524,1540284404982276118),(527,208924054626364),(532,69827176439837),(536,3416115),(538,68727597400123),(541,68727597391925),(542,1148538315999994006),(544,1720561983155847230),(545,8781663611061588770958),(550,262472305868950137102397882384),(552,9408884439714182652111),(555,1013428677172764817),(563,1391681012521934877),(564,16912449623),(567,262474118076943804446558969862),(574,66524815892497),(575,123160269340877),(579,572010485298765856),(580,13135396885451952685060),(581,11806353092076256960529),(582,1531393202459156509),(583,169881459138601),(584,138554371711148),(586,999917878962077846),(589,101712879157288),(595,74958714018885525090000928),(597,1878069770399211546),(599,139652339056761),(601,1148553159809392795),(603,136905573982377),(604,628949711471100877571980787868),(607,117658214146076),(614,981902380337037433),(615,138553499295900),(617,126458199482470),(620,122408425186410819356295234),(625,53330676359185),(628,1540300897656692758),(630,12148039837),(634,563016477431799828),(637,4686036011202611003453),(641,1121499673254854708),(642,139102583783488),(648,9335178503470135394356),(649,1139511872942538909),(652,186937781706814),(653,106115624149152),(654,139103255052384),(656,1139547610023682263),(657,604182749218441098733561381021),(658,9298172445126060277967),(659,38386863053417298377703444),(661,8523538482),(666,1884387),(669,59380540547113),(675,139102583488540),(676,1878069768117198889),(678,463918593932075030),(679,131407277514886),(680,4612235493319075242016),(681,169878909001766),(683,9408979023553030185167),(684,1071984270166769830),(685,13209264929291949719559),(686,77078356160925530475372706),(688,9408911461309530554439),(690,8438091526908350608424726570614822),(693,17614096554156082120668583234478899241),(696,1441249196060975164),(698,990898033041670301),(699,945856316234855744563084771390),(700,2531364),(701,1333088032240345093),(705,1639378441399271468),(709,138554371571884),(713,1648378493358686254),(714,1648386740299874350),(720,1062963875161702575),(721,17614339910880350967769306588158156806),(724,1144045712428351662),(725,9408839394919600980130),(726,1148557009174143191),(727,29140413743109),(729,1860034479557951510),(731,1387177409069359124),(732,544968543817842729),(745,9076798003793396162695),(753,7969862727490079981701),(758,74357977846845786507894990),(766,37781330218939061262164000),(771,1333091880732368901),(778,4686036005155699957847),(779,562985691106246678),(781,2891867),(784,11806208975238779494439),(785,1135037963551768741),(786,136904768684216),(790,193529012559937),(791,119688342168844044039979074),(794,1139534415682822360),(798,76473634987712128990503090),(800,2150175607070007400802309141545004),(802,77078097902025242429817047),(811,517287690242321588260864942443869596254240),(812,139104060407996),(813,6652892822303616835679901754458120),(814,1098984424098644125),(817,1950111969327956028),(826,140203706269886),(827,11275640973),(828,9408839381174900383916),(829,1751936540138848260),(830,69827176439873),(831,1751958533056086060),(832,1787965337157812228),(833,227053312294950),(834,1823994134176776196),(835,1842008532686258180),(836,69827377766465),(837,229256563998828),(838,25568894996),(839,193520556703761),(840,572025875709796372),(841,3547445),(842,563017027657572372),(843,1022657253322652385856062849062),(845,9924825742699498405954),(846,1918587496001439842308),(847,10219973647878851231810),(848,1148557009912447198),(849,2334740),(850,3514653),(851,3547421),(852,3383583),(853,77078097902025242631143639),(854,3547423),(856,6288121451133903653367543031668789),(857,3350821),(859,1148555360443310255),(860,252559716987521837668862312452),(863,3449129),(864,1013430876934693071),(865,1540300898461999186),(866,3547433),(867,4685765761686911057940),(868,9187491979034535583942),(869,1783483730447679532),(870,14352044320389790793794),(871,1819512527466643500),(872,9187491950993028603944),(873,14499618272979467206722),(874,14942340130748496445506),(875,1176501089039917271056484411686916),(876,14610042008051426590736),(879,68726725165116),(880,130306155274338),(881,8302016732800856096832),(882,9187586557922022973480),(883,56627600588817),(884,170980970766377),(886,572024229797994543),(889,3547447),(890,136905708208309),(891,3350845),(892,9039904516195933970589),(893,53332622852176),(894,77077249216676667621441576),(895,16711868597),(900,3547457),(901,80273342496875),(904,9408708773486836072605),(906,3449161),(907,3481929),(908,1697926886896181301),(909,77078356151934276219707554),(910,1878194567183605837),(911,864771401797632064),(912,14610298737421724516418),(913,1134987379439861884),(914,1143994578694602878),(915,195719646748677),(917,15200409884801336999968),(918,56629010014249),(920,562995036955156509),(924,4686035998007800414273),(925,572013781887393833),(926,1396172513494868009),(928,963850593599782998),(929,1035908187637710950),(934,2891897),(935,1008886589873487968),(938,3416172),(939,1585320401457127441),(940,140204712845519),(943,725146064822698032),(945,948300458099537511668274356290),(947,193520556818511),(948,63145470000283397004500115044417675293),(957,657604719426961424),(958,193522570109007),(959,3416229),(960,572024229395562561),(964,68727665008700),(969,1603450796161540132),(970,229252201357353),(972,1333094629511577608),(978,119686054439279543999332385),(979,1134992872366907445),(986,1139538264174731440),(991,1396185707835727894),(992,94569275629705),(996,66524480446505),(1000,193520556703823),(1005,73751264213560905136504969),(1009,76473782561597088164388905),(1010,9335047902374241239068),(1016,66524614664230),(1018,9335065929974206136480),(1021,1117012568181407864),(1023,170430141308978),(1024,123709958062225),(1026,139101979811997),(1028,563016478237302820),(1030,9261373532570748764310),(1032,208915598770227),(1033,22952026199),(1037,1148557009912430780),(1042,609131789255658019473500823617),(1047,869298094323564692),(1053,1612356293946564646),(1063,4685936917165254262831),(1068,1333162805674975270),(1073,1004356048586539028),(1075,139654620708951),(1077,66524480446484),(1078,136355080093737),(1079,140204511649982),(1080,544971293200973856),(1081,572023677492101152),(1083,1116972980930379896),(1085,572023677492043805),(1087,66526963572796),(1102,1612349146650951721),(1107,9335169517714511872120),(1111,77077322904563873509294228),(1115,175926223011869),(1116,186920533786644),(1117,1720444885033271358),(1118,210015244755038),(1119,188022797295638),(1120,1148524020670759033),(1121,208930027315308),(1122,1148524020670759074),(1123,1720444882952806462),(1124,3416421),(1125,139102583586856),(1126,3383639),(1127,4685896368825353682976),(1129,3383607),(1130,210015244755041),(1131,3416445),(1132,4612235510914549776416),(1133,4612235516962065334304),(1134,4612235510914549915680),(1135,140203706269907),(1136,11806353092076257116189),(1137,1130504673687797908),(1138,1589840493758890006),(1139,1819512527936544812),(1140,9150202127933975830577),(1141,1540282755446104086),(1142,170428463489046),(1143,170430141284405),(1144,1148557009912430812),(1145,22817726484),(1146,9408839395470833500310),(1147,3383679),(1148,609136020754362200886062203014),(1151,1040471),(1153,134702322122872),(1155,1013430876867502273),(1156,101716972797992),(1157,2150175607069564678944540112306220),(1158,936854835097075848),(1159,1148557009576755388),(1160,1008885487811174433),(1161,36875853429412795251048468),(1162,176480140107836),(1163,1148557007965921461),(1165,311994441502525245713119985710),(1166,1013430876934242449),(1167,4686035998008270110752),(1169,101712879058984),(1171,169329153187869),(1172,23891435556),(1173,3416405),(1175,11363757328498919055401),(1177,93096623288861797659353129),(1178,3514721),(1179,3579091724402914983968),(1182,207266465456193),(1183,11806208975238846586912),(1185,115465033918161135642271766),(1186,1139516821281816738),(1187,238048294379556),(1188,436900846270414868),(1189,1148557009576886460),(1190,1720444884831944769),(1191,1148553161353314526),(1192,53332152852509),(1193,1013431976446238880),(1194,1112492474403037332),(1196,114907488952417),(1198,136905774579798),(1199,1121531561642000436),(1200,139104060145843),(1201,101709120962600),(1202,262470492037476332793191841836),(1203,15089733905814147612676),(1204,1121530462735098040),(1206,1333091880732508167),(1207,9076901584935490994326),(1208,3088693),(1210,66524010545172),(1211,66526963572784),(1212,2398355985747843219478),(1213,1148547662855143593),(1214,139102919237789),(1215,1441256895997812768),(1216,963872030854643752),(1217,972883634532098184),(1218,950360688592978068),(1219,139102986592444),(1220,139102986543292),(1221,139101979771037),(1225,1007724),(1226,1711436585125773332),(1228,53331682918420),(1229,1724914395571945504),(1230,22817431572),(1232,3514709),(1233,1148554810553598136),(1234,8389042205),(1236,963858837386477632),(1237,1121502421430075528),(1238,180326416850961),(1239,1148538315932745878),(1241,2629753),(1243,136903694753961),(1244,9187347846801680384148),(1245,3383655),(1246,9408974489714014150812),(1247,1720444883154198590),(1248,9335052421375286984858),(1249,9335065933273479381197),(1250,1148554810553467064),(1251,9335065910730269368468),(1252,139104060407987),(1253,77078356160953570572337314),(1254,1612345298024652847),(1255,113262516625542),(1257,1139516820946288797),(1258,4611978786491584528416),(1259,6912647209),(1260,69827377963068),(1262,5172603779724764302148122281754800),(1263,4686035980413802266662),(1264,11806488217657465446417),(1265,1396185707835703334),(1266,4685765761686709780512),(1268,7969822190145429897349),(1269,68009198652320438912565405),(1270,105016045478050),(1271,193520556818497),(1272,274854729019115366590001463342),(1274,139102986444973),(1275,9298122869237550063666),(1277,1139547610023649464),(1278,1441221706257014832),(1279,436900846270414856),(1281,1148557009711120606),(1282,572008833883791398),(1284,3911083585281550499844),(1285,208923115102330),(1286,71637414930176079903924360),(1287,1139514621721690274),(1288,1720444885033271361),(1289,886403153092084788631398088770),(1290,169328817643556),(1291,1878069772278399036),(1292,9335164993771436155048),(1295,170428463489062),(1297,3914970574576625223016298763239456),(1298,9408979023552426016954),(1299,69827377963105),(1300,209465488941153),(1301,95668787273862),(1303,69827377766480),(1304,228704928907296),(1305,991340),(1307,1148555358362910895),(1308,1720513054888411198),(1309,1333094629981364262),(1311,1396185707835727910),(1313,1918587497101152796676),(1314,114856734558500736306462780),(1315,572025876515127325),(1316,307041168638452088749129244700),(1317,208915733127228),(1318,572025878662758438),(1319,195720317935657),(1322,69827377643580),(1323,68727664689212),(1324,2785331),(1325,74357719601440902302318798),(1326,9408708771837098868896),(1327,4612235510912603635741),(1328,1148557009912266936),(1330,8781695134059420057773),(1331,130857454665901),(1332,136905573982401),(1334,69827108847638),(1335,1720444885033271343),(1336,1148555905367113890),(1337,9002839869819178000541),(1338,3514697),(1339,572025878662783014),(1341,1711554783766609940),(1342,1135037963551768748),(1343,193522570108960),(1345,74357940935341591244529842),(1346,56628875796521),(1347,2785429),(1349,1139534415481471191),(1351,68723503702036),(1352,13209264933140576059430),(1354,963869836059918422),(1357,27985420348),(1359,12886466733),(1360,1950162546862833712),(1361,1071986469257322701),(1362,1148524019194282141),(1364,9002839869819446468756),(1365,614083548268930287712624230520),(1366,1121520016703365301),(1367,3416084),(1368,1139535515060002990),(1369,1720444882952634419),(1370,27985068052),(1371,963850594338021462),(1372,66524816048157),(1373,1148557009711120574),(1374,869298643609600157),(1375,1148554809747972277),(1376,170427859386390),(1378,572025876515356704),(1379,9334921797191997907104),(1380,9076770979996205047831),(1381,1013430876867518649),(1382,229256563433501),(1383,9371909852130196578344),(1384,1927609364018274324),(1385,170434436153382),(1386,4095636594410358423596),(1387,208915733127276),(1388,9076870067985173766183),(1390,1535784102480298022),(1392,66524010586141),(1393,229252536901661),(1394,170428664815654),(1397,572025878662783005),(1398,193520556818509),(1400,1612451401232195625),(1402,8523849815),(1403,99141657449580472465145860),(1404,68727664451613),(1406,130857454641328),(1408,77076142290422957662797969),(1409,9002857887516893552808),(1410,9408708773487171616928),(1411,869299194036486289),(1412,262466865186185465618499870747),(1413,77078356174465467019624610),(1416,369324309858295813),(1417,3121509),(1418,8523409190731657134287),(1419,9076811514592278274246),(1421,76473782561643824523026564),(1423,51682885156884),(1426,869295895300382880),(1427,572025877656207380),(1428,314470321470415540720478142508),(1429,4612235511461017100317),(1430,463918593730748438),(1434,9408852906269715611783),(1437,1148541614803321039),(1438,1013428677844263072),(1439,1013428677172789405),(1440,8302021240249377882269),(1442,563017027993051177),(1443,1144000075715223573),(1444,3481957),(1445,972878685320429701),(1446,16711950505),(1448,140203236532443),(1450,1387141674136125481),(1451,544992186069606422),(1452,25301065788),(1454,572025880273731646),(1455,846777897163235461),(1456,170428463538214),(1457,2072663),(1458,9408911461310067622054),(1459,140204511650014),(1461,9408965512751396298927),(1466,8707800057628622971040),(1467,9408852906269715513494),(1468,180325276000273),(1471,1148555360442638399),(1472,6308945942),(1473,1121531560098963625),(1474,196819964190758),(1475,38387195094804027274428424),(1477,14362534021),(1479,8301827554674377588872),(1480,3416100),(1481,208915598630972),(1482,9408947491206262562978),(1483,1135011022027219100),(1484,1720444885033402430),(1485,1396172512890789910),(1487,9408947485158747242658),(1488,136353804714048),(1489,68727597441053),(1490,7047444454062500708488),(1491,2785491),(1492,1035913683047718933),(1494,23892107362),(1496,229260792365237),(1497,9076766473646993752159),(1498,229252201357332),(1500,9335043396581497151656),(1502,196819964190761),(1503,193520556793888),(1505,1860056471401119782),(1506,572010485097414688),(1507,9408947485158948569250),(1508,14093884496541143916583),(1509,1585336894333083680),(1510,1148557008100319422),(1511,4685909895567288565780),(1513,15976492714780099256361),(1514,1612345298024710185),(1517,981897982156210240),(1518,62870636594536924620849285),(1520,1013431976647655581),(1521,9298172442926567243900),(1522,139104932782273),(1523,186937780977702),(1525,208915598417979),(1526,139103657705574),(1527,9408965508355497582782),(1528,1720444884831576111),(1529,227056064118871),(1530,9076811514592278274198),(1531,1531394301769334804),(1532,37480722203628425615786028),(1533,37480722203630075017445425),(1534,37480722203628425615786033),(1535,1396185711593791535),(1537,1013429776952918153),(1538,23891632164),(1539,1139542110049312935),(1540,8458074321772422896898226222800942),(1544,208915598286893),(1545,27985420365),(1547,196819493986351),(1548,9408974506756511072358),(1549,8121057383),(1550,66527702081572),(1551,108211847827261846859669536),(1553,170428396429350),(1554,1639378441399312433),(1555,170437120507942),(1556,1148545463832150192),(1557,23891640423),(1558,195720317837317),(1559,1148557009039663285),(1561,572010483352510493),(1564,140203236507838),(1567,11806488233050628382752),(1568,1148555359436914878),(1570,544961945942671368),(1571,2150098845719447346883892655210500),(1572,544996034963906582),(1575,27985059917),(1576,972895723387936791),(1577,1144020420103487504),(1578,2916459),(1579,1148557009711014095),(1580,1148557009576493229),(1581,9408978994413287415970),(1582,1711554783766782029),(1584,127557308907629),(1585,14905446628855839596585),(1586,981902380337037398),(1587,38387896201692564689485856),(1589,9408947493957323702462),(1590,2785371),(1591,9335169515514481582200),(1592,106115355779234),(1593,463909247747694600),(1595,56627600588808),(1596,1616814808764809224),(1597,196819494232105),(1599,1148544911525945506),(1602,21542969404),(1607,1148556459015676111),(1608,2941239),(1609,197366498344998),(1614,14499618259234564980780),(1615,25503432811),(1616,106113677393948),(1618,1035907085978312785),(1620,631423777755100336306609701014),(1621,9076798001593969721415),(1624,229260523905149),(1628,175928370536496),(1635,1396185707030372393),(1637,176478126587936),(1638,93699942347398218380722214),(1639,69823657410009289765077124),(1642,66498484090639526938181777),(1643,1148555360443285679),(1646,1585447395251576864),(1647,15089670863666976956420),(1648,66526963810336),(1649,66526963695648),(1651,195721459155021),(1652,193520556695584),(1655,1396172513696170031),(1659,8302034753247350751377),(1662,1148538315999994054),(1664,3407993),(1665,1139547611432681641),(1666,68727597588540),(1667,193520556679200),(1668,169328817643561),(1669,131407076188294),(1670,6912983127),(1671,119859250946199),(1673,1585320401456857105),(1674,1585320401457127453),(1675,2891858),(1677,999917878962077875),(1678,106394253839212728713723936),(1679,101167217483897),(1682,391848905736101929),(1683,1441256895997812796),(1686,66524010586132),(1687,756683908745666600),(1691,122113314174702018139258909),(1694,972878685320413319),(1695,73751264213560905136504964),(1696,103912372674681),(1703,83722024154955344087973954),(1704,195719982391337),(1706,1540287703718486038),(1708,37480722203628425615786021),(1712,106115624304809),(1714,572025880273862718),(1715,1013430876934627488),(1716,991314),(1717,869298094323605664),(1719,609133602681357510002217107588),(1721,66524614639638),(1723,77078356174464369454448802),(1724,169328817643540),(1725,96716463925156081215733777),(1727,1013431976714764481),(1730,140202632265903),(1733,53332153090077),(1734,1531394304520994857),(1735,11806479192865823432736),(1736,12618969113984703447062),(1737,117660630065216),(1738,238050777505840),(1739,140202833731774),(1740,17047216301),(1742,67628085788694),(1743,1387144422915194909),(1746,463918595878404137),(1747,1139541561568633005),(1748,1148552610657870031),(1750,534848433545741432216198643844),(1755,66526292459573),(1756,1130525566757953671),(1758,69827377963102),(1759,122604070346873),(1761,118209647952019),(1762,9408852908468806017232),(1763,70124818809619494066225312),(1764,1071986467646464175),(1765,1013428677844263047),(1766,1139534415481462938),(1767,972865490509791241),(1769,1441221704109490224),(1770,314468809833471633322033012780),(1773,1135026966690889852),(1774,136903694680233),(1775,1008899235062554720),(1777,1711437685778194461),(1778,7121258456904314945672),(1780,1035947774888738918),(1781,1148554810553204905),(1782,1878069767647412269),(1783,53332153090113),(1784,22012485711),(1785,140202631618623),(1786,51682885484597),(1788,6510272577),(1790,196819494019113),(1791,1148554810553540792),(1792,1387137825643855877),(1794,1148557009576632508),(1795,1013406682913554568),(1797,1148557008301646014),(1799,66526963810333),(1800,1441187618040913952),(1802,1396172512689463318),(1803,1013416031782633648),(1804,108211995432745131888222249),(1805,140204712976574),(1807,27985616978),(1809,6912925737),(1810,1860038328989302806),(1811,441381903896182804),(1813,140202833797265),(1814,1144032512986611838),(1815,98966516703367),(1816,9335047910077265846336),(1817,1144000075715584033),(1819,7969961814929628725395),(1820,66526963277841),(1823,139652338819167),(1824,69827377766417),(1825,85771571437601),(1826,1639505985754783820),(1827,981897982155816976),(1829,9408852905719624155286),(1830,1013431975707672733),(1831,1711436586065338413),(1834,262463237744544753136515039236),(1835,8120827974),(1838,1116979029250982008),(1841,69825498456124),(1842,963862685005815845),(1844,262470492037476332792856092678),(1846,136905774579814),(1847,1008926177124515936),(1848,262470492037476332790507159556),(1851,180326417227855),(1853,1387137825644027924),(1854,56628405936148),(1855,8560118009301034123397),(1857,1144006668691431464),(1858,8191327264454791561351),(1861,77077322904561673680732317),(1863,2785367),(1869,57730008154594898541330440),(1870,169334790332452),(1871,869283245211426837),(1872,843863),(1873,1035923583149596809),(1877,3088404),(1878,981897982156013608),(1880,544988885588361264),(1883,991319),(1884,208915598770267),(1886,619028357324096069213833412762),(1888,1004372544012664870),(1889,1396172513494843433),(1890,15089914069593136472110),(1892,1112492474403037348),(1893,9408979010356273127603),(1898,4612235516959112183837),(1899,14905541226988472623148),(1903,14905446628856040955950),(1906,23891599396),(1907,103911969529885),(1908,140202632265839),(1909,9408978994411810865312),(1910,123705863176220),(1914,1044941228771451043),(1916,1387144422915194925),(1917,76473782561597088365715497),(1919,262463237744585288282276012038),(1920,7121298999747663904928),(1921,70427898814747243195924628),(1923,9076843046387410395302),(1924,9150598491985956544632),(1926,1139530566855147724),(1927,227056533954630),(1928,9408965513853054943334),(1929,56628405936157),(1930,9408956494009484279928),(1931,140204511649887),(1932,1008928926910218396),(1933,71939609662750368669941926),(1934,229256563531829),(1935,1148557009174118615),(1937,7121271971552024608925),(1938,5839003701),(1941,1135034662265421999)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2753348 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x284a173c2e71609 0x2d2426e84d719ce 0x1ca43978d0d1376 0x1b9429988291d1e) (w 0x209c24d8b0b1066 0x18241c787ef1046 0x17ec32f80931056 0x18640fd8a688c33)) (q (w 0x126c58387b883f7 0x18661c7816702ee 0x2cc2c083211651 0x186446d88d911ba) (w 0x18543b188bb06ca 0x208c4138acf07a6 0x20d43148609105a 0x29a4049882b03f6))) (q (q (w 0x20a44d280030bee 0x29a446540b38fa6 0x60a190c8330bea 0x112c54d87b9062a) (w 0x20d446a8a2f0f52 0x20a419080b303f6 0x2ce304838f0936 0x60e1c786090935)) (q (w 0x3432190c18d0165 0x1856049882b09de 0xbe447b8b290cd5 0x160463884630dba) (w 0x3b542e089130572 0x1f4c2d480c50666 0x14bc20d84c516ea 0xa7c756840d08aa)))) (q (q (q (w 0x18a426a84f30706 0x2cf400188330bda 0x17fc55689fb12d2 0x1fbc4118615104e) (w 0x20ac29981fb106a 0x2cc0c183210126 0x389a059c0b3094a 0x13846704183835e)) (q (w 0x7ee059883102da 0x59c0c48d2f0a29 0xc3c7893505fa 0x20c43f789a50c1e) (w 0x3c6438d43218166 0x30bc48b85f90836 0x3aaa2f6c5070fde 0xc30ac611018a))) (q (q (w 0x209c19088330bda 0x2cc418883503f6 0x1d6475641fb826e 0xc8646584c90982) (w 0x161c2c286fd178d 0x1fbc19086590eb2 0xc86465860306a6 0x15d63e985750005)) (q (w 0x1fc3dc844b0d1d 0x5fc24b810902a2 0x24d447680db0e22 0x183c3c8878f0de6) (w 0x18e433983650aea 0x180c059883108d6 0x16ac14787d3069e 0x3a740a841098fde))))) (q (q (q (q (w 0xe3c388817f12c6 0x91c0d087910d26 0xa3c2c4834f010e 0x53a043c7ef0b56) (w 0x299207acd0f01ea 0xb2a0a7c3dd0ad2 0xcd22bac23d1212 0x23b4001857501ea)) (q (w 0xd940a7849d01b6 0x19bc33a85d70bd6 0x1bcc756859d11be 0x4243078791010e) (w 0x180c0598831071e 0xa3c3e9834f0422 0x132a043c7ef0b56 0x282a07ac5070826))) (q (q (w 0x42633785c10c4e 0x3ab42c485690b89 0x3d4084859d0b2e 0x20cc307878711ae) (w 0x258a07ac6031062 0x59c0ac83b911da 0xe3c28a850b02b6 0x3d20a7c0b31062)) (q (w 0x16ac14780b30642 0xf4423840f58fde 0x111c24e8479079a 0x23b40cb814f01b6) (w 0x29d449a871112c6 0x1e3c379892b1376 0x183c3c887870f0a 0x19bc1b2882b0b1a)))) (q (q (q (w 0x11ac258867316ce 0xd3c147808701ea 0xe3c3f7882d0b56 0x180c05988310fa6) (w 0x111c7348478810f 0x338428581530956 0x384206882d1046 0x1e3c49a87871256)) (q (w 0x3ab405988310c1e 0x12ac22386d481eb 0x142c6f681550d9e 0x23b41bc837f19c2) (w 0x1e1c3c786f3126a 0xa7c30780f50f22 0x208c0bf82fd0006 0xc8441987ef105a))) (q (q (w 0x3ab420680b31062 0x21c26a84ff09fa 0x56447640878fa6 0x7ec04340f582b6) (w 0x2fcc0e84087906a 0xdfc207882d1046 0x12146c882db0b92 0x23ac07384810832)) (q (w 0x1e4437984e101ca 0x1e14466878711ae 0x20cc307878f126a 0x209c05988310642) (w 0x20d40fd87d3010e 0x174c0ae8cfc810f 0x2cf422a8ead16a2 0x180c250818d033e)))))) (q (q (q (q (q (w 0x20c475b882709f2 0x20d404388290166 0x39e27d89d8810f 0x5540a484ab12c9) (w 0x142c207822f070a 0x2b5c45d87890a1e 0x24d43c388d70c52 0x1e1447b837d0f1e)) (q (w 0xeca0a7c4e70c1e 0x209a0a9c3b70682 0x5ac52341559d6e 0x1aac372882682b7) (w 0x12942fd8093138a 0x3ab4261813e82bb 0x11544e1413f967a 0x13e43ac8ead032f))) (q (q (w 0x167c6e4867083a3 0xfdc3158a5683f7 0x156c10d86871412 0x2a6c37587130ec2) (w 0x31c060829f0a66 0x20b44118327151e 0x2cc41080931056 0xc8637f800285fb)) (q (w 0x5cc41042fd85fa 0x37bc41043358166 0xd0641384610166 0x2a3a069c0d30005) (w 0xd44194385864e 0xf4417e883287a3 0x13f415642fd866a 0xaac00142ad8806)))) (q (q (q (w 0xbf617e83408557 0x67a172c2e50005 0x1e8c53d434187fa 0x1a9c09e43d18e66) (w 0x6cc00143d187a2 0xbb617680028367 0xa1fec65d0005 0xb3c00142cb8596)) (q (w 0xb361668002859f 0xa1a4c3490005 0xb2400142d185a2 0x33606680028593) (w 0xa06ac0d50005 0x17e4001440f8bee 0xb8e17180028833 0xa174c2e90005))) (q (q (w 0xabc1b141b7836e 0xaa6154800286c7 0x6fa0dec2af0379 0xb1c00141bf855e) (w 0xd661ac8002858f 0xa255c9030005 0xd0c00144b19306 0x132e59280028687)) (q (w 0xa27dcb5f0005 0x8ec00145699552 0x15d650780028477 0xa2e9c2af172d) (w 0x8dc00145ed9606 0x17de5d88002846f 0xa2fcc7db0005 0x301c0014619922e))))) (q (q (q (q (w 0x51e0a380028cbb 0xa2aec55d0005 0x2ee4001468f9432 0x1bf658280028dcb) (w 0xa37fcc5b0005 0x35ac001471b9372 0x1d8e6e180028e6b 0xa3b2c97d0005)) (q (w 0x347c00147779c6e 0x1e2e55f80028f07 0xa3cdc2af1c5d 0xabc146479d9d92) (w 0x87610e8002851b 0xa3d5c8af0005 0x19e400147ad9d96 0x1ede52e80028cf3))) (q (q (w 0xa3dcc9550005 0x8e400145138a26 0x1eee4e380028473 0xd721a2c3450005) (w 0xd5c001435d855e 0x1f566f2800286af 0xa3edc82f0005 0xabc1af42318462)) (q (w 0xd7e2768002855f 0xa276caad0005 0x2e0c00147ed9a7e 0x4600880028fe7) (w 0xa3fcc8e30005 0x28c00147fd930a 0x22e04580028147 0xa04ec09d0005)))) (q (q (q (w 0x2240014817952a 0x6560ca80028113 0xa40cca730005 0x148c001434d869a) (w 0x1bd637a80028a47 0xa40eccb10005 0x2674700400385ce 0x207e25082ac85cf)) (q (w 0x222230bc0e50c2d 0x69c05c482f90ce 0x287c6bc897501ba 0x1e6c69e483791da) (w 0x634136809c8f37 0xee418a864684db 0x3a2c2578629052a 0xbbc0ca829f13ee))) (q (q (w 0x63413683e71006 0x20e6307878711ae 0xf9c41ec2e50f05 0x105c696483f84da) (w 0x1bcc442883f143e 0x191c41c88270f22 0x235c13683e70c52 0x21061c1860f0f0e)) (q (w 0x11e4421c0bd0f55 0x9b41f38803063e 0x12bc30787871256 0x3952422c3151082) (w 0x11c423c84650186 0x2184442838f066e 0x211430787871256 0x20e441381c3045e))))))) (q (q (q (q (q (q (w 0x211420b8836908b 0x1a4c379826d07ce 0x20e4413860f0f22 0x210c2394837910a) (w 0x20dc50f82d90ba2 0x24ac3c886f31006 0x2104257860f0f0e 0x105c3d54473862a)) (q (w 0x102c40880bd05b2 0xf9c401888508e6 0x235c3c886f304da 0x20e4413860f0f0e) (w 0x102e18a8841095e 0x30449784351ca9 0xa7c50f8d79018e 0x183c3c886930de6))) (q (q (w 0x2184442840b107e 0x20e4413826d07ce 0x72463f88828817 0x21bc44144359006) (w 0x172c31382dd0392 0x1bcc13683e70c8e 0x183c3c388d70f22 0x21042578839104e)) (q (w 0x209a239c40b06ca 0xc541da8839086a 0x634205836508e6 0xb9221ac841095e) (w 0xecc21a82dd053e 0x1bcc0c68473062a 0x102c1b2860f0f22 0xedc42c8112886b)))) (q (q (q (w 0xde41bf86ce88e7 0x37421a48118d0a 0x31c0d38974906f 0x38441b88111087) (w 0x10d416a883f125e 0x1a4c41c88270816 0x2184442860f0f22 0x2ed2136c26d07ce)) (q (w 0x2ef216ac787018e 0x17ca205c1c91926 0x2f5221ac63b0552 0x1a1241bc1c918f2) (w 0x2c241cce5512da 0x2116453883f8eb2 0x211e6158b131329 0x2f521d2c6290749))) (q (q (w 0x21264dd82d90b9e 0x212e3c887850de6 0x342242cc1890451 0x13f4337486992e2) (w 0x11a2443c6030c72 0x3e4167446996c6 0x96612c8d1b092a 0x224e1e685451999)) (q (w 0x22ae2ea85e5059d 0x119416c855b1021 0x72442548af8ba2 0xd94774889c9097) (w 0x22ee3c2884b1376 0x1f9a468c0bd059d 0x5b453f44bf897e 0x71c07082dc91b3))))) (q (q (q (q (w 0x81c7518200838f 0x100c2688d6691b7 0x104c6bf43f987f2 0x14ba0cfc4f9033e) (w 0x15aa268cb3d114e 0x1d1c1cf8cdd177e 0x15ae0b987030e26 0x229e06880cb07f5)) (q (w 0x160c19c86f70ee1 0x26a471c87dc8673 0x1b5237bc85102fe 0x1454287844909b6) (w 0xbb445586f491bb 0xbcc5c58b4a91c7 0x129428388511352 0x12945c5811891d7))) (q (q (w 0x1f740f8888a91f7 0x7c618a8325064e 0x14ec247857d1a12 0x220c47d82ed11fb) (w 0x2d3441388eb0126 0xa7c2a98d9e91f7 0x1f7404988830392 0x209c47d80d1102e)) (q (w 0x154e00488eb169a 0x220c4718e6518ed 0xa402b84a50126 0x154c03588270056) (w 0x220c47e88268053 0x154e4448b4d0126 0x205e25285e50de9 0xe5a475c37104dd)))) (q (q (q (w 0x1704384827102d6 0xa0c23b844f0e66 0x35ea47dc7dd0ca6 0x1d740b387c30e12) (w 0x1944615852f071a 0x23f618a857d0b6a 0x234c138816b0e55 0x174422789e30b82)) (q (w 0x23f432988fb0506 0x7241b8868f062a 0x177c475858d0fba 0x1a345254283904e) (w 0xa0c445821913be 0x1fb405e86250c3e 0x209c0e488170a46 0x12940498883169a))) (q (q (w 0x37fc446838f0052 0x22242a982ed081e 0x1d842e88ab48507 0xc0a205cbbd0816) (w 0x2c2403982a50d4a 0x12a4205858f1652 0x2cac63282490afe 0x1f0c18a8269108e)) (q (w 0x2f404482cb08aa 0x6ec1b283f90972 0x132c04588270fda 0x18a41fe87dd032a) (w 0x8e437a888b0bca 0x21844018885081e 0x220c2998029094a 0xa632f82f30126)))))) (q (q (q (q (q (w 0xa45a683d9104d 0xbcc4d480931106 0x2224283828310a2 0xde41bf8efe8053) (w 0x1cb40e38e7d0b02 0x2d34413853b0dd2 0x298437a888b053e 0xbcc014888d12ba)) (q (w 0x2184442828310a2 0x222425280931106 0x86448a839c8053 0xa043e1881902f6) (w 0x1ce4288271052e 0x220211cca291495 0x29f2109c0290426 0x163403685bd141a))) (q (q (w 0x1ea41aa86650f86 0x20742b380730e8e 0xdc43148213081e 0x214431f888905ea) (w 0x37aa039c0291102 0x84e44482f5081e 0x63c09987790721 0xd542ad821b0f86)) (q (w 0x1c4c3a3876119de 0xe142998a9b0dd6 0x2234109829f064e 0xa4440886100e6) (w 0x2224049888310a2 0xa4731888080e7 0x19542be80de8267 0x177c1078133062a)))) (q (q (q (w 0x340c4ae80291102 0x222c428888905ea 0x2d24772407380e6 0x14f40d089aa81bf) (w 0x14cc23c872f1692 0x146a099c0931106 0xa540bf8f231e56 0xa0e6e388da8427)) (q (w 0x1cbc0868b49175a 0x1f7406284790266 0x65414a85670426 0x18fc03982f51006) (w 0x222404988830a66 0x4ce0398889136e 0xbd40998d031115 0x39fc0df41339112))) (q (q (w 0x159c6cc8ac70506 0x200c0ca8153052a 0x17ec03982f50126 0x6e20cac8890266) (w 0x159c28d83b912b2 0xa44408803052a 0x4cc4ae807305ea 0x6560ca888b1112)) (q (w 0x43410381a10759 0x377414a85670896 0x59c0c487c31c7e 0x1cc09985fb032a) (w 0xa4440888905ea 0x220c396809c8267 0x222409988270126 0x27845e18700832b))))) (q (q (q (q (w 0xa4440819510a2 0x220c09988270392 0x1d1a0dcc8890126 0xbb418a850f0bee) (w 0x21443ee8c33119e 0x6e43e1818902fa 0x24c44181c90706 0x59c09988271112)) (q (w 0x6e6014888109ce 0x24c4418efb12bd 0x18cc1078133104e 0x3c62109c8891116) (w 0xa0e40d88f106b2 0x1fb4167802f013d 0xb644d6829d0f86 0x1d743ad86f314ea))) (q (q (w 0xa0c2be85b51856 0x167c55d826104d6 0xd14512851108fe 0x200c0e4836f0fc6) (w 0x220c41386331102 0x43410188510126 0x2144109810f0206 0x6e4446895d0052)) (q (w 0x2224099888b041e 0x4341798b0a821b 0x222c0dc888d12ba 0x19e2086c8891006) (w 0xb3c26a8349074e 0x143405e840f0bee 0x1d2c23c8d510342 0x1c5c49588c91722)))) (q (q (q (w 0x220c2258b790e26 0x1f0c17981670126 0x209c01488810312 0x15aa087c8890266) (w 0xbfc40e870306d2 0xdbc4ea82ed006a 0x220c43088850392 0x220409988270126)) (q (w 0x318a0dcc8890052 0x6e4428420391ba 0x43e0868167021e 0x59c0c48d130f85) (w 0x23543d789351c7e 0x2204087888d021a 0x5f410c41b98052 0x21444f088cf0f86))) (q (q (w 0x23543d887090372 0x43c4468e3f0392 0x22240498883021a 0x4cc41380291102) (w 0x27b42de410d82ce 0x123c499410f9576 0x24c441888d0c66 0x83c09988271112)) (q (w 0x6e43748a3e8373 0x222404988830392 0x220a0dcc133104e 0x209c4448093150a) (w 0x4cc0dc888b064e 0x279421887028373 0x7241b8817911c2 0x11e40d088d0841f)))))))) (q (q (q (q (q (q (q (w 0x209a109c92b1722 0x4cc0498883041e 0x222444680291102 0xa7437589e2841f) (w 0x68428181c91722 0xbb41ac851301a6 0x220c09988270372 0x1992130c8890126)) (q (w 0x2ca45fc8ed71326 0x1ea46838bcb0daa 0xca418c85f70e8e 0x5e410780ad062a) (w 0x221444682610fba 0x220c014888110c2 0x6e4176888b0126 0x26845f3420f9112))) (q (q (w 0x30ac3ae875b0de6 0xd9423f82830afa 0x167c0e48abb0d42 0x83c2fd86330a22) (w 0x220c401888b068a 0x4cc41380290126 0x83e44481b905da 0x98601486891101)) (q (w 0xa0e2fc82ab156d 0xb2e413829d1c29 0x2d24338879f083d 0xd0c772859f174a) (w 0x140c0d08677062a 0x44c06d82cb059e 0x20743e186eb0506 0x43440185fb09c6)))) (q (q (q (w 0x4cc413840f05da 0x220444480931106 0x6e4069820f0052 0xa0c130888c8507) (w 0x2dfc5c24261841e 0x2a6c381876111c2 0x17ac0e489e5111a 0x4cc41385e5053a)) (q (w 0x86444480931106 0x1f740bc820f071e 0xa0e014888104c2 0x13545de8df311c1) (w 0x1c0c3a387611a2a 0x6e420782ed0426 0x24c4418133104e 0x83c1c782191112))) (q (q (w 0xa444082610fba 0x2b1444641b98506 0x1f7410c81790372 0xe3c014888104c2) (w 0x34c16641b9841e 0x274428420f86b2 0x390444642618372 0xa444088030006)) (q (w 0x1f0c130888b021a 0x6e442888890112 0xa0e15483c28113 0x434044871b0fb6) (w 0x22240dc885105e6 0x26f411c888c8113 0x220404583151116 0x4dc179810d0052))))) (q (q (q (q (w 0x200c13482611112 0x2260dc88510112 0x222c0ca836502a5 0x4344018089134a) (w 0x22240dc885105e6 0xd2c15481408113 0xeca0cac40f07fa 0x1f0c19f805f1d36)) (q (w 0x200c138829918e2 0x29dc44642618392 0x9844e987111116 0x220c40181c9032a) (w 0x209c01488810126 0x2144179810d0266 0x2243ee88890372 0xe1c40181408113))) (q (q (w 0x25d47758e64821b 0xa7c40180c513ee 0x9a41a787dd0112 0x200c4608389021a) (w 0x96c3f8410d8112 0x43428d413384ae 0x36c2394141911a 0x1e4437986c51582)) (q (w 0x21ac30681c9017a 0xecc63f83151106 0x209c0868803076e 0x1bf40a0888d0112) (w 0x183a086c88d1006 0xaac1664141927a 0x6e6069811c832b 0x2bc212dc9b30731)))) (q (q (q (w 0x1e443c286c51376 0x399415b42618c1a 0x183418a87910d26 0x9844418c7f076a) (w 0x986413829f1006 0x14c422283ed0abd 0x30b42be853d0b82 0x9b413a42cb803e)) (q (w 0x221405c888b13ea 0x180416540b99006 0x39946848e7b0172 0x220c06e81c10b2e) (w 0x29d439e82db05b2 0x1e3c37986931192 0xea430687910f0e 0x209c13083651182))) (q (q (w 0x8a4086829f05de 0x2e6044865f1006 0x6243e186f70111 0x338205cc8510172) (w 0x1374119410d89aa 0x20a40e587d30a1e 0x17846354233904e 0x9d678a852c84c3)) (q (w 0x23dc46684df1285 0x235c49a82328597 0x1e443c3878f0e12 0x20cc17e88310c1e) (w 0x20843e981791046 0x139c1be42339052 0xcfe1118a148607 0x33da1a2c70d0525)))))) (q (q (q (q (q (w 0xf3c1f2434f8942 0xe462ff849f0d92 0x21c21d4c44907d1 0x13c41fb43c3927e) (w 0x100c1c843cf89d6 0xc9436343918126 0x2cc4108321018a 0x287c01f88ec87b3)) (q (w 0xfe604d8478807f 0x13f44e0812b1449 0xd1636983448257 0x3ab2173c0c705cd) (w 0xff6487898b0982 0x13f4756858503ad 0x17d41fe8347144a 0x21c30182fd0eb2))) (q (q (w 0xc5443f41d78cbe 0x21c41083fd0807 0x1d640eb88310cbe 0x21c201882087fb) (w 0x100e0eb88310cbe 0x262c75684c10255 0x1d641fe85db0806 0x4ae32f80870c06)) (q (w 0x1abc3668df10ecd 0x2e4419580250362 0x3c7454d8c1308f2 0x24d4636812b1066) (w 0x1e1c3c7892b14ea 0x20840eb88310c26 0x208c416865f010e 0x941598cde8257)))) (q (q (q (w 0x2e44636847907ee 0x15fc2c087871256 0xeac4ec877d0c26 0x20cc17e88310e9a) (w 0x19ea0ebc823105a 0xea435783f3007a 0x2fe40d883fd989e 0x11c4117802508ca)) (q (w 0x31b43aa877d1722 0x8bc11544039256 0x18fc20184788457 0x35c5c844039256) (w 0x100e201840b9256 0x107e2c1809b0ed9 0x1d543be871d17f1 0x1a4c4118793035a))) (q (q (w 0x1e3c49a88c90f22 0x184c3c3892b18da 0x11941fe84888863 0x11c429b8bf9004a) (w 0x23243aa877d08f2 0x18fc1fec92b18da 0x10c45198b91045a 0x1e3c53a89350806)) (q (w 0x18fc41186130f0e 0x100e095883503ae 0x30414f8cef0575 0x2cc410882d1172) (w 0x1d6c4d0875d0de6 0x24c41585330a7a 0x20d420188310642 0xc8441844318256))))) (q (q (q (q (w 0x1ec2247c40308e7 0x3b1433f837d0cc6 0x1dc43b784d9109e 0x12a614f85830ed6) (w 0x12a422484e707e1 0x18fc411882d1d06 0x24c41580b31042 0x151441243f1906a)) (q (w 0x12e61d48471079a 0xfdc36a818f0545 0x33bc51f855b0972 0x208c41684a3053e) (w 0x14cc05988210bfe 0x86c63680931056 0x1bcc34989bb1342 0x30ac3ae87530eb6))) (q (q (w 0x10c424781ad07e2 0x24c415853303ae 0x4ac41a84031062 0x12a419a8d068547) (w 0x3b94116848f1d06 0x1c5c464874b1856 0x20ac41082a30e26 0x100c41880930166)) (q (w 0x4ac41a81d70c7e 0x2cf2095c823105a 0xe4424f8ead0302 0x4fa151c12b1052) (w 0x604250813f9516 0x20a42bf83359066 0x63c23a43f18256 0xf414985cd0e1e)))) (q (q (q (w 0xfa41f98c2b0a72 0x232453a83f1189e 0x184c3c3878f1256 0x11ec41182a31062) (w 0x3ab2151c40d07ea 0xd643b286e51596 0x1e1c6098833098e 0x20a404988310c26)) (q (w 0x8721f8c40d0256 0x20cc5438b910342 0x306c3c3857f1256 0x11cc09588290c26) (w 0x87615183f11056 0xa8e59e8b3f1d59 0x4ac414849f0722 0xfc609588290302))) (q (q (w 0x11d4193846317f1 0x2fe2201c92b176a 0xacc23884631a0a 0x184c3c3892b0806) (w 0x9423c4403845a 0x31b41fb86b30912 0x29d4772821b0806 0x1e3c49588c91376)) (q (w 0x184c60d87870f0a 0x20b429983f11062 0xfba1f8c21d1046 0x1224000802107b6) (w 0xfdc36986b30e1a 0x62e6853d08c6 0xf6e1f9842507dd 0x19ec01c803b05b9))))))) (q (q (q (q (q (q (w 0xf6c01081b10d5e 0x14f429c822d0002 0x20b42e885cd08ca 0x1bcc10e847b1046) (w 0x29d43c388c90f22 0x24c41886130f1e 0x24ac23883f11056 0x24c41886130f0e)) (q (w 0x1e1a0d8c3f11056 0x20c410ec6131e3a 0x6c41f8882b0126 0x6c60958829066a) (w 0x20a40c38b410545 0x6c441084a10256 0x20c2095c12b1052 0x4ac4138eb70da2))) (q (q (w 0x5560aa88308363 0x232c0d8882905fa 0x271441a412b8256 0x2694593840f05da) (w 0x20c4252819308c2 0x11ec1c782331d6e 0x4ac3e9846916c6 0x57452a88348363)) (q (w 0x11840d880c505da 0x8cc75b88310326 0x11a45b1847b071e 0x5520aec12b0fa6) (w 0x11ec0ae88210166 0x17242338d9e82ab 0x2b444d084770ba2 0x1f4c41981cb0642)))) (q (q (q (w 0x209c05988210256 0xf6441a415d82aa 0x57409f81d102ce 0xe4424f812b0fa6) (w 0xc820aec155104e 0x1f4c0ae8193818a 0x5760aa88270256 0x209c09581930fa5)) (q (w 0x2efc5fc419382aa 0x1d1c615853d045a 0x1cbc49584491692 0x2b40c984791332) (w 0x20a417e81790c7e 0x4ac3e9882302ba 0x20ac29980b31042 0x130c07e40b38126))) (q (q (w 0x272c29a84351506 0x10643d68597144a 0x13e43018c570b5a 0x20cc0e58a9a81fb) (w 0x21c4108ae301fa 0x4ac3e987ef106a 0x184c3c38155104e 0x258a0aec0b31062)) (q (w 0x2b344ec8783065a 0x55407888268327 0x1e1c0ae81931066 0x1f4c05988310c26) (w 0xb4c32a41b18256 0x28cc0fe857d01f2 0x59c1bb8873062a 0x2b8c20c84a1027e))))) (q (q (q (q (w 0x64c41981b11042 0x24ac46488f702ba 0x1f4c30987870f0a 0x20c40aa88270256) (w 0x1da45fc413f8166 0x2e4449a8c6d045a 0x1124384892b11ae 0x1e443c3878f088e)) (q (w 0x208c519861319c6 0x1f4c0bc80b31062 0x55609f88290256 0x11e411680c507f9) (w 0x24ac5c88a75126a 0x28cc31f87870f1e 0x208404381d70c22 0x208c09f882902aa))) (q (q (w 0x2cc418812b0fa6 0x2ce2618988810f 0x2d8c0148b6304d9 0x4fe6aa88888257) (w 0x4aa0aac2ef010d 0x24c6f4412b81e2 0x13cc3fd415d8ff6 0xb8c0db82c88327)) (q (w 0x9c41c86ce8363 0x18442fb87868397 0x2d3405882e903a3 0x1f7455c807283af) (w 0x4ac1ac831510a2 0x2c2039cb6303ae 0x309457b41d7969a 0x1a64438839902de)))) (q (q (q (w 0x1dc4365800706ce 0xacc0c7809b0182 0x306c77281af08f2 0x9c2998cef0ab6) (w 0x1bcc38481db0c7e 0x26ec3c388c91256 0x3be43c78a750f0a 0xa7c30887910d26)) (q (w 0x22140958d9300e6 0x10c1f7400783ae 0x188201dc03b0087 0x9c01d86b906da) (w 0xb9c0608ae50816 0x1e1c49586f30e12 0x1e44349878f14ea 0xee0958d930c22))) (q (q (w 0x23b435a836d1939 0xa7c00280a704a6 0xee0ed803a800b 0x173429c857d03e1) (w 0x24ac01d82b908ea 0x1e4434987871192 0x364c039829f0c22 0x1ffc00381d70256)) (q (w 0x18446c987910de6 0x4ac039829f03ae 0xa65b18028800f 0x342201dc0d30f75) (w 0x1ce34980870816 0x78c1df804107dd 0x2e4423888390d0a 0xca409c83191a6e)))))) (q (q (q (q (q (w 0x1b143798709004e 0x29d43c3892b0f22 0x30c05f86110f1e 0x21c6c988851572) (w 0x106014812b000e 0x29e1b683670395 0xec3ee804108f1 0x1e1c4958b6300e6)) (q (w 0xa400386110f22 0x14d4185863c800f 0x2f343018b67144a 0x31bc3fd80b11e32) (w 0x193c3268845107e 0x1cba014c38f0836 0x287a01dc47901be 0xe0446988f71792))) (q (q (w 0x1ce67488dc8083 0x2fe2878ce91215 0x1a7206fc05f06c1 0xfcc1f4801f007a) (w 0x4e65b1888c807b 0x183c2e4868b0f0d 0x235c46141cb9ad2 0x128417b41d79256)) (q (w 0x12840c685e283e3 0x8ce304808883fb 0x183a129c05b0085 0x2440b142a396b2) (w 0x1c2432b409189e2 0x24d43c388d70f22 0x2e444641638f1e 0xae451380888573)))) (q (q (q (w 0x27444542d3871e 0x2104440409d85a6 0xe3c04482b9013a 0x13c427589f0813b) (w 0x1e0c00842b98afe 0xc8419e889505a7 0xb7606a82e50592 0x35940e481c30571)) (q (w 0x224453683ab1b7a 0x225215cc0870706 0x9c15c82e38642 0x225414e8d728573) (w 0x106419e8be5059a 0xb740db82b90022 0xb9408c80db0706 0xe9c51b42b981aa))) (q (q (w 0xc1c16487f904d2 0xae444c8321112a 0x354172811d001a 0x81e10380868573) (w 0x191c14e88d70ac9 0x103c44782cf0392 0x18a44ec88950126 0x126216ec8ab0ffa)) (q (w 0x98c1f283b701ee 0x231433885a70b4a 0x9a400882dd1132 0x22ac18a833d0692) (w 0x13ec04387fd0ff2 0xb9415c8ddf0056 0x3de06a800d0016 0xb940e8c33d03a1))))) (q (q (q (q (w 0x98c41e801084c7 0x3dc251889504c7 0x51c33940f7813a 0xf6c0ec414789f2) (w 0x29640e388ad08e2 0x24ac3c886f313b2 0x1e3c53a87871192 0x173c59541d98c22)) (q (w 0x229400e82db054e 0x300c1f68b16803b 0x19242be8b75088a 0x1bac37788d70e2e) (w 0x1f9c3148383003a 0x21c27681d91166 0x9a41a5831500ae 0x1fe4455814709f6))) (q (q (w 0x4406d800d0056 0x8dc2508117023a 0x35407b81fd031a 0x7604e82e5001a) (w 0x20040378d410e69 0xae0c68b5d09aa 0xac25885191b59 0x24ac6a083b306ca)) (q (w 0x182c3c887870de6 0x13b443b80f10022 0x1284172818d0eee 0x30e407987428057) (w 0x21dc27c82291182 0x6343bb84cb09da 0x1c92037c4a105ca 0x12843bb806f0056)))) (q (q (q (w 0xb32015c2e5031a 0xaac1698419067a 0xac172874f019a 0xac171809d003a) (w 0x225200ec09d003a 0xae17283210f06 0xac00881d11129 0x252a015c32105ca)) (q (w 0x106419e86190836 0xae015809c80df 0x3de2ec85ef0599 0x2dd20a3c295010d) (w 0x9a4601852f0836 0x76614283b883a3 0x6ec2f6879d12dd 0x240ec84cb043e))) (q (q (w 0x13dc00a81d1009a 0x46c032804909e6 0x4c0c684a101d6 0x27400e802b05ca) (w 0x176c2f882cc803b 0xd7c0bf82288057 0x766079880a83a3 0x7f6069834b0fb5)) (q (w 0x8de06682ab059d 0x4ba15cc1030451 0x139c511412f89fa 0x17fc3f942dd869a) (w 0x235440e87a885c7 0x5fc176c0a30022 0xbf6171881505ca 0x1bea183c6290851))))))))) (q (q (q (q (q (q (q (q (w 0x1f2c27385c90896 0x28c0b3818905ba 0xb9414a88150022 0x22cc17e87e7060e) (w 0x74131809d05c6 0xb7621487e68147 0x420cac0cd0329 0x8e618a833d0472)) (q (w 0x2662170cc9105c1 0x1f9c05e81770896 0x7417281fd0592 0x3ac43b41fd84c6) (w 0x6841b942e381d2 0x74051808703fa 0x22cc11c82630f96 0xbb2051c01d04c6))) (q (q (w 0x205445980a30312 0xc84131801d05ca 0xd242d540a3813a 0x21a0fec321102a) (w 0x15f4210423986e6 0x1434109874685db 0x17ac42c87cb0896 0x135440a82e50bae)) (q (w 0x23140fe8cd702da 0xd2c1a482690fce 0xc8440a8603003a 0x7f6131809d0146) (w 0x1f6c0d081b10471 0xe1c6b081ba8363 0x4c63b181310422 0xeb2109cb910e8d)))) (q (q (q (w 0x684225816709aa 0x40c42c87cb0fb6 0xbf619088150452 0xbf42d581b30471) (w 0x40c3e587db0342 0xc8440a822910b2 0x7413180a303fa 0x387c3a34239813a)) (q (w 0x21dc21e813085fb 0x6c419081d105c6 0x205442c87cb0fb6 0x33443b41318642) (w 0x4c6190813101aa 0x135422f82fd0a19 0x227a0d8c4950932 0x112c0d883e10076))) (q (q (w 0x1f2c0b386030342 0x8e409880eb10b2 0x8a405e801d03fa 0x2740518321102a) (w 0x17c1f541d184c6 0xf3402a87d5010e 0x2f4075844b0362 0x59c30180ff03a2)) (q (w 0x8e409888590f96 0x2054114801d03fa 0x98c04e80a30642 0x134015849880ab) (w 0x3ac02a802b8232 0x180c0fe82390262 0x27400e82630146 0x3ac015401d85ca))))) (q (q (q (q (w 0x14346ca87508057 0x13540bd80558896 0x18c02488e90f96 0x216c13c80548093) (w 0x24da02ac1671246 0x5f43f3409d865a 0x59c02a809d0f96 0x125426a885b06de)) (q (w 0x12408a86030056 0x11c202ac85b01d6 0x227c0e4836f15ba 0x4402a83cd07c2) (w 0x176c22f82d11636 0x248c17480090bd2 0x15642d86030056 0x1c240be848b0f95))) (q (q (w 0x27bc04e87510fce 0xa44a540a382ce 0xa600884ab121e 0x152051c36f0145) (w 0x135405140558be2 0x454014805511ea 0x3ac00e885b0092 0x224301802b1246)) (q (w 0x1aec2e786828093 0x17c1b781e7106e 0x7243e581a104f2 0xf3444f818b05a2) (w 0x333c74285db0be2 0x2a427c8b3516ee 0x248c075800910b6 0x2252004c6030056)))) (q (q (q (w 0x22400e80090092 0x23a41e087ca8013 0x1c2465c848b04e2 0x27bc04e87510fce) (w 0x5cc1b780290146 0xae1e484d510b6 0x684024c21313dd 0x135401589230592)) (q (w 0x1dfc164402b90b6 0x12442d405585d2 0x1a142bd84788093 0x318c0ee82df01ba) (w 0x21c024836f1972 0x24ac46b8beb00aa 0x1d1c38486f30d8a 0x216c01389ef0ea2))) (q (q (w 0x182024c037114a 0xfbc1aa801f17aa 0x1d8401d85330d32 0x227c36987130e8e) (w 0xf341f080351722 0x229401385db093a 0x30c4b3401f806e 0x27c196807107a2)) (q (w 0x1f2c0be82870fce 0x14541aa83f7088a 0x18645280271a0e 0x1bcc02a8ec3010d) (w 0x44c03087510e8e 0xf84026804f113e 0xa742f882a9093a 0xb240d0801f059a)))))) (q (q (q (q (q (w 0xaf200fc0eb006e 0x234c46b89350e02 0x792026c6eb0de2 0x374340805d004a) (w 0xbfc367404f85be 0x1c1435f804f0386 0x237415e872118c6 0x5cc026836f1a0e)) (q (w 0xdc452892b08f2 0xf2026c8d717d6 0x1b5462e84710156 0x32e41cd8c63065a) (w 0x1d443a487090e2a 0x235c23c8beb009a 0x5cc1b780271256 0x80c65c404d914a))) (q (q (w 0x134381874706d2 0x136c1b7801f1246 0x9c0b9804909ca 0xa430188a50152) (w 0x128444a802b10b6 0x2600e80890012 0x285a00fc3c91e3d 0xe6c4bc87030b96)) (q (w 0x175c2f582cc8053 0x87c5b583b08057 0x1ab40464049918a 0x204c58f873f0186) (w 0xec4110836501ca 0x13844528c710092 0x12d421f87fa809b 0xc4c5cf867108fe)))) (q (q (q (w 0x1f9c0268211070e 0x8a442c817f0f96 0x11ec0138503112a 0xb9401587b9003a) (w 0x1363ed81990f56 0x227c0e482e11779 0x1172027c58d0b2e 0x19bc2e0847f0866)) (q (w 0xd94043804f00ab 0x1241d8823f0366 0x11ec42c8c7101ca 0xb9401587b9003a) (w 0xa743ed81990f56 0x391a027c04d0552 0x12ec2108e6f06e6 0x154336859d0b62))) (q (q (w 0x8fc11e8087025a 0xcc38883b1099e 0x1246f5855d10b2 0xaac027878b172a) (w 0x1342ee85f10552 0xac3dc801d08f6 0x6643d581a105ca 0x20ba015c2630fb6)) (q (w 0x74019c47b1d6e 0x1c6a026c02b0093 0xb94026c04d0506 0x23fc00e404f8fb6) (w 0x22cc31482dc80ab 0x5fc0158263112a 0x2d8c008404f809e 0x228a027c01d009e))))) (q (q (q (q (w 0x23fc072846105ae 0x21c63883b106ca 0x24c38d87f30552 0xb943dc801d009e) (w 0xae01587db0332 0x1f6c015818d0099 0x1f04471402b85ca 0xd2417284a5023a)) (q (w 0x20ba026c18d0056 0x63475b88150452 0x13600e847b009a 0xc3c2528f0311c5) (w 0x134024818d05ca 0x1edc40781ee8093 0x740c6804d0092 0x62427084a68093))) (q (q (w 0xb9400e83b702ce 0x205413488c5050a 0x1240158349112a 0x9a2026c01d1d6e) (w 0x162c4ee404f850a 0x167c66b847f0c72 0x11ec02785fb1b0a 0x9a4024833d003a)) (q (w 0x13404981d9118a 0x1f12026c02b0692 0x13e72187df02d2 0x118444c8d8b0fd5) (w 0xcf4008834b15ea 0x7402680490056 0x3942778b568057 0x8a42574049803a)))) (q (q (q (w 0x74079847b0092 0x388c0434049831a 0x7402488b3169a 0x1260c680f30452) (w 0xd9404384611b49 0x74252808b136e 0xcc0c680f305ca 0x126024865f003a)) (q (w 0x1b0a026c2b91389 0x2f44798729119a 0x18600e84610056 0xac172804d1131) (w 0x136207804901e6 0x134045c30111e5 0x118401580bd00c2 0x2f4045404d803a))) (q (q (w 0x18600e84610056 0x184045ceb71129 0x12600e8049009a 0xca026c065010d) (w 0x205400e818d0452 0x204c44a406184c6 0x23cc39488cd00c2 0x7401580bd04c6)) (q (w 0x1bd4081800280c3 0x76402a8e6d1146 0xac02480610126 0x21a015c9510007) (w 0xc3c39880498ace 0x24c001802b111e 0xbac043402b88c2 0xc01587e1154a))))))) (q (q (q (q (q (q (w 0xae049889b03b2 0x15614f8b2d010d 0xaa030cb4d010d 0x38fc686402b9d42) (w 0x24c15888a308f6 0x2d3402a40658056 0xc44c88a301ca 0x14ac032802b0126)) (q (w 0x2ba015c003053e 0xdca02ac0e90286 0x26dc04380658352 0xac04484a30006) (w 0x3c4c3d9408d8c12 0x18940438b950e22 0x2343e387cf136e 0x24c0ec82f30006))) (q (q (w 0xac04485ff0946 0xd94396408d8c12 0x1c441db87e1013b 0xc4db8299010e) (w 0xbcc0c4809303b2 0x182401580890946 0xedc04e8086813f 0x27c4518c53136e)) (q (w 0x128c17980930006 0x264304802b0112 0x27604680998312 0x273a04fce7d0e85) (w 0x19c03d890d086e 0x15410f8241013e 0x176c2e9830500ab 0x29a404383b9076e)))) (q (q (q (w 0x3143cd89b70532 0x2340c4809d026e 0x24c0ec82f30006 0x2242ff84a30c7e) (w 0x15203dc6090056 0x176c2e983050f36 0xee41db8137018a 0xa6404c8a69010e)) (q (w 0x7641798003136e 0x17fc251863f0126 0x624304802b0112 0x1c4415f87de80ab) (w 0xc0ec86ab172a 0x26dc04386250bfe 0xbcc03d8a690126 0x182401580890946))) (q (q (w 0x1f3c0d486e680f7 0x154043807b1146 0x128c0018093136e 0x156304802b0112) (w 0x57403dc4c5120d 0x223c3f08391167a 0x24c15f8ca113ae 0x128c4db80870006)) (q (w 0x236304802b0112 0x21c4eb889b05e1 0x24c1c789b7011a 0xac04484a30006) (w 0x2f4a015c0550c12 0x1d743a980559376 0x21c04ccd51011b 0x2f9445088a9136e))))) (q (q (q (q (w 0xac23480890946 0xae30480930006 0x1e1c04ec1a91721 0x24c44a809f8c1a) (w 0x11442f38b668147 0x105473780af89fe 0x31fc4bd80830ac6 0x20e2cb8887100e)) (q (w 0x11ec04380a30039 0x36dc001401d8106 0x22041b28093112a 0x3947124083803a) (w 0x2d940e086110f0a 0x20c61c84d50872 0x225400e88810b2e 0x18e461c85010126))) (q (q (w 0x165c30080830ce2 0x92c35c4083803a 0x19c44bf8afc8147 0x40e04f808681ff) (w 0xed2096c28f048d 0x12841a04131918a 0x235455787a88287 0x10bc56a4169817a)) (q (w 0x172c559817b880a 0x12b420d8c648363 0x7960b9891083a3 0x7be3e18eb70f95) (w 0x3bd20fec1730e9d 0x764054856305de 0x80c08188768407 0x80e05480030056)))) (q (q (q (w 0xa544e988d90035 0x24d40a0871f05de 0x40c39186110f1e 0x59c08680fa8423) (w 0x180c1e383c51dd6 0xfec39184071e1a 0x11d2086c2030802 0x14fc72288710566)) (q (w 0x1b545fc876f11ce 0x29d44648d0719ba 0x24ac636878f126a 0x1a4c14f8ef90f0e) (w 0x7f4109c6130f22 0x844392810d0e3e 0x141c1dd870b0206 0x13e42508d6e8207))) (q (q (w 0xfec2038f0d0c06 0x40c3a782030802 0x30ac3a1410d8e46 0x12641d186050afa) (w 0x1efc00d80db098e 0x1a4c46484a1124e 0x18443c887870de6 0x4ac38f810d0e4a)) (q (w 0xf1c1e281030e9e 0xfec39184071e1a 0x2b4a081c2030802 0x12640e4829f0dd2) (w 0xf1425b84a3010e 0x17fc2fa815d078e 0x101c78681030ff6 0x80c20083fb0e46)))))) (q (q (q (q (q (w 0x101c1908f0c8207 0x80c20083fb0e46 0x2fe4519410d8206 0xdbc67483c31a0e) (w 0x21dc3a783bb03fa 0x5c101415d821a 0x7f627c8392802f 0xa101c73908d1)) (q (w 0x18042ab42119d3e 0x8e630182ac8453 0x35da11ec4a50de9 0x1064107423f8bea) (w 0x67e250819e841f 0x1042123c603103d 0x15bc4f842638b22 0x1f6135807c84d3))) (q (q (w 0x1aaa141c5d50c89 0x31c0c1428f8c06 0xa5611783388307 0x21a14cc0271021) (w 0xa2404342ad85ea 0xa2e14580868513 0x21a0d9c1b3010d 0x158c043427f84fe)) (q (w 0xa5e14b80868573 0x21a140c281010d 0x1ac043406d80da 0x6de0db808680d7) (w 0x21a0e9c1d3010d 0x7e404341d583aa 0xaf6174808683f3 0x21a100c201010d)))) (q (q (q (w 0x81404341ff83fe 0x8160ed8a2a810f 0x6f20ddc1db0375 0x76c14d41bd83b6) (w 0xd6445b801a83b7 0x6e0818723062a 0x1dec40084d50881 0x6c2fb82bd08fa)) (q (w 0x1e14384892b11ee 0xdbc30787910f0e 0x3c3425080fd0e4a 0x5c1fd8401080e) (w 0x21dc08180030e3e 0x57200dc723021a 0x1c24495893518da 0x182c3c887870f1e))) (q (q (w 0x21dc08180030e3e 0x311a00dc01b021a 0xb7c16c80dd054a 0x6d4392410386de) (w 0x5760aa8710821b 0x7640aa82b90401 0x6640cd80f302ca 0x59610d840281e7)) (q (w 0x5720ccc9470f21 0xc141b1419b828e 0x2a40a380f2836b 0x76602d8c4681e7) (w 0xa6e15e87830035 0x11f47238e2b0219 0xfec00d870b0776 0x1c7c0548401080e))))) (q (q (q (q (w 0xa6c75b87410006 0x3246a7803c8153 0x2a6c0d580ab065a 0x2e44636847908e2) (w 0x29d4055cc131256 0x1d3c30987870f1e 0x6c38583bb0152 0x2a6001871f0536)) (q (w 0x2a6a01cc0390531 0x3264958b9101ae 0x2a400d80d79a02 0xab402486248153) (w 0xa6e0548877021b 0x135c166c3a91425 0x3434389876109ba 0x17ec30e840f0192))) (q (q (w 0x1d041e982030e4a 0x1843a7829b0946 0x6c1dd8049055a 0x24c015871f0e86) (w 0x21da064c0a910ee 0x1d02101c0a90642 0x1d0c06482031c46 0x80e05488770126)) (q (w 0xc9c0498a850e85 0x1c7c06482030036 0x6e05488770056 0x6c2054c3271589) (w 0xb6c16f82a504ae 0x235c5c981628193 0x24d428a84270f0e 0x393c06441638f1e)))) (q (q (q (w 0x3263148371080a 0xa5c0d8c185171d 0x81415c420380f2 0x165c2f385550abe) (w 0xac42a425796ce 0xa2c103429b8126 0xa2c140821e854b 0x15ac67481f28517)) (q (w 0x7ce45281730e8e 0x7663cc81d91475 0x7ce18b832303e5 0x1cbc5a48583149d) (w 0xc8c19381f318da 0x7ce1b5809b0eda 0x7cc1fa84490525 0x714389818f0e1e))) (q (q (w 0xc5c19186bd03b2 0xdac06388a50182 0x229418b81d904a6 0x1af41b580c70182) (w 0x10c0f441c58e26 0x10e38986bd00b6 0x71468481a90af1 0x64a0e2c09d004e)) (q (w 0x3c00d419389ee 0x1b0200ac019002a 0x13dc5f641d9893e 0x24c11384c31bd2) (w 0x2820f4c4ad0a0e 0x6a023c0a5008e 0x4a412141f3809a 0x90e20986588253)))))))) (q (q (q (q (q (w 0x16342e78c2717dd 0x234c4dd889d17aa 0xa5c0f242538392 0xb7606e83ae83cb) (w 0x1bcc46b88f70191 0x3263c887870f0a 0xb8606a81b70591 0x472172c99b0cc9)) (q (w 0x3a84447411d80d6 0x10ac24042e98126 0x8dc00d42eb8906 0x7e6026806b03f2) (w 0x21c2045c2e90115 0x239c5b0423782b2 0x268a174c27718c6 0x7444742ef8092))) (q (q (w 0x90a00ec89910a6 0x39bc2c285bb021e 0x201c5b3859709fa 0x8a611486330c02) (w 0x90e0a3815513a5 0xa62025c6030095 0x554497873d038e 0x2af41428389076e)) (q (w 0x31410880c10fbe 0x1a4c6bc82b7004a 0xa7c30587910de6 0x20c44788071122) (w 0x9644b8003062a 0xa640d3857b12e9 0xa7c0e4873d125e 0x1e4434986c50de6)))) (q (q (q (w 0x66c06e80e10c16 0x20c44788071122 0x66c12287de8337 0x66e30587910d26) (w 0xd940a381550761 0x1bcc0cd88ed1736 0x20c447860b0f22 0x9644b80250006)) (q (w 0x194c2ba841303f5 0x106431985851c0a 0x1eb429a863c8337 0x66c73784fd16ce) (w 0x1d6431988070832 0x69e44b851d0c06 0x2d9c1b281f7111d 0x18cc28e84fd179a))) (q (q (w 0x846062836a83ef 0xa164c583150f91 0x7dc73782110fbe 0x225c28e8759034e) (w 0x7de15c8228834f 0x130451286f91395 0x30aa114c60309fa 0x35e404d876d0b06)) (q (w 0x39bc206898b062a 0xa7c2ad8ef90452 0x1d6440388650fbe 0x23243c886930de6) (w 0x18443c289bb0f0e 0x7dc447853310a6 0x249c44b851d034e 0x214c30887910d26))))) (q (q (q (q (w 0x34009801683ef 0xf9407489ae801b 0x127200bc5410027 0x3a41f2844b10c6) (w 0xa5c3de8e4308da 0x3142a086030b8a 0x18540cd42998fae 0x34301801717b6)) (q (w 0xade3ac8e310fae 0x221c5ed85851545 0xadc42a85970572 0x196215bc01b0eb2) (w 0x221c5ed8585021e 0x1d6430185970572 0xa6614c801a85e3 0x5dc4a480e91765))) (q (q (w 0x111422c83e50f7a 0xd6c3eb80c50532 0x11b43ac810f0b3e 0x66c2c288550036) (w 0x1a8c09e410f8c06 0x1f5c03880c502da 0x167c2d8835b0842 0x2522038c3150b0a)) (q (w 0x86c1fb4177818a 0x29d40708c6d031e 0x5844958bb51376 0x47c3c387850f1e) (w 0x229c05d860b053e 0x1ef40b881770fae 0x27b42e0844508b2 0x13540388abb06ca)))) (q (q (q (w 0xf941e580e9093a 0x19644e48315021e 0x180c20685850336 0x213400d846d0eb2) (w 0xbc442a853310ae 0x167c259838a80e3 0x13f44438bcd0976 0x18cc15b807117b6)) (q (w 0x6c23687590c06 0x5c42a4071801a 0x1d6431984fd16ce 0x2b8414287d6802f) (w 0x1c400b8bdb0336 0x6c00687590c06 0x182c14a8868802f 0x386c17c87e1183a))) (q (q (w 0x6a409688c1043e 0x2fe2038c00d037a 0x29d463681ad0436 0x24ac5c887551376) (w 0x14cc3c387850f1e 0x165c3f086110177 0x1f6403881470b82 0x201420686330d6e)) (w 0x196420e841300de 0x718b0a 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,484616590993431537272693412140117333016616),(1,1581108),(2,6287809451250353047659524900691987),(3,16980386006),(4,631424380373002425892116021300),(6,163),(7,119860593524869),(8,16912449588),(9,77077507489113046001016966),(10,14631420108),(11,5172640911577901318091196599115840),(12,119860593524883),(13,9798992004),(14,8265109688217842221120),(15,77078356169957470822301816),(18,9408974507856224002144),(19,67),(20,37782916652445147639054358),(21,2040001),(22,22817447965),(25,17047683159),(26,68725986926624),(28,32038858707711989729271812),(29,6912507924),(30,12101424428912837042194),(31,170428463489031),(32,1860056473280094255),(33,228701170335751),(34,130868802688602808906743815),(35,7674638256168252833927),(36,16712015912),(37,9408979006508049604770),(38,9195020328),(39,123155772473377),(41,572023677492002845),(42,15976740412759604633641),(48,16711950376),(50,53329871052817),(52,28790136861),(53,9195003944),(54,9731907624),(55,1148557006959288372),(56,347130056084704306949147979403318524379164),(57,14943448025054197596192),(58,56630687735849),(59,1207024624592855044),(61,1013428127417245853),(62,477902587829124472164515381380),(65,1148544913606451296),(66,123708816728197),(67,8560118009300832550952),(68,14362280022),(69,15033172055),(70,1607843348000186409),(72,86442881931259165788028945),(73,2040039),(76,58281028919337),(77,1787965339506745350),(78,27984830505),(79,8120606761),(81,252559717098202302111119622148),(83,6003855705616592020794650608680964),(84,572025876515299360),(85,8458576931171360785832577847427113),(86,56631359037472),(87,1148545463832207567),(88,139104865665144),(89,139103322087612),(90,1139537164662710374),(91,9408979015856448610466),(92,140202094542912),(93,13909403534560745504821),(95,7139670653092971817871136736509984),(100,13909417057456000344086),(102,10000425012),(103,572025880273395757),(105,10537312308),(106,10000310324),(107,8389599285),(108,933473892974127122781447921705),(111,2398355975301677449233),(113,188022327492615),(115,572025880273756226),(118,10182976556045925785604),(120,139103322169537),(121,1335336),(122,871603483872476814523761074209),(123,1022420481855356980),(125,9076798001593970114721),(126,77078356066362033465212980),(127,6491002498155510675586175904260128),(128,2531348),(129,6287809440370020653111814417072132),(131,8782592875429484397964748338118660),(132,940911507954759504569386270845),(133,139650796069038),(134,16711876648),(142,7969822190144825892904),(147,214020291254243630300654520572190951057104303491694596),(148,7748474770410060284051),(149,16980385985),(150,8707732500884695056524),(151,9408843898516745183378),(152,77076142290418560287391904),(153,66527902998575),(154,122608030015634),(156,139654957023358),(159,103372308125947652242915350),(160,69827109331009),(161,1148541614467702977),(162,1720444885033148487),(163,12953460776),(164,1720444885033164879),(167,4686036011203215237186),(169,9334921800491069620384),(170,12953526312),(173,69827377504285),(174,9408708769087849996328),(177,933444572132135912988148727840),(178,487338850233052525334213587354317234806821),(180,81922140119137),(186,11806479192864413949969),(189,7748194942240917650452603566669868),(193,53879626940421),(199,1842008535035191302),(200,572025876515299369),(201,9150598493086072537208),(202,1098981675520647220),(203,1139534415682797773),(204,207261968801828),(205,9408979023551284920372),(206,22817177619),(207,1148541614467686593),(211,77077286006536938063659049),(216,8301827553025110147208),(217,95118829191208),(218,9298019304593834606645),(219,90718635196456),(220,7969822190145429897268),(221,94569074032681),(223,94569074032693),(226,74957828471581146341613609),(227,170427658084359),(229,8389599340),(231,22817447955),(232,8744761115165628940374),(233,127005338427432),(234,127004801294376),(235,27985420396),(236,1121520017039089871),(237,7084346957107567919145),(239,272377942098479825194458595342),(242,1008903627672453153),(244,9187491981233893638246),(246,19647332235241384120156177),(247,136353804320784),(248,68010268676078800585883676),(249,80273543823400),(250,991252),(251,77077286006536938063659061),(252,9003060547847702609960),(253,9408965512754483560623),(254,1148541615004549206),(255,6789194543930004275240),(256,8560118009300832780328),(257,8301741978034516303912),(258,95668719894569),(259,8560118009300698333224),(261,307041168638452088749129302044),(263,1139511872741154868),(264,3557105693),(265,307045703659964279786043777056),(266,169328817643549),(267,2924897),(268,7896071240446439505981),(269,1612468993418608719),(270,68727597441077),(271,102266259734690),(275,138555176222816),(276,77078356039340435700990109),(277,23891255341),(280,136904768675892),(281,16711860310),(282,195735887781965),(283,4464539943540600832023),(284,1148544363515281623),(285,5111771392894879038907413972549684),(286,136905708281908),(287,9408979025201693687970),(289,139101174210600),(290,169333179719709),(291,1148544363917959383),(295,1711563579859542061),(296,128461577598996836237328431),(297,1022615550695096493853028958249),(298,170427658133519),(299,77078097838970447989162118),(300,549710667369959786622731059252),(301,544971293200973872),(302,229256563884092),(303,631425288912419899384035377314),(304,1148548762098712766),(305,69827176489007),(308,33551455035463848864268334),(310,1013427576855535702),(311,572017632728301609),(314,631424381738367772259096199288),(318,32038895664264827462058000),(319,106114751782952),(320,11879702568),(321,9408942985959314227415),(323,102266460979345),(324,106114751766568),(325,102266460979240),(326,864795044049289269),(327,9408942985959515554007),(329,12102532341912853676110),(331,11879456808),(333,16710942784),(336,51509734935510302828009201757075947524),(337,8389599292),(338,8560118007651430891560),(339,93695662009124756369096708),(340,12550823988),(341,12013690932),(342,16711622696),(343,5111711971772292256281481385705525),(344,8523620439),(346,27984691220),(348,15638257704),(349,1072094461326914589281287962642),(350,12415565864),(351,68723033841693),(352,25569362023),(353,4612230989720588820497),(354,1878067571577167904),(355,103914923008052),(356,846777896022474804),(357,15237582622516415488022),(358,59489605753717006379189048721902452802),(359,9002839868169239298100),(360,9002857882567748780084),(361,138550814122036),(362,207261968801797),(363,3800421137435886690326),(366,2150098845719558045365482536615940),(368,846777893941313576),(369,1117010915222388856),(370,38387896273750158727315488),(371,186937646686213),(372,122112945239820544485171238),(373,1540278906820091926),(374,8117504253867792105581),(375,1148554810553204776),(376,5172640916414637979042398949867560),(379,68010268680582400213254172),(383,562985690569449504),(385,210015244525627),(388,15975173135897138208809),(392,1441187619047546897),(400,16711868468),(407,14905446626656480772125),(411,262462633392378466706752110620),(413,307041168527758110209454997532),(415,1387141674136117293),(417,851275997957562420),(418,6652892824117005601132842364534850),(423,8302034753247283642513),(426,193520556580881),(427,1139531663682060340),(428,139100905775156),(429,1139514621251829917),(430,7084410015748688412725),(436,1441220604597854240),(437,3557105684),(442,11806488200064071442464),(445,1878070867628875802),(446,210015244501051),(450,68723839246356),(454,123709823844497),(464,16913375373),(466,7748194943147648823083879971110956),(468,180326417145926),(478,210023767433310),(480,7563957791726800871560),(481,11806461178467313885216),(484,9408956492909435781240),(485,1613956),(487,15053115179580162408514),(490,391858250913751047),(493,22012354568),(495,999917878962151559),(497,53332622835748),(499,16913186940),(507,15053020595190753755202),(508,1788115973472428038),(511,1711436585125814331),(514,1720444884832075841),(516,1711473419906539573),(519,16712114228),(523,37782842847449505214029845),(524,16980549684),(527,307042075775561172739262947334),(541,68727597391925),(545,8781663611061588770958),(550,262472305868950137102397882384),(552,9408884439714182652111),(555,1013428677172764817),(564,1015895),(567,262474118076943804446558969862),(574,66524815892497),(579,572010485298765856),(582,1531393202459156509),(584,138554371711148),(586,999917878962077846),(589,101712879157288),(597,134698496884788),(599,139652339056761),(607,136353804419100),(614,981902380337037433),(616,626472621581226255008058835064),(617,126458199482470),(628,1540300897656692758),(634,563016477431799828),(642,139102583783488),(656,1139547610023682263),(658,9298172445126060277967),(659,38386863053417298377703444),(666,1884387),(675,139102583488540),(676,1878069768117198889),(678,463918593932075030),(679,131407277514886),(680,4612235493319075242016),(684,1071984270166769830),(688,9408911461309530554439),(692,9002839868169843277876),(696,1441249196060975164),(698,1139514621251829812),(699,945856316234855744563084771390),(700,2531364),(713,1648378493358686254),(714,1648386740299874350),(720,1062963875161702575),(721,17614339910880350967769306588158156806),(724,1144045712428351662),(725,9408839394919600980130),(726,1148557009174143191),(727,29140413743109),(729,1860034479557951510),(731,1387177409069359124),(732,544968543817842729),(745,1135011021691519029),(763,229260792365108),(766,37781330218939061262164000),(771,1333091880732368901),(779,562997786539630624),(781,2891867),(785,1135037963551768741),(790,193529012559937),(791,119688342168844044039979074),(794,1139534415682822360),(798,76473634987712128990503090),(800,2150175607070007400802309141545004),(812,139104060407996),(813,6652892822303616835679901754458120),(814,1139542110049198132),(826,140203706269886),(830,69827176439873),(832,1787965337157812228),(833,227053312294950),(834,1823994134176776196),(835,1842008532686258180),(840,572025875709796372),(841,3547445),(842,563017027657572372),(843,1022657253322652385856062849062),(845,9924825742699498405954),(846,1918587496001439842308),(847,10219973647878851231810),(851,3547421),(852,3383583),(854,3547423),(856,6288121451133903653367543031668789),(860,252559716987521837668862312452),(864,1013430876934693071),(866,3547433),(869,1783483730447679532),(874,14942340130748496445506),(875,1176501089039917271056484411686916),(876,14610042008051426590736),(879,68726725165116),(880,130306155274338),(881,8302016732800856096832),(884,170980970766377),(886,572024229797994543),(889,3547447),(895,9408978994413287260212),(900,3547457),(904,9408708773486836072605),(906,3449161),(907,3481929),(908,1697926886896181301),(912,14610298737421724516418),(914,1143994578694602878),(915,195719646748677),(918,56629010014249),(925,572013781887393833),(926,1396172513494868009),(939,1585320401457127441),(940,140204712845519),(943,725146064822698032),(945,118207835955252),(955,7969961814928219332660),(958,193522570109007),(960,572024229395562561),(961,101163459354676),(964,68727665008700),(970,229252201357353),(972,1333094629511577608),(978,119686054439279543999332385),(979,1134992872366907445),(982,9408979010356273111092),(986,1139538264174731440),(991,1396185707835727894),(1000,193520556703823),(1010,9335047902374241239068),(1016,66524614664230),(1018,9335065929974206136480),(1021,1117012568181407864),(1024,123709958062225),(1026,139101979811997),(1028,563016478237302820),(1030,9261373532570748764310),(1033,22952026199),(1038,229260523446324),(1047,139654621479032),(1053,1612356293946564646),(1057,66524010586117),(1059,563009333961916436),(1060,124833028320445410897633318),(1061,1697913689065635881),(1075,139654620708951),(1077,66524480446484),(1078,136355080093737),(1079,140204511649982),(1080,544971293200973856),(1081,572023677492101152),(1085,572023677492043805),(1087,66526963572796),(1091,140203706245335),(1097,767589927709886157148872302654),(1107,923326994590113926),(1111,59489240620826539114568158078287790084),(1115,175926223011869),(1117,13909993571534684864553),(1118,210015244755038),(1119,188022797295638),(1120,1148524020670759033),(1122,1148524020670759074),(1123,1720444882952806462),(1124,3416421),(1126,3383639),(1129,3383607),(1130,210015244755041),(1131,3416445),(1132,193522570108957),(1135,140203706269907),(1138,1589840493758890006),(1142,170428463489046),(1143,170430141284405),(1144,1148557009912430812),(1147,3383679),(1148,609136020754362200886062203014),(1151,1040471),(1158,936854835097075848),(1165,311994441502525245713119985710),(1166,1013430876934242449),(1167,4686035998008270110752),(1171,169329153187869),(1172,23891435556),(1173,3416405),(1175,11363757328498919055401),(1178,3514721),(1179,3579091724402914983968),(1186,1139516821281816738),(1188,436900846270414868),(1190,1720444884831944769),(1191,1148553161353314526),(1193,1013431976446238880),(1200,139104060145843),(1201,101709120962600),(1202,262470492037476332793191841836),(1204,1121530462735098040),(1210,66524010545172),(1211,66526963572784),(1216,963872030854643752),(1219,139102986592444),(1221,139101979771037),(1229,1724914395571945504),(1234,8389042205),(1238,180326416850961),(1239,1148538315932745878),(1245,3383655),(1247,1720444883154198590),(1253,77078356160953570572337314),(1254,1612345298024652847),(1259,6912647209),(1260,69827377963068),(1265,1396185707835703334),(1268,7969822190145429897349),(1269,68009198652320438912565405),(1270,105016045478050),(1274,139102986444973),(1277,1139547610023649464),(1278,1441221706257014832),(1279,436900846270414856),(1281,1148557009711120606),(1282,572008833883791398),(1288,1720444885033271361),(1290,169328817643556),(1295,170428463489062),(1298,9408979023552426016954),(1299,69827377963105),(1303,69827377766480),(1304,228704928907296),(1305,991340),(1308,1720513054888411198),(1309,1333094629981364262),(1311,1396185707835727910),(1313,1918587497101152796676),(1314,114856734558500736306462780),(1316,307041168638452088749129244700),(1317,208915733127228),(1318,572025878662758438),(1323,68727664689212),(1324,2785331),(1325,74357719601440902302318798),(1327,4612235510912603635741),(1331,130857454665901),(1335,1720444885033271343),(1336,1148555905367113890),(1338,3514697),(1347,2785429),(1349,1139534415481471191),(1352,13209264933140576059430),(1357,27985420348),(1359,12886466733),(1360,1950162546862833712),(1361,1071986469257322701),(1365,614083548268930287712624230520),(1368,1139535515060002990),(1372,66524816048157),(1376,170427859386390),(1378,572025876515356704),(1379,9334921797191997907104),(1380,9076770979996205047831),(1386,4095636594410358423596),(1388,9076870067985173766183),(1392,66524010586141),(1394,170428664815654),(1397,572025878662783005),(1398,193520556818509),(1404,68727664451613),(1406,130857454641328),(1408,77076142290422957662797969),(1412,262466865186185465618499870747),(1416,369324309858295813),(1418,8523409190731657134287),(1430,463918593730748438),(1434,9408852906269715611783),(1437,1148541614803321039),(1438,1013428677844263072),(1440,8302021240249377882269),(1442,563017027993051177),(1443,1144000075715223573),(1445,972878685320429701),(1448,140203236532443),(1450,1387141674136125481),(1454,572025880273731646),(1459,140204511650014),(1467,9408852906269715513494),(1472,6308945942),(1475,38387195094804027274428424),(1480,3416100),(1481,208915598630972),(1484,1720444885033402430),(1485,1396172512890789910),(1488,136353804714048),(1489,68727597441053),(1490,7047444454062500708488),(1491,2785491),(1492,1035913683047718933),(1498,229252201357332),(1502,196819964190761),(1503,193520556793888),(1506,572010485097414688),(1510,1148557008100319422),(1511,4685909895567288565780),(1517,981897982156210240),(1518,62870636594536924620849285),(1520,1013431976647655581),(1521,9298172442926567243900),(1525,208915598417979),(1527,9408965508355497582782),(1528,1720444884831576111),(1530,9076811514592278274198),(1531,1531394301769334804),(1532,37480722203628425615786028),(1533,37480722203630075017445425),(1534,37480722203628425615786033),(1535,1396185711593791535),(1538,23891632164),(1540,8458074321772422896898226222800942),(1544,208915598286893),(1545,27985420365),(1547,196819493986351),(1548,9408974506756511072358),(1549,8121057383),(1551,108211847827261846859669536),(1553,170428396429350),(1556,1148545463832150192),(1557,23891640423),(1564,140203236507838),(1567,11806488233050628382752),(1568,1148555359436914878),(1570,544961945942671368),(1572,544996034963906582),(1575,27985059917),(1576,972895723387936791),(1578,2916459),(1579,1148557009711014095),(1580,1148557009576493229),(1584,127557308907629),(1587,38387896201692564689485856),(1590,2785371),(1591,9335169515514481582200),(1593,463909247747694600),(1595,56627600588808),(1597,196819494232105),(1599,1148544911525945506),(1602,21542969404),(1607,1148556459015676111),(1615,25503432811),(1616,106113677393948),(1618,1035907085978312785),(1620,631423777755100336306609701014),(1621,9076798001593969721415),(1628,175928370536496),(1635,1396185707030372393),(1637,176478126587936),(1642,66498484090639526938181777),(1646,1585447395251576864),(1648,66526963810336),(1649,66526963695648),(1651,195721459155021),(1652,193520556695584),(1655,1396172513696170031),(1667,193520556679200),(1668,169328817643561),(1669,131407076188294),(1670,6912983127),(1675,2891858),(1678,106394253839212728713723936),(1682,391848905736101929),(1683,1441256895997812796),(1686,66524010586132),(1704,195719982391337),(1708,37480722203628425615786021),(1714,572025880273862718),(1716,991314),(1734,1531394304520994857),(1735,11806479192865823432736),(1737,117660630065216),(1739,140202833731774),(1740,17047216301),(1742,67628085788694),(1747,1139541561568633005),(1748,1148552610657870031),(1756,1130525566757953671),(1758,69827377963102),(1759,122604070346873),(1762,9408852908468806017232),(1765,1013428677844263047),(1766,1139534415481462938),(1767,972865490509791241),(1769,1441221704109490224),(1770,314468809833471633322033012780),(1773,1135026966690889852),(1777,1711437685778194461),(1786,51682885484597),(1788,6510272577),(1790,196819494019113),(1795,1013406682913554568),(1797,1148557008301646014),(1799,66526963810333),(1800,1441187618040913952),(1803,1013416031782633648),(1804,108211995432745131888222249),(1805,140204712976574),(1809,6912925737),(1810,1860038328989302806),(1813,140202833797265),(1814,1144032512986611838),(1817,1144000075715584033),(1829,9408852905719624155286),(1830,1013431975707672733),(1831,1711436586065338413),(1834,262463237744544753136515039236),(1835,8120827974),(1838,1116979029250982008),(1841,69825498456124),(1844,262470492037476332792856092678),(1848,262470492037476332790507159556),(1851,180326417227855),(1854,56628405936148),(1872,843863),(1880,544988885588361264),(1883,991319),(1884,208915598770267),(1886,619028357324096069213833412762),(1888,1004372544012664870),(1903,14905446628856040955950),(1906,23891599396),(1907,103911969529885),(1910,123705863176220),(1916,1387144422915194925),(1920,7121298999747663904928),(1923,9076843046387410395302),(1924,9150598491985956544632),(1927,227056533954630),(1928,9408965513853054943334),(1930,9408956494009484279928),(1931,140204511649887),(1933,71939609662750368669941926),(1934,229256563531829),(1935,1148557009174118615),(1938,5839003701)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2753348 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0xec41dc866d01f5 0x17142a781550c06 0x1c2087c1470b82 0x104c087806f15c2) (w 0x6c23685850cb2 0x5c301800d0096 0x13f45b38012802f 0x18cc00d80170032)) (q (w 0x3e478040138eb2 0x25840978ebd0626 0x2f34319804b100a 0x2ec42a40178b0a) (w 0x13f4007840d002e 0x1bcc16d8365179a 0x1d6400686110f22 0x36c14f80270016))) (q (q (w 0x3b9410d8d588017 0x2a8a007c5331856 0xd7457086590572 0x16e200bc5850fae) (w 0x13244c582f1062a 0x386c54f829f002e 0x5e301819b0b2e 0x663c880550f09)) (q (w 0x305c0e689cd03bd 0x1a0436582550266 0x2ed44dd819d063a 0x1e140d686f31256) (w 0x25d40c187910f0e 0x314299829f0c16 0x8ac0e3841e80ab 0x6a41b5853f0f2a)))) (q (q (q (w 0x1e443c386f31192 0x13fc6ed840d0c1a 0x221c14f88791872 0x182a037c3e70b2e) (w 0x36641d840718332 0x1ac0df40bb86a2 0x43e0e080870402 0x90c0018b4703e9)) (q (w 0x6a44948d68825f 0xae40e98f0682c3 0x1bcc0e48a9082e3 0x5de3c289bb0f22) (w 0x66626184bd0029 0x14c42de86e10b85 0x166c0b882810ab2 0x2520cec2b903a6))) (q (q (w 0x20041ef8f1b04ce 0x13dc1ee84430942 0x369c0ed85c0812b 0x224c0bb41bd8b52) (w 0x1e4437983831096 0x371459d8be2837f 0x1b8a0edc4a1048e 0x12841238dc51676)) (q (w 0x8c34d807683bf 0x8e09d813d024a 0x23e203bc44f0a49 0x4f630184f9166a) (w 0x39320fac5d5129d 0x1dc3f48ddb0302 0x8061f380c50942 0x165c6148a6704bd))))) (q (q (q (q (w 0x5540c683b884ab 0xa160aa8e1684bf 0x50e0a182470029 0x237c7254295833e) (w 0xb7c1e6858d01b6 0x13e40e488bb02ee 0x5214cc7910de6 0x30a457e82b7889e)) (q (w 0x165c5a882b9028e 0x157c0288e4a85e3 0x165c46f860104ae 0x14627c8b670bce) (w 0x95e22a85890b81 0x14602883dd002a 0x52179cb3d0029 0x63459e8b4100f6))) (q (q (w 0x134035801a80f7 0x22e0458880809b 0x82e1bc837f0415 0x24d43c886f301e9) (w 0x3d6671860b0f1e 0x17a46dc8d0b0925 0xbd630186730cea 0x11ac3d685350be5)) (q (w 0x10640cd801509fa 0x180c07986330eb2 0xc06636800e85fb 0x184c193816319c1) (w 0x9c62a821282c7 0x183c3c388c90c7e 0x220c6838300860f 0x9c31f830705fa)))) (q (q (q (w 0x26ec3c388c91256 0x1e3c49a8a750f0a 0x84a183ceb70c1e 0x58e01381631152) (w 0xc1c0b182bd05a5 0x66c00a416382e6 0xbf400580128427 0x2f6c1e689af01d6)) (q (w 0x31b4007840d0752 0x364c426863f0eb2 0x26ec3c388c91256 0x182c3c78a750f0a) (w 0x1f42005c16310aa 0x35c42e400f888e 0x1e0a009c1630016 0x21740098307857a))) (q (q (w 0x30aa005c1630016 0x2024609853302ca 0x2324429886503ee 0x29d43c289bb0f0e) (w 0xb4a009c60b0f1e 0x220400982bd05fa 0x2e005888f1d6e 0x52009c0b50fc1)) (q (w 0x315c0cc4163832e 0xa0c10081659396 0x13e400684a1048e 0x161400a41f78c06) (w 0x2c0fb886a8403 0xb4e00383e683ef 0x19620fbc00b03ee 0xbf63ac85870332)))))) (q (q (q (q (q (w 0x5410f830d1b99 0x1d6405982fd0b3e 0x5217ece0b0b5a 0x91c0ed8077098a) (w 0xbf43d384f90942 0x2c00681f7062a 0x520edc00b05a6 0x91c03b818112a6)) (q (w 0xb0a0fbc4f90942 0x7dc17a87b306ca 0x13e431f84a11c56 0xb0c36c4247934a) (w 0xe6401f82230136 0x76c123800a8447 0x1c241938222848f 0x202430787910de6))) (q (q (w 0xa7c4358cef06de 0x1bcc75b8861064e 0x91c269860f0f22 0x3f400841db83b6) (w 0x3f60ed800b001a 0x3f607e81db060d 0xaf4003878307cd 0x3f600581db01fa)) (q (w 0x59630184f902c9 0x59403b8ba70279 0x13e43fb84a10506 0x24ac00586091742) (w 0x2e07e860b0f0e 0x30aa07ec0c509e9 0x2efc6838ce917f2 0xee446081670442)))) (q (q (q (w 0x8543f441db8762 0x76a111c3150096 0x1e3c49a87871192 0x183c3c886930446) (w 0x76c652851483b7 0xee40b3878f126a 0x183c3c886930446 0x224402a888e83b7)) (q (w 0x62401f81db1942 0x88c1d883b906ca 0x183c3c886f30d26 0x55438880270006) (w 0x156005814701e6 0x15400580d70005 0x3402582fc80ab 0x2c14a805481e7))) (q (q (w 0x76e2c68bee80ab 0x27a2111c5e90925 0x3adc05c424782fe 0x2e0058055071e) (w 0x18f202ac7590331 0x6cc15242838f5a 0xb0e10c864a854b 0x520dcc1810371)) (q (w 0x9fc4f5430b89fa 0x168a0c3c187076e 0x21fc125803f0786 0x2b940b9836f1972) (w 0x183c3c886f30e12 0x2bf40f280fe8497 0x18cc3ac8887002a 0x225c454824a83cb))))) (q (q (q (q (w 0x183c3c8870903ca 0xae42cb86010a82 0x2f6a0f2c21d0016 0x21743ac8017110e) (w 0x340f280d70b2e 0x2ac452d40178016 0x170c2de845303a2 0x24d43ab87c3052e)) (q (w 0x1354305819d0f1e 0xf9c4408e1b1406 0xae42cb860108d2 0x5c10e80d78016) (w 0x5200bc0171b26 0x95422881d188aa 0x2d4427c8b670bce 0x1e1c78e83e683cb))) (q (q (w 0x340f2860f000e 0x2e8400582b9002e 0x182415c801703ca 0x338200bc00b001a) (w 0x520abc15702be 0x2be2cb8887015e 0x190c28586271e2d 0x1e1c3c788d7126a)) (q (w 0x15f405783e70c1e 0x16f457e80b7088a 0x165c15c80831852 0x5c005800d028e) (w 0x5e005801705e2 0x1d640cd88870029 0x165c0afc011016f 0xf2125c601043b)))) (q (q (q (w 0x1194000832d088e 0x8d423884791536 0x11ec2a088c91256 0x327c3c78a75004e) (w 0x2dc307878711ae 0x612586010b2e 0x92c00089630f05 0x60058017001a)) (q (w 0xae414081d3010d 0x2dc1838896807b 0x2c00b86010b2e 0x2142000c001001a) (w 0x35e000846901ae 0x5c75b89810f05 0x2ba000c0d70002 0x51c2cb82b915fa))) (q (q (w 0x5c0018000815f 0x35e62b82128003 0x3fc0b3814d0585 0x1e443c3870911ae) (w 0x15f475b86091742 0xc1430784550b76 0x124443783a1061a 0x299c12a85bb0516)) (q (w 0x323c00a845515fa 0x2d440f280d707ce 0x180400685970572 0xbc400080170016) (w 0x19ca000c00b0002 0xd9406d83cd101a 0x1bcc39e8b9b1176 0x94a00bc6030f22))))))) (q (q (q (q (q (q (w 0x125c24a85e9079a 0x2e6c06bc0db0c06 0x5360be8cd481ff 0x70c47682dd0611) (w 0x1bcc0e38ae506de 0xd940ed41d3853e 0x1e4437982df1892 0x4d20edc1c90c26)) (q (w 0x5209ac2a90556 0x84e2f48639162a 0x88a06bc0d703b5 0x180c45d80d7079a) (w 0x181c23c40d78f0a 0x2fa053c0a703b7 0x386c44740bf9a0e 0x30472a4223912e))) (q (q (w 0x34b451d8ef90497 0x1e4434986c5004e 0x94e14f88430c1e 0x2f343ac819b0615) (w 0x3014125427f8c06 0x6a46968a3b05f6 0x1a4c36280271a12 0x183c3c388c90f22)) (q (w 0x1c2125c0011086 0x232412581a30456 0x1c6000860f0f0e 0x1c40d1c27f0021) (w 0xd9400684690172 0x210c01c407186de 0x24bc3c3892b039e 0x183c3c88693053e)))) (q (q (q (w 0x24bc72a8ac103d6 0x210c14f843b039e 0x1a4c36286f3004e 0x18fc64f892b0f22) (w 0xe6307878711ae 0x24ac3c886c503b5 0x33820f5c60f0f0e 0xcdc0b68bbf0c82)) (q (w 0xa8c17d802706fe 0x327c3c789351826 0x183c3c388d70c7e 0x8bc0e540398072) (w 0xdbc00080390546 0x6413f403980e2 0x11a444b82231102 0x2244000860f001a))) (q (q (w 0x941b788528033 0xd9401c80190c7e 0x11c407684788073 0x5e00b801080e3) (w 0x26ec5de819f10a9 0x1634000860d0f0a 0x18e400a86750b2e 0x2e427c86030ce6)) (q (w 0xdbc076cd971d6e 0xaba01cc3650072 0x32e400c41cb817a 0x88e30587910e12) (w 0x16341e680db1951 0x7240bb884b05be 0x92e3c886f30c06 0x3745218e5517ed))))) (q (q (q (q (w 0x22440f582a701c2 0xc9c196831b12ee 0x401c83990446 0x1e443798709004e) (w 0x88e30587871256 0xa2e5e6824b1831 0x21544028e0f0fc1 0x386c03742a39142)) (q (w 0x1354000873d0546 0x68c27e84ff002a 0x400680190516 0x6630587910de6) (w 0x1fc421d81cf1ca9 0x18fc64f892b004e 0xa2e305878711ae 0x30e4151c00310a9))) (q (q (w 0x412581eb0516 0xe411180190c16 0xaa6421828a8497 0x5b416ec69d08f1) (w 0x135467080dd01c2 0xe464f81eb054e 0x24ac3c886f30002 0x18fc305878711ae)) (q (w 0xbec012885285f7 0x6431f824b0552 0x88e01c80010446 0xa9c06e80e105b9) (w 0x1e1c49586f303d6 0x69c19683271122 0xe40008399071e 0x25dc30587910e12)))) (q (q (q (w 0x1e1c46481608497 0x5da0b0c60b0002 0x4442a8f1f0b1a 0x87430580010006) (w 0x876301800d02c2 0x874336816102bd 0x39c20afc603001a 0x384636800f1826)) (q (w 0x586495802701ba 0x18fc64f878f126a 0x7ac305878711ae 0xa9c000803902be) (w 0x57c31f8c9f03d6 0x1bcc00082230072 0x182c3c388d70f22 0x1cf437f421d8496))) (q (q (w 0x874429801d004a 0x182c3c886f30496 0x4006865f0446 0xc5c129421d8072) (w 0x2e475888808447 0x87675b8039043a 0xe641958173034d 0x184c3c88709073e)) (q (w 0x87401c8001071e 0x2e40af80188497 0x8bc32140199d6e 0x5846ce415f8f12) (w 0xe400c81eb02be 0x4125821d0412 0x1e3c49a878711ae 0x1cf413f415f8c16)))))) (q (q (q (q (q (w 0x214c00e80251182 0x182c3c886f302be 0x874110824b0172 0xe4000800d0cbe) (w 0x18d40b1415f9d6e 0x58627c860318ae 0x420b1c32704b5 0xc5417e88a90446)) (q (w 0x18343c887090732 0x57c00680390002 0xbf40fb87e08413 0x876196800d062a) (w 0x88627c89530425 0x87427c8b670942 0xe7c0b382990412 0x18343c887090732))) (q (q (w 0x82601c800102be 0x16342cb817709a5 0x34c16841778002 0xb640f3829d0342) (w 0x31b434f41e78392 0x108c60981eb00e2 0x79c2698b51099a 0x1bcc0138e4d03ea)) (q (w 0x59c3c3892b0d8a 0x8641968163110a 0xe7c18a800707ce 0x3adc3c887090732) (w 0x18341048177071e 0x1c601c815f0002 0x11f40f780d30299 0x182403881fd098a)))) (q (q (q (w 0x1c1f3821902c6 0x1c241cc8209062a 0x40af860d0f22 0x1e1c78eb70072) (w 0x3cc02a8b6703bd 0x7c202ac4f90c66 0xbda038c4f9033e 0x128403b80710286)) (q (w 0x1c410940f389f2 0x13e45b384a100ee 0x228412280f280e3 0x3ce02a88550006) (w 0x15442e824500e1 0x88407c878280e3 0x2d9c30184a1092e 0x165c02a885d11be))) (q (q (w 0x3cc038c07109f2 0x183414c87910d26 0x1c05c80390002 0x14207cc15f1d6e) (w 0x3e44608c7f0712 0x3b4079859716a2 0x18343c882990d26 0x3adc0af80070172)) (q (w 0x1e01c8001001a 0x2dc00a866d0505 0x1d6413f84190336 0x9c0e940398022) (w 0x3b6421860f0f22 0x386444d40f98002 0x3e40a1c56d0ade 0x1e1c46487851376))))) (q (q (q (q (w 0xe400080070c1e 0xe3c00686030a6a 0x1dcc45786968073 0x2ef429985950e4e) (w 0x220c44281c918f6 0x197c13982770072 0x1e443798027000e 0x1e144dd87871192)) (q (w 0x3e675b80010c1e 0x342457082250415 0x183c3c88693000e 0xd940a181a30002) (w 0x2324003800d0032 0x183c3c289bb0f0e 0x3adc07c80b90002 0x39540ab8ac081f3))) (q (q (w 0x210c21d81cf0516 0x24ac3c886f3004e 0x235c608863f193e 0x2aa0a1c60f0f0e) (w 0x327c3c78a75004e 0x183c3c388d70c7e 0x1c0abc1430157 0x22bc238415f8002)) (q (w 0xa8c0e485330e4e 0x327c608814302be 0x1e443798027000e 0x1e1c46b88c91256) (w 0x430787851376 0x31b436a415f8c7e 0x214c1748c1318f6 0x224444780250392)))) (q (q (q (w 0x1c07c863f02be 0x24ac3c886f3004e 0x183c3c289bb0f0e 0xe5468e40258002) (w 0x135400a83090b0a 0x2dc78f888706ca 0x180413887591c36 0x3b400840f98b2e)) (q (w 0x1c00680f91152 0x1e3c49a8791004a 0x2d9a076c0010c1e 0x3b41f386330c5a) (w 0x183c3c78935004a 0x386c037801081db 0x94076801906ca 0x20c0d340198002))) (q (q (w 0x6601280010032 0x308c16c824d04f9 0x2a6c4d681dd0ba2 0x2ac4958b9108e2) (w 0x235c53a8c9f1822 0x1e443c3878f0de6 0x1c000860f0286 0xf6a037c0190c7e)) (q (w 0x2e446368c0903c6 0x1e3c53a892b04e6 0x7430987871826 0x1bc43288911102) (w 0x432f8eb70032 0x660128541000e 0x76615886d18c1 0x165c2d68e2b0f99)))))))) (q (q (q (q (q (q (q (w 0x1c00082790072 0x9600c82d30032 0x2e427c8055002d 0x643068eb7004a) (w 0x2d4402840178002 0x228201cc20d0b2e 0x21742d58039002e 0x9405c84f900aa)) (q (w 0x3adc0038271001a 0x35c3e340178032 0x13e40008e2b0942 0x1c00082790c1a) (w 0x115408440258032 0x9942af83dd002a 0xe433a85e714e2 0x942cb8b5116ce))) (q (q (w 0x34306878711ae 0x180c003801704e2 0x72012c01909f2 0x18240f7845b04e2) (w 0x1e1c464800704f2 0x6426980010c26 0x15c1ed401d804a 0xffc0d88c1312ca)) (q (w 0x15f41d082c31d72 0x29d400e85970b82 0x184c3c3878f11ae 0xe3c00b863f04e2) (w 0x2184442827704e6 0x940f7845b1d6e 0x1c00082790c12 0x35c07940178032)))) (q (q (q (w 0x5c05c84f90002 0x1e4434980191d6e 0x3adc00b80b90942 0x16aa000c0190c26) (w 0x1c200ec4f90072 0x7430687910d26 0x2e40038271001a 0x400c8eb7002e)) (q (w 0x9840b88a708003 0x1e00685971882 0x5e00682b903c9 0x1a4c42f848d0fd5) (w 0x663c3892b0f22 0x7606580d10e49 0x55442f836f007d 0xfe401b801d0226))) (q (q (w 0x38b445684db0e42 0x5f414b80a500f2 0x112c22387cf00da 0x1bcc0008ce3088a) (w 0x341c3c3892b0f22 0x143c305878f126a 0x9c305878f126a 0x961218856803b)) (q (w 0x21aa00ec4e70039 0x143a01cc9751492 0x182c3c78935003a 0x22d40978018803b) (w 0x43f580fd0c16 0x24d4287801d09ce 0x3d200cc6110f1e 0x1e4716401d8a12))))) (q (q (q (q (w 0x2a1c036890d0226 0x142c222844b0f9e 0x1e1c3c7892b126a 0x5cc42f81550c16) (w 0x760b38001003a 0x1462b9856f0809 0x19a202ac1730031 0x39a2037c3810266)) (q (w 0xe0c01c89bf007e 0x1bc01cc44901ce 0x4dc273850b06fa 0x23dc3c886f3004e) (w 0x1e3c49a877d0f0a 0x327a00ec01d0c22 0x1e1c46b801d004a 0x7602a80190c22))) (q (q (w 0x139c012c0011c65 0xe2038c019003a 0xdf4037850b088e 0x403883bd00d2) (w 0x23dc3c886f3004e 0x183c3c789350f0a 0x6400e8055004a 0x766a888a28033)) (q (w 0x1a02012c4c90029 0x13f4100403981ba 0x343ac88f1047e 0x1c623d81c480ab) (w 0x28fa041c36f0e59 0x2d444740ab8392 0x2e61938526816b 0x95a068c4a30219)))) (q (q (q (w 0x18dc10f85a9050e 0x2cc329828d037a 0x76400a858508aa 0x148402a85f50126) (w 0x5bc63340d7801a 0x11540c940e78f96 0xaba076c4d10a52 0x2840828097041a)) (q (w 0x25e04083c1008e 0x9c414881cb0171 0x25c55540a1871e 0xe3c04080a1008e) (w 0xddc17180e71162 0x22cc04284550c52 0x135427b84f90326 0x60407688b1064e))) (q (q (w 0x12840c085290942 0x2a2c3608014808f 0xf242d54097832e 0x28600689f5100a) (w 0x32aa035c06b05c5 0x128403d40b9896a 0xc7c19886ca80f7 0x3ce00688c481cf)) (q (w 0xd6a07ac00d043d 0x341a140f9801a 0x416006894481fb 0x2c02084c00d0ae9) (w 0x3463f412f801a 0x50e00683568267 0xa1a0afc00d13d9 0x340a94177801a)))))) (q (q (q (q (q (w 0x67e00688a682a7 0x66a098c00d0261 0x340c3419b801a 0x5960068164830f) (w 0x9520aec00d02b9 0x3402541a3801a 0x69e00682288097 0x9fa05bc00d016d)) (q (w 0x18a434a400d801a 0x71657588b0837b 0x72e062844b1291 0x1f20e7c4e702da) (w 0x44c0ff81050062 0x1b456381530772 0x2e92018c1470312 0xb8c0ff8105005e))) (q (q (w 0xc456381530772 0xbe0a3818900da 0x216c01781cf0f95 0xc624d88950fce) (w 0x31401886911161 0xc644f89d70fce 0xfa41e483cd01f5 0x176c0968717083a)) (q (w 0x161c62c81a10e5e 0x112c01d847913ea 0xec41dc87cb01e6 0x51c301804b005e) (w 0xf5c02c80448097 0x1a1c04781cd01c2 0x4841fb8b090046 0x15fc09d821b024a)))) (q (q (q (w 0x211c35389bb0e2e 0x6b439987290e5e 0xec2998479035e 0x5b402588b10666) (w 0x227c43a88a50936 0x39f43f380c510b6 0x227c01888b3018a 0x72a011c8950fce)) (q (w 0xbc3e5804f09ce 0x22cc24d88950fce 0x22cc0e2885b015e 0x225442d87e7015e) (w 0xbc10887e6805f 0x36640da40238046 0x51c1db825f005f 0xc60c680f10936))) (q (q (w 0x22cc3148af90fcd 0x8c07888b1052a 0x2bc018403b90b6 0x3c4458803b057e) (w 0x8e3f3885b0046 0x8c0628101124d 0x166404a40238fce 0x45c065804c8063)) (q (w 0x134123403b8236 0x11601d80e905c6 0x294089807905c5 0x111422587cb00da) (w 0x51c0bf8169145e 0x12e01182431162 0x116011817f0089 0x51c025815d1165))))) (q (q (q (q (w 0x12e42d80230936 0x13e02589d7113d 0x1663ac8c6f0141 0x121a03cc5c91a2d) (w 0x13c459817309ce 0x26ec38a830080fb 0x1d143a4892b1192 0x111426a850d0e8e)) (q (w 0x3e41a381fb144a 0x1fec206898b0b0a 0x22c43198759034e 0x1c0a047c60310ea) (w 0x5cc1b7839b1e3a 0x5cc0478095864e 0x13c1c7889f0046 0x112027c89500fa))) (q (q (w 0xe2022c85b0936 0x12846e5403981c2 0x22c419381bc80fb 0x397403e8f0901da) (w 0x6042508115017a 0x131c076408f8046 0x80c171808e8143 0x2a40b787cb00da)) (q (w 0x60405088b1008a 0x22ca022c0230942 0x1284050804503ee 0x23e011804f0302) (w 0x296011807b009d 0x292c3d186f30155 0x22c40fb83271166 0x23c052885b0142)))) (q (q (q (w 0x13c0c084a1113e 0x114459404f8046 0x1ab40938cb8808b 0x31c06080e10e12) (w 0x239419183170ea2 0x398c5e2850f179e 0x229443a88b309ce 0x2bf2047c36f02e6)) (q (w 0x386c00f898b02be 0x4dc047401f8b2e 0x22c2047c04b0046 0x8c047801f012a) (w 0x13c44a804b0572 0x12e44a8071003f 0x164c224862f0cd5 0x2e2038c7750526))) (q (q (w 0x1fec1f4814b130e 0x1c4211844718de 0x331c16d870f01b6 0x1ea405e809b031e) (w 0xdac02186eb0e26 0xe0c27381a9013a 0x201402c88b3053e 0x229443a847b06a6)) (q (w 0x5fc02786050a82 0x105c32340598046 0x1ea449588d708f2 0xa7c52688d50c52) (w 0x15c222890c80e3 0x4c43cc829300fe 0xc5420b800f0e1e 0x1d1c021818f0f96))))))) (q (q (q (q (q (q (w 0x15e450a86bd0e26 0x6a404e836b00ca 0x11ec03888b30266 0x13c2a088a510ea) (w 0x164458802302fe 0x12c44a801f10b6 0x13c00b8044801f 0x99c102401f801e)) (q (w 0xf7c021c4431e36 0x3c242cc83dd09ee 0x1ec42d801f008e 0x13c011800f0942) (w 0x15243b08dfc801f 0xe0c37482d8803f 0x2154011c29f0392 0xac42f80d10126))) (q (q (w 0x11e04188a2808b 0x139c0b9809d1461 0x3440228093008e 0x2154011885e808b) (w 0x1f1a011c02b0126 0x5ac0f481ed1002 0x35c1b881a9064a 0x24c44780b50fc2)) (q (w 0x1cec251863f0056 0x11c0c88226808f 0x8e06880450046 0x228c456808d0039) (w 0x7604980d10046 0xa7c1b781730bf9 0x215c04c40239142 0x116015809310aa)))) (q (q (q (w 0x8c3ac802500a9 0x24c11c836b1752 0x128c00e810d008a 0x7e193801e8047) (w 0x128c08680830089 0x3fc3a940238046 0x214c6a884f90dd2 0xafc3f0402590aa)) (q (w 0x223c0b081f7044e 0x116251810d0126 0x13241b580c50fbd 0x1d6402a8165002a) (w 0x128c08682390bea 0x7c11340478126 0x8c0128045008e 0x128c049801d021a))) (q (q (w 0x9d2007c00f0056 0x2c4458401d88ae 0x9a2011c00f003f 0x13a4537842d15da) (w 0xb2c49a813f090a 0x1e5c3d088cd11ee 0x22cc26f88751bc6 0x81a012c00f1112)) (q (w 0x51c15c85970c46 0xedc12080f28057 0x1f2c0c4812f121a 0x1d1428684450896) (w 0xac44f813f119a 0x165c522402b828e 0x120444f85c90572 0x1d1446b88cd027e))))) (q (q (q (q (w 0x1f2c225850d0e8e 0x5b4012802b00da 0x222427081470c7e 0x51c0ae4025801e) (w 0xac15888b28057 0x3c44480250fce 0x96011885b0936 0x12140e083650ac1)) (q (w 0x234c4668e2511de 0x227c2cb8b550dba 0x3c444829f165a 0x3c44484e110ce) (w 0x11e007882e808b 0x12e007854d1111 0x222407280450049 0x11246ea4025801e))) (q (q (w 0xed41b28df4808b 0x394025889f0266 0x1f9c0bf802b09c2 0x222402380230666) (w 0x9418a885b001e 0x222430b801e8047 0x8c0b98023001e 0x61c14480f2803f)) (q (w 0xa12011c03302ba 0x51c12f812b005e 0x9642d801f112a 0x941788ea1113d) (w 0x7c44a800f1112 0x216c24d802310b6 0x7c44a800f1112 0x3c7928888803f)))) (q (q (q (w 0x8d4390401f803e 0x1cfc3ae8c6d05d6 0x30404d81070e66 0x229443a81a906d6) (w 0xa7c1ea8b1108d2 0x7c007888908c2 0x7e007888901ca 0x222011c0750111)) (q (w 0xb32012c00f1a4a 0x135c26e89bb0e2e 0x11c468687290e5e 0x1184013829b07a6) (w 0x39dc0718e688057 0x1cdc2b9862b0afe 0x3c7452b86df0e26 0x7c0158327070a))) (q (q (w 0xac42348461004e 0x22a015c00f0112 0x7c007802b00c2 0xa6c00780230057) (w 0x94015401f803e 0x224234801f064e 0x4451400f801e 0x8e00088b4803f)) (q (w 0x2262012c00110bd 0x115415b402b8002 0xce00088ac805f 0xdc43df82371299) (w 0x1e1447b87910de6 0x374a023c00f0c1a 0x11a025c323067e 0x1f82027c3270c52)))))) (q (q (q (q (q (w 0x226202ac8a1016a 0x16601180010256 0x1ac40e084d50aed 0x1e443798371147e) (w 0x4e2032c78511ee 0x16401240718002 0x1d643d800e80b3 0x214203fc0010fd5)) (q (w 0x2cc00a408384da 0x2a2c26380f90d82 0x23e169808a811b 0x51c142810b04bd) (w 0x134123801a812b 0xee01d80e901d6 0x1c64026c0011119 0x23c041800f0c1a))) (q (q (w 0x15c204cc00f0116 0x26e05987b5062a 0xfbc0c0819f1b9d 0x5403a809b0fd2) (w 0xf341ee83e117ea 0x1c643df806501b6 0x1c2415c86050942 0x1e3c53a87910de6)) (q (w 0xe6204dc00f0c1a 0xdbc572803f0146 0x16dc50a8005035e 0xa7c77c8027064e) (w 0xc54138875e800b 0x115405987b50a5e 0x2a2c01880150332 0x26c01980050046)))) (q (q (q (w 0x1e4438486f30d26 0x3c15c84a10c1a 0x2542e9825e800b 0x3c000807b028e) (w 0x22f456488ec8067 0x23dc5d384a10706 0x1e1c3c286f31256 0x3c302860d0f22)) (q (w 0x26e019885c812b 0x23418a82150fad 0x2a2c00a819d0166 0x1e44349809b01e2) (w 0x181425080310c1a 0xcc012408d801e 0x14046863f012a 0x152002c099001e))) (q (q (w 0x3c00f804f00ea 0x1f8419989d88067 0x2154078807b1142 0x3c002801f0066) (w 0xf3c03740058132 0x313c06e86b90d0e 0xfc1e68e5705ce 0xdc451f87bf00ca)) (q (w 0x1bcc15c8891004e 0x1e1c49587910d26 0xac305878511ee 0x395a00fc00f111e) (w 0x2e62019c1450292 0x31b40198dd504d2 0x18a406780411826 0x1e1c4958891004e))))) (q (q (q (q (w 0xac305878511ee 0x43c50f4033801e 0xcc44b80bb0706 0x7c4298155028e) (w 0x182c15c87910de6 0x4002802b111e 0xea002c00f0132 0x3adc002401f82aa)) (q (w 0x15045138033801e 0x5fc00f403b801e 0x1e3c49a88d8803f 0x10600780330c1e) (w 0x214202aceb7001d 0x402a888d0e32 0x4e202ac00f0c1e 0x1541f385050282))) (q (q (w 0x3c2a080330002 0x3c2a080330032 0x4409888c80ab 0x3c3078785119a) (w 0xec032c5410066 0x90c02085468077 0x150402a803b07ce 0x1504019801900ca)) (q (w 0x2c2574033801e 0xee47f800f0066 0xcc005804f1119 0x22a020c03b001e) (w 0x9c0208083029e 0x2c01d888d110a 0x2232020c00f0066 0xcc005803b0282)))) (q (q (q (w 0x2e020808f001e 0x141403482430a8d 0x183c3c7804107ce 0x64005c00f0016) (w 0x15142024019801e 0x8423a83ef0b92 0x9c76f82b30d0a 0x18c40b786d68043)) (q (w 0x11c16a88730732 0x1e1c49582bb0042 0x23dc028878f14ea 0x28fc34987090096) (w 0x11ec002829f04a2 0xfc3c687851376 0x1bcc3df80dd06e2 0x3c005860d0f22))) (q (q (w 0x74429740218032 0x3bb43f28033967a 0xee42984a11516 0x85419782e70d09) (w 0xb6c01f80dd0076 0x24ac34980270706 0x94442e88570f0e 0x26ec23d8005053e)) (q (w 0x1e343c886f30f0a 0x84007800b0c1a 0x2a2c01940218032 0x1fc019c4c70302) (w 0x8c01589270942 0x1e443498021004a 0x2c00c800f0c1a 0x39c0c180388043))))))))) (q (q (q (q (q (q (q (w 0x287c5cc85430c8e 0x1bcc013838305b6 0x10243c288f70f22 0x183414f878711ae) (w 0x14314800f0dda 0x2c010847b0032 0x93c01c87a48047 0xdbc16d8d8f02c6)) (q (w 0x235c4648709004e 0x1bcc14f8cef0f0e 0x1e4434985b7018e 0x8c012800f0c1a) (w 0x11ec00c80050042 0x2a010c00f0016 0x3c43f4401f803e 0x51c1dc40238fbe))) (q (q (w 0x960aa8897031a 0x224419785af0d09 0x31418a802501e2 0xb6c01f80dd042a) (w 0x94434980270706 0x1414f87851376 0x1e343c886f308f6 0x7c011800f0c1a)) (q (w 0x90c3ef40238016 0x2c01184a1112e 0x18343c3892b005a 0x31c23c4023801e) (w 0x15bc32380e70072 0x9c1c18d6505b6 0x9443c388d71256 0x1bcc14f87851376)))) (q (q (q (w 0x18a4306878d0f22 0x11ec0028023001e 0x269403f40058016 0x16401584a1003e) (w 0x3c0058019000a 0x3c04f8021071e 0x2e26a80d8800b 0x16fa007c0050641)) (q (w 0x2b6416f401982ee 0x234c424401f8b66 0x30fc0bd8a108043 0x2d72011c62906ea) (w 0x2e1b8860d0016 0xdc40e48ec101b1 0x1c042e58682804b 0x5e41968a5f0736))) (q (q (w 0x20ec33082d8805b 0xc428403b8b96 0x11a4119403f800a 0x11e00282ce8083) (w 0x332025c0050591 0x1406a404f800a 0x15600282aa80a3 0x106202cc005081d)) (q (w 0x141634065800a 0x1be002835880d3 0x12aa03ac00512c5 0x1407e407b800a) (w 0x23600285688107 0x42204ac0050475 0x142fb4099800a 0x276002833a8137))))) (q (q (q (q (w 0x1d8a04fc0050cb9 0x1434e40a1800a 0x29600287768147 0x290a054c0050f05) (w 0x143d640ab800a 0x2d60028142815f 0x4205cc0050461 0x1440e4011800a)) (q (w 0x306002823c8177 0x962062c00501a5 0x1410740c7800a 0xe00280028197) (w 0x652066c0050579 0x1407b40cf800a 0x34e00281b681a3 0x6ca004c0050011))) (q (q (w 0x140fc40d5800a 0x366002819a81af 0x6e206ec00505c1 0x1415240e1800a) (w 0x36002800c81c7 0x4d205bc005016d 0x116c2684005800a 0x39e250800f0316)) (q (w 0x278a060c5fb0181 0x1e1c379892b14b2 0x6fa074c60f0f22 0x5bc06f40eb9b7e) (w 0x3c60ad87e681bf 0x425780e91741 0x82074c1c90c12 0xe415340218392)))) (q (q (q (w 0x152c216891a8073 0x212a079c5c71076 0x23dc33382df18a2 0x1e4437981c90076) (w 0x27ea01dc7851376 0x48c1bd40f7855a 0x15602a801a81f3 0x1061f380410161)) (q (w 0x2222015c02b1129 0x1ac08b404d809a 0x1284062818101c2 0x5ac1cf406b819a) (w 0x1c402040e186de 0x1bc04d407187ce 0x26e18a809a81f7 0x4407d87df1572))) (q (q (w 0x183c3c380cd0152 0x8c0ac80c881fb 0x6ac0e380a28047 0x11e45c885d108ca) (w 0x1e1c49586f308e2 0xad2051c60f0f22 0x1b2c01c80c30356 0x2ae45ff82770632)) (q (w 0x9c07e80a300a6 0x1bcc3c383711122 0x14e0a0860f0f22 0x1d1a051c91f0021) (w 0x139c28789370136 0x26e066837102e6 0x111c5fd88c90a7d 0x28143c087a903ba)))))) (q (q (q (q (q (w 0x9dc04e86310606 0xdc44fe839b06ea 0x28c31f8ccb09ce 0xdc44528027026e) (w 0x1e433e409d89ce 0x2f1404e87e711b2 0x22540b9809b06e2 0x114463405380a6)) (q (w 0x142c3be8b91045a 0x215c6368a3308e2 0x23dc3c3892b10a6 0x18343c789350f0a) (w 0x216c429802709ce 0x35407a404580a6 0x13c050804b061a 0x341a027c0dd0036))) (q (q (w 0x112029cce7042e 0x8cc00780458006 0x6ea022c8ff008a 0x140a54079811a) (w 0x32c0628181012e 0x128406684c700de 0x5403e801a800b 0x19405980dd019e)) (q (w 0x1be2508a8b019a 0x2cf43d981991239 0x22dc438816702de 0x1e44384806f062a) (w 0x1600284a10c1a 0x23608d8b4b03e5 0x26e02283710009 0x4204eca8b05e5)))) (q (q (q (w 0x1284019409b8136 0xc543fa809c8067 0x4c3e38ab90316 0x3b9c3d940138942) (w 0x66400a838d0166 0x2a2c18880130062 0x1c24009c0330942 0x1b2a050c60d0f22)) (q (w 0x9405040a38072 0x18341b880450942 0x141c04780110136 0x3340544025808a) (w 0x8c508408f804a 0x1e44384800b0047 0x18a43c388d71c9e 0x18343c288f7004a))) (q (q (w 0x2e04780450942 0x1c241c780e90045 0x1e1c46b8e4f0f22 0x1e1447b80250c52) (w 0x2e005808f0c1a 0x664328844f0b41 0xb8c08c40238132 0x27c0ff80d300d2)) (q (w 0x16143da85c101ae 0x3b404b81930a3e 0x1bc04c82810046 0x9625080f7019a) (w 0xf3406380ef0929 0x227c63b8c730342 0x65c0cc809d0062 0x1a600784a1012e))))) (q (q (q (q (w 0x1c0c46980f90145 0xe5c0d281ab0e02 0x2d418a824903da 0x13dc0c981990166) (w 0x5bc13c805f00d2 0xcc45287cb0fce 0xdc4022800f01ce 0x114008807b004a)) (q (w 0x1ac0784025804e 0x1644b44069808a 0x9402280cd00d2 0x5340c9834e80d3) (w 0x23e062800f08b6 0x70c56a86a90121 0x37c1728701170e 0x1f2c13c831100be))) (q (q (w 0xdc40a5811f011e 0x1140c080c5001e 0x26e16086428123 0x16fc1d282711335) (w 0x163404d857d0afe 0xdc42a0826f10da 0x10a04ec6290aa2 0x227c021c59907ba)) (q (w 0x64c227807d013a 0xc6c04884c51e12 0x18a42a884a1062a 0x114007815b0fce) (w 0xbb412e4091958a 0x21404087a90796 0xc5426a8193117a 0x3c22d808f069e)))) (q (q (q (w 0x1c9c01c4081808a 0x1ec43d486f31192 0x26c365857f074a 0x216314853304c6) (w 0x16342be82f90031 0x21b4137809b010a 0x64c03e8043113e 0x2042628f09168a)) (q (w 0x2440b787cb08b6 0x22941b886290942 0x114007815b0fce 0x2240348025004e) (w 0x189c329400b8016 0x135400a86670b0a 0x23dc01180970d82 0x183404c87850502))) (q (q (w 0x1284545806500de 0x28e43294019808a 0x5404b858509aa 0x23dc42a80310332) (w 0x6430687850076 0x440328a8b0706 0x6602284a10006 0x8e00c80750151)) (q (w 0x70c5f8805f1889 0x8d41a28269089a 0x3ac6b284f109d6 0x9c28383831b7a) (w 0x18a442b80450942 0x1e1c464892b0032 0x1e3c53a878511ee 0xfc00180230c1a))))))) (q (q (q (q (q (q (w 0x3c42d40198016 0x2c01f80190006 0x1e4023400b91fe 0x8e001885a8033) (w 0x23417180510239 0x2fe460d4025814a 0xb1460f83c3177e 0x9c002802b02e6)) (q (w 0x1e1c03880110a66 0x1e144dd87910e12 0xdbc306878f126a 0x2bc31e40058016) (w 0x1d6406c866d002a 0x180c03280b7001a 0x150429a838f001b 0x1c4002800b1166))) (q (q (w 0x2a4002c00b0022 0x2f741714011819a 0x5f428a8113088a 0x304200ac173018a) (w 0x305c13d85810582 0xdbc039839d0db6 0x543f3832d02f2 0xd543e5829700da)) (q (w 0x2ec38187470ec2 0x22940668005004e 0x3c3a00ac0111112 0x11dc5bb8729079a) (w 0x2542c680bd01de 0x4f42f8845f11be 0x94147807705ea 0xac03584f90942)))) (q (q (q (w 0x444598889002a 0x18fc2a0838f019a 0xa2002c00b000a 0x12008c5810656) (w 0xdc23740059d42 0x33c2e8801b05b2 0xf0c18a831908e2 0xdbc0b588b701c2)) (q (w 0x5418a80dc802b 0x24ac07d807f116e 0x1e443c387090de6 0x1445680650c16) (w 0x22d200ac00b019a 0x2c06680150152 0x4a407a40158002 0x6c06a817108da))) (q (q (w 0x37402580d105c6 0x222445986010012 0x2600580c5019a 0x1d1c03683550f95) (w 0xc540418a9b007a 0x2dc45880cd0012 0x5c01586010b2e 0x1444f88b31112)) (q (w 0xc1402740098016 0x21c07a800703aa 0x1b414b803d01c6 0xd5428787cb09aa) (w 0xcb40bc8a9b0e8e 0x2dc45880090fce 0xae400b85970056 0x22cc002889f0c02))))) (q (q (q (q (w 0x5400580cd1112 0x2e02004cdf9000f 0x68c0728b6709aa 0x227c15c8b51005e) (w 0x1400488951166 0x160058015000e 0x226405c8df90111 0x1430480610092)) (q (w 0xab402c82ef0016 0xc42f4005800a 0x8a003c00b000a 0x1e0038001000a) (w 0x16415682ef10bd 0xc0058005000e 0x72467780f2800b 0x1e002800b0b96))) (q (q (w 0x62004ce110009 0x444033806300aa 0x234c00f4015800a 0x2ff40ee853e802f) (w 0x32e46748d0705d2 0x66002817300e6 0x174423280a70541 0x11c40ed8beb0b02)) (q (w 0x1b14379815703ae 0x1e1c46b892b0f22 0x22b400c80050c26 0x1e44379870910fa) (w 0x31b43c789351192 0x217c30987871256 0x2c459802b0016 0x6e1ed865a8033)))) (q (q (q (w 0x7e00281e10205 0x36c1cc822b054d 0x16c02e8115003e 0xdbc23e801b00ae) (w 0x1bcc384887d115a 0x29d43c388c90f22 0x2c002860d0f1e 0x60445a823518da)) (q (w 0x128428380c50066 0x18343c388c91256 0x3634009401b8016 0x1e44379870906de) (w 0x1430687871256 0x4c5d188b48027 0x134005801b00fe 0x217c00588b31d6e))) (q (q (w 0x1c82009c00b0032 0x186c4b240198072 0xbfc1b48009017e 0x2aa004c00502e6) (w 0xb7c1eb84790e4e 0x234c010892b1192 0x2b400487010e06 0x14cc0e488b100a6)) (q (w 0x229429a889f001a 0x216c1b7817310ea 0x6e00280130002 0x111c1f181e313fd) (w 0xd465c800909ca 0x62004c00502e6 0x24d463681ab19ba 0x234c4958b910e2a)))))) (q (q (q (q (q (w 0x1c0438187050e0e 0x22c417f80350012 0xdbc00d8597016e 0x21d4452885b02e6) (w 0x1400986030002 0xb44584019826e 0x14d444f800d0392 0x14009800110b6)) (q (w 0xcb46428008801b 0x342cb80b71162 0x21d4452885b06de 0x1f9c00986030002) (w 0x222400980010032 0x444a80130002 0x225442d8df90026 0x72004c0130002))) (q (q (w 0x14b2006c001030a 0x12840c08be1005e 0x66009800909f2 0x4458807b02c9) (w 0x189c0038f108037 0x9745c986470afe 0x1c0c46989bb11ae 0x443a88a50e02)) (q (w 0x5d471587ca800f 0x643f3832d000e 0x6c27c800110b6 0x1e00280130012) (w 0x232415385310e4d 0x1c0438188d3002e 0x36a47844017800a 0xe840d88151002a)))) (q (q (q (w 0x9c418a800d0b82 0xc441cf839b03de 0x1044528011002e 0x180406281810162) (w 0x227c5a8802f0b2e 0x11841b780e505ae 0x2c0028001009a 0x17042be86de8023)) (q (w 0x5e2308271072a 0x540bb826b1c0d 0x19d40fa863b0716 0x4c2cb800916ce) (w 0x534550873e802b 0x135478a8517117e 0x7bc0068017002a 0x165c017801102de))) (q (q (w 0x39416b889f16a2 0x1184020885b06de 0x4c0038001009a 0x2c00280c50012) (w 0x17046938670801b 0x18045a88597005e 0x189c2be889f0e06 0x295c36f8e231536)) (q (w 0x118400684bf065a 0x216c003804d0082 0x1400480130002 0x1e00780018016) (w 0x18240448df90115 0x2152004c001000e 0x214400080931c46 0x160028009000e))))) (q (w 0x3a8400080070465 0x1406088a2800f 0x2c0008093000e 0x6) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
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
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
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
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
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
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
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
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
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
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3349 := (m.bitC 2 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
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
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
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
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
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
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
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
  intro h15 h27 h28 h36 h42 h44 h46 h50 h52 h58 h59 h64 h76 h91 h100 h106 h114 h120 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u79 := (R u15 Z724 15)
  have u21 := Z1042
  have u85 := Z1043
  have u34 := (R u50 (R u42 (R u36 Z1726 36) 42) 50)
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2753348 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3997,(R u1 Z3 1),(R u1 Z3 1)⟩,Z1037,(R u101 Z1894 101),(R u121 Z3036 121)⟩,⟨⟨Z288,Z4124,Z288,Z288⟩,(R u120 Z1215 120),(R (R Z2193 u44 44) u59 59),Z3321⟩,⟨(R u76 Z603 76),(R u21 Z1462 21),(R Z2430 u79 79),Z3614⟩,⟨(R u76 Z816 76),(R u27 Z1571 27),(R u50 Z2771 50),Z3837⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4019,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1076,Z1957,Z3102⟩,⟨⟨Z403,Z4152,Z403,Z403⟩,(R u57 Z1242 57),(R u76 Z2256 76),Z3445⟩,⟨(R u15 Z619 15),Z1510,Z2472,Z3665⟩,⟨Z883,(R (R Z1632 u28 28) u64 64),(R u120 Z2842 120),Z3878⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4043,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1110 85),(R u101 Z1999 101),Z3167⟩,⟨(R u42 Z469 42),Z1325,Z2365,Z3512⟩,⟨Z700,Z1530,Z2594,Z3735⟩,⟨Z936,(R u37 (R u1 Z1678 1) 37),(R (R u120 Z2909 120) u128 128),Z3905⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4083,(R Z162 u12 12),(R Z162 u12 12)⟩,(R u85 Z1157 85),(R u57 (R u42 Z2067 42) 57),Z3226⟩,⟨(R u27 (R u15 Z529 15) 27),(R (R u27 Z1367 27) u59 59),(R u15 Z2389 15),Z3566⟩,⟨(R u15 Z747 15),Z1550,(R u120 Z2678 120),Z3786⟩,⟨Z995,Z1811,(R u121 Z2936 121),Z3954⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4003,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 Z1048 21),(R u101 Z1901 101),Z3052⟩,⟨⟨(R Z294 u69 69),Z4130,(R Z294 u69 69),(R Z294 u69 69)⟩,Z1219,Z2201,Z3328⟩,⟨(R u76 Z607 76),(R u85 Z1482 85),Z2444,Z3619⟩,⟨(R u76 Z820 76),Z1588,(R u120 Z2795 120),Z3860⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4025,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u21 Z1080 21),(R u37 Z1961 37),(R u57 Z3106 57)⟩,⟨⟨(R u1 Z414 1),Z4158,(R u1 Z414 1),(R u1 Z414 1)⟩,(R u121 Z1268 121),Z2276,Z3460⟩,⟨Z650,Z1514,(R Z2484 u128 128),Z3707⟩,⟨(R u50 Z898 50),Z1637,Z2858,Z3882⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4048,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1129,(R u36 Z2022 36),(R (R Z3183 u46 46) u58 58)⟩,⟨(R Z480 u12 12),Z1335,Z2375,Z3519⟩,⟨Z719,Z1537,(R (R Z2616 u52 52) u59 59),Z3760⟩,⟨(R u27 Z945 27),(R u101 (R u65 Z1704 65) 101),(R u57 Z2924 57),Z3913⟩⟩,⟨⟨⟨Z179,Z4089,Z179,Z179⟩,(R u85 Z1168 85),(R u57 Z2080 57),(R (R Z3236 u59 59) u64 64)⟩,⟨(R u76 Z542 76),(R u76 Z1434 76),Z2394,Z3572⟩,⟨(R u15 Z779 15),(R u15 Z1556 15),(R (R Z2697 u100 100) u114 114),Z3792⟩,⟨(R (R Z1013 u28 28) u52 52),(R (R (R u36 (R Z1839 u34 34) 36) u44 44) u52 52),(R u121 Z2940 121),Z3959⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4008,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1062 85),(R u37 Z1915 37),(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59)⟩,⟨⟨(R u15 Z309 15),Z4135,(R u15 Z309 15),(R u15 Z309 15)⟩,(R u120 Z1224 120),Z2214,Z3337⟩,⟨(R u76 Z611 76),(R u85 Z1493 85),(R (R Z2459 u46 46) u64 64),Z3652⟩,⟨(R u21 (R u1 Z836 1) 21),Z1608,Z2824,Z3864⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4031,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u21 Z1086 21),(R u101 Z1985 101),(R u57 Z3118 57)⟩,⟨⟨(R u65 Z437 65),Z4165,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1296,(R u101 Z2310 101),Z3495⟩,⟨(R (R Z668 u69 69) u79 79),Z1518,Z2488,Z3713⟩,⟨Z904,(R Z1654 u128 128),(R u120 Z2891 120),Z3886⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4069,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u21 Z1133 21),Z2046,Z3204⟩,⟨(R u76 Z496 76),Z1339,(R Z2380 u106 106),Z3525⟩,⟨Z723,Z1541,Z2630,Z3764⟩,⟨Z959,(R u36 Z1771 36),(R u57 Z2928 57),Z3942⟩⟩,⟨⟨⟨Z247,Z4093,Z247,Z247⟩,Z1182,(R (R (R (R u42 (R Z2138 u34 34) 42) u44 44) u46 46) u58 58),(R Z3259 u128 128)⟩,⟨(R u76 Z593 76),Z1438,(R u15 Z2402 15),Z3578⟩,⟨(R u15 Z786 15),(R u27 Z1560 27),(R u37 (R u21 Z2719 21) 37),Z3817⟩,⟨Z1020,(R (R (R u36 Z1843 36) u44 44) u52 52),(R u121 Z2944 121),Z3983⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4014,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1068 85),(R u101 Z1937 101),Z3093⟩,⟨⟨Z353,Z4140,Z353,Z353⟩,(R u120 Z1228 120),Z2220,Z3352⟩,⟨(R u76 Z615 76),Z1503,Z2463,Z3658⟩,⟨(R u85 (R u65 Z862 65) 85),(R (R Z1628 u28 28) u64 64),(R u120 Z2838 120),Z3874⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4036,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u85 Z1106 85),(R u101 Z1995 101),(R u121 Z3143 121)⟩,⟨(R u65 Z450 65),(R (R Z1311 u28 28) u58 58),(R u101 Z2322 101),Z3505⟩,⟨Z683,Z1524,(R (R (R u50 (R Z2562 u34 34) 50) u52 52) u58 58),Z3719⟩,⟨(R Z931 u114 114),(R Z1658 u128 128),(R u120 Z2904 120),Z3900⟩⟩,⟨⟨⟨(R u36 Z148 36),Z4074,(R u36 Z148 36),(R u36 Z148 36)⟩,(R u21 Z1143 21),(R u120 Z2053 120),(R Z3208 u128 128)⟩,⟨(R Z510 u106 106),(R (R (R u27 Z1363 27) u28 28) u59 59),Z2385,Z3547⟩,⟨(R u15 Z731 15),Z1545,Z2643,Z3780⟩,⟨(R Z988 u91 91),Z1785,(R u121 Z2932 121),Z3947⟩⟩,⟨⟨⟨Z284,Z4099,Z284,Z284⟩,Z1199,(R (R (R (R u42 (R Z2143 u34 34) 42) u44 44) u46 46) u58 58),Z3263⟩,⟨(R u76 Z597 76),Z1447,Z2414,Z3598⟩,⟨Z793,(R u27 (R u15 Z1565 15) 27),(R u101 (R u85 Z2745 85) 101),Z3825⟩,⟨Z1031,(R u101 Z1889 101),(R u121 Z2979 121),Z3989⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3998,(R u1 Z5 1),(R u1 Z5 1)⟩,Z1039,(R u101 Z1895 101),(R u121 Z3037 121)⟩,⟨⟨Z289,Z4126,Z289,Z289⟩,Z1216,(R (R Z2194 u44 44) u59 59),Z3322⟩,⟨(R u76 Z604 76),Z1470,(R Z2432 u79 79),Z3615⟩,⟨Z817,(R u27 (R u15 Z1572 15) 27),(R Z2777 u56 56),Z3854⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4020,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u21 Z1077 21),Z1958,(R Z3103 u128 128)⟩,⟨⟨Z404,Z4153,Z404,Z404⟩,(R u57 Z1245 57),(R u76 Z2259 76),Z3454⟩,⟨(R u15 Z621 15),Z1511,Z2476,Z3668⟩,⟨Z894,Z1633,Z2849,Z3879⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4044,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1111 85),Z2009,(R (R (R Z3179 u46 46) u58 58) u64 64)⟩,⟨(R u42 Z477 42),Z1326,Z2369,Z3514⟩,⟨Z701,Z1532,Z2607,Z3756⟩,⟨(R u27 Z941 27),(R u101 (R u65 Z1692 65) 101),(R (R u120 Z2910 120) u128 128),Z3908⟩⟩,⟨⟨⟨(R u76 Z172 76),Z4084,(R u76 Z172 76),(R u76 Z172 76)⟩,(R u85 Z1159 85),(R u57 (R u42 Z2070 42) 57),(R (R Z3232 u59 59) u64 64)⟩,⟨(R u15 Z530 15),Z1431,Z2390,Z3568⟩,⟨(R u15 Z748 15),Z1551,(R u120 Z2680 120),Z3787⟩,⟨Z1001,(R Z1813 u100 100),(R u121 Z2937 121),Z3955⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4004,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u21 (R Z1059 u5 5) 21),(R u101 (R Z1904 u69 69) 101),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R Z298 u69 69),Z4131,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u120 Z1221 120),Z2203,Z3331⟩,⟨(R u76 Z608 76),(R u85 Z1484 85),(R (R (R Z2456 u44 44) u46 46) u64 64),Z3620⟩,⟨(R u76 Z821 76),(R (R Z1600 u79 79) u91 91),(R Z2804 u114 114),Z3861⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4027,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 Z1081 21),(R u37 Z1969 37),(R u57 Z3111 57)⟩,⟨⟨(R u1 Z415 1),Z4159,(R u1 Z415 1),(R u1 Z415 1)⟩,(R u121 Z1271 121),(R Z2299 u46 46),Z3465⟩,⟨Z654,Z1515,(R Z2485 u128 128),Z3708⟩,⟨(R u50 Z899 50),Z1640,(R u120 Z2886 120),Z3883⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4049,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u21 Z1130 21),(R u36 Z2029 36),(R (R (R Z3184 u46 46) u58 58) u64 64)⟩,⟨(R u76 Z486 76),Z1336,(R Z2376 u106 106),Z3521⟩,⟨Z720,Z1538,(R (R Z2618 u52 52) u59 59),Z3761⟩,⟨Z946,(R (R (R Z1762 u100 100) u106 106) u114 114),(R u57 Z2925 57),Z3915⟩⟩,⟨⟨⟨(R u76 Z181 76),Z4090,(R u76 Z181 76),(R u76 Z181 76)⟩,(R u85 Z1169 85),(R u121 Z2102 121),(R Z3237 u59 59)⟩,⟨(R u76 Z547 76),Z1435,(R u15 Z2398 15),Z3574⟩,⟨(R u15 Z780 15),Z1557,Z2700,Z3810⟩,⟨(R (R Z1014 u28 28) u52 52),(R (R u36 (R Z1840 u34 34) 36) u44 44),(R u121 Z2941 121),Z3960⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4011,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 Z1064 85),(R u101 Z1933 101),(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨Z333,Z4136,Z333,Z333⟩,Z1225,Z2217,Z3339⟩,⟨(R u76 Z612 76),Z1496,(R (R Z2460 u44 44) u64 64),Z3653⟩,⟨(R u21 (R u1 Z842 1) 21),Z1609,(R Z2829 u56 56),Z3866⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4032,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1103 85),(R u101 Z1986 101),(R u121 Z3132 121)⟩,⟨⟨(R u65 Z441 65),Z4166,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1305,(R u101 Z2311 101),Z3496⟩,⟨(R Z669 u69 69),Z1519,(R u57 (R u50 Z2490 50) 57),Z3715⟩,⟨Z920,(R Z1655 u128 128),(R u120 Z2892 120),Z3896⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4070,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u21 Z1140 21),(R u120 Z2047 120),(R Z3205 u128 128)⟩,⟨(R u76 Z497 76),Z1340,(R Z2381 u106 106),Z3539⟩,⟨(R u15 Z725 15),Z1542,Z2639,Z3775⟩,⟨Z969,(R u36 Z1773 36),(R (R (R u57 Z2929 57) u58 58) u59 59),Z3943⟩⟩,⟨⟨⟨Z261,Z4094,Z261,Z261⟩,Z1187,(R (R (R (R u42 Z2140 42) u44 44) u46 46) u58 58),(R Z3260 u128 128)⟩,⟨(R u76 Z594 76),(R u76 Z1439 76),Z2409,Z3579⟩,⟨(R u15 Z787 15),(R u15 Z1561 15),(R u37 (R u21 Z2720 21) 37),Z3820⟩,⟨Z1022,(R (R (R u36 (R Z1844 u34 34) 36) u44 44) u52 52),(R u121 Z2945 121),Z3984⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4015,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u85 Z1069 85),(R u101 Z1939 101),(R Z3099 u128 128)⟩,⟨⟨Z400,Z4148,Z400,Z400⟩,Z1229,Z2221,Z3372⟩,⟨(R u76 Z616 76),Z1504,Z2465,Z3660⟩,⟨(R u85 (R u65 Z868 65) 85),(R (R Z1629 u28 28) u64 64),(R u120 Z2839 120),Z3875⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4037,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u85 Z1107 85),(R u101 Z1996 101),(R u121 Z3144 121)⟩,⟨Z455,(R (R Z1312 u28 28) u58 58),Z2325,Z3508⟩,⟨(R Z694 u46 46),Z1525,(R (R (R u50 Z2563 50) u52 52) u58 58),Z3721⟩,⟨(R Z932 u114 114),Z1659,(R (R u120 Z2906 120) u128 128),Z3901⟩⟩,⟨⟨⟨(R u36 Z151 36),Z4076,(R u36 Z151 36),(R u36 Z151 36)⟩,(R u21 Z1144 21),(R u120 Z2057 120),Z3209⟩,⟨Z512,(R (R (R u27 Z1364 27) u28 28) u59 59),(R u15 Z2386 15),Z3550⟩,⟨(R u15 Z734 15),Z1546,Z2644,Z3782⟩,⟨Z989,Z1791,(R u121 Z2933 121),Z3948⟩⟩,⟨⟨⟨Z285,Z4100,Z285,Z285⟩,(R Z1205 u56 56),Z2170,Z3317⟩,⟨(R u76 Z598 76),(R u21 Z1449 21),Z2416,Z3602⟩,⟨Z797,(R u27 Z1566 27),(R u101 (R u85 Z2746 85) 101),Z3830⟩,⟨Z1033,(R u101 Z1890 101),(R u121 Z3026 121),Z3990⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3999,(R u1 Z9 1),(R u1 Z9 1)⟩,Z1040,(R u101 Z1896 101),(R u121 Z3039 121)⟩,⟨⟨Z291,Z4127,Z291,Z291⟩,(R u120 Z1217 120),(R (R Z2195 u44 44) u59 59),Z3325⟩,⟨(R u76 Z605 76),(R u85 Z1475 85),(R Z2434 u79 79),Z3616⟩,⟨Z818,(R u15 Z1573 15),(R u120 Z2793 120),Z3858⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4021,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u21 Z1078 21),(R u37 Z1959 37),(R Z3104 u128 128)⟩,⟨⟨Z405,Z4156,Z405,Z405⟩,(R u57 (R u27 Z1248 27) 57),(R u76 Z2268 76),Z3456⟩,⟨(R u15 Z622 15),Z1512,(R Z2482 u128 128),Z3670⟩,⟨(R u50 Z896 50),Z1634,Z2850,Z3880⟩⟩,⟨⟨⟨Z113,Z4045,Z113,Z113⟩,(R u85 Z1112 85),Z2011,(R (R Z3180 u58 58) u64 64)⟩,⟨(R u42 Z478 42),Z1330,Z2370,Z3515⟩,⟨Z709,Z1533,Z2613,Z3758⟩,⟨Z943,(R u101 (R u65 Z1698 65) 101),(R (R u120 Z2911 120) u128 128),Z3909⟩⟩,⟨⟨⟨(R u76 Z175 76),Z4085,(R u76 Z175 76),(R u76 Z175 76)⟩,(R u85 Z1166 85),(R u57 (R u42 Z2074 42) 57),(R (R Z3233 u59 59) u64 64)⟩,⟨(R u27 (R u15 Z531 15) 27),(R u76 Z1432 76),(R u15 Z2391 15),Z3569⟩,⟨(R u15 Z749 15),Z1553,Z2682,Z3789⟩,⟨(R Z1010 u28 28),(R Z1814 u100 100),(R u121 Z2938 121),Z3956⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4006,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u85 Z1060 85),Z1905,(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R u15 Z305 15),Z4132,(R u15 Z305 15),(R u15 Z305 15)⟩,Z1222,Z2205,Z3333⟩,⟨(R u76 Z609 76),(R u85 Z1487 85),(R (R Z2457 u44 44) u46 46),Z3644⟩,⟨(R u76 Z822 76),(R (R Z1605 u79 79) u91 91),Z2806,Z3862⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4028,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u21 Z1083 21),(R u37 Z1970 37),(R u57 Z3112 57)⟩,⟨⟨(R u1 Z420 1),Z4160,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u121 Z1280 121),(R u101 Z2304 101),Z3467⟩,⟨(R (R Z665 u69 69) u79 79),Z1516,(R Z2486 u128 128),Z3710⟩,⟨(R u50 Z901 50),Z1646,(R u120 Z2888 120),Z3884⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4065,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u21 Z1131 21),(R Z2035 u56 56),Z3192⟩,⟨(R u76 Z488 76),Z1337,(R Z2377 u106 106),Z3522⟩,⟨Z721,Z1539,(R (R Z2619 u52 52) u59 59),Z3762⟩,⟨(R u27 Z954 27),Z1765,(R u57 Z2926 57),Z3916⟩⟩,⟨⟨⟨(R u76 Z184 76),Z4091,(R u76 Z184 76),(R u76 Z184 76)⟩,(R u85 Z1170 85),(R u121 Z2106 121),Z3257⟩,⟨(R (R Z564 u79 79) u91 91),(R u76 Z1436 76),Z2399,Z3575⟩,⟨(R u15 Z781 15),(R u27 Z1558 27),(R u37 (R u21 Z2710 21) 37),Z3813⟩,⟨(R (R Z1015 u28 28) u52 52),(R (R u36 (R Z1841 u34 34) 36) u52 52),(R u121 Z2942 121),Z3981⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4012,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1065 85),(R u101 Z1934 101),Z3086⟩,⟨⟨(R (R Z347 u69 69) u79 79),Z4138,(R (R Z347 u69 69) u79 79),(R (R Z347 u69 69) u79 79)⟩,(R u120 Z1226 120),Z2218,Z3341⟩,⟨(R u76 Z613 76),Z1500,(R (R (R Z2461 u44 44) u46 46) u64 64),Z3654⟩,⟨(R u21 (R u1 Z847 1) 21),Z1620,(R Z2830 u56 56),Z3868⟩⟩,⟨⟨⟨Z87,Z4033,Z87,Z87⟩,(R u85 Z1104 85),(R u101 Z1987 101),(R u121 Z3137 121)⟩,⟨⟨(R u65 Z443 65),Z4167,(R u65 Z443 65),(R u65 Z443 65)⟩,(R Z1309 u28 28),(R u101 Z2317 101),Z3500⟩,⟨(R (R Z670 u69 69) u79 79),Z1520,(R Z2537 u114 114),Z3716⟩,⟨Z921,(R Z1656 u128 128),(R u120 Z2897 120),Z3898⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4072,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u21 Z1141 21),(R u120 Z2051 120),(R Z3206 u128 128)⟩,⟨(R u76 Z499 76),(R u27 Z1353 27),Z2382,Z3540⟩,⟨(R u15 Z727 15),Z1543,Z2641,Z3776⟩,⟨Z972,(R u36 Z1774 36),(R u121 Z2930 121),Z3944⟩⟩,⟨⟨⟨Z262,Z4097,Z262,Z262⟩,Z1190,(R (R (R u42 (R Z2141 u34 34) 42) u44 44) u58 58),(R Z3261 u128 128)⟩,⟨(R u76 Z595 76),(R u76 Z1440 76),Z2411,Z3591⟩,⟨Z791,Z1562,(R u101 (R u85 Z2736 85) 101),Z3821⟩,⟨Z1027,(R u37 Z1873 37),(R u121 Z2973 121),Z3987⟩⟩⟩,⟨⟨⟨⟨Z35,Z4016,Z35,Z35⟩,(R u85 Z1073 85),(R u101 Z1940 101),(R Z3100 u128 128)⟩,⟨⟨Z401,Z4149,Z401,Z401⟩,Z1235,Z2222,Z3412⟩,⟨(R u76 Z617 76),Z1506,Z2468,Z3661⟩,⟨(R u85 (R u65 Z873 65) 85),(R Z1630 u64 64),(R u120 Z2840 120),Z3876⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4040,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1108 85),(R u101 Z1997 101),(R u121 Z3150 121)⟩,⟨Z459,(R Z1313 u58 58),Z2358,Z3509⟩,⟨(R Z697 u46 46),Z1527,(R (R (R u50 (R Z2565 u34 34) 50) u52 52) u58 58),Z3722⟩,⟨(R Z933 u114 114),(R u37 (R u1 Z1672 1) 37),(R (R u120 Z2907 120) u128 128),Z3903⟩⟩,⟨⟨⟨(R u36 Z157 36),Z4077,(R u36 Z157 36),(R u36 Z157 36)⟩,Z1154,(R Z2059 u100 100),(R Z3210 u128 128)⟩,⟨(R u27 (R u15 Z524 15) 27),(R (R (R u27 Z1365 27) u28 28) u59 59),Z2387,Z3563⟩,⟨(R u15 Z736 15),Z1547,Z2645,Z3783⟩,⟨Z990,Z1808,(R u121 Z2934 121),Z3951⟩⟩,⟨⟨⟨Z286,Z4101,Z286,Z286⟩,(R Z1206 u56 56),Z2188,Z3318⟩,⟨(R u76 Z600 76),(R u21 Z1452 21),Z2420,Z3604⟩,⟨(R u76 Z814 76),(R u15 Z1569 15),Z2753,Z3833⟩,⟨Z1034,(R u101 Z1891 101),(R u121 Z3027 121),Z3991⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4000,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1041,(R u101 Z1898 101),(R Z3050 u91 91)⟩,⟨⟨Z293,Z4128,Z293,Z293⟩,(R u120 Z1218 120),(R Z2196 u59 59),Z3327⟩,⟨(R u76 Z606 76),(R u85 Z1481 85),Z2435,Z3618⟩,⟨Z819,Z1583,(R u120 Z2794 120),Z3859⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4024,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u21 Z1079 21),(R u37 Z1960 37),Z3105⟩,⟨⟨(R u1 Z408 1),Z4157,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u57 (R u27 Z1251 27) 57),(R (R Z2270 u100 100) u106 106),Z3458⟩,⟨(R Z643 u5 5),Z1513,Z2483,Z3689⟩,⟨Z897,Z1635,Z2852,Z3881⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4047,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1128,(R u36 Z2016 36),(R (R (R Z3181 u46 46) u58 58) u64 64)⟩,⟨(R u42 Z479 42),Z1331,Z2371,Z3517⟩,⟨Z715,Z1536,(R (R Z2615 u52 52) u59 59),Z3759⟩,⟨(R u27 Z944 27),(R u101 (R u65 Z1703 65) 101),(R u57 Z2923 57),Z3911⟩⟩,⟨⟨⟨(R u76 Z178 76),Z4086,(R u76 Z178 76),(R u76 Z178 76)⟩,(R u85 Z1167 85),(R u57 Z2076 57),(R (R Z3234 u59 59) u64 64)⟩,⟨(R u27 Z532 27),Z1433,(R u15 Z2392 15),Z3570⟩,⟨Z777,(R u27 Z1554 27),(R u120 Z2691 120),Z3791⟩,⟨(R (R Z1011 u28 28) u52 52),(R u36 Z1825 36),(R u121 Z2939 121),Z3958⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4007,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 Z1061 85),(R u37 Z1908 37),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R u15 Z308 15),Z4134,(R u15 Z308 15),(R u15 Z308 15)⟩,(R u120 Z1223 120),Z2207,Z3335⟩,⟨(R u76 Z610 76),(R u85 Z1490 85),(R (R (R Z2458 u44 44) u46 46) u64 64),Z3651⟩,⟨Z830,Z1606,Z2823,Z3863⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4029,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u21 Z1085 21),(R u37 Z1972 37),(R u57 Z3117 57)⟩,⟨⟨(R u65 Z434 65),Z4161,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1288,(R u101 Z2307 101),Z3488⟩,⟨(R (R Z666 u69 69) u79 79),Z1517,(R Z2487 u128 128),Z3712⟩,⟨(R u50 Z903 50),Z1653,(R u120 Z2889 120),Z3885⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4066,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u21 Z1132 21),(R u120 Z2045 120),Z3201⟩,⟨Z491,Z1338,(R Z2378 u106 106),Z3524⟩,⟨Z722,Z1540,Z2626,Z3763⟩,⟨(R u27 Z956 27),(R u36 Z1770 36),(R u57 Z2927 57),Z3917⟩⟩,⟨⟨⟨(R Z190 u100 100),Z4092,(R Z190 u100 100),(R Z190 u100 100)⟩,(R u85 Z1171 85),(R u121 Z2109 121),(R Z3258 u128 128)⟩,⟨(R u76 Z592 76),(R u76 Z1437 76),(R u15 Z2401 15),Z3577⟩,⟨(R u15 Z785 15),(R u27 (R u15 Z1559 15) 27),(R u37 (R u21 Z2716 21) 37),Z3816⟩,⟨Z1016,(R (R (R u36 (R Z1842 u34 34) 36) u44 44) u52 52),(R u121 Z2943 121),Z3982⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4013,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u85 Z1066 85),(R u101 Z1935 101),Z3087⟩,⟨⟨(R (R Z352 u69 69) u79 79),Z4139,(R (R Z352 u69 69) u79 79),(R (R Z352 u69 69) u79 79)⟩,(R u120 Z1227 120),Z2219,Z3349⟩,⟨(R u76 Z614 76),Z1501,Z2462,Z3656⟩,⟨(R u21 (R u1 Z849 1) 21),(R Z1627 u28 28),(R u120 Z2837 120),Z3873⟩⟩,⟨⟨⟨Z88,Z4035,Z88,Z88⟩,(R u85 Z1105 85),(R u101 Z1988 101),(R u121 Z3138 121)⟩,⟨(R u65 Z449 65),(R (R Z1310 u28 28) u58 58),(R u101 Z2320 101),Z3501⟩,⟨Z671,Z1521,(R u50 Z2548 50),Z3718⟩,⟨Z923,(R Z1657 u128 128),(R u120 Z2898 120),Z3899⟩⟩,⟨⟨⟨Z141,Z4073,Z141,Z141⟩,(R u21 Z1142 21),Z2052,(R Z3207 u128 128)⟩,⟨Z502,(R u27 Z1358 27),Z2383,Z3545⟩,⟨(R u15 Z730 15),Z1544,Z2642,Z3778⟩,⟨(R Z983 u91 91),(R u36 Z1775 36),(R u121 Z2931 121),Z3946⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4098,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1193,(R (R (R u42 (R Z2142 u34 34) 42) u46 46) u58 58),(R Z3262 u128 128)⟩,⟨(R u76 Z596 76),(R Z1442 u91 91),Z2413,Z3595⟩,⟨Z792,(R u15 Z1563 15),(R u101 (R u85 Z2742 85) 101),Z3823⟩,⟨Z1028,(R u37 (R Z1888 u5 5) 37),(R u121 Z2976 121),Z3988⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4017,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 (R Z1075 u69 69) 85),(R u101 Z1941 101),(R Z3101 u128 128)⟩,⟨⟨Z402,Z4151,Z402,Z402⟩,(R u57 (R u27 Z1239 27) 57),Z2255,Z3420⟩,⟨Z618,Z1507,Z2470,Z3663⟩,⟨(R u85 (R u65 Z875 65) 85),(R (R Z1631 u28 28) u64 64),(R u120 Z2841 120),Z3877⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4041,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1109 85),(R u101 Z1998 101),Z3158⟩,⟨(R u42 Z466 42),(R (R Z1314 u28 28) u58 58),Z2359,Z3510⟩,⟨Z698,Z1529,(R (R (R u50 (R Z2567 u34 34) 50) u52 52) u58 58),Z3724⟩,⟨(R Z934 u114 114),(R u37 (R u1 Z1677 1) 37),(R u120 Z2908 120),Z3904⟩⟩,⟨⟨⟨(R u36 Z160 36),Z4078,(R u36 Z160 36),(R u36 Z160 36)⟩,(R u85 Z1156 85),Z2064,Z3211⟩,⟨(R u27 Z528 27),(R (R (R u27 Z1366 27) u28 28) u59 59),Z2388,Z3564⟩,⟨(R u15 Z743 15),Z1548,Z2646,Z3784⟩,⟨Z992,Z1809,(R u121 Z2935 121),Z3952⟩⟩,⟨⟨⟨Z287,Z4102,Z287,Z287⟩,Z1213,(R (R Z2191 u44 44) u59 59),Z3319⟩,⟨(R u76 Z602 76),(R u21 Z1456 21),Z2425,Z3613⟩,⟨(R u76 Z815 76),(R u27 (R u15 Z1570 15) 27),(R u50 Z2770 50),Z3835⟩,⟨Z1036,(R u101 Z1892 101),(R u121 Z3028 121),Z3992⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
