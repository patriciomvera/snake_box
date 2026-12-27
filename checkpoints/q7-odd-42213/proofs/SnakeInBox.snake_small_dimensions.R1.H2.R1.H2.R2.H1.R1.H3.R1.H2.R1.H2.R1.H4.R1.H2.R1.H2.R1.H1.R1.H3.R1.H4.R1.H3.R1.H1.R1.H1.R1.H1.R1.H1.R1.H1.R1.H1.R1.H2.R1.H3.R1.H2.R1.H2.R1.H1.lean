import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1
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
private def s2752866 : Store4 := (node (node (node (node (node (lf 57349) (lf 3288670225) (lf 8255168603) (lf 3260711)) (node (lf 112711552966797) (lf 4094074909) (lf 1013431976714698912) (lf 3285391)) (node (lf 1677901832) (lf 127007486189767) (lf 16980484301) (lf 117661971955796)) (node (lf 95668787273862) (lf 8781650092566125265038) (lf 16846119099) (lf 95668787273862))) (node (node (lf 13221568645) (lf 29140480991253) (lf 53332555767837) (lf 3195205)) (node (lf 29138736029715) (lf 139100905906333) (lf 59380406698020) (lf 85772107743256)) (node (lf 33537051025429) (lf 43985364631620) (lf 17248919761) (lf 136354743648356)) (node (lf 8560081976655523119240) (lf 14027432081) (lf 16040845503) (lf 8560081976655523119240))) (node (node (lf 13355901063) (lf 4161159206) (lf 139103322218709) (lf 3342667)) (node (lf 83418980732527781374738436) (lf 55530505183301) (lf 9076870068535266394278) (lf 123155772080156)) (node (lf 1351717) (lf 1695949) (lf 2056439) (lf 1351717)) (node (lf 7315365933) (lf 14698569875) (lf 3162371) (lf 7315365933))) (node (node (lf 84122371432583) (lf 4228341787) (lf 1576312102422495310) (lf 3277151)) (node (lf 1237015) (lf 125908377247941) (lf 15638241449) (lf 123156577386536)) (node (lf 125906229436549) (lf 15906480325) (lf 16577781975) (lf 125906229436549)) (node (lf 4228243471) (lf 51682885648454) (lf 3227925) (lf 4228243471)))) (node (node (node (lf 1106053) (lf 11879653521) (lf 16846135515) (lf 3244331)) (node (lf 7674638256168252833928) (lf 8389107741) (lf 1153045214430625952) (lf 3195259)) (node (lf 720660063086346376) (lf 127007083520135) (lf 1135037413527748780) (lf 136353669906516)) (node (lf 26940786663461) (lf 53331750395977) (lf 68726792364093) (lf 26940786663461))) (node (node (lf 13221798021) (lf 29140413874196) (lf 68725718556749) (lf 3342661)) (node (lf 46732801122323) (lf 516155) (lf 1062977070778040484) (lf 116558433779736)) (node (lf 103914654638235) (lf 128106595147973) (lf 1153052362330144944) (lf 103914654638235)) (node (lf 483373) (lf 1728595) (lf 1153058959534047422) (lf 483373))) (node (node (lf 22541666164743) (lf 101716973658265) (lf 139103322218653) (lf 3260753)) (node (lf 117108525670547) (lf 55530236715013) (lf 9076870067985174806694) (lf 138548935098396)) (node (lf 55528894308389) (lf 1679437) (lf 2056419) (lf 55528894308389)) (node (lf 11611185293) (lf 50583239802948) (lf 3252619) (lf 11611185293))) (node (node (lf 110511187370119) (lf 12685107355) (lf 15101321431) (lf 3162467)) (node (lf 47830433718279) (lf 1026932878649892996) (lf 16712016041) (lf 117659824472116)) (node (lf 3154452519) (lf 5436465223) (lf 140754200477880) (lf 3154452519)) (node (lf 12819243183) (lf 135804653068439) (lf 3277079) (lf 12819243183)))) (node (node (node (lf 1409359877) (lf 3959857203) (lf 53332555817045) (lf 3211569)) (node (lf 5570207763) (lf 68723570745373) (lf 15504023779) (lf 3342715)) (node (lf 1270064576834273307) (lf 963883583378350214) (lf 1958119) (lf 126458199326806)) (node (lf 26391030841380) (lf 12396644407632502292496) (lf 563017030879117372) (lf 26391030841380))) (node (node (lf 2617434119) (lf 846777897163571348) (lf 105181121517887267174711324) (lf 3260743)) (node (lf 29138736029701) (lf 4161241136) (lf 1892455) (lf 126454038577176)) (node (lf 8117414157133615939732) (lf 8560226109437932765320) (lf 1153051262549885104) (lf 8117414157133615939732)) (node (lf 1532077) (lf 6107619411) (lf 2105597) (lf 1532077))) (node (node (lf 40133852209157) (lf 101716906541208) (lf 139103053652125) (lf 3178845)) (node (lf 117108525703317) (lf 11953940561512800755716) (lf 128108608659625) (lf 1736788)) (node (lf 55528894275589) (lf 6241755205) (lf 1859763) (lf 55528894275589)) (node (lf 8707709976289488437388) (lf 120960574963908) (lf 3326211) (lf 8707709976289488437388))) (node (node (lf 92919001325701) (lf 1548349) (lf 1843297) (lf 3342691)) (node (lf 10256777027746147745798) (lf 56630687899719) (lf 1941613) (lf 138550545711156)) (node (lf 6912548903) (lf 7449731143) (lf 8389615675) (lf 6912548903)) (node (lf 11745419407) (lf 1108003719927611542) (lf 3178789) (lf 11745419407)))) (node (node (node (lf 4630683653) (lf 12550840499) (lf 51133398294557) (lf 3309885)) (node (lf 10403111059) (lf 139100906021021) (lf 59930162520101) (lf 123154966773776)) (node (lf 120409073885339) (lf 44535120453701) (lf 1958063) (lf 126458870415456)) (node (lf 92919941079177) (lf 14027448465) (lf 1153060609606910172) (lf 92919941079177))) (node (node (lf 11208302727) (lf 4228276263) (lf 139103053766869) (lf 3195211)) (node (lf 46731190509573) (lf 507952) (lf 56631426072614) (lf 98966515908636)) (node (lf 123705863938193) (lf 647245) (lf 811091) (lf 123705863938193)) (node (lf 4094042157) (lf 14698586323) (lf 2105569) (lf 4094042157))) (node (node (lf 40134926082057) (lf 4228358203) (lf 1826911) (lf 3342685)) (node (lf 117108525670533) (lf 112713432342661) (lf 136904835915945) (lf 1884262)) (node (lf 99517145063557) (lf 14027432133) (lf 16712130791) (lf 99517145063557)) (node (lf 7449485359) (lf 120960574849172) (lf 3227913) (lf 7449485359))) (node (node (lf 110511187435657) (lf 33539064504349) (lf 6510329936) (lf 3342701)) (node (lf 117657878806662) (lf 12027664488512367419398) (lf 1639378441399271468) (lf 125357748158536)) (node (lf 10847144907794660253702) (lf 14966989007) (lf 16980599003) (lf 10847144907794660253702)) (node (lf 26941189333009) (lf 6376104027) (lf 3309861) (lf 26941189333009))))) (node (node (node (node (lf 155653) (lf 11215841098488869093392) (lf 6376087579) (lf 3309863)) (node (lf 918828892453707908) (lf 8389107765) (lf 1153045214564941984) (lf 3342703)) (node (lf 1677885448) (lf 113812943986823) (lf 16980484269) (lf 123159530176596)) (node (lf 126455515512999) (lf 1712209) (lf 2072701) (lf 126455515512999))) (node (node (lf 13221601413) (lf 33538661720085) (lf 68725987057741) (lf 3227973)) (node (lf 46730922074131) (lf 851282596235411612) (lf 55531914428452) (lf 1245208)) (node (lf 51131384569883) (lf 40136872591368) (lf 15906513073) (lf 138553766936676)) (node (lf 8560118005452542083208) (lf 15101206729) (lf 1153058960071049438) (lf 8560118005452542083208))) (node (node (lf 13356032135) (lf 4161159190) (lf 123709890928797) (lf 3178833)) (node (lf 83418980840616371454885892) (lf 42336097181701) (lf 8781695141208057757862) (lf 125354795368476)) (node (lf 29140078370853) (lf 1794253) (lf 2023651) (lf 29140078370853)) (node (lf 12685025453) (lf 1744981) (lf 3187075) (lf 12685025453))) (node (node (lf 92918464454791) (lf 8254906427) (lf 123710025195735) (lf 3293535)) (node (lf 1677910035) (lf 117111747289221) (lf 136904835899561) (lf 138549740404776)) (node (lf 810742502202318980) (lf 13758931085) (lf 2039929) (lf 810742502202318980)) (node (lf 7449600047) (lf 51682885648406) (lf 3277077) (lf 7449600047)))) (node (node (node (lf 1204357) (lf 797232803100295312) (lf 14832853147) (lf 3260715)) (node (lf 1204243) (lf 33538661785629) (lf 1859683) (lf 3219847)) (node (lf 828750302635278484) (lf 127008023109831) (lf 1957999) (lf 138552693194836)) (node (lf 22542605918217) (lf 53331750395921) (lf 68727664902236) (lf 22542605918217))) (node (node (lf 1543577607) (lf 32988905898004) (lf 51132995575837) (lf 3162439)) (node (lf 15944596496389) (lf 516143) (lf 1044961022799544484) (lf 117657945423896)) (node (lf 103914654638221) (lf 110514274869385) (lf 1071986469257216176) (lf 103914654638221)) (node (lf 483375) (lf 5839167571) (lf 1153056760510791870) (lf 483375))) (node (node (lf 40133852209159) (lf 136901614280873) (lf 139103053717709) (lf 3293521)) (node (lf 117110136283283) (lf 55531042086981) (lf 15638257893) (lf 1376296)) (node (lf 55528088969221) (lf 5436448837) (lf 2056403) (lf 55528088969221)) (node (lf 15906218149) (lf 50583239802900) (lf 3260675) (lf 15906218149))) (node (node (lf 110512261111943) (lf 16845873339) (lf 15101321423) (lf 3195235)) (node (lf 5838675991) (lf 1630279) (lf 15638012073) (lf 123157382692916)) (node (lf 25841275035655) (lf 6376005711) (lf 140754200363192) (lf 25841275035655)) (node (lf 11879702671) (lf 1108007568553951430) (lf 3293463) (lf 11879702671)))) (node (node (node (lf 2483101701) (lf 3557187603) (lf 68725987057755) (lf 3244337)) (node (lf 3025491222364862709779) (lf 95509714816837451367415836) (lf 15436906723) (lf 85771570872336)) (node (lf 1270064576834265106) (lf 1035941177416278150) (lf 16040911055) (lf 136353804124246)) (node (lf 22542538801160) (lf 123709085573321) (lf 68726725247036) (lf 22542538801160))) (node (node (lf 4764917767) (lf 828761849185206420) (lf 123709890978005) (lf 3293511)) (node (lf 46730922074117) (lf 4161241136) (lf 56631493189671) (lf 136349643374616)) (node (lf 8117414157133615890572) (lf 1044945627757707400) (lf 1007715) (lf 8117414157133615890572)) (node (lf 12483674284) (lf 5839151123) (lf 17249050849) (lf 12483674284))) (node (node (lf 22541666230281) (lf 136351858458792) (lf 8265136760400524181660) (lf 3244381)) (node (lf 99516071190661) (lf 11953940565911115702276) (lf 16712016103) (lf 1753174)) (node (lf 10773348923201055662084) (lf 7315497029) (lf 1728691) (lf 10773348923201055662084)) (node (lf 1433647) (lf 120960574963860) (lf 3350935) (lf 1433647))) (node (node (lf 110511187370117) (lf 4094124085) (lf 53332690051153) (lf 3178861)) (node (lf 118207768879251) (lf 47833655336967) (lf 68726792429645) (lf 116561655005256)) (node (lf 56627600613383) (lf 7449862223) (lf 8255135803) (lf 56627600613383)) (node (lf 16040583343) (lf 1108007568553853078) (lf 3195173) (lf 16040583343)))) (node (node (node (lf 4630814725) (lf 12148170899) (lf 68725718605853) (lf 3326269)) (node (lf 7748434236364146507923) (lf 103915996946589) (lf 55531981545509) (lf 125353990062096)) (node (lf 102265051635858) (lf 40136939708425) (lf 16040911055) (lf 136354475212896)) (node (lf 101716705222823) (lf 123709085556937) (lf 1153060609606910140) (lf 101716705222823))) (node (node (lf 13355786375) (lf 4228276247) (lf 121510733455517) (lf 3244363)) (node (lf 46732801187861) (lf 491568) (lf 60480052314150) (lf 109961632350236)) (node (lf 123705863905425) (lf 745549) (lf 811059) (lf 123705863905425)) (node (lf 7315267629) (lf 14295916691) (lf 17249050873) (lf 7315267629))) (node (node (lf 79790579942186610048679940) (lf 4094124083) (lf 53332690034775) (lf 3162463)) (node (lf 117110136348821) (lf 125908377215173) (lf 128108608430249) (lf 2031736)) (node (lf 125906229469349) (lf 14832771277) (lf 16712130775) (lf 125906229469349)) (node (lf 4228243495) (lf 1761367) (lf 3326217) (lf 4228243495))) (node (node (lf 110512261243017) (lf 68723570860085) (lf 6510313552) (lf 3162479)) (node (lf 1253401) (lf 12027736546106405347334) (lf 16980484325) (lf 126457259802696)) (node (lf 96218610196615) (lf 16040730831) (lf 16980598971) (lf 96218610196615)) (node (lf 3288703017) (lf 6241869907) (lf 3326245) (lf 3288703017))))) (node (node (node (node (lf 155655) (lf 11879702697) (lf 4501428942933745877018) (lf 3162411)) (node (lf 7674638247921714299016) (lf 4094009373) (lf 9445746397716005126304) (lf 3252619)) (node (lf 101715631349911) (lf 127008023060679) (lf 15906480301) (lf 125358553464916)) (node (lf 126455515504774) (lf 53331750412361) (lf 68727732019293) (lf 126455515504774))) (node (node (lf 11074183301) (lf 32988906012708) (lf 53332555702301) (lf 3260741)) (node (lf 29139004465171) (lf 1135011022429847708) (lf 59380406452260) (lf 92369177608216)) (node (lf 51131384569877) (lf 43985364631560) (lf 17248886961) (lf 138553901154406)) (node (lf 8560118009301034123400) (lf 14027399313) (lf 1153058960071049406) (lf 8560118009301034123400))) (node (node (lf 1122313) (lf 3355754518) (lf 139103322218701) (lf 3211601)) (node (lf 99516071190675) (lf 55531042054213) (lf 9076843046387410583718) (lf 126454307012636)) (node (lf 55528357437477) (lf 1794255) (lf 2023635) (lf 55528357437477)) (node (lf 15906250925) (lf 51132995624981) (lf 3195139) (lf 15906250925))) (node (node (lf 110510650499207) (lf 4501284810151336230938) (lf 15101321435) (lf 3318163)) (node (lf 47830433718291) (lf 125908377182341) (lf 128108474212521) (lf 109963242962996)) (node (lf 1026915284316102788) (lf 15906611405) (lf 140754200477928) (lf 1026915284316102788)) (node (lf 4058562945784431820814) (lf 47834259308566) (lf 3293461) (lf 4058562945784431820814)))) (node (node (node (lf 1204359) (lf 1466419) (lf 9224371956933029675162) (lf 3309867)) (node (lf 1543675923) (lf 68723570810925) (lf 6913040483) (lf 3277179)) (node (lf 828746454143238280) (lf 118211393151111) (lf 201218077802574) (lf 123159664394326)) (node (lf 26940786663433) (lf 53331750363153) (lf 68727664902204) (lf 26940786663433))) (node (node (lf 2617319431) (lf 101716973625493) (lf 68725718556701) (lf 3211591)) (node (lf 29139004497941) (lf 12819316910) (lf 1062975421309026468) (lf 123155503644696)) (node (lf 121508719763613) (lf 1044949476249747652) (lf 1153052362329948336) (lf 121508719763613)) (node (lf 163831125229612) (lf 6107603027) (lf 1126035162746568894) (lf 163831125229612))) (node (node (lf 40134925950983) (lf 136901614280857) (lf 121510330736797) (lf 3342673)) (node (lf 86321931657349) (lf 55531042021381) (lf 136904835916005) (lf 1474612)) (node (lf 29140078338053) (lf 6241787981) (lf 2056371) (lf 29140078338053)) (node (lf 12684992653) (lf 46734747664404) (lf 3293443) (lf 12684992653))) (node (node (lf 84122371432581) (lf 12819325083) (lf 14967070935) (lf 3228003)) (node (lf 5838659603) (lf 47834058006599) (lf 136904835670185) (lf 125356405981236)) (node (lf 56628003282983) (lf 7449747535) (lf 2056315) (lf 56628003282983)) (node (lf 16040468655) (lf 999917328870719638) (lf 3244315) (lf 16040468655)))) (node (node (node (lf 4630585349) (lf 483379) (lf 53332555816989) (lf 3178813)) (node (lf 10134659219) (lf 103916399665309) (lf 1876069) (lf 1179664)) (node (lf 102814874558611) (lf 1035945575865442438) (lf 16040911023) (lf 138552827412566)) (node (lf 26391030841352) (lf 14027448521) (lf 141304224653501) (lf 26391030841352))) (node (node (lf 4765048839) (lf 846776247694688404) (lf 139103322218715) (lf 3342663)) (node (lf 46732801155093) (lf 507964) (lf 60480052543558) (lf 138548666662936)) (node (lf 88521223381137) (lf 1044949476249747592) (lf 1007699) (lf 88521223381137)) (node (lf 1417261) (lf 12470404365078758055954) (lf 2105593) (lf 1417261))) (node (node (lf 40133852274697) (lf 136351858458776) (lf 9298167940976811278492) (lf 3277149)) (node (lf 117108257235077) (lf 117111747322053) (lf 15638257865) (lf 1835104)) (node (lf 10773348927599370608644) (lf 5167947789) (lf 1126035161941164210) (lf 10773348927599370608644)) (node (lf 3288719399) (lf 117112082825364) (lf 3178761) (lf 3288719399))) (node (node (lf 110512261111941) (lf 4094124061) (lf 53332622934096) (lf 3195245)) (node (lf 118207768879239) (lf 56630687948871) (lf 68726792429613) (lf 117661166649416)) (node (lf 6912598055) (lf 6375989263) (lf 1702428837122097210) (lf 6912598055)) (node (lf 1450033) (lf 9076798001593970114710) (lf 3227941) (lf 1450033)))) (node (node (node (lf 10000343173) (lf 12550824083) (lf 53332555767885) (lf 3350935)) (node (lf 1220629) (lf 139100905971885) (lf 59930162274341) (lf 126453501706256)) (node (lf 119859250946194) (lf 44535120453641) (lf 16040911023) (lf 138553498501216)) (node (lf 101716168319113) (lf 14027432137) (lf 1153060609606779068) (lf 101716168319113))) (node (node (lf 10134610055) (lf 3422871575) (lf 139103053766813) (lf 3260747)) (node (lf 46732801122309) (lf 1613893) (lf 128108608413863) (lf 116558702215196)) (node (lf 88521156264080) (lf 745551) (lf 679987) (lf 88521156264080)) (node (lf 4094009381) (lf 14698602707) (lf 17249050849) (lf 4094009381))) (node (node (lf 79791760533807327459983364) (lf 8254890043) (lf 53332690001999) (lf 3211615)) (node (lf 117110136283269) (lf 117111478853765) (lf 16712016101) (lf 2064508)) (node (lf 125905424130181) (lf 15906513101) (lf 2023655) (lf 125905424130181)) (node (lf 3154436111) (lf 52232641470535) (lf 3178773) (lf 3154436111))) (node (node (lf 95118293082253) (lf 68723570860061) (lf 123709890896033) (lf 3211631)) (node (lf 1677901844) (lf 12027736550504854511622) (lf 15906676941) (lf 136352864600136)) (node (lf 127005338443943) (lf 14966972615) (lf 2056411) (lf 127005338443943)) (node (lf 26941055115281) (lf 8255152219) (lf 3211559) (lf 26941055115281))))) (node (node (node (node (lf 141838207991812) (lf 11879686313) (lf 14967087323) (lf 3195179)) (node (lf 7674638256168252850312) (lf 8389107757) (lf 1153045214564843680) (lf 3187075)) (node (lf 6789122479188201341064) (lf 118210990497927) (lf 139104127590605) (lf 126458065109076)) (node (lf 1384489) (lf 53331750412305) (lf 68727731888189) (lf 1384489))) (node (node (lf 13221666949) (lf 32988906012692) (lf 68725987057693) (lf 3293509)) (node (lf 46731190509587) (lf 1564735) (lf 1062977070778040516) (lf 109961363914776)) (node (lf 414364153013288972) (lf 43985364615176) (lf 1153052362330144976) (lf 138555109113976)) (node (lf 8560118009301034107016) (lf 15101206673) (lf 1153058960070918334) (lf 8560118009301034107016))) (node (node (lf 13745036271623) (lf 4161060886) (lf 123709890863261) (lf 3244369)) (node (lf 117108257235091) (lf 46734143692805) (lf 9076870068535266164902) (lf 136349911810076)) (node (lf 29139809902597) (lf 14631420108) (lf 2023603) (lf 29139809902597)) (node (lf 12684992677) (lf 51132995510293) (lf 3227907) (lf 12684992677))) (node (node (lf 92919001325703) (lf 12819341499) (lf 123710025162959) (lf 3342687)) (node (lf 1677910023) (lf 954875284611965060) (lf 16712016073) (lf 116560312827956)) (node (lf 1368103) (lf 1695823) (lf 1153058410315186360) (lf 1368103)) (node (lf 11879702695) (lf 51682885550102) (lf 3326229) (lf 11879702695)))) (node (node (node (lf 9798992004) (lf 434227) (lf 1810525) (lf 3326251)) (node (lf 3422724115) (lf 68723570810909) (lf 194620404039779) (lf 3309947)) (node (lf 828750302635262088) (lf 127008023044231) (lf 201218077605934) (lf 125358687682646)) (node (lf 26940786647049) (lf 12396576851988690042896) (lf 68727664771132) (lf 26940786647049))) (node (node (lf 4764803079) (lf 846777897163571364) (lf 105181121531399715726917660) (lf 3227975)) (node (lf 46731190542357) (lf 4228358193) (lf 1062977070777794724) (lf 125354526933016)) (node (lf 6936696433977169445004) (lf 936859236700815496) (lf 1153052362061512880) (lf 6936696433977169445004)) (node (lf 1433773) (lf 5704933395) (lf 17249050873) (lf 1433773))) (node (node (lf 22541666164741) (lf 136901614182553) (lf 139103053717661) (lf 3162451)) (node (lf 99516339658901) (lf 11953868503918762827780) (lf 128108608659657) (lf 1638472)) (node (lf 55528894341157) (lf 7315529805) (lf 1859795) (lf 55528894341157)) (node (lf 15906349229) (lf 50583239688212) (lf 3318163) (lf 15906349229))) (node (node (lf 92918464454789) (lf 16845856923) (lf 14967038159) (lf 3309923)) (node (lf 5838659591) (lf 56630151028807) (lf 9150634525732254580904) (lf 126455917625396)) (node (lf 2751782919) (lf 6375989319) (lf 8389615707) (lf 2751782919)) (node (lf 12819226791) (lf 1108007568553951382) (lf 3326235) (lf 12819226791)))) (node (node (node (lf 2483200005) (lf 417811) (lf 68725718605909) (lf 3277117)) (node (lf 10403094675) (lf 139100906021045) (lf 59930162520133) (lf 117657408552976)) (node (lf 120407060603027) (lf 1646665) (lf 1958095) (lf 125359358771296)) (node (lf 26391030824968) (lf 15101206735) (lf 139104127525053) (lf 26391030824968))) (node (node (lf 10134560903) (lf 846777897163456660) (lf 123709890977949) (lf 3162443)) (node (lf 29139004465157) (lf 4161241136) (lf 60480052543526) (lf 1277980)) (node (lf 123705863938201) (lf 1044949476249731208) (lf 1007667) (lf 123705863938201)) (node (lf 3288703013) (lf 14430150867) (lf 17249018081) (lf 3288703013))) (node (node (lf 40134926016521) (lf 136351858360472) (lf 9298154428528259072156) (lf 3293533)) (node (lf 117110136316053) (lf 125907840344261) (lf 15638257833) (lf 1867876)) (node (lf 99517413531813) (lf 7315628109) (lf 2040055) (lf 99517413531813)) (node (lf 4228259887) (lf 990909030104334484) (lf 3211529) (lf 4228259887))) (node (node (lf 92919001391241) (lf 8389107771) (lf 6510329948) (lf 3309933)) (node (lf 83573018345606) (lf 56630687883271) (lf 1639370194458083372) (lf 123158724870216)) (node (lf 6912532487) (lf 14027448519) (lf 2072827) (lf 6912532487)) (node (lf 3288719401) (lf 1794139) (lf 3260709) (lf 3288719401)))) (node (node (node (lf 11074084997) (lf 1482805) (lf 68725987057749) (lf 3178821)) (node (lf 15944596496403) (lf 139100905971869) (lf 59380406698052) (lf 136349106503696)) (node (lf 1286173) (lf 44535120437257) (lf 16040960209) (lf 126459138850916)) (node (lf 8560118009301034123428) (lf 15101206733) (lf 1153060608667254972) (lf 8560118009301034123428))) (node (node (lf 11208417415) (lf 4228177943) (lf 123709890928845) (lf 3293515)) (node (lf 83417800140907063963435012) (lf 46734412161093) (lf 9076870068535266394310) (lf 117658213859356)) (node (lf 123156108116112) (lf 181425459019852) (lf 67076786634802) (lf 123156108116112)) (node (lf 7315234853) (lf 14430134419) (lf 17249018081) (lf 7315234853))) (node (node (lf 79791760605864921497911300) (lf 4228341811) (lf 1576312652513886286) (lf 3244383)) (node (lf 6641530511650192507012) (lf 125907571875973) (lf 15638241481) (lf 98967321215016)) (node (lf 125906229502117) (lf 14832738501) (lf 2023639) (lf 125906229502117)) (node (lf 7449468967) (lf 52232641372183) (lf 3195157) (lf 7449468967))) (node (node (lf 112710479126669) (lf 4094074925) (lf 1153045214564942032) (lf 3244399)) (node (lf 13745371906056) (lf 118211393167559) (lf 15906676909) (lf 138551887888456)) (node (lf 127004935774343) (lf 16040714439) (lf 2056379) (lf 127004935774343)) (node (lf 3288702993) (lf 6376087635) (lf 3227943) (lf 3288702993))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf82394c2f107c1 0x3f2395c2f508ba 0xeac1f1472d816a 0x162c29a83c88e5f) (w 0x1cce26d83308e63 0x83c39ac0b5044d 0x157c23783ea8e6f 0x12e429d82448e73)) (q (w 0x1cf617883e68e77 0x1cfe024804f000d 0x168a3a0c0eb01f9 0xba23a1c5450a96) (w 0xf441e984fb004e 0x1d161dc85790b32 0xf4a3a3c53d07c5 0x1d2e2cc87498a96))) (q (q (w 0x16623a6c20f0485 0xeac1e5474f8aee 0x1d4e2af83ee8ea3 0x67611a819d0461) (w 0xfb61f6854507e5 0xf521f9c46705fe 0x6123aac0dd05ba 0x1a04300475783de)) (q (w 0x1d662d7874e8c03 0x1d6e37884fb0dd9 0xf4a3aec48d0969 0x13b42b5475f81ae) (w 0x1d861d583e089db 0x18e23b1c4fb0e9d 0xe8c23f47658d16 0x1da62bb859c8ecf)))) (q (q (q (w 0x129a3b5c5390945 0xc141f8476d89ca 0x1dc616a83d08edf 0xfb23b9c5770b35) (w 0x16cc3b44775860e 0x1de6273856a8eef 0x1dee35c80d70d79 0x7760f081dd0481)) (q (w 0x12220f0c2d507b1 0x83c114477d8746 0x1e0627d859e8eff 0x18fa2e7c5cf0bd5) (w 0x6b419f860d0cca 0x1e0e28c81b28bd7 0x3a3c2c55b0ad1 0x174c3074787860e))) (q (q (w 0xedc1e9460f835a 0x1e2e29d84a28f13 0x1b9a3c6c29f0b39 0x1dee3bd80cf01a2) (w 0x11443c7c5010b3d 0x113406483d88f23 0x4dc36a479385aa 0x1dd623187748f2b)) (q (w 0x11fa3cbc5790819 0x14f41e64799888a 0x183630681ac8f37 0x1e323cec5570ad1) (w 0xd7c1a3479f8892 0xf0408b840c8f43 0xc2c18086f4822f 0x1e9610782268f47))))) (q (q (q (q (w 0x782204c4090aa9 0x1e408447a7889a 0xe0c02283368f53 0x1aa412686e68f57) (w 0x1eb616d84aa8dcf 0xcda2c0c5810aa9 0x163a3d7c2d5073a 0x14f411347b18a6e)) (q (w 0x1ed615382408f67 0x15643dbc5b50ac9 0xa0c2c744bd897a 0xcfc3b2867c8f73) (w 0x1ef60a081908f77 0x168a3dfc2890575 0x1a142e347c18aee 0x1f1600386090f87))) (q (q (w 0x6423e3c29d0365 0xa5c3e347c98292 0x1c3e1863a8f8f 0x13c42c647c3867e) (w 0x1f3600d81928f97 0x18ea3e7c20f0449 0x14ec12047d18d0a 0x1f5610782408fa7)) (q (w 0xa6614c82a10365 0x1742150c1490945 0x14e424f45d18ba6 0x13c42c545d38792) (w 0x1f662bc85548faf 0x1f6e21080bb0795 0x1cda3eec5590ac9 0xa0c11347df8506)))) (q (q (q (w 0x1f8e20f84768fc3 0x149a3f2c20f0fc1 0x14240e2c52f038a 0x15fc0d947e78a4e) (w 0x1fae14182ba8fd3 0xf223f6c0e10201 0x171c00347ef858a 0xb141e747f18b92)) (q (w 0x1fd602c81028fe7 0x91a3fbc0590645 0xef42c047f981c2 0x1b9416286ec8ff7) (w 0x1ffe1a9858a8ffb 0x652400c1f50571 0x2d43bf480380b2 0x1f163e281ac900b))) (q (q (w 0x89a403c38d08f5 0x1ee414180b50a6e 0x18240d647b9883e 0xf2c29a858a8c13) (w 0x202e299849e9013 0x6ca31dc63b067d 0x163a406c29b052a 0x20461e4880f8a6a)) (q (w 0x40a409c1b10559 0x13ec2544815808a 0x20660e38230902f 0x1cfa40dc0b50451) (w 0xf222e3c5c90b8e 0x170400345c9883a 0x2d408145c18b86 0x1cfe07583e48b87)))))) (q (q (q (q (q (w 0x11da40ec42108ed 0xa2415a481f88b2 0x208e15e83c89043 0x1692412c0e70201) (w 0x3ac36948278aee 0x20ae13882ba9053 0x912416c3ab07c9 0x14f4122482f841e)) (q (w 0xb94255483187ca 0x20d6141858c9067 0x1f2a41bc0b10205 0x1ec411347cb8506) (w 0x1f8605687e09073 0x402418c0eb1061 0xb941ec483b80b2 0x20fe0568102907b))) (q (q (w 0x210636780590d95 0xa3c421c0bb044d 0x211e1418224908b 0x1972424c3b707dd) (w 0x1d96230833f0eca 0xaea425c07b021d 0x14d41f0484d8402 0x21460a0822a909f)) (q (w 0xf52429c2bd07b1 0x14ec2504855876e 0x10b43a848578452 0x14bc1ae852890b3) (w 0xf9429c84b490b7 0x217e21683ca90bb 0xfaa28ec51d0365 0x118c1f5486188ce)))) (q (q (q (w 0x1a2c3104863877a 0x12e2432c6450c43 0xe6c24448678a72 0x21ae278859a90d3) (w 0xc5c1d587fd0799 0xe5c233848690db 0x21c643383e490df 0xf92439c4fb0b35)) (q (w 0x35c1ea487585e2 0x21e62a8823290ef 0x1a43dc3b710ed 0xeac43a45d18ba2) (w 0x21fe17884ba90fb 0x8ca440c48d096d 0x11a43a948199032 0x2c00480f89107))) (q (q (w 0x221e24684b8910b 0x135419a488985e2 0x11041e9488b8746 0x223e05d885e911b) (w 0x2132448c3091115 0x14643f448938512 0x1aea44ac5ab0b4e 0x188a44bc6ff0512)) (q (w 0x1f46168833f0fa2 0x22662cc85490959 0x16a62d485410b55 0x16ae37f82c50e45) (w 0x11da44dc55b0ac9 0x1734003489d884e 0x17162e280068b9b 0x6b2003c5cb000d))))) (q (q (q (q (w 0x181c0d645cb8c0a 0x6b630581ac8c0b 0xcfa303c637067d 0x18f419f460b8c72) (w 0x18e631f833e8c6f 0xed219fc641067d 0x19b424743b58c9e 0x18fe338848e8c7b)) (q (w 0x123a320c66b091d 0x19a4247464f8cde 0x19a63468574891f 0x15d2335c6910ae9) (w 0x1a3c2ba466d8d12 0x18ae343862a8aeb 0x19ea32dc6870cb5 0x1a1c2e5466f8d0e))) (q (q (w 0x181e34386068b97 0x123a1dac6870769 0x1a2c2ef448f8d0e 0x17ce34585f28bbf) (w 0x1712338c68b0ce9 0x1a2c30245c58d16 0x182e345860a8c0b 0x19b2320c68b0c81)) (q (w 0x1a142ec466d8d16 0x178634285e08bb3 0x17fa2fac6850be9 0x1a1431145ff8d0a) (w 0x18be342862e8c47 0x17da31ec6850c79 0x1a0431245f78d02 0x18c634086308c4b)))) (q (q (q (w 0x1a324c6810c91 0x1a040d640078d02 0x18de3408636835b 0x189a2f2c6650bc9) (w 0x199431946278cca 0x192e332864a8c67 0x198a32bc6650cad 0x19942e646638cca)) (q (w 0x18e633286388b9b 0x17ba2fdc61d0bf5 0x18742ed45ef8c3a 0x179e30e85e68bb7) (w 0x1d1230dc61d0c35 0x52442b461d8686 0x19d628b83468ccb 0x13c4256467b8e86))) (q (q (w 0xf54207854f0b26 0x524252468187b2 0x5243c582248d0b 0x1a2623583468d0f) (w 0x1d2c1dc85010cf6 0x3a33dc44107a6 0xa0c364468b85ba 0x8443e2468d8502)) (q (w 0xb6c19b468f8426 0x1d161d1869189be 0x8cc40c801f02c9 0x13f41cf85268e97) (w 0x1a2623286888f17 0x15fc40c82a50461 0xa0415d48578a9a 0xe8c2758334913f))))))) (q (q (q (q (q (q (w 0x6ec1a985ea9143 0xab2451c4a10946 0x1f042d382ad83e6 0xe5c23f48a58aee) (w 0x3a454c46b114f 0x22b63af88ab8776 0x8ba457c40f08ed 0xeb43e148b1804a)) (q (w 0x2bc08148b3875e 0x8dc0a084a2916b 0xf3c1e4809d0a72 0x1e6e3cd8226916f) (w 0x1fc245cc5770b4d 0x5c444048bb81c6 0x40411f8194917b 0x230610a87c4917f))) (q (q (w 0x230e0c982410296 0x2cc05180e70ba1 0x3f2462c1030202 0x1742463c0e30146) (w 0x231c462804f0092 0x232e10b82429193 0x10441e448cd81c6 0x23462af88b8919f)) (q (w 0x90a469c46d068d 0x15ec2ce48d58a7a 0xa4c0d6861691af 0x236e00385e291b3) (w 0xb3a1b1c3630105 0x237624f84a10296 0x237e071809f01f9 0xaac45f85c70c11)))) (q (q (q (w 0xaec14282b90552 0x70446c45c791be 0x237e0b884b891b3 0x36c1e948e1891a) (w 0x239617f873891c7 0x1732473c44b0ee1 0xb1419348e9813e 0x5bc12248eb80b2)) (q (w 0x22ee07388ba91db 0xf4a477c41f08f5 0x15bc3b248f1813a 0x13c16748f38b1e) (w 0x14fa47ac197094a 0x15c42c748f7842a 0x16b247dc27d11f3 0xc42e048fd8abe))) (q (q (w 0x28c24e81010326 0xf2c1e480530166 0x181c32583ad071e 0xdac27c86730cee) (w 0x23fe23d8477069e 0x1932480c09d0205 0x8041c7464d9192 0x95c11b464d8c9a)) (q (w 0x40401881929193 0x19cc27c49038092 0x6ec1a789058c0e 0x23fc1d687ee920f) (w 0x11dc1b581bb120e 0xb2c32648ff88f6 0xb1423d847706d6 0x64a326c8ff0ba6))))) (q (q (q (q (w 0x6ec48248ff809e 0x242e00c84a49213 0x902321c6070c85 0x127c252853b0312) (w 0x158418283ea921b 0x24460dd84f8921f 0x6416785d10c51 0x245642486d09227)) (q (w 0x91248bc5b10f81 0x40a48cc101031a 0x13c252891b8032 0x38c07385c50296) (w 0x244446e853b1232 0xe3c32286210ce2 0x24762d888d091bb 0xd3c2d382a71219))) (q (q (w 0x16c42bb855f0696 0xb242e0490d91ba 0x143c45e82fd0fee 0x19cc315866f03ee) (w 0x2341b581bb09f2 0x16408080e70206 0x183413a80c28cdf 0xad400385cd0bc6)) (q (w 0x64c252823f0592 0xaa4306491f811a 0x52c46189218b9a 0x7dc0fd891f0312) (w 0x40404680e70cde 0x243402c83890206 0x1164326821f0402 0x19be23d847706d6)))) (q (q (q (w 0x634461c53b0971 0xc1408089190e4a 0x21241f580e105d6 0x9d4132490d876e) (w 0x183406182a9042a 0xb2400385cd0bc6 0xbac20184010fee 0x38407383f50eca)) (q (w 0xe240818101011a 0x7ec48686ff00b2 0x1c2c1db855f03ee 0x11dc22c836b0cde) (w 0x99610f864d08f6 0x100e0eb81d5048d 0x13d4326c1b90b25 0x13cc16585d28cdf))) (q (q (w 0xb14325838e921b 0xeb413b83c90c1a 0x23ce1b5876511e6 0x11ea47cc27711f1) (w 0x243433781f711e6 0x22f417e48f38402 0xb2600082c90fee 0x13cc1a5880b0b15)) (q (w 0xa2416480c2923f 0x17ac046856f0b1e 0x143c02c81030202 0x18cc3258683071e) (w 0xdac306860f0bca 0xb2647c847b123e 0xb22432c865071d 0xb26337821f03ee)))))) (q (q (q (q (q (w 0xb2246dc8db0185 0x99613288f30402 0x11da164c1411191 0xcc25c426584ca) (w 0x7640ea888091e7 0x13c05981029247 0x249e24684a0924b 0xf2c1e782cb1165)) (q (w 0x24ae1b984b49253 0x164167492d86de 0x174446d86290206 0x246e027891a925f) (w 0x40c080808d0ba1 0x23ca498c18f0296 0x1fc430948f38062 0x24ce1a582ce8c27))) (q (q (w 0x127a49ac5110a5d 0x52c4854937891a 0x170449888fe9217 0xe3a47fc6730cf2) (w 0x1292498c33d0676 0x10c249cc35106ae 0x195449dc0a3013e 0x24f631d86370fe2)) (q (w 0x30a49fc60f0cf1 0x244a4a0c411082a 0xfe43b24913878e 0x25161ab849e9287) (w 0x27c31186530861 0x251e1e38913059e 0x85c02c89130945 0x246408080fd0a76)))) (q (q (q (w 0x12fa489c9391206 0x246628884d5060a 0x182a4a4c48d11e5 0xe3c32285df1282) (w 0x252e1db83d69283 0x12924a1c9391285 0x188433882cf1222 0x25041c780a30c8a)) (q (w 0x3f449c894308f2 0x19c6080804f00b2 0x19dc47f86571275 0xcf44a384a51222) (w 0x164027818d0ce2 0x24e4481810101fa 0x23fe13882b48ce3 0xad449dc2a90c11))) (q (q (w 0x2743f8823704e2 0x40408180e301ce 0x7dc0a0818f0296 0xf1c08140e783f6) (w 0x90413a818d125e 0x14ec30682a9056a 0x19e448884a50942 0x7ec0fb85d10b9a)) (q (w 0x1fdc46e49419272 0xcf41fc82fd08f2 0x19dc31586570862 0x5c405589110ce6) (w 0x246c0c98103094a 0x38c4a0804f124a 0x39c48189390ce2 0x61c10f80fb04ae))))) (q (q (q (q (w 0x1662073c20104ca 0x13d4252467189e2 0x25061db88e291bb 0x12662c284990a7d) (w 0x12622c2c80b0b19 0x9dc15a858504be 0x107c21182cf0b96 0xc941c2860684bf)) (q (w 0xcc1da862504be 0x30c46d85dd0bc6 0x7dc0808103011a 0x87c0db818f0296) (w 0x107c21384130846 0x97e04688da831f 0x9021dac029001d 0x18340c6853b0552))) (q (q (w 0x24bc2e681030946 0x38c0fd81f704be 0x8fc2c482b4831b 0x13c48d8193094a) (w 0x87c4818913031a 0x63c20f84270846 0x2092073c26501ce 0x39c36b418d8092)) (q (w 0x63e00b819281cf 0x16b2132c1bb0c99 0x13c0cb464d8a22 0x24c423c404f8296) (w 0x118423c480b87f2 0x202c2188339069a 0x186432d86490cae 0x195e14986150c2e)))) (q (q (q (w 0x85c071818b0489 0x183430f85cd11ea 0xa1c02c804f0b96 0x251a481c4230b12) (w 0x188407e86451016 0x129449c88f5047e 0x13c0a281c10322 0x171c32b4621831a)) (q (w 0x16402989030c42 0x87c0c688bf0556 0x188615d82b904b2 0x195e2bb85b10b39) (w 0x129411f83c701f9 0xa4c0a281c10322 0x231c0c680070c2e 0x13c310841f0842))) (q (q (w 0x87c15d82b904b2 0x274164462181ce 0xf5a164c103032e 0xae21ebc3b701b6) (w 0x22fe02c880b917e 0xb260c380fb0591 0xe3c05187f10c8d 0x191e02480531252)) (q (w 0x231e1a5834f0ba5 0x2494323882b0591 0x11ec23b836b118e 0xf2401888b28c8f) (w 0x231c1c28101032a 0xb1408180b3064e 0x12742c9482b80b2 0x240e2af891491eb)))))))) (q (q (q (q (q (q (q (w 0x38407e809d1191 0x76c0c881411206 0x23e413882870c0a 0x61c07d82bb0572) (w 0x1914073847708b2 0x11dc1b5891f071e 0x164029862108f6 0x2192322c0e71016)) (q (w 0x2362405c9330696 0x9640c884a503b6 0x1924498846090cb 0xa4c30a86170cb6) (w 0x9641b58865028a 0xb24029880b0b8e 0x87c15d82b904e2 0x11ec23b836b009e))) (q (q (w 0x22fc322862101ce 0x113c35b404f81ce 0xf541af84548593 0x171e28b87c088c3) (w 0x1884073882b0c8d 0x23941a3404f809e 0x39e1db843b089a 0x1cc2027c04f0dad)) (q (w 0x13da30ac34b069e 0x1f1230bc6390cee 0x15bc2c74621850e 0x135428884c08c8b) (w 0x7dc0fd860c8c8f 0x196e14f86568c93 0x11e2027c04f0da5 0xaac15c4731870a)))) (q (q (q (w 0x9dc15482b49017 0x21962a485ac9057 0xd1c1ce82d5065d 0xfac1f8846d006e) (w 0xc1c1db855f11ca 0x23261db83f4917f 0x101246cc2750569 0xeb41e441218242)) (q (w 0x240e24684a2880b 0x123445e83710971 0xedc487437182e2 0xe541ce8346921f) (w 0xf541af82e89227 0x2c06582e987a6 0x15ee2bd859a922b 0xfac020891501ed))) (q (q (w 0x246e2ad83b707de 0x226a48fc36b08ed 0x61c420489b8b6a 0x23760a288dc9083) (w 0xf52497c16b0329 0x246a3d0c3d30f42 0x1524260491b81f6 0x134c2da85110b46)) (q (w 0x168c2a484be9263 0x134c4988511097a 0x7dc40549318b6a 0x24ce45d81009017) (w 0x1b4217ec2fd0fed 0x220248dc04f1236 0x237430649398a16 0x40c05180b30b9a))))) (q (q (q (q (w 0x24e439248dd858a 0x156c49888d10b52 0xaa415388dd0b6a 0xeb446748dd8556) (w 0x233e0c688dc875b 0x182446ec2150481 0xb14481814b1266 0x156c49886d89273)) (q (w 0xae40fd89391263 0x51449c49439016 0x65249cc2c51206 0x11ea49cc93903ee) (w 0x250a4a3c41d0712 0x5c449848cf919e 0x13c36b86cf119e 0x1e82467c8411236))) (q (q (w 0xedc236846f1202 0x240646788410da2 0x231417ec63505f9 0xbf248dc2c5031a) (w 0x182217ec8c5058a 0xaa449c49319266 0x240c0a581451262 0x11e440583851236)) (q (w 0x246e22c86cf058a 0x5c423c838505f9 0x246c22c86cf02de 0xa7c3c842fd8dae) (w 0xbf4480491b8b76 0x1dca17ec841119e 0x103c2e948418b5e 0x15dc420859d09e2)))) (q (q (q (w 0x21061bf85ac8ba7 0xfd2467c38b08f5 0x2042480c0e105d6 0x3a45bc8b704e2) (w 0xbfc1a3493181ba 0x24e62da804e9267 0x162a4a1c3b70ea9 0x32c498494d8ade)) (q (w 0x1941d283349263 0xcd4010832c80cb 0x254606583d4929f 0xcba458c8b10461) (w 0x9c44354953806e 0x2556273856490d7 0x13c2ad82fd1272 0xbf628b87e6809f))) (q (q (w 0x1f9e280844b0e9d 0x8c2027c04f0da5 0x1eda49cc0db101a 0xdbc23c47b78aae) (w 0xaea4abc3850642 0x19be3378959850e 0xae24adc4030571 0x24aa4aec2ab1246)) (q (w 0x13cc24f492b85de 0x1234495495f8582 0x258e177832092c3 0x19da496c92d08f1) (w 0x259627b82d10c4e 0x90248fc91f08f5 0x9124b3c2ab02ea 0x173445d896982ee)))))) (q (q (q (q (q (w 0xbe24b5c60d0c12 0x12d217cc4b502ee 0x24b41b6c36d06d2 0x25b6106853e925b) (w 0x8ca4b7c67d0a1d 0xb1445b49718282 0x25ce288852a916f 0x164a0ffc1ff0575)) (q (w 0x11b41f5497589e2 0x24662af891892ef 0x25e616680b3079d 0x14cc2d6850b096d) (w 0x13024bdc58f0ada 0x12f62ab84bf097a 0x11e24bec37f0625 0x16dc3ce438d871a))) (q (q (w 0x13ec2de85988f3b 0x260627d859892ff 0x15aa4c1c4f1093d 0x1a4007456b8b6a) (w 0x42c01b810e930b 0x262643c84aa930f 0x262e2e0861f05a1 0x12a2433c8670e51)) (q (w 0x159a0afc4ff02be 0x134c2b344ff8ab2 0x263e24884a8931b 0x26461c285e7067d) (w 0x264e2da84dd0acd 0x24124cac3b707e1 0xedc1e84997837e 0x266e16284a29333)))) (q (q (q (w 0xb6c1e8499d891a 0xa1c13282ba933f 0x23340ba88c09343 0x121a460c2470486) (w 0xffc1e549a38746 0x2d41e643ff87f2 0xf4401383d2934b 0x26a610082b8934f)) (q (w 0x8dc118821b0769 0x26b605680fc9357 0xf624d7c5190b51 0x16624d8c0d905ba) (w 0xe9c24249b38b62 0x146c18084be936b 0x56c11b49b78aba 0x14442d149b98492))) (q (q (w 0xa0c15a49bb8aba 0x26fe12e88f6937b 0x16a24e0c0450645 0x271628b89c388d6) (w 0x58a4e3c56107e1 0x1ec08641cb8396 0x1dbe2b0876e9393 0xfba4e5c2db07a9)) (q (w 0x2d43a049cd8ab6 0x274627387b6939f 0x83c421c2811085 0xf4c1af83d493a7) (w 0x118623083d293ab 0x12d24ebc30b0e71 0x9b42d349d98a16 0x134c2b2426f84de))))) (q (q (q (q (w 0x13343ee45598ab2 0x1f7621f83d8899b 0x16dc4edc5570ac9 0xfac02083ee93bb) (w 0x27862ad83b713bf 0x89a4f1c03f07e1 0xedc47349e5813a 0x279e1ca833691cf)) (q (w 0x27a62a0854b13bd 0xf624f5c1290b39 0xd1a4f6c0d705b6 0x11fa3bac3f30eea) (w 0xeec1e949ef88d2 0x15ee27d857a93e3 0x272a4f9c1e90a59 0x118c3cb49f58776))) (q (q (w 0x11942be840c93ef 0xde41bd85a893f3 0x158418284c686f3 0x27f61de89de93f7) (w 0x1dba4ffc2830b25 0x1ec3a5476f877e 0xe8403f80888e97 0x15dc14f887280ff)) (q (w 0x40c3d5847a8113 0x137c16d832c8743 0x12ba17fc2ff072a 0x61c27747ab8282) (w 0x2806180833489df 0x26f2501c2a70569 0x145c2974a05854e 0x282618983ea940f)))) (q (q (q (w 0xf221bcc3790a59 0x35c3c44a0b883e 0x283e16d8998941b 0x129a508c3bd07dd) (w 0x72c2534a138a9e 0xcda0e5c54f0956 0x31c4fa4a158746 0x15dc27d89b2942f)) (q (w 0x28660ef850e9367 0x19c250dc5af0ad1 0x159a338c49f081e 0x35c1194a1d8b6a) (w 0x288609282b4943f 0x432511c2a71001 0x11ac2e3474b8e96 0xd041cb82fc8b8f))) (q (q (w 0x1d1c12242fd8b72 0xaa404687c4944b 0x289e1208967048a 0xc42514c55d097d) (w 0x130e26084c30ac2 0x1444263c55d098d 0x71c01481629457 0x16642a484a9094e)) (q (w 0x58e2dd84fb0f02 0x28b605480bd0ba1 0x27da517c41f1021 0xd1a4fbc435077a) (w 0x90a1cdc3930736 0x6ca3a3c0eb0e8e 0x16742cc81cf04ce 0x1a3e34782269463))))))) (q (q (q (q (q (q (w 0x25de2af83bd12ed 0x1dc2519c3c70f49 0x23b40a94771887e 0x18242e685f501de) (w 0x6fc2c94a358c1a 0x28e61468225146f 0x3bc122803507c9 0x14e02981029477)) (q (w 0x1cba51ec5010ee5 0x61c12b4a3f81d6 0x290e1db89ca9483 0x209e288855d104d) (w 0x1e12522c38308f1 0x13a450e4a47849a 0x29261b082e6943b 0x292e2ab85b70acd))) (q (q (w 0x1d422b4c24d0ad1 0x13dc2c64a4d883e 0x294618c8474949f 0x12f23ddc7bb0a1d) (w 0x27442944bd8a22 0x294e03d810890a7 0x263252ac34d0861 0x134c25e498d8b6a)) (q (w 0x1dbe079876e897b 0x167a173c02905cd 0xe7c2984a578a06 0xe9c2434a598a02) (w 0xedc4464a5b8276 0x27361db89cc911b 0x286a413c5b1104d 0x15744c64a1b8aae)))) (q (q (q (w 0x22a62dc88a8931b 0x1872044c5b10111 0x15dc42b461d8872 0x2436214890c90af) (w 0x193233dc5b90cf5 0x16bc2e9464d8aba 0x264e2ab89928ba7 0x231a48ac3bb1229)) (q (w 0x13740b148c7869a 0x1856214861482c7 0xcfa52ec1490efd 0xa8252fc411083a) (w 0x2ac47442a1891a 0x36c3a4878c8157 0x23cc3e24749889e 0x8940eb8259011a))) (q (q (w 0x1f5412281910452 0x892474c171041e 0x83c47481910372 0x248c0c848e982e2) (w 0x23a4008822894c3 0x12340b88193041e 0x19fc28748e98292 0x29960a8822894c7)) (q (w 0x1f02533c3ab0fdd 0x16e44da4a698b66 0x29ae0b88244936b 0x29b62bc843d0f19) (w 0x297a537c35f05cd 0x1fbc538c3cd145a 0xecc07283e494e7 0x80a53bc2f114eb))))) (q (q (q (q (w 0x96c1204a798c26 0x1f4c25b425b84b2 0x7660ec81d70fa7 0x123425ac2f10969) (w 0x29f607580fe94f7 0xa76281829d0b3d 0x10d453fc445068d 0x73c51888949503)) (q (w 0xd1c23287c10a32 0x2a043bb85990a02 0x296a541c5770b8e 0x197422f4a5b88d2) (w 0xf4a543c60b150b 0x105c1e44a899262 0x2a2e2e8898b067e 0x2a3607682170489))) (q (q (w 0xf242c780190c41 0x177405f46218796 0xdac1924a8f8b82 0x5523b0c2ed0ec2) (w 0x17c40aa4a91836e 0x28960758a249527 0x152c2a284590b4d 0x157428e84c8952b)) (q (w 0x127c0df84f88a3b 0x2a3a54bc5390946 0x2a6607580ed01de 0x2a6e2af846907e9) (w 0x2a761cf84470909 0x163a54fc0b50cc9 0xc40784aa1850e 0xfb2551c2430482)))) (q (q (q (w 0xbea552c0370076 0x84439a4aa78c6a 0x11e41a684768e6b 0x7d41c185309553) (w 0x2ab61c285ea9557 0x2abe2e6860302f1 0x89231bc6370ca9 0x17042ea4ab18292)) (q (w 0x54c2e685f88bab 0x14041ce85269567 0x2ade1b487c2956b 0xad415d82a90c91) (w 0x91429d84b69573 0x2af60a482289577 0x89411380171565 0xbcc516863e957f))) (q (q (w 0x6dc3474ac185e2 0x40c11580e90026 0x53c1124ac381fa 0x2b1e0468a8e958b) (w 0x2b2622e845b0c75 0x2e405382bf0f85 0xbb41d588590792 0x3541ec485985e6)) (q (w 0x3ac1214acb85ba 0x2743bf4acd841e 0x2b4626584c0959f 0x2b4e31d862f05f5) (w 0x289256ac1710fa9 0x5c40ca4ad782e2 0x2a9e2e88aa695b3 0x2b6e122853d0e7d)))))) (q (q (q (q (q (w 0x12fc0b382eb1061 0x3b41f14add8982 0x9c04b800e95bf 0x3ac46a873e812f) (w 0x2b8611183ce91ab 0x91a571c2ab0bd5 0x1282572c88707be 0x183a573c1bd0382)) (q (w 0x219a574c27304fe 0x175402e486785e2 0xbdc07788708bab 0x288e51185a490e3) (w 0x162a575c17110cd 0x902576c56f082e 0x2b5a461c1711186 0x278a56bc17115ca))) (q (q (w 0x183c34149e38086 0x2bc6021831295df 0xaea579c1410449 0x35c1184af58446) (w 0x2be614187ce95ef 0x2bee39485390969 0xf32470c2f111c1 0x2844b54afd858a)) (q (w 0x22ec3044aff8162 0x2c0e07180fc9603 0x892582c41f116d 0x8fc15a42118422) (w 0x2d4162879a960f 0x2c2620b84048f37 0x192415d4b0b858a 0xe463218390961b)))) (q (q (q (w 0x190e0a582cd0945 0x2c3e0b982f7110d 0xe24160894508f5 0x14402586128583) (w 0x5bc3f846138406 0xfe42c54b118c12 0x3a42e84b138ade 0x9ec2c640e581ca)) (q (w 0xa9c2d44b158ae2 0xbc0168ada962f 0x9840884adb81d6 0x5e430285fc8223) (w 0x2c6e4a4882c9633 0x2a3206cc0d91079 0x116c2f5483d82e2 0x233e21188ce963b))) (q (q (w 0x1f5258fc0ef0fe1 0x21c2590c2b30312 0x78c25b4b2382ee 0x1c2f44b2583b6) (w 0xb143b54aa39546 0x14f43ed476b8fde 0x59c3ea47db9086 0xd40ca4b27854e)) (q (w 0x2cae17d802f1653 0xf84596c033158d 0x20b2597c3ab0e5e 0x18bc05f8b2b011a) (w 0x2cc619f863b0bce 0x2cce008814b032d 0xf2259ac5b31171 0xfe42024b379316))))) (q (q (q (q (w 0x1016314833f05a2 0xbdc0ca802b1059 0xff429f417382e6 0x2c6e17b8b1a9673) (w 0x3941ff8659085d 0xf341a883e507c2 0x10ba59dc3ab0796 0x1245944b3d867a)) (q (w 0x2ca607285d107ca 0x40259fc2930561 0x2d0e0748b418092 0x24f2322c4170c89) (w 0x1fbc17988c707f2 0xdbc05983ab11d6 0xda4208863a968b 0x11e41f08aa908ee))) (q (q (w 0x2c2c17d4b478756 0x2d262e88635067e 0x2d2e0b88a8d0f85 0xb141668adb15a6) (w 0xf3453e83ff06a2 0xeac39f836f0796 0x298a5a6c0eb0e5e 0x2b5c45e87f10556)) (q (w 0x231c5a44a63961e 0xdbc55388eb168a 0x298c0c680a30166 0xdbc5a680b30146) (w 0x3ac39783ab0e7e 0x230615588c0918f 0x181a463c8c70d95 0x10bc59d865106de)))) (q (q (q (w 0xf2c1e6835107fe 0x39452f48eb8756 0xeac1e5845d01fa 0x2b5e01a819294c7) (w 0x126074804907ca 0x293a59dc651085d 0x181c2f586730ae2 0x293e3038b3b082e)) (q (w 0x12259dc3530791 0x17ec59485d11522 0x2ca6259853e8093 0x199c1f2836f08bd) (w 0x2cc05180eb0092 0xeac10f88c70e82 0x12452f8a3f07f2 0x231c3a080b30146))) (q (q (w 0x3ac1f2836f043e 0x14fa5a2ca3f0756 0x25c40cb4b498aea 0x14fc10682150c92) (w 0xbc4179863f0b9a 0xcec200840500b2 0x3ec2b1825708be 0x28fc1f2836f013a)) (q (w 0x28c07580490cce 0x87c46387410166 0x2a440c949718756 0x2a9c2fc817115b2) (w 0xd2c1684b4d8b9a 0x25c4080847b00b2 0x28c07580490c52 0x87c46387410166))))))))) (q (q (q (q (q (q (q (q (w 0x231e1d58b450792 0x25c60c98a910329 0x2d1600a831b1315 0xdbc00a831b0fa1) (w 0x40a07fc3e501fe 0xeac1e68a63002a 0x231e46386ca94c7 0x2a161b785c51509)) (q (w 0xf245a7c34b08f5 0x8aa5a8c33f14be 0x2a7e54f81490b12 0x1b325a9c2810455) (w 0xa044754b55816a 0x23ae36681490456 0x23ac07fc0eb01fd 0xf2c1e6835107fe))) (q (q (w 0x2a7c36648eb8756 0x28fc47583ab0796 0xffc07f48eb918e 0xeac1e583cd06a2) (w 0x1b3207fca3f11d6 0x249407f80b5118e 0x172616585c881ff 0x2d02463c36908f1)) (q (w 0x2b2419f87f101ca 0x28c059845b08ba 0xeac2e48a3f14c6 0x17240248b508b93) (w 0xeac53180b30146 0x3fc51f845b08ba 0x12405a8a628093 0x8aa024c0ff147e)))) (q (q (q (w 0x1b2a07fc27f029e 0x51459f45c98092 0x8ec10a86490322 0x186424681710a7e) (w 0xcc07685cd154e 0xff420c841707c2 0xb3439783ab067a 0x16e42414619858a)) (q (w 0xcb426a86d891d7 0xbd4492c6cf0746 0xaf407685d1067e 0xf8401982eb06a2) (w 0xb14166872f0756 0xf341e586d50c32 0x16cc3b146198756 0x2a7e232834694c7))) (q (q (w 0x2cfe29f823d12e1 0xd4401980ed1315 0x17e41fe8b3e9683 0x173419f8b3f8c7e) (w 0xc6c17880ed0ba2 0xd441d58b4105da 0x298c3764b418066 0x28aa531c6eb0de2)) (q (w 0x1bdc38c8b51899e 0x59c0b889250e2e 0xb1c00a801b0326 0xbac15e872f1682) (w 0x642492c3ab07c2 0x9dc5274b4182aa 0x262a527c4170bd6 0x2d1417881710f9a))))) (q (q (q (q (w 0xb1c17687c28f9b 0xf2c49283cc96af 0x2cfa30cc6190756 0xb1c5ab85d10b9a) (w 0x3b43e68b450756 0x17aa163c3510066 0x2b4a492c2f502da 0x5140c84b3f918e)) (q (w 0x97429f4b598c12 0x2d1e3f88b4696b7 0xeac1f0803301da 0x1b0a5aec2cd0e5e) (w 0x15dc2d887630f1a 0x1bfc5a8872496bf 0x64c0b38b5f0e46 0x1f345a2898b0036))) (q (q (w 0xbac1a8840f01da 0x2d16210841f0066 0x1244267875b094d 0x1cae376872b0dde) (w 0x1f4456980030f99 0xb1c5a286e50e56 0xcc1a882bd16ba 0x104439783ab07c2)) (q (w 0xf2c1e68619083e 0x10ac3e142c78756 0x63a30cc0b90832 0x5c0cb418f8022) (w 0xe44193472b8022 0x196c35b439185da 0x16e43be86ce8f87 0x1354515477d826e)))) (q (q (q (w 0x1df438c86f7168b 0x1b7421484170722 0x5c43e186a30d6e 0x1cac0c9820102ce) (w 0x103c5978011002e 0xeac1f082eb078e 0x2d4609d86948723 0x18240a282f50c7d)) (q (w 0x15d40c8853f0c32 0xaa4155823b047e 0x106409283ab0562 0x17343f885d1085a) (w 0x8ee019808d0172 0x2e42e681251571 0xeac1f08033011a 0xb1c2e483910e5e))) (q (q (w 0xac62d8878c824b 0x8aa0fcc1f90c11 0x13e25aec14304fe 0x524332822b0382) (w 0x14442488a2889f3 0xbb416846658996 0x194432a86070c4a 0x193a312c351085e)) (q (w 0x195617682f10c72 0x1f4430f82f5091d 0x161c29f865505a2 0x2d2217ac3510c4a) (w 0x123e17686550c72 0x2d8621484170c75 0x1b0a0fcc1fd03f1 0x1aea0fec7170892)))))) (q (q (q (q (q (w 0x12ba5b1c6f70892 0x64a5b2c4fb09be 0x18240fc81d50baa 0x9ec1084b678fe2) (w 0x103c0928a628423 0x15c413e8590824b 0x298e19c8b3c84fb 0xd445ab864f1671)) (q (w 0x1dfc1e583cd0292 0x2cf617883ab041e 0xd343ea818b064d 0xff4335842f0552) (w 0xeac0a48ac10a7e 0x2da61e38659041e 0x2dae0c881690c11 0xaac0b481dd03c9))) (q (q (w 0x2d5c2b98a350c92 0x2b041e4853f057e 0xbc42868b3d16d2 0x1a0c2e683ab05da) (w 0x52410788430ba2 0xd444c541dd8286 0x289a560c3cb079a 0x298c59b4b6982e2)) (q (w 0x9743354b378672 0x165c25643fd87fa 0x2f40a3877e96db 0x297459e8ac096df) (w 0x2dc65b785cd0756 0x3b40778b6f03b9 0x9cc3248b6a83bb 0x2dce107822504fe)))) (q (q (q (w 0x2d842c98b3b067d 0x2dcc11181dd0c8a 0x17343f885d10756 0x3b40778b7116de) (w 0x62c3ea41dd85da 0x174432c8b369677 0x83c0a18b68966f 0xeac05d8b37154e)) (q (w 0x6e412d8b6696eb 0x5c45ba8191044a 0xeac1078b37154e 0x5245b94b758176) (w 0x2dd63f885cd16ea 0x2ae25bbc2ab0c11 0xd4c2c94b798506 0x2d8454583c916f7))) (q (q (w 0x17345bc4a8b8fe2 0x2dc40ee8b7516f3 0x3bc07685c916de 0x1d8e3b186dc83bb) (w 0x21cc5b684910db1 0xc6c30c83c896db 0x44c0934b75832e 0x8ec1e4898b0676)) (q (w 0x3b43f885ed0756 0x98c29f411381de 0x8fc15945ed8482 0x18641e4831b12e2) (w 0x17e45ba8155037a 0x15cc5ab4b758b9a 0x25c411e853f0c92 0x4941e4831b057e))))) (q (q (q (q (w 0xbc43278b750bf2 0xb1c59782ed0b9a 0x3b407783e103ba 0x15ce1d585c90e5e) (w 0x18241aa81bd0225 0xaac154898b0322 0x8ec15c83c9047e 0x3bc07687f10756)) (q (w 0x1cbc59783ab07c2 0xf2419c898a8227 0x8042ea8125169a 0x15cc08980ef01da) (w 0xeac1f081dd058e 0x49a089c5c90e5e 0x85412d824104c2 0x2d340b885d503f2))) (q (q (w 0x262c19c8355154e 0x482092c7f1078e 0x10b41d586450ade 0x5c41488b408243) (w 0x49419c8b2b1516 0xf2409088591316 0xb1c5978113085a 0x18d41d583e103ba)) (q (w 0x3b42e685f90ba2 0x44e39780ef0b92 0x8fc15582a916b1 0x3bc08987f10572) (w 0x2362089c72f01da 0x2cbc2e686490552 0xeac1f081dd058e 0x172439780ed01de)))) (q (q (q (w 0xe4436641138226 0x641e480b90b92 0xf840ee82c70226 0x11e2089c3ab0e5e) (w 0xcc1d58a710632 0x29441e4412585da 0x89a092c3ab024a 0x2d5c109848f16b6)) (q (w 0xf34093c3ab0caa 0x104420e8a5f145a 0xf820eec2ed0756 0x4961d5872f024a) (w 0x1cbc01980ed16e1 0x7e61e383ab07c2 0x23411dc0bd168d 0x1cbc1d583e10066))) (q (q (w 0xeac0fc83cd04b7 0x262c1a5847483f3 0xf2c1e4808d017a 0xeac1f0803303f2) (w 0x49608981250e5e 0x18e429f825d1571 0x2cfc176848f0caa 0x64c1f0823d02e2)) (q (w 0x2cbc0008011002e 0x10442e483ab0e5e 0x44c210841f083a 0x2cb2092c125058e) (w 0x1cbc1e483e10032 0x49423b41f98756 0x19e427c41258226 0x107c16682130ba2))))))) (q (q (q (q (q (q (w 0xf2c1e68229083a 0x1cbc019825b0292 0x2d14392425b87c2 0xeac12d811284bb) (w 0x231c484425b824a 0x10845978b331216 0x44c2e48411083a 0xf8412d82c7024a)) (q (w 0x11dc08942618756 0x48455b426184c2 0xf240fc8475059a 0xcc130841f121a) (w 0xeac397808d07c2 0xb1c09281130b92 0xbcc093411384b6 0x4964d986d68243))) (q (q (w 0x1e0413888511131 0xbcc5ab412789f6 0x99c3c1425b857e 0x71c2a188950f82) (w 0x13ec26f8b65094e 0x2b5a0e3c57710e6 0xac0c94261805e 0x98613083e50062)) (q (w 0x1702163c4490905 0x189432883e501da 0x24a18cc351085e 0x12ec327409381da) (w 0xcfc0b4853f06e6 0x174451a8669167a 0x24c00385cd1582 0x28ec5b782790246)))) (q (q (q (w 0xd44107822707fe 0x50c1d583cb079a 0x3b41f243558efe 0x1f443f881210723) (w 0xd5418c845d1592 0xf2c1e683ff06a2 0xeac1078a3b16de 0xaa459d83248243)) (q (w 0x19ac1b7836b166e 0x14fc200866708be 0x2dcc0a18b690c7e 0x1fc42e68a2d0176) (w 0x83c51d81210152 0x19aa18ccb6f0756 0x12ec31f853f04c6 0x44a131c20f0faa))) (q (q (w 0x62415943198632 0x14341f28263047e 0x50c1118b6905f6 0x1a0c31a85cd16e6) (w 0x297c1e482bf08b6 0x1fc45648a2d08ba 0x28ec5b781210152 0x44c18c83ab041e)) (q (w 0x17343f88b728243 0x4840a4877f0152 0xeac1078b6f1476 0x134324892e8243) (w 0xc663e886390bd6 0x65433981f70b95 0xf94015803109ee 0xc9218cc31906de))))) (q (q (q (q (w 0x18fc16884bb0316 0xd4c27b43558c52 0x10be200853e8823 0x1574248851115a1) (w 0x164c1a9831889f3 0xc661d588f90c8a 0xdac1b985d106a9 0x14fc1f28a8701da)) (q (w 0x107c214858705ea 0xf343bf83ff044e 0x28ec5b7888f0796 0x12ea17ac3ab041e) (w 0x2a45bc435582e2 0xeac1078a3b05ea 0xbd6090811316de 0x5a43e481d70fa9))) (q (q (w 0x9ec14685cd0c1a 0x5243bf82250152 0x83c5b78a3b05ea 0x17e2090c3ab0242) (w 0xc944b882d10c4e 0xdac1f2802b0062 0xf9217ac00106de 0xbcc02689710062)) (q (w 0xbd431c87d10bf2 0x29c30c404d8002 0x143626584a685eb 0x64a2b9c0ed1195) (w 0x2a342e8801b002a 0x186620781248bab 0x189636e83ab0796 0x59c0b884f90e49)))) (q (q (q (w 0x18d601789708c4f 0x18d41f2465582de 0x17cc2e280ef02de 0x18d609086cc8be7) (w 0x18ac334c17105f5 0x17ec30f86550baa 0x101619d840505a2 0x65c36b814116d9)) (q (w 0x18fc29f82150c92 0x6415e85d10b9a 0x1ada2fdc5b30aee 0x1e7c09285fb014e) (w 0x21d417985770b66 0x101436a831b0756 0x1016200801907be 0x142c29d87b50b51))) (q (q (w 0x17ee0b883550972 0x1b5c25685431149 0x50411a82970b2e 0x85411e86490322) (w 0x18fc092853f041a 0xaf404e85b30bf6 0x6404685cd0ba2 0x18ae2d885fa8b2f)) (q (w 0x141c32487bd0959 0x114c2488215047a 0x18fc09287190a7e 0xf0c2cb87170c56) (w 0x174415e811308b2 0x48454c811f0b9a 0xeac1f280ef011a 0xfdc20084050032)))))) (q (q (q (q (q (w 0xbea202c1210226 0xf940b88a87057e 0x18c400280ed151a 0x117c32e86610be6) (w 0x48408983ab080a 0x2a0436a44058032 0x18942028367024a 0x18641e441258c6a)) (q (w 0x49636e83ab024a 0x10162ae851114d1 0x1d6c286c4910a19 0x4922cbc6ed0dde) (w 0x17b230cc1870b06 0x63c05f45ed842a 0x2d3c19f4625951a 0x132315c0190ba2))) (q (q (w 0x4841d5862b169e 0x61c089845b08ba 0x14fa318c3c70c32 0x123a31ac6410cda) (w 0x18d431682fb057e 0x23c2b983e50552 0xeac318800501da 0x186422d845d0b06)) (q (w 0x14fa318c1870226 0x19242ba82b90472 0x2ae43128635937e 0x297c31c85e70c9e) (w 0x18c41e48421083a 0x117402481210756 0x44c2c1861908b6 0x18d42ea4631830e)))) (q (q (q (w 0x18e4026864f1572 0xf2c1e6841d14be 0x160c09083ab0c62 0x61c089845b08ba) (w 0xc7c4c546318c32 0xf2423d89710696 0x2a3c2e084210be2 0x175419f4635831e)) (q (w 0x18d41e583cd083a 0x18c40b88a8d10e2 0xeac30c845d08b6 0x61c02481210226) (w 0x178c2fb81548c33 0x5560df81548c63 0x1ac217dc2fb07c9 0x15c447b463589f2))) (q (q (w 0x5cc2fb8a908c83 0x2fc54785e304c2 0x61c02481210756 0x96c3e68ad282e7) (w 0x48408983ab009a 0x268418c45e3830e 0x117405382890c56 0x61c20f811308b6)) (q (w 0xc661d58a0b0032 0x18aa0b9c83d02e5 0x17de2b9824702de 0xa1c0cb81550b25) (w 0x17ac2fa86490636 0x117456486390fa2 0xaac5a788f908b6 0xc6454c83e50bee))))) (q (q (q (q (w 0x116c20f8a0b0032 0x48408983ab08ba 0x18c405f4319830e 0x642318c00504c2) (w 0x19240aa82b9047e 0x17042e683e50be2 0x14dc22f8a3b06de 0x19142c785930cba)) (q (w 0x10b447d82890be6 0x44c1d580a70172 0x55618c81870242 0x198431e842f08bd) (w 0x2a340b481ad0c12 0xdbc3188a8f011e 0x2a1a0d6ca9907ca 0xa1c322859306a6))) (q (q (w 0x5cc47c8319035a 0x6454c83e506de 0x1240aa81210792 0x6b60c381130756) (w 0x10be1f2836f150d 0xc6409083ab1532 0x61c08983f902aa 0x14fa2f9c1ad0852)) (q (w 0x9dc2c386090c7a 0x8f611e823f056a 0x5c4527836f07ca 0x1cac0c781f703f6) (w 0x5540d684290be6 0xc640c381130756 0x6b6155860c82ab 0x192455c82b9050e)))) (q (q (q (w 0x1342e6864f0c82 0x3b41b983550242 0xf34543836f07ca 0xf2c2148a4d07fe) (w 0xeac0c3811302aa 0x7dc0fd823c8633 0x6c00a81970326 0xdcc1f283550632)) (q (w 0xffc1e68a8706de 0xeac1e58429149a 0x5560c3811302aa 0xd2c053804d0c55) (w 0x108423d83cb0792 0x116c22e81210756 0x61c0aa81250226 0x178c047848e847b))) (q (q (w 0x17dc15483e50fa2 0xf2411e80191532 0x116c22e83ab0796 0x55409081250226) (w 0x14445144319830e 0xc6415f86ff099e 0xf9439282eb0922 0xf2400c8a9902e6)) (q (w 0x1c8c09083ab0796 0x8f40aa8619030e 0xc66313872282e7 0x18941e6804d0ba9) (w 0x107452f85e70632 0x117422d823d02e6 0xeac30c8155024a 0x61c02481210226)))))))) (q (q (q (q (q (q (q (w 0x65401583e4809b 0x17ac4928a60824b 0x2b1c1f2836f15a6 0x15c424e84f504c2) (w 0x44c322858f0b26 0x24340c380490242 0xeac1e482cd0fde 0x23c5474155809a)) (q (w 0x127424b82610a7e 0x1720b9c4011626 0x22040ca81e31352 0x2cc4307800502da) (w 0x17843248287017e 0x23e416681550bb2 0x2b2419f86390fde 0x116c20f8a0b149a))) (q (q (w 0x48408983ab08ba 0x61c026890d0092 0x5b6046842e80bb 0x19241b7816b0249) (w 0x17742f286070b96 0x5b4092c0bf151e 0x554166828702e6 0xeac3a883c911f2)) (q (w 0x243409081130092 0x17602e8187009a 0x24341d580ed085d 0x44c1fc841f009a) (w 0x2a1c0894155830e 0x5ae026890d030e 0x19040b6cb6716d5 0x5ce3f8849709ea)))) (q (q (q (w 0x16420b6c7f102d9 0x12840b685330522 0x23d4130817304fa 0x17405380b90512) (w 0xeac1e587ef0792 0x17602681870092 0x5ce24e826102e5 0x163413b828702d9)) (q (w 0x5b613084a10a66 0xdcc0b482ab03c9 0x2d84304864906ea 0x10ba0f2c7f10b9a) (w 0x126c32081e501de 0xb140b9816d028a 0x243402483ab059a 0x44c1fc841f009a))) (q (q (w 0x5b602e8155030e 0x5ac1b78b0707c9 0x4841308a8f031e 0x44c1fc841f0092) (w 0xf340aa842d030e 0x1742c483ab02da 0x126410a812482d7 0x12427a816b002e)) (q (w 0x44c1fc890d0242 0x1740aa842d030e 0x1341d5816d079a 0x9dc143812482d7) (w 0xf340b585851216 0xfe4216815502da 0x44c02483ab00ba 0x13448681870242))))) (q (q (q (q (w 0x3b45a582fa80bb 0x75c3064125800a 0x85412381451656 0x5bc1308b0f07ca) (w 0x4943f880ef1476 0x116c56486390c5e 0xbd41e6412588ba 0xb34165812482ab)) (q (w 0x44c1d587ef0792 0x4920b5c187009a 0x44c1d582cd058a 0x5ac20e804d030e) (w 0x2ccc488890a82db 0x12940e0829282df 0xc9c2b9818b0552 0x18940b78125017e))) (q (q (w 0x19dc55c816d079a 0x297c31c85e70c36 0x5ac2108473083a 0x44c1d5845d08b6) (w 0x17402680490242 0x16cc3b34049830e 0x17602e86dc8243 0x1ada024c0490da9)) (q (w 0x2c5c57241258f3e 0x5ae45e81710a16 0x101436c416d88b2 0x44c22c85b302da) (w 0x61c024804d00ba 0x1242e486a48093 0x1761078a3a809b 0x44e1b7836b0641)))) (q (q (q (w 0x28520b6c05d1459 0x117a0b7c07b09d6 0x22920b9c3390676 0x8c40c7c5470432) (w 0x8643c185ac83cb 0x2d5435142318a9a 0x5b61d5816c847b 0xae43f880ef0805)) (q (w 0x1832130c2ab0ae6 0x21d43e8427d9342 0x9f647c827c8523 0x75c15a429384c2) (w 0x1b2a13ec27d0576 0xbc1f242cd8092 0x28c07281010ba2 0xa4c36e40e58756))) (q (q (w 0x1d441d583c90032 0x116c22e8ac90c72 0x56c272898885eb 0xbd217dc7230dfe) (w 0xbd61d583c9169e 0xcfa18cc5370449 0x6423d80e50696 0x3963a883ab0792)) (q (w 0xdd61b7873f0d45 0x100e1d582f5150e 0xc6c31088c1154d 0x2a8447c83c915b6) (w 0x28c08083ab07ca 0x163c1448a990d46 0xeac1e48019043e 0x100c200833d0ea2)))))) (q (q (q (q (q (w 0xe6c2758330867b 0x404022831b0dfe 0x1cfc17580eb057a 0x100e19e86dc8737) (w 0xa2413ec5cd04f9 0xf940468a9901de 0xf2400c821f06de 0x91a202c7510756)) (q (w 0x177401a85cb0556 0x18fa217c0bf151e 0xaac24b84b30c1e 0x23c2b98a8d0a7e) (w 0xa2454c83e5085e 0x100458986451542 0xbd447c8405150e 0xeac1e48019043e))) (q (q (w 0x100c36e80fb0ea2 0x197c33182928807 0xcec19c801908be 0xbec149c3ab0792) (w 0xafc16582bd013a 0x1b8a17dc3ab0792 0x12420182fb0526 0xdd217dc75105ea)) (q (w 0x92416643398756 0x12aa19ec2fb067a 0xcf21bac2350aa2 0xa4e3a882f50526) (w 0xf2454383f70735 0x1cfc1b782f50e3a 0x12437182490d6a 0xcf61d5829305f6)))) (q (q (q (w 0x124439282f71509 0x1bfc0ad84e50956 0xcec16582bf0e46 0x1ad4051873f067a) (w 0xbec14986e30492 0x1d441e482bd0032 0xa4e17a80490756 0x28e4112849d157d)) (q (w 0x17410789ff0506 0xeac1e483cb0152 0xa4c02486cd057f 0x2afc0db82b285f7) (w 0x5d432742b3844a 0x9fc2ba86090a7e 0x98c11f82b304e6 0x38452985ab092a))) (q (q (w 0x2a1c1b7837307ca 0x1fc402486e30756 0x199c10781730b9a 0xaac259817884c7) (w 0xace1ef8243048a 0x2afc19ec1b70575 0xf7e10782250737 0x100e139827f0c19)) (q (w 0x1254327896707be 0xf940708a530b56 0x98c200853f0566 0x1b242e681370c06) (w 0x5b402e820f0d6a 0x1c7405a80bb0152 0x12417d86e30de2 0xf2400c809d05ea))))) (q (q (q (q (w 0x98e1d582930796 0x392149c3190b1d 0x672072c45d08b6 0x136c51d8333041a) (w 0x1bdc1758719154e 0x13ac0ce833285eb 0xbd4246853f041a 0xeac37b86c1053e)) (q (w 0x4920cec2eb009a 0x10040ce81258b66 0x15dc39f836f150e 0x2744bc87ef04c6) (w 0xaf41e580a3015e 0x3941d583c90596 0x13ec257419d8d46 0xf2415e820d89c2))) (q (q (w 0x98c1d586af02b6 0xdd217ac19d009a 0x1bdc0ad829f09ca 0x25b217dc7170d82) (w 0xbc411a85cd0c9e 0xbec0ad829f05e6 0x100409287170d82 0x4961d5873f0aee)) (q (w 0x2d7c0fe81c716c5 0x1cfc092825b0b62 0x274072826308b2 0xf2c05180af0032) (w 0xbd41d583c9057a 0x2d22026c04d033a 0x15cc1f282b30552 0x2fc54c8005011e)))) (q (q (q (w 0xaec0db88a281cb 0x14ec10a85eb15ce 0x29c130862b1476 0x98c2c1804901ca) (w 0x18e43a88019043e 0x17fc2f0845b08ba 0xeac1e482cb1592 0xf92092c04d01f6)) (q (w 0xd2c07787d105e6 0x676053847b0c56 0xaa45a7848f0fa1 0xf942c1808f0ae6) (w 0xf2400c821f1532 0x1f42047c3ab0ea2 0xf94047825b169e 0xf2400c821f1532))) (q (q (w 0x4940ce87510756 0x116c3a883c90032 0x23e13183ab08ba 0x1ec425847d065d) (w 0x1b5412486cf0242 0x1b3a090c2eb013a 0x1b542d9818f0e96 0xeac09083e501c2)) (q (w 0x1164124809d092a 0xb3415e808f04c6 0xf243a8804d058a 0x63c119408f8756) (w 0x1654256412182b6 0x56c4dc812110f2 0x116416686d70492 0xf2c1e482bd013a))))))) (q (q (q (q (q (q (w 0x13413183ab011e 0x13411e83ca809b 0x5b4072408f8756 0x18e419f85e10bfe) (w 0x116c22e83ab1592 0x48416586d68243 0x642c18049023e 0x3ec1d583cb0792)) (q (w 0x1cca092c263011e 0xe0c1f286ef05d6 0x11ec03d80ef1636 0x29c36f87fd0c56) (w 0xb2c19f812102da 0xaf413185830092 0x1341e583c90032 0x117404780fb0756))) (q (q (w 0x1f6c361419d88b6 0x134092819d0dda 0x4865a78120824b 0x642c18049023e) (w 0x3ec1d583cb0792 0xa420cec263011e 0x18ac1a5859701de 0xeac35c80a708f6)) (q (w 0x29e00c82bd0b06 0x67405387db0241 0x117422d8125092a 0x6413185830092) (w 0xeac02683cb0792 0xb1a053c08f01f6 0x1bac090c5b3026e 0x48609086e0824b)))) (q (q (q (w 0x6761f280e114a5 0xacc0ce41c786de 0x71c54384010a7e 0xdcc3ae8178833b) (w 0x2a1c0d585ed06de 0x180c29f84010aea 0x6745b187688357 0x126c11282710b62)) (q (w 0x1243f781210356 0x274131858308b2 0x5b43338173023e 0x6402e85cd0c06) (w 0xeac1e580a90792 0x23c053820f0f2a 0x13422c81250dae 0x23e0538263011e))) (q (q (w 0x23c36680bb0d6d 0x23e1d5804d0796 0x1ada026c04d0d99 0x9c457940a78f2a) (w 0xb342d88873041a 0x15dc047804d041e 0xeac1e482bd04c6 0x1adc09a8694809b)) (q (w 0x103c3e186dc811f 0x4860268421083e 0xfe4092c339150d 0x5ce36e804d0852) (w 0x15dc026840f0561 0x1adc2158124833b 0x5cc02683f9033a 0x92442541258242))))) (q (q (q (q (w 0xc9c3e186e30dfe 0xf3404e80e50022 0x198433185df0c02 0x10a41a683510cba) (w 0x1241d58a8708be 0x3ec02683f9081e 0x3960928121014e 0x41c02287610d9d)) (q (w 0x33c16682491096 0xdbc41680e1014e 0x49409080e50d6e 0x1d743b186d681cb) (w 0xa5c452855d0db2 0x1b5436e85b30eee 0x10ac543836f06e6 0x103c22c80e5085a))) (q (q (w 0x1b34090804d07f2 0x11e023810081cb 0x48610282070365 0x496026841f0da9) (w 0x1fc42b981110125 0x5b411483cd0036 0x17bc1d5805d041e 0x5b610f823c8223)) (q (w 0x297c20e81110c75 0x39421083f908ba 0x28b41e64173809a 0x2a1c22f83510cce) (w 0x444329419d87f2 0xfe40ce8a630cb2 0x210c088c3ab00ba 0x1340928173041e)))) (q (q (q (w 0x75c561412581ca 0xad415d86a3047a 0x17c40a94173843e 0x3941418172833b) (w 0x6ae24c858482e7 0xb34529877d0d75 0x2740898173014e 0xf943d28a3301c2)) (q (w 0x10a4543836f0506 0x11c402683f9081e 0x44407283ab024a 0x3940928471009a) (w 0x14fc24d81528223 0x17442e0866b0be2 0x9e4091828b0126 0x1dfc11383cd0036))) (q (q (w 0x83c08880bb085a 0x1241d580e500ba 0x772026c04d07f2 0x28fc351405d858a) (w 0x396281874e8127 0x174424d83fd0a7d 0x44e00d8ac10223 0x774176805d14e5)) (q (w 0x14c40f687c680bb 0x14041ce8ab50b36 0x107c1d5805c8247 0xf34089877e80bb) (w 0x442089c20f0f4a 0xf34114822714ca 0x3962d880e48223 0x107c36e865b0d99)))))) (q (q (q (q (w 0x1adc0268477081e 0x49602684770842 0x5ce5a28b27104d 0x107c076823b0225) (w 0xf84397803300ba 0x13423b81250756 0x44e49182b680bb 0x9f2049c04d0125)) (q (w 0xf2c144808d0172 0x3ec1e581f90756 0x1cbc1d583e10066 0x28ac0cc88788173) (w 0x1b6426b85111452 0x272417586cf05e2 0x1ada092c0e1020e 0x29c1668125019e))) (q (q (w 0x9243654125885a 0xeac1f08049024a 0x2e636680b90e5e 0x49643c84d10955) (w 0x66636787ef0dad 0xbc40ad81250db1 0x27241d586cf0332 0x27415e86cb0492)) (q (w 0x3841e583c907c2 0x24c02483ab0e5e 0x552092c6cd009a 0x10ac20c82ed16ae) (w 0xeac4e486b70d9e 0x16cc2bb879f0492 0x1b3c20c825a82ab 0x15dc3cf816f0d6e)))) (q (w 0x2741e682bd0b66 0xf8436586dd02aa 0x1cbc07080ed01de 0x2e402483ab0daa) (w 0x494026805d0126 0xb98d9a 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,220453289377796),(35,13745371881479),(36,66526292647977),(38,66526829535317),(39,8412530502476195242009),(41,22541666254865),(46,66526963753045),(50,1044945627757289607),(63,7563957791726800871560),(68,139103590326429),(71,88520953921552),(73,83571004596309),(75,108312298430598),(83,88520954478620),(85,1823973793681547270),(92,66526292647988),(108,1031445275242373253),(114,16980345005),(115,995413729444700317),(127,55528894341140),(136,20605082688318704854974116465674960902),(137,463926291117604911),(139,9224371956933029240979),(144,12483698857),(145,77380587633865028164722869),(147,77380587539282838314983444),(175,1044961022799421613),(177,9335174023513095176360),(181,77379443273631287554531369),(182,83568588398613),(185,1139537712808247349),(198,2751668231),(199,1153060607727411379),(206,14315123785353289572356),(213,309515538629754068378285654053),(214,222105577144364),(226,1153052362061512877),(229,70126147096801536703266948),(236,56628137549862),(240,990909029768831124),(242,77380587507740047933087892),(255,4026900497),(264,68723436593188),(280,9076797987848128454828),(301,27204041057644087159070738),(302,9298064345537507721318),(303,25389360799404313821626372),(306,68725651152941),(311,1153056759436763291),(329,563000534983155748),(332,139100905914525),(334,1153060607593193645),(336,463926291520200745),(342,16040583354),(351,4612100397427566485544),(352,454917444944371785),(356,139103053717532),(371,954875284611965093),(372,8412674679794329354372),(380,807170154874578020768418431015),(382,1135034664748851407),(383,1031442526463713481),(396,67623992074276),(414,4026900517),(415,224306412503116),(426,60480052314153),(433,887303695062114436),(438,56631426162767),(440,56631627472937),(444,9445804952206869774512),(454,53332622778385),(456,47834259308563),(461,247606143699950348204742164486),(464,70125114011524982825492500),(470,53332421550148),(474,108312969494662),(491,8117535783463230546077),(502,122060220711062),(505,1013428127551529110),(511,52232909922324),(513,222105442885678),(516,9076816019291618558130),(520,1639370194458026028),(560,76170591758968490734878868),(588,37782953708079925550268453),(602,495452590436966473),(606,16711999714),(609,589329584920792348176835461254),(611,1071984270166769830),(614,140754200355045),(630,1153058407294894249),(631,9150634525732254580777),(636,15504023718),(639,1153058409375654072),(646,129757876101316),(654,8523413684433733386406),(684,17181909223),(692,1153058410314768537),(693,16712007864),(697,5838979091),(698,1819522427433730106),(701,1153060608197230779),(704,9076816018191502762162),(706,563009333827764284),(724,140753462083774),(736,213856219611140),(737,46732801155080),(738,216055242866692),(739,1153060609338384591),(741,213858904293420),(742,222652312633348),(743,3318039),(744,224851335888900),(745,9335174000965120073796),(748,3252489),(749,3350793),(754,3318037),(755,3350805),(757,3320765255823988736044),(758,53881573171238),(762,3252517),(765,1153043557310316585),(767,3252519),(770,216057927548972),(771,213861052039244),(772,217707194990636),(773,216060075294796),(774,222105241501740),(775,224854020571180),(777,1480737233094692327419541605974025),(778,68725181653069),(779,4021840617514677665836),(782,1153060607526346952),(785,3252549),(791,3252551),(793,3318087),(794,1031415584334331928),(795,191870819483724),(796,222657145061452),(797,217709342736460),(801,454917444138770437),(802,68725584339004),(803,1108012517094400166),(804,222105241526313),(805,3318097),(806,137454457438398),(811,16980345020),(818,15504023750),(820,98530332314965985013850118),(823,68726255484973),(824,77380587633793002971570244),(826,16040804556),(829,139103322153108),(832,69218862368708617372147772),(834,486444289657053225),(835,454900949786730537),(836,15101321420),(837,959377234770149510),(838,138548934582325),(839,18135842856281024290144260),(840,1031441426616492168),(883,9187433413538822389784),(916,463922444504809545),(918,46732801155094),(919,51682885672982),(920,53332622827593),(922,382838957635182617),(923,46733271146521),(924,118211594543302),(925,56629546762262),(926,463922444504735766),(927,47834259308569),(928,5838675988),(929,140753462083795),(930,1031448024021803144),(931,51682885484569),(932,1153060607123431581),(934,4161183766),(935,140754468831452),(936,50583374045204),(937,122060220809366),(938,959382182841196677),(939,126456656355462),(940,139104932954332),(942,60480052568134),(943,990909030104211609),(946,427891448395448396),(947,1153045214564942025),(948,140754468700348),(949,454914145604149284),(950,8707894651363880632489),(951,1040449724912705683),(952,1013427028241260745),(953,140754468831420),(954,8302003219252859027591),(955,139103322210492),(956,140754200109240),(957,689132662241525788),(959,3557064724),(960,1153060608197492924),(962,140754200223928),(963,968384434159108228),(964,120960709206164),(965,9445804950009323200717),(966,9445872513898734067869),(967,1153060607593390268),(968,1153060606586618013),(969,959379434061930643),(971,9335052421375286984858),(972,9445872500154973159629),(973,3726625148993857298457),(974,16711950520),(976,981901830849675412),(977,1040445326731427912),(978,4026966036),(979,959379434061930644),(980,7416311777694326096017),(981,1062977070777794597),(982,8560320698775009566884),(983,1044952225297277064),(984,68725651243059),(985,45633759518740),(986,12818202662),(987,2040040),(988,563003285439946777),(989,499949041896489006),(991,8389001245),(992,1153060609338491102),(994,2140029502323630850052),(995,139100905971886),(997,130300517498933),(999,4026966052),(1001,60480052248614),(1002,4161183782),(1003,130300517498972),(1004,9335160511064878760114),(1005,53332018634781),(1006,1013427027905642644),(1007,68725181423641),(1008,562979093835128857),(1009,68725987065941),(1010,8389042196),(1011,140754468643021),(1012,16845750444),(1013,8389042224),(1014,10133643272),(1015,454914145604223049),(1016,218254266122244),(1017,454914145604149268),(1018,40134926082068),(1019,328801260268757017),(1020,10133946406),(1021,9076816018191838306482),(1022,8412616116498780954676),(1023,563017029805252677),(1024,1450046),(1025,328789163828887577),(1026,46732801245209),(1027,53332488560657),(1028,563009333223923732),(1029,385065),(1030,103915996954781),(1031,68725651431484),(1032,563000536661000252),(1033,12819218605),(1034,9194119188),(1035,1139538264443338916),(1036,828761849185280148),(1037,382835108740366361),(1038,53332622876701),(1039,14966071388),(1040,8389115933),(1041,108308070047826),(1042,1677787143),(1043,16980435134),(1044,14361501719),(1045,1024059),(1047,3557081110),(1048,47833453740057),(1049,8560320698775009263749),(1050,68727664902197),(1051,29138735923205),(1052,563000534983155732),(1053,40134926082070),(1055,29139004497928),(1056,9224480044422792798398),(1057,46732801359901),(1058,562996686222671901),(1059,68723033915428),(1060,1108007568553975958),(1062,4026867729),(1063,67626274054214),(1065,120960573808661),(1066,118211795779732),(1067,1130504673687732372),(1069,1153052362061488304),(1070,495452589698629654),(1071,562996688168656916),(1072,9076811512392852299974),(1073,1108009218089869510),(1074,1108016365452378302),(1075,463922444504735782),(1076,9445746396615486808224),(1077,1153060609605869629),(1078,68915412937760300121620500),(1079,1153045214095073440),(1081,1153060609606852796),(1082,463918595878494230),(1083,959382182505652377),(1084,1022418282630906004),(1085,968391031027835033),(1086,463918596079820822),(1087,495452589698654246),(1089,123709488251030),(1090,14362534021),(1091,56631627399206),(1092,463926292795432998),(1093,1040455222471213192),(1094,1139534415213011092),(1096,1040455222470705287),(1097,68722228437009),(1098,1153056759436787884),(1099,1135017067729715261),(1101,16712007895),(1102,68725987065885),(1103,3557163037),(1104,1013420430365892744),(1106,1153060609338359994),(1107,1153045214564942031),(1108,15101296847),(1109,117112149426308),(1110,8117526758668903694468),(1111,14831853662),(1112,846777897163571333),(1113,3136320334185749331972),(1114,46731190542344),(1115,55617265986633109827395657),(1116,1153060609338359998),(1117,218254736023556),(1118,60480052568105),(1119,118211795820679),(1121,56629546958889),(1122,224855832338440),(1124,9076798001594171441302),(1126,4160954387),(1127,68725986926609),(1128,1153060607727689918),(1129,122609976590540),(1130,47833453936665),(1131,1153060607593251003),(1133,25389360799403214108672004),(1134,4161232934),(1135,56631426072617),(1136,463926292795433001),(1137,990909030104211613),(1138,118211594543305),(1139,1139528917520589001),(1140,56631627259945),(1141,123709958095008),(1142,27490542338055),(1143,68725986992208),(1144,120960574963733),(1145,56631425687559),(1148,8389361723),(1150,1126030763626258622),(1151,1548350),(1152,9076798001593969074199),(1153,56631627382820),(1154,4575283472122610548780),(1155,4575283472122811891761),(1158,68726255427661),(1159,1040453574143418569),(1161,14631444681),(1162,1026937826452086931),(1163,139104731644126),(1164,127008761372873),(1165,1139547608681193629),(1166,139103120842942),(1167,6510313551),(1168,2324496943060726366212),(1171,59380540940324),(1172,30528771529027799841030148),(1173,463924644064911433),(1174,56631426293839),(1176,117110136283270),(1177,981902929958609095),(1178,1153049063459520688),(1179,59380540940356),(1180,7859141737249454276765),(1181,217707530534956),(1182,2515249074903823188992562502352900),(1183,200664764760108),(1184,990910129817165981),(1185,968391031363379333),(1186,454917444675936324),(1187,53332018831433),(1188,56631627014151),(1189,990910129817288852),(1190,68726725247067),(1191,1044949476249747589),(1192,959382182505652371),(1193,7674750867053080666247),(1194,140754200477897),(1195,53331616145476),(1196,8389001261),(1197,4161134614),(1198,6913040431),(1199,563005485335814217),(1200,463926293332353097),(1201,463914747386470468),(1202,32946918275626545650696196),(1203,6912622639),(1204,56628204453895),(1205,255033179362054345897000714244),(1207,215511728767022),(1209,1062977070912110768),(1210,130300517253180),(1211,14698602694),(1212,454914145603756037),(1213,609133601721721461763639574566),(1214,1076486768202145926),(1215,1139548160047980764),(1216,1153060609606852828),(1217,130298906689604),(1218,905307647540011140),(1219,828750302635262087),(1222,16711999672),(1223,1062977070912282788),(1224,10219933115482406223945),(1225,16711983288),(1226,1108003720128938134),(1227,4575283472122610548773),(1228,120960709206212),(1229,454917444139032612),(1230,463926292661215268),(1231,1031445275242807497),(1232,8389361709),(1233,1153045214564786336),(1234,382851052867067929),(1235,120960574963845),(1236,4161085457),(1237,7268863942938726662278),(1238,29139004497942),(1239,140752388079791),(1240,990909029500035205),(1241,16980418780),(1242,1013431976714305681),(1243,1044962122311262409),(1245,140754267463902),(1246,8389115957),(1248,75321446023236),(1249,1153052361591742654),(1250,140752589545662),(1251,1040449725517054102),(1253,1031441426750709908),(1254,1121518367436087446),(1255,47834460495897),(1256,2040009),(1257,5704687645),(1258,117112082899092),(1259,127008023134415),(1260,131398552535110),(1261,17181909224),(1262,16712007905),(1263,1108007568553951367),(1264,1121518367436087431),(1265,1108003719927357575),(1266,81917643235378),(1267,1044948926493917320),(1268,138003609215111),(1269,77380587633858428141805723),(1270,8449599694788474871961),(1271,1153045214430683344),(1272,120960574455955),(1273,9445804952206936891567),(1274,1031441426146295955),(1275,1139534415481462938),(1276,1013430877135978650),(1277,8781695141207319584934),(1278,1108007568822427783),(1279,68726725247029),(1280,8560329696078257004680),(1281,1564732),(1282,12818817077),(1283,1153049061916008624),(1284,609136020754357694537387278470),(1286,990910129817165977),(1287,1031445275377049801),(1288,1108007568822427798),(1289,1062977070777917636),(1290,1044958822098567304),(1291,1031441426146336915),(1292,201218077605927),(1293,16980582584),(1294,136905707946153),(1295,7859141737249454194841),(1296,51131451678741),(1297,1153058960071049393),(1298,51682885287961),(1299,31131684727663347938410500),(1300,1071984270166999238),(1301,127558852591782),(1303,563003285440069692),(1304,9445872513898734149806),(1305,418881499220639797),(1306,2028456379463271964571826162647044),(1307,563000534983090213),(1308,563000534513369133),(1309,47834259144711),(1310,140754468577468),(1312,136351858229289),(1313,1031442526463664276),(1314,14026547294),(1315,1153058408234393753),(1316,1067469673342738564),(1317,136904768757944),(1321,7416352313939464470676),(1322,105181121517887267174752284),(1323,1153060607593250989),(1324,9445872504003465158832),(1325,1153045214094631057),(1326,55528894308372),(1327,1837521980522930254),(1331,454914145738465353),(1332,1139545961628704990),(1333,56628204609558),(1334,1153060607526084765),(1335,995412079304810661),(1338,47833453633555),(1339,463918595274121235),(1340,121332028120386467543837097988),(1341,495452590638293065),(1342,47830433693704),(1343,1139534415615705294),(1344,139103322218702),(1345,140754468913377),(1347,432397797070323788),(1348,990909030104211590),(1350,5838782483),(1351,15717068780756244143063044),(1353,14315123789751604518916),(1354,140751649882207),(1355,13429788187545255379012),(1356,3209967671400791711748),(1357,1013428127752831126),(1358,9445746397714998100125),(1359,123710025089228),(1361,25994192743172843956649988),(1362,122060220211335),(1364,6510329933),(1365,1153051262548844593),(1366,240187571441019956135555612716),(1367,30829305680793252013326340),(1368,454896551270432809),(1369,30224768984008543076139012),(1370,9445872507302469804233),(1372,27112472617),(1373,60480052051990),(1374,454892702778335252),(1375,247606143699950350403966746630),(1376,247613700556333164107648778244),(1378,454896551270432813),(1380,1783478785128718412),(1381,990909029500002437),(1382,47832916992025),(1383,9999654948),(1386,56629010014249),(1388,56628070391816),(1389,47830433603591),(1390,74357719601440902301278233),(1391,51682885648403),(1392,3394583752918373408805),(1393,3320765255824324378668),(1396,224854221955118),(1397,463922444504735785),(1398,68726725238869),(1399,201764276387884),(1400,1035941177416278183),(1402,29140279664661),(1403,7859159753297432559769),(1404,8389042212),(1405,495452590168531017),(1406,454910297112125460),(1407,255033179472752825838554259477),(1408,2140029502324100751364),(1409,1677885459),(1410,55617265986633110162939977),(1412,68725584339012),(1413,563005484866117705),(1414,222105375817769),(1415,463926292795170823),(1416,17531121683047830522052612),(1418,68726724976693),(1420,30829748429675369062522886),(1422,240189082819664412155060797484),(1423,1787976882365546500),(1424,279256165802909733),(1425,6912925703),(1426,56631426015279),(1428,4501469469831491633191),(1429,98531217785703672605704233),(1434,1139545960756265150),(1436,441403896880578610),(1441,47831507476487),(1448,123705863905296),(1449,29139474292756),(1454,29140078370836),(1456,1783494178157273166),(1463,46732801286149),(1467,217707530633260),(1469,563000536124137532)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2752866,get4 s2752866 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2752866 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x96c2c6849d1581 0xf3429b82130036 0x19141d582270456 0x28cc0d5839a824b) (w 0x55610782bf044a 0x1b520b7c27f1589 0x4ec349419980ba 0x2a40aa41ab826e)) (q (w 0x1241d58283024a 0x5f414c41258066 0x13442488777098a 0x209a0aac55d0892) (w 0xa640d9813104da 0x183415487d48263 0x295c09841c782f2 0x5bc0e381d30532))) (q (q (w 0x83c36c81550dae 0x1b3c17884490b66 0x17f42e682eb0dba 0x2a401980bd0b8a) (w 0x12409286cb14a6 0xf84053809d01c2 0x13439781990756 0x24c02e80b90176)) (q (w 0x17605c80bb0d6e 0x44400d827f1565 0x83c076877f044e 0x49402e83cb079a) (w 0x2e439783e10066 0xce02680490756 0x15cc024c1db02f1 0x2cc2e8404d951a)))) (q (q (q (w 0x29c083405d8146 0x892049c09d0176 0xd3419040b9837e 0x1a8c05786b6820f) (w 0x49626c84fe8223 0x1b6a098c5150981 0x111c1a341558066 0x8140bd81a482f3)) (q (w 0x71e2748a4a8333 0x7760aa85571439 0x8da0f6c0171531 0x2bf20fcc0cf101a) (w 0x9c52441fd8756 0xf22013c4ab0952 0x92c36d420d8ce2 0x77636681dd0066))) (q (q (w 0x8ee2bb88ff0b39 0x8f627e82d7095d 0x14640d281ef0b51 0x79414b87c70242) (w 0x88425141218492 0x27fa0f2c53f079a 0xa0c5178225093a 0x2b8a110c20f083e)) (q (w 0x16d40aa424b8552 0x9860f3818484b7 0x98e21484170bd5 0x13da13cc49b0799) (w 0x93c0e3427d927e 0x7720e3c1550d46 0x24a0e3c1c7139e 0xbc407083cd1382))))) (q (q (q (q (w 0x1c6412782c510fa 0x7741d586ad0dee 0x24e0aa81dd0442 0x1ab2145c24f09d9) (w 0x96c049828b0442 0x2632049c1dd02aa 0x77411086ad049e 0x159a049c1550126)) (q (w 0x264c36b429189c6 0xac60aa824f053f 0xace35784e313b5 0x96c0aa80930562) (w 0x71c0ee82830e6e 0x17f402440938dba 0x6b20e3c243048a 0x16ec04941ad8552))) (q (q (w 0x13642b2425b82aa 0x7942b6820c8563 0x7961d582c5091a 0x49612781250db1) (w 0x155c09282b10d61 0x1b5a092c15504b6 0xacc2ab824f0522 0x774049812503ca)) (q (w 0x1b3a049c25b02aa 0x55404986a30516 0x24e0ee89cf04b6 0x4961be83770909) (w 0x55624681490941 0x131a0eeca670dd9 0x58425541e58a26 0x103c093416185be)))) (q (q (q (w 0x79618081e4824f 0x83628181c30a51 0x1b3a12dc1490f9d 0xa2e36d87b709ce) (w 0xa463f7840f0ed1 0xac62dd86d70756 0x9c436b82c50d0d 0x174c37642b18562)) (q (w 0x14a2159c3170ffa 0x6cc0f482b79306 0x209c245820d04ce 0x16ec26984bd0a22) (w 0x21b40f68874841b 0x1bbc0ee899d0842 0xacc10686ed0756 0xc5c15886ed0ffa))) (q (q (w 0x16ec14841dd8516 0x9c434341ed8756 0x7b614582c503da 0x1c5c2dd85571505) (w 0x1bba0eec1dd03da 0x774376855911c2 0x12e20eec5bb0516 0x5c441184a70916)) (q (w 0x137420784fb0756 0x58c26686d905e2 0x58e14581dd0b76 0x1b2a0eec2c51349) (w 0x263a0b1c6db02c6 0xe1c23c41ed8996 0x141c2288598841b 0x1e603c86948517)))))) (q (q (q (q (q (w 0x99c15142918212 0xac60a182248547 0x8f2011c02306c5 0x13540f2423d89be) (w 0xace2d985c683cb 0x296215fc5b914b5 0x151c11842c78b7a 0x7660ba81d88463)) (q (w 0x1eda026c0050099 0x9343ce42cb89a6 0xbd602c8a7c859b 0x103c210878d0d41) (w 0xbee2bb85af0ea2 0xbec35684e713b9 0xbee0b187410d4e 0xbec19cc24d1435))) (q (q (w 0x93414f42fb82c6 0xbec3a081fd0d46 0xcd20fec09302c6 0x7f436d429f80d2) (w 0xbee0a3822883fb 0x16bc2ab86750f81 0xd8e07586a2869b 0x246c39784590699)) (q (w 0xd8c08885af14da 0xd3628588bc8223 0xce40b1811103f9 0x16a2088c6db02c6) (w 0x14a422981e9080e 0x260427d84df0246 0x21cc3e385190112 0x422091c5b10aee)))) (q (q (q (w 0x3ac080406d80da 0x2ec362416380b2 0x24e049811083d3 0xe8c3e385190a4d) (w 0x15dc2d8812310e6 0xcc049411189f6 0x1f1c46b81b28127 0x8ac0a8868e8247)) (q (w 0x112c1a340ff81fe 0x941ec41fd8872 0x192219cc2e51066 0x133c3d6436384e6) (w 0xb242ce43758922 0xe1e2a48a308593 0x183207fc40301fd 0x2c6213ac275050a))) (q (q (w 0x76c56d81bd04b2 0x2b341228a7d0f4a 0x6f6075820f0efe 0x8aa12cc0c9001d) (w 0xf9a142c27f067a 0xcf60778245006a 0xd1a1cdcaf5032d 0xd2c19143df85c2)) (q (w 0x5240a18a3487fb 0x45c1a34401841e 0xa9c22c8746880b 0x16c42bb88271376) (w 0x8ee2d8823a882f 0x30220cc3b107c5 0x2b7a214c5c10bba 0x105c351442b8766))))) (q (q (q (q (w 0x3be07788ec882f 0x8aa217c39f068d 0x11260a4868710a6 0xb6c26f8a131395) (w 0xee41e8445389f6 0x83c535447d8872 0x126e07589ac891f 0x70e28181c30a59)) (q (w 0x2ac2251c1af1025 0x556107815510d6 0x1872254c36107b1 0x12b622084650ece) (w 0x22a225ec4651375 0x140425683470882 0x12b4220874e895b 0x13161d88728895b))) (q (q (w 0x11fa266c501068d 0xbc441844d3873e 0x25406f44d982e2 0xf4c13889e489c7) (w 0xa7409144e78b3a 0x9c414082c88247 0x1b5c2bb86cb1562 0x9c432b429d841e)) (q (w 0xa9c23b82b5081e 0x1b644dd882708b2 0x9d455c42c98aee 0x1096212847a84eb) (w 0x202c13a44ed8712 0x22f41b8850e84eb 0x209c30286d90cfa 0xaec15382a903f6)))) (q (q (q (w 0x48c13881d3056a 0x5ac36c44f58cae 0x103c23b84591376 0x1b2c366857709ea) (w 0x5ae36a86d7053a 0x14b214ec2d5068d 0xa9c1bc44f5948a 0x145c15d82b503ea)) (q (w 0x10e413884fb068e 0x13ec3b989b30896 0x10ac214416b82d6 0x112e21c834686f3) (w 0x10c227fc1711575 0x16c40b544318c6e 0x1eec25a416b88e2 0x1ca40ba85390762))) (q (q (w 0x2aa41c282c910ce 0x6dc49042c988f2 0xaec15a801703ae 0x141e10787a5044a) (w 0xcf428382710ed1 0x11dc207842b041e 0x2b2c0cc88ac8857 0x48c124807b09d6)) (q (w 0xb2421586cd0d9e 0x16c423b840f02d6 0xa0405b87a48247 0xb260768b1e8333) (w 0x12340ba82c10f75 0x26ec36c888914f6 0x116436b85770b62 0x5d6091845b08ba))))))) (q (q (q (q (q (q (w 0x222430581df12dd 0x2aac15d41df94f6 0x21cc207827108f6 0x15dc4d985b10583) (w 0x5ac215c4e109f6 0x54169417582ea 0x1812283c3250642 0x188c56445138552)) (q (w 0xecc1c845078a0e 0x5402d85d70b8a 0xbc45918321064a 0xe462a484c880b7) (w 0x139c1388a031529 0x139e2bb85b10cae 0x48c107847b081e 0x127c483889e8aa3))) (q (q (w 0x113c24682bd0d6e 0x13ac27386d9066e 0x11642c185b11376 0x1ec2bb845b08ba) (w 0x5ac0ba81230d9e 0x83c36b85510706 0x482215c16b0856 0x1b3403d84eb01ae)) (q (w 0x11640b585b10d9e 0x48621581750246 0x2b2423c831d07cd 0x105449e412389da) (w 0x11dc55483e706d2 0xe2c212417588f2 0x48c02f81751592 0x27c3f885c50bae)))) (q (q (q (w 0x2c8c3e2409f8022 0x29415582a9036e 0x1e9415a82250d62 0x227c0cc82810936) (w 0x4843514123841e 0xf8c1d88a5482eb 0x2ca20ccc47908ee 0x15d4287885d07ba)) (q (w 0x19440cc845d08b6 0x17142e085cd0cfa 0xaac1548adb155e 0x40412280b10142) (w 0x5d407580fd159a 0x5ac0c380930b06 0x48420b8123041e 0x61c2c1809e8243))) (q (q (w 0x1d2204fc10102d6 0x27c36686b70b62 0x3ac07e810115b6 0xcc204fc12102ea) (w 0x26ca090c4e505b6 0x48e2bb84fb0582 0x72a0b5c5bd0959 0xec196417581aa)) (q (w 0x27c36a4199866e 0x17341648968813f 0xa0615481ad0c12 0x12ea160c0190645) (w 0xc8a198c85d047e 0x19742e282c300a2 0xec41b9845f150e 0x2c8c39f885d07ce))))) (q (q (q (q (w 0xb0e53b82f101d6 0x12fc26080430621 0x27e0b5809e8717 0x207a0b5c08d0851) (w 0x11a41f543dd881e 0x10960a4899a882b 0x163a215c9771225 0xedc1f5444f883e)) (q (w 0x126e4a7800e88bf 0x64224fc7b30795 0x5a458844ad8026 0x2d8420d842882d3) (w 0xf4220dc7f10c76 0x1bfa0bac3d902ea 0x1c7438587230e8a 0xdac29c83e089cf))) (q (q (w 0x22ec12243e186da 0x83c05080b102d2 0x9a4094811a89db 0xe8c30e41298132) (w 0x156616289368aa3 0xc4a2b2c4350ecd 0x4a408d83ed001a 0x27dc4dd859d04d2)) (q (w 0x15e41a28483026e 0x1c4208dc565086a 0x25fc38789bb126e 0x1c3c162859909e2) (w 0x15e44bf811b0dea 0x46e2b28093086a 0x1ba4094c0550b85 0x9a634b86ab0dea)))) (q (q (q (w 0x15e424189eb13ed 0x24c1344567886a 0x120c09e878d0ace 0xe9c2bc811b0aca) (w 0x1b4208dc43508fe 0x46c21a847f0aa2 0x40448083248237 0x10d61bf852c84d3)) (q (w 0xd1a2a8c55f14d1 0x118c08d456586ee 0x10562af84148237 0x28a22b3c00901ed) (w 0x3f22bac51b0616 0x20c22bcc1010022 0x256217bc17705ee 0x23e4304458783f6))) (q (q (w 0x11a459a45899342 0xac49445918abe 0x16564bc80fd0206 0x165e08780790d9d) (w 0x166e332804309f1 0xcfa158c28d0561 0x54459459d8826 0x40c1e783cb0056)) (q (w 0xbc25c45ab81fa 0x12e64a48101005a 0x40410a802d0f89 0x256c12182470af2) (w 0x1f2c257402d919a 0x8ac11381410a6e 0x27c38142158506 0x14e457e45bb8126)))))) (q (q (q (q (q (w 0x278c24d4425884a 0x126e18285610ede 0x83c2e0c149108d 0x171e2f686048b87) (w 0x51449381bb0321 0x17262da8778828b 0x7b22e9c92b0e51 0xd4408341ed89f6)) (q (w 0x15462348550820f 0x21ca1b6c36d12c5 0x2a8a2eac5770b62 0x175e10780a9017a) (w 0x21a22efc3af0795 0x3dc1fa45e1887e 0xbe617c84b68bc7 0xf6225bc4131299))) (q (q (w 0x11a442445ed8886 0x10b4407885e8bdf 0x17de1e385928be7 0xc42300c4431281) (w 0x2cc2e64125824a 0x119c4ef46038146 0x186e23189de8c33 0xf5230ec53507c9)) (q (w 0x2842e2462181aa 0x123459281128b8b 0x15cc56688da8227 0x18963d88ab08c47) (w 0x189e1c4842308f5 0x18ae4e582db0395 0x9a2318c45d07cd 0x10ec1a3463780b2)))) (q (q (q (w 0xc2c430463d889a 0x6ec15d45618ac2 0x12c41241c18382 0x25404c812e8c7f) (w 0x2b4147822a8133 0x476205811c8457 0x9d2205c3bb12a1 0xaac4ad42758156)) (q (w 0x3a402382028c83 0x183430285cd0c22 0x11e15d82b503ae 0x11ec23b836b071d) (w 0x8e0e4802281d3 0x49a0e4c34b05a5 0x49e1e683cb057a 0x1882101c4631421))) (q (q (w 0x10ec1e942d385ba 0xe3e06885ec85bb 0x17b61dd80cb07a5 0x43c1e980211155) (w 0x4dc221838f130e 0x18862dc89348c23 0x185620f861508f5 0x19161a0834508a9)) (q (w 0x37a327c2e10fb9 0xe5c21746518012 0x26e10e809a8ca7 0xc4a32ac4fd0a19) (w 0x1fc232bc97713fa 0xc4232cc0510096 0x1ce232dc6650b36 0xdec1bb865d8e86))))) (q (q (q (q (w 0x197e479896886f7 0x245a039c0731309 0x145c23786618abe 0x20e0e680828cc7) (w 0x4820e6c30f138d 0x7f2090c06b0606 0x25400746678cc6 0xd1a335c9e1139a)) (q (w 0x34328466d887e 0xf4404b840c8ca3 0xae40dc802c812f 0x16c43f3402d856a) (w 0x28c40f987c0881b 0x1e220f9c5770b4e 0x19ae1db89a70cd6 0x19b2338c5b103e5))) (q (q (w 0x2c42e2466d8866 0xf861b483e08b8b 0x20dc05880130efd 0x1aac05686be8ceb) (w 0xb3e00a82ce815b 0xc46188837d1081 0x16021bec3c10811 0xef43ec43c18782)) (q (w 0x104633c84108813 0x1ba438a88450d7d 0x10ec32845818e02 0xf561dc83d507a2) (w 0x164c0eb834f0bd5 0x268447c82bb056a 0x143453781ec8d27 0x28643ae41ed89f6)))) (q (q (q (w 0x4e44da450d910e 0x15e401a86228d4b 0x3ac46a8741048e 0x17be2af85ee806b) (w 0x11dc23c84131559 0x12412246239552 0x27642d640498486 0x186a35cc56d0a66)) (q (w 0x11bc1bd461b877a 0x1976237865c86f7 0x18c2088c4df0221 0xe8c310463185da) (w 0x1ad405a86f08dbf 0xa4c27887aa8dc7 0xa0c15e83c713fe 0x195616b8654878f))) (q (q (w 0x12f62dc857d0979 0x15243f481e70981 0xfe42c744c18aba 0x24c38243f98ade) (w 0x2c0a375c70f0dd3 0x14402585d100ba 0x6dc250405d918a 0x133c16f84aa8943)) (q (w 0xb3616686e485bf 0x133e2af846913bd 0x1c1a2e8c0c913e1 0x1b963888093013e) (w 0x119e1a38467114d 0x12ea376c2710f21 0xc8a0edc1db03c6 0x1b320e4c3250392)))))))) (q (q (q (q (q (q (q (w 0x9bc15641e38ad2 0x15f44fc85a30b4e 0xdec2ad8347077a 0x9be2db846908fe) (w 0x9bc2db846909a5 0x120c1ad848684df 0x120e22189b0855b 0x267a25dc1710e75)) (q (w 0xad2269c3b90866 0xa020dcc2b90372 0x184007428192ce 0xee4219875e80c3) (w 0x3cc1df88828ddf 0x14344ae8aee8de3 0x1c06068810e8a1b 0x182c32c83fd0649))) (q (q (w 0xc96287867d0cfe 0xf621fec5b90ecd 0x7c3d642e385c6 0x1eda00fc54f0396) (w 0x183c20844dd89ba 0xa9c400885a8823 0x1c8e22e87308cff 0x19e419f84f715d9)) (q (w 0x1b6066806c8cf3 0xa24066c69308f5 0xaac2e54693884e 0x5400d81968e57) (w 0x65e58586788037 0x1cbe386881d0d7d 0x1ffa399c8270e21 0x38c4b5473986a2)))) (q (q (q (w 0x186c30c83468e77 0x1244265815e8c33 0x1d262de87988e8f 0x3042b982ab1275) (w 0x54c2fc85f50bca 0x27c3744573802e 0x17e659087ce8bcb 0x732171c43f05c5)) (q (w 0x215c36641cd81ea 0x1d2e33a88ba8dd3 0x15f423681170f0d 0x1d3e1a98964822f) (w 0x28e41498593093a 0x20e429a80bd0792 0xa4e107841f089e 0x7821c8c3910b59))) (q (q (w 0xf2606b81e1887e 0x165224ec3030659 0x26ac42a4595923e 0xa3c21387b08b5b) (w 0xd9428447518fc2 0x1d760d785088eb7 0x1c3a2ddc5bb0e19 0x9cc39a45e58bca)) (q (w 0xf061e083468e6b 0x1d8628d830b0cb9 0x183a128c21f04a1 0x24c35f4763850e) (w 0x103c31246bd8d7a 0x1b32224c2830892 0x474097404f809e 0x4be3ae852a823b))))) (q (q (q (q (w 0x13a312c2830c49 0x73c284475d8f72 0x42403680608ed3 0x1b622d841880c3) (w 0x1b4a084c0310bad 0x42412044198126 0x159a084c20f0486 0x146c4e1400b8016)) (q (w 0x175e14185f88acf 0xb722d6c5ad0d99 0x153c17442dd8772 0x16be2d781f28bf3) (w 0xbcc3f88b610fdd 0x2cc051832305da 0xf02176c05905ea 0x59c515421d843a))) (q (q (w 0xa3405c858c85e7 0x1e9427686088173 0x1d6a17ac20f0562 0x17dc11343238946) (w 0x4dc22b43c18b0a 0xd141a0847f090e 0x13b6154872a8683 0x18ea2fbc55b10c5)) (q (w 0x28ec3f88abf09e6 0x14d42b780a5016e 0x28e42c787a50b26 0x213a05bc20f051e) (w 0xa3c05b858f06d2 0x14b42b687d686d3 0x3443d3472b8b46 0x1dce45886cc8edf)))) (q (q (q (w 0x121c244846b0cd9 0x2ae055860c8913 0x206a3bbc4d513f5 0x2d429d853904f2) (w 0x19c420688d284f3 0x5d23bcc55f0cc6 0x135436f417585b6 0x180630086cc8dbf)) (q (w 0x15a206dc0db0d99 0xe7c3a445698b6e 0x14644f985a48e93 0x16940e182a28efb) (w 0x109c41c41c38aee 0x33c36642a38506 0x1dfe1418838819f 0x195e1a2846d0cad))) (q (q (w 0x11da10dc21b0d99 0x35417147838826 0x20d40db831885c7 0x70613f81c10576) (w 0x8b60d0822d0349 0x1b3214dc29b0d99 0x934366415782ae 0x8be11786cc849b)) (q (w 0x1b32119c2330d99 0x8d436640d781ae 0x8de11b86cc846b 0x1b3206fc21f01bd) (w 0x32c36640c5818a 0x34e06986cc8197 0x1b3206ec0dd0d99 0x56436642498492)))))) (q (q (q (q (q (w 0x86610c86cc82b3 0x1b3214ac2950d99 0x56c3664297852e 0x95610f825482b7) (w 0x1b32129c21f04a5 0x1e3436643198ebe 0x1e3643b86cc8ebf 0x1b323cac87b0d99)) (q (w 0x1f1c36647999032 0x1e7e43c86cc8f3b 0x1b321ebc3d70d99 0x1d5436647ab922a) (w 0x1eb649c86cc8eab 0x1b323d8c9ed0d99 0x291c36647b39356 0x22604486cc8f73))) (q (q (w 0x72a3deca1f0d99 0x250c36641cb843e 0x1f1650686cc8f87 0x1b323e3ca890d99) (w 0x24c436647c9916e 0x1f3658286cc8f97 0x1b320c7c18f0d99 0x7e436642318462)) (q (w 0x5860b086cc83f3 0x138a088c1110d99 0x2bdc36644e3843e 0x17b62f686cc8fa3) (w 0x1b8a205c40b0d99 0x57c36646e3843e 0x160610f858082bf 0x19421eac21f07a9)))) (q (q (q (w 0x1bbc3664651843e 0x7e10f801e8ddf 0x1b32315c21f0c55 0x1d1c36643c98792) (w 0x1f5e47186cc8e8f 0x1b320bac21f02e9 0x87c0e145698ad2 0x87e11686cc8387)) (q (w 0x8b638482cb0e0d 0x3c216fc49105bd 0x12ba003c0070bd2 0xd6627e853106b2) (w 0x2da058c0b105f5 0xda423a40b7884e 0x2de21380b708ba 0x155217dc4190da1))) (q (q (w 0x8d21b4c57f0432 0x232214ac219052a 0x9dc3b144198abe 0x14c64d8825888eb) (w 0x1dc22f4c3b711c9 0x254c4ca46cd876e 0xfcc04b83468ec7 0xedc2a089a709c6)) (q (w 0x8c11740978d9a 0x95c29280850106 0xfb44508065007a 0x18641838aa50a8e) (w 0x24cc1f840238746 0xf630c80f70406 0x1d9c24080230279 0xf444d386cd0746))))) (q (q (q (q (w 0x3c3ba83e9076e 0xf42ad89a701be 0x2842011c6cd076e 0xfcc1a38463012e) (w 0x1b3400685ed012a 0x3d43ba400d8046 0x1b3456580c7001e 0x3242af803c8047)) (q (w 0x1b341db8023001a 0x1e92006c3b707a6 0xa3c41c40238d1a 0x10cc2f48346807b) (w 0x1bca006c00d087e 0xacc540406593a2 0x25e0dd84a08107 0x157c2be846d0b45))) (q (q (w 0x24e04986dc818f 0x1a064c5470465 0x14f41d782450cbe 0x47608e81328377) (w 0xb5c27e84df094d 0x80e1ab84f68267 0x95e272815b095d 0xb5e19d896515d9)) (q (w 0xcee26f8913066d 0x32612680c903c5 0x672126c3bb05d1 0xad43e7819d89da) (w 0xf1c51740bd817a 0xd5e20f877f0506 0x80a0f1c5b503c5 0x6a41088b150292)))) (q (q (q (w 0x77645981dc8353 0x1a42101c0d11395 0x1152108ca1700e6 0x137c0ba43c786b6) (w 0xd6c1ca834682eb 0x5d41dc821107d3 0xccc1ae856482eb 0x153c16d84e50eda)) (q (w 0x84450b80730772 0xfa43d8407382ea 0x1ce1dc821100e6 0x1b020bac985066d) (w 0x10e423d84e7007a 0xc5c24a8069068e 0x272c04e82030786 0x267c1ad8383081e))) (q (q (w 0x137c0ba83950746 0x1cc3c68a1705a6 0x1cc169800f05b6 0x40c356403d942e) (w 0x11401e806988f6 0x272c04e83a30706 0xd6c1ca83470772 0x137c16d8333065a)) (q (w 0x2b3c4e54073881e 0x19540a084550772 0x27c322831506ea 0x5d6238807307b6) (w 0xb6c0fe82150d91 0x290c04e82ff09be 0x84604e82a28407 0xb6c473847d068d))))))) (q (q (q (q (q (q (w 0xe8435a42a385fe 0x27410182110546 0x137c01e82db1486 0xe843554203881e) (w 0xb6c0ba8203015a 0x2b620784df007a 0x8aa0bac4410b75 0xc541ba82038282)) (q (w 0x1c7436086ad0c8a 0x2b40ba8073007a 0x27d404e881480e7 0x8460398745001e) (w 0x1d400e801f1395 0x27410a401f85b6 0x3c10889f50d6a 0x5d40398745003e))) (q (q (w 0x2b426f803d05b6 0x5d61db875280e7 0x101c22a82030479 0x137c00f84e302ea) (w 0x1b04151871d1486 0x1cc006803d0d5a 0x2540ba40ad815a 0x148406341759486)) (q (w 0x3c01284af0a3e 0xcdc1e3840702ea 0x290c00682a3015a 0x9626f82db00e6) (w 0x1ac099874508a9 0x272c229862b0a9e 0x94004865107aa 0x2626f803d05b6)))) (q (q (q (w 0x153c1dd833901bd 0xb6c00483d107b2 0xd1a004c4df007a 0x3c099806b13ce) (w 0x17442a783b90396 0x137c16d83d101b2 0xe5409040258012 0xeec1a381cb001e)) (q (w 0x1272039c4df05b6 0x272a056c347072a 0x10ec056807304b2 0x137c0048025089a) (w 0x7c19d407385b6 0x24012843b00e6 0x3a004c4df05b6 0xb6c004801f8816))) (q (q (w 0x2b41ce8198804b 0x5842a7875480e7 0xb6c0398024815b 0x9626f8009015a) (w 0x1b82039c47b0d59 0x1cc23d869900a6 0x274269803d0706 0x6641d2840f1396)) (q (w 0x102c26f80ad001e 0xee416d800907a2 0x148c10f4053804a 0xec021805304ae) (w 0x102c056800f0332 0x2401283b91396 0x1a201dc2db09be 0xec19980450706))))) (q (q (q (q (w 0x272c04e84d3007a 0x6641dc83d1081e 0x102c0568025001e 0x2616d84df0012) (w 0x2192012c3b9068d 0x25d4257403b8a86 0x14e2dc89c48087 0x11ec349836b1139)) (q (w 0x1a6213858f0ade 0x16ba039c6670ef1 0x196408140ad8aae 0x16e43c5834681b3) (w 0x37e2658511097a 0x422090c36b0cf1 0x186c1894109816a 0x127a099c55b0bee))) (q (q (w 0x14f409341618176 0x4ca093c0bb1086 0x1d32099c2cb068a 0x2f2018c7d50062) (w 0xa0c3bf820f1472 0xf3c1a585aa817b 0x1e443be829882eb 0xbe20ccc39d0a02)) (q (w 0x18b433e81cb8a1e 0x146407281b28407 0x11b406387970232 0x1972072c43d077a) (w 0x10dc1a389330a2e 0x16e423f8119888e 0x1daa108c3a308d2 0x1fec53f421595c2)))) (q (q (q (w 0x144445281f30926 0x157c1598551031e 0x11143c7421f88d2 0x8544a281dc8457) (w 0x546162827902a2 0x776369809f05f5 0x1e6c402836d02a1 0x83c246865f058a)) (q (w 0x17f4155851282a3 0x1404680490e9a 0xecc43a4049841e 0x215210ac281047e) (w 0xbc547401d803a 0x4619383210022 0x442017c41f1011 0x69c36541118012))) (q (q (w 0x56e0ad86ca834f 0x316062821b0465 0x8f64a3876508ed 0x1842033c0670d95) (w 0x68c365425781a2 0x1b3c1c686948347 0x9e61e2849884b3 0xa6615582a91601)) (q (w 0x91c151c2eb05e5 0x2b7401d82a711aa 0xb4e2ae851101d6 0x8d216dc67f0b49) (w 0xd941a342f38f96 0x2bc2f942f9880e 0x5ae00b816a85ff 0x472018c74d0062)))))) (q (q (q (q (q (w 0x6c414d807d0132 0x13cc39c893680fb 0x4762de822a8133 0x1e0a0d8c5b913dd) (w 0x13ac365422b87f2 0xad411183cc862b 0x19dc0d684a5152e 0x251c4ab8639120a)) (q (w 0x83c0b782c5075a 0xce62af86568447 0x100210fc5b3043d 0x16c40e1433b828e) (w 0xd2e24684b88387 0x1b2a127c24f0d95 0x81c365435d89d2 0x55e0ab86ca840f))) (q (q (w 0x1b2a1bac4e10d95 0x135c36543a189a2 0xee626d86ca874b 0x1b2a104c2090d95) (w 0x66c3654205840a 0x1de03b86ca8337 0x1b2a03dc07b0d95 0x1bc365407180e2)) (q (w 0x18e03186ca80df 0x1b2a035c06b0d95 0x5ec365415982b2 0x5f60be86ca82f7) (w 0x1b2a0bfc17f0d95 0x1d4365415d82ba 0x92612486ca80eb 0x1b2a0cfc19f0d95)))) (q (q (q (w 0x68436541a5834a 0x60e0c381828343 0x5920c0c1870301 0x61c1054165830e) (w 0x9460c382508417 0x12aa0c3c18704a5 0x109c214425382b6 0x6021ddc091101e)) (q (w 0xdd412943c583de 0x2fc4c88010879f 0x28bc0a580910512 0x1dac58587f30fde) (w 0x46486841f058a 0x246127835d0ad5 0x226a0f1c55703c5 0xfe4066424f86ba))) (q (q (w 0x1d92066c47b06d6 0x1fc42c443d5896e 0x11da1a5c34b12ba 0x6041d243e9819a) (w 0x14442a484bf0992 0x8140d943f39376 0x16c439343f9840e 0x9c439384f10b3e)) (q (w 0x1a1c1108685081e 0x524162871b0ed6 0x17c400181528803 0x9fc2e785cb01e2) (w 0x89c114840304e6 0x904084824302ee 0x107c4ff40f1841e 0x1ec18a833482ef))))) (q (q (q (q (w 0x268c09983468453 0x4ce2df82ad10de 0x90627e82e1095d 0x3ac39f84b3105d) (w 0x5c0a942ad8a72 0x101c04a83d882a7 0x1ac03a8347001e 0xcb4199839d072a)) (q (w 0xcb64bb8346812b 0x26c200fc7c3003d 0xb741a343338c7a 0x45a1cec0db0f4e) (w 0x17a419989770876 0x26e08a809a822f 0x45622682e107b1 0x23f2170c2a70c99))) (q (q (w 0x237c285853b0f6a 0x131a201c17106aa 0x69a0bfc30902fe 0x57441943098412) (w 0xcba0aec3a10922 0x239c16a83d1078e 0x17a41db8977068e 0xc14249837c865f)) (q (w 0x240fe821b08c2 0xc1c3e387870f96 0xedc2af8755065e 0xa7404a41fd8bd2) (w 0x157c4bb899507d6 0x25618a85e9076e 0x17a416a832b0659 0xc1c01b8994853b)))) (q (q (q (w 0x157c0fe829d003e 0x7f62248716803f 0x1e5214ec2e510a9 0x56411b42e585ca) (w 0xefc3c340d381a6 0x946128835c8657 0x8ca00ec0210039 0x9243d5821b02b6)) (q (w 0x69c13081a2865b 0x98610381a68347 0xcbe1f2836f07c5 0x237210ac2390429) (w 0x8e60fd8649035a 0x1a3a037c06f0611 0x10d2002c0050142 0xd6c3be430986ee))) (q (q (w 0x140451e85990f3a 0x15ec249436f8aee 0x229420488d104ce 0xd1c23689bb031e) (w 0x157c331857706de 0x1c62133c71d0b76 0x23444dd82a715aa 0xefe2bb85bb08da)) (q (w 0x2d4c0a481270e2d 0xd1c20687030176 0x49e2dd8663077e 0xa2c138825b0e2d) (w 0xd1c09386c10f22 0x198c2bb8267077e 0x124a093c71d0b76 0xdb44cb41498baa))))))))) (q (q (q (q (q (q (q (q (w 0x99e24685591206 0x5fe18a851102fd 0xe40d98157034d 0xdec297403982f6) (w 0x5f4098417b8a2e 0x5c43e94131874a 0x205c16382e68517 0x9ac2a483f9094e)) (q (w 0xdd427d87811302 0x15c1008ad884d7 0x81424582b680af 0xade1d285150262) (w 0xce40d888a9085d 0xb9e1cb8340858f 0xd061ba815b095d 0x157c23484cf1411))) (q (q (w 0x284408281a286db 0x28541da82d908ae 0x8a403d83070f0e 0xe8c2af8469062a) (w 0x1d9a082c1370de2 0xd0208cc4690232 0x82a16cc3df09fa 0x4dc54e41eb83d6)) (q (w 0x2ec17386c9068e 0x130205dc70b0dc6 0x7162888621038a 0x117c2d4837f06d9) (w 0x2a6a105c469076e 0xbac28580e10e86 0x5c42fd828b048e 0xe40cf428b88d2)))) (q (q (q (w 0x132401f8a9a8073 0x14443a1855d07e6 0x67e23489bb0a92 0xd1c1cf85050a59) (w 0x268a0cfc19f0616 0x1692183c5e10d12 0xd1c3b885450a96 0xdee02985a908ca)) (q (w 0x2f6110841f0179 0x19d4396827f0e75 0x1a9c4b387370e6a 0xfaa1bfc20f0df6) (w 0x16a42a589e912fa 0x5221dfc55f0b4e 0x63c4528555052e 0xdbc1a3846d077a))) (q (q (w 0x157c2bb86630b62 0x99e1d682668293 0xa5e141841f07d1 0x88c0ea80f10e3d) (w 0x26cc15387d50572 0x201c22c840f1172 0x16c42c18033071a 0x4d403f834681e3)) (q (w 0x1a6c072820900ee 0x16c42c182230d86 0xdd409140778cc6 0x3c403b407f8b62) (w 0x157c4e9807f01f6 0x88c38740778d9e 0x160c01980770dea 0xb14133407780fe))))) (q (q (q (q (w 0x1bd4387894701e3 0x1fc03b81490e22 0x1b7203bc0330b06 0x56c0fc4123852e) (w 0xae40ec86c50e3e 0x19e430781d30556 0x1f3436741498492 0xdac06682890292)) (q (w 0x268423d847711f2 0x92436e841f0c2a 0xd0203bc0770246 0x1cda0a4c4f1057a) (w 0x88c35786c30dda 0x1f6c2d8858300fe 0xdfc3318339068e 0x54403f870e83ab))) (q (q (w 0xdfc0ea86ab0e22 0xd1a0a8c0770066 0x198c19c81d586de 0x1792111c5b10abe) (w 0x1bd403f894701e2 0x160c0a882230e22 0xa1439d407f8066 0x48e03f812281e3)) (q (w 0x24b415e848b04a5 0x524357415192ae 0x1d945858b0915da 0x65c11e41498066) (w 0x1854019814900ba 0x11ec23b836b1342 0xd2c3a7405d883e 0x2c2457680a30166)))) (q (q (q (w 0x1bec35387650b56 0x11ec23b836b00ba 0x107c01986151342 0x1dc03f81230dba) (w 0x1de1fd8b3880bb 0x10c41548a2101fd 0x5bc03b85eb0c72 0x25842f54077841e)) (q (w 0x8ac154819d0c46 0xa0c4de81c10c4e 0x2be400b820f12ce 0x1c4007407f8fca) (w 0xa541028039034e 0x3141ba80cf03f2 0x6b201cc15b0492 0x11d415d82b5012e))) (q (q (w 0x1b42059c33f0c72 0x178a02ec6d500ba 0x15f41de8313080a 0x3162af83450686) (w 0x1834304860301b1 0x233431f82b903b2 0x20e04181f281b3 0x11a42dc83390176)) (q (w 0x2ee02e87a50abe 0x2ec07fc1dd0db9 0x140c540859e8177 0x27da091c5b90cc6) (w 0x14641a381b304da 0x1544331811d0246 0xb9c0bc411d8b22 0x11a42dc8339058e)))))) (q (q (q (q (q (w 0x9c408e86dc8247 0x2ee07f805d0176 0x11a42dc8a05077d 0x1b4a05dc0bb00ba) (w 0x2ee05d811d8066 0x87c3318a8104d5 0x2ec02e86dd0b72 0x225c3e486c28293)) (q (w 0xd7c1e782b50512 0x153c1cf81b1081e 0xb9c153836d068e 0xce41248123077e) (w 0x17423480bb0b72 0x742091c1490b06 0x15f41a385050102 0x14c44a85a702ae))) (q (q (w 0x2062af84690b72 0xd641a38397140d 0x5e62dc837502b6 0x22520cbc29b0101) (w 0x157c23485b91406 0x48e09186a2833b 0x67410384a3032d 0x17405d82ff0d6e)) (q (w 0x1b620cbc1230292 0x20206cc2a701b2 0x16e406c8895040e 0x9dc35b855f08d2) (w 0x65c13882870512 0x52405d805d0246 0x17601986d30d9e 0x157c23485b90105)))) (q (q (q (w 0x17602e86d08103 0xfaa041c50b11f9 0x6641a340bb8a96 0x15dc2d8866301ca) (w 0x2f436e40d98abe 0x274c35b40e581b2 0x39636a805d01ca 0x121a091c74b01f9)) (q (w 0x274c1d185b9014e 0x174072846908e2 0x65e3318a808293 0x1b220b6c16d0fc9) (w 0x65c4e9816d0232 0x52423485b90ece 0x121a072c05d01ca 0x1d9c0cb83a3020a))) (q (q (w 0x1b42082c4690b72 0x1a0c0e540e581ca 0x396072811c8233 0x1b420a4c4f313fd) (w 0x7042b940e581ca 0xbfa0b6c7e515f2 0x63c20441978512 0x124c1a3846d0333)) (q (w 0x198c2d8811106de 0x56400741118abe 0x3d407981a302b3 0x55c13040f58492) (w 0x68e08886dc833b 0xbc1b583ff0c2d 0x185423b847b1342 0x92407a810d013a))))) (q (q (q (q (w 0xc54351841f00f6 0x2c2400c82d6805f 0x26841b5876502ea 0xbc47787e30c2a) (w 0x6620f8033062e 0x34c1f6832b0ea5 0xbe03d824901ea 0x1624307862f0231)) (q (w 0xbc358848d12ba 0x11641b580cd04e2 0xc5c23b847b1342 0xc5420f88f90066) (w 0xd2c36c402f8032 0xbc4bc85950146 0x1b540d1841f0032 0x6608e80e500ba))) (q (q (w 0xbe072811100b9 0x28e02e81050d45 0xf2c07083a91105 0x2be36480af01fa) (w 0x84405781970d6d 0x28c2dc8767081e 0x6402e8469005e 0xaf40214019823a)) (q (w 0x64368402f9022 0x10e019870c8033 0x182202ec2791021 0x7b44d940a38246) (w 0x1b741ab86d4815f 0x33600c80af074a 0x16c406382db068d 0x157436e85770cc6)))) (q (q (q (w 0x39600c83a50a22 0x1c5c162805d0b09 0x2be43f280bd0dee 0x39405ec283041e) (w 0x10ac24d40cd819a 0xc142888777074a 0x1ab207ac9190a9e 0x39414182930e6e)) (q (w 0x6406680f5062e 0xbe41c3838a819b 0x82429785290732 0xb1415b838d0d2e) (w 0x1f0405784590e1e 0x1c3437a85b1104e 0x14442ae80930dba 0xd5a057c019074a))) (q (q (w 0x2bc02180bd074a 0x8ea057c0cd0032 0xc0435e8347087a 0x2ad4153817313a6) (w 0x144436e85b1104e 0x1b5205ec019074a 0xc5c05e82830526 0x10ba057c0cd015e)) (q (w 0x26ec2a481c50aea 0x2f625e85b908d2 0x1994017840f0249 0xf02017c5b90b36) (w 0xbc38782c500ba 0x1f940a086ab026e 0x1b741418af90fbe 0xcc37a81dd0b02))))))) (q (q (q (q (q (q (w 0x288a017c20f017a 0xbc1d186df038a 0x2bc2dc85110aba 0xd1a017c019074a) (w 0x198c2d8836f018e 0x6cc10c823280bb 0x1d1c0ad8131004e 0x1b72013c3a50922)) (q (w 0x2be2ae851100ba 0x81415c87e905c1 0x13c429581f5040e 0x11641b5876515da) (w 0x23bc23b86150706 0x33620f83a50a22 0x6401780af07b6 0x8140be81a4815f))) (q (q (w 0x2bc36a40e5874a 0x2bc17d86dc815f 0x6cc10e800e81eb 0x195416f8131136e) (w 0x1574248874702b6 0x332082c17f074a 0x10c07a80190066 0xacc0ea4043815e)) (q (w 0x66c01340af8b72 0x157427c8179020a 0x16e416d4027897a 0xbf41a3839f038a) (w 0x12f42dc80af004e 0x642ae8511074a 0x1772013c043005e 0x5c060803109da)))) (q (q (q (w 0x10e0a78049005f 0x1262ff804d0fe1 0xad2013c0270da1 0x100a026c2b906c6) (w 0xfbc1f6854b05d6 0x2a42ef40af8abe 0x33607080ae8183 0x15c422740f5891e)) (q (w 0xa9c041410584f6 0x20e0b8824709fe 0xd1a086c3690365 0x4462a5857d0ac2) (w 0x20c175854b0829 0x2bc07084690976 0x33404140af88d2 0x20c17580ba8107))) (q (q (w 0x1fd2041c55f0bf6 0x200c11c818d0c06 0xebc29f40bb82e2 0x12b40ca40cd842e) (w 0xb4208cc23f0592 0x84c1e68abd083a 0xc05483af0182 0x2a639986dc8007)) (q (w 0xc6c23c837306a9 0xc1e68a5f063e 0x1c30f83af0182 0x50c276860f144e) (w 0x123c0b8802b0322 0x2dbc15582a915b2 0x209c36e4003841e 0xa9c01380030db2))))) (q (q (q (q (w 0x2d74051400387b6 0xaa40138003016a 0xdbc46940038556 0x157c2d8891d0cc6) (w 0xa9c00186dd000f 0x28bc15884108007 0xa0c107822102ee 0x28e2768a928057)) (q (w 0x4c0518287146d 0x4e56c81710322 0x185423b812108f5 0x107c15582a90c1e) (w 0x1b6427c86d68147 0x164c0df819102ce 0x107c00980a3050e 0xaa415580030056))) (q (q (w 0x33405f4013804e 0x15bc1ff84970036 0xdac2f583d5075a 0xaec144847708f6) (w 0xaac15484ed0bba 0x4c337890d083e 0xc015841f07b6 0x4e01382a90556)) (q (w 0xaec24a82870145 0xac1ed8013009e 0x9c15482ab0006 0x2341224003823a) (w 0xc36a4013842e 0x6e05787248007 0x9f42c5840f08fd 0x1b62051c39f0692)))) (q (q (q (w 0xd1c00d80a3117a 0x142c288856d0afa 0x164423485a90b4e 0x9c02985b90abe) (w 0xa9c15482ab0da6 0x2252051c0030066 0x1b4c2dc855f08d2 0xc01980a3036a)) (q (w 0x5a2001c2b9054e 0x107c3ea81050182 0x13e42cd83c48147 0x49c2d8871c816b) (w 0x30610782b0817f 0x33648e83dd1365 0x11ec07483850cf1 0x1834307864b0c2a))) (q (q (w 0x662090c41f11f2 0xdbc02e83470b42 0x1b742d88663000e 0x4600880e88247) (w 0x2b5415380cd0db9 0x1e72066c6d9004e 0x157c2ea805d0a32 0x33606686dd01d3)) (q (w 0x9c36c88e90dad 0x157c06684930246 0x1aac096810a819b 0x1cdc35f80e1013a) (w 0x274c0c3848f0f4a 0x42e13880330ac6 0xad422c82a7135d 0x42c044879d0e5e)))))) (q (q (q (q (q (w 0x9c2ea89b304e2 0x171a044c5b10066 0x143c321867d0376 0x23a445e848d009e) (w 0x5c4044870f06e2 0x2fc06687110dba 0x9c00181f703f6 0x75c01540898066)) (q (w 0x9945b781050146 0x1d74008402b883e 0x4843258495121a 0x8040fb88f90c92) (w 0xac20f82650066 0x1b54008c0270006 0x140427a402b8112 0x19840638459068e))) (q (q (w 0x14440fa85b10cc6 0x297415781088113 0x22436e40a384b6 0x1d7a044c02b0006) (w 0x28c22c872f115e 0x15dc2d886eb1376 0x22405486dd016a 0xcc01584b10006)) (q (w 0x4401380bf004e 0x6c04080118daa 0x1b7200dc0270022 0x4400d85110aa2) (w 0x12f40cf401b81fe 0xae0d785b90a22 0x16e415f80830d39 0x25ea041c469004e)))) (q (q (q (w 0xaa415782ef04c6 0x5c414585fb054e 0x157c0fd81f70d62 0x2ec36c408988d2) (w 0x20c00d85b90112 0x4400180270402 0x28e05786b08113 0x1b12044c0890d9d)) (q (w 0x65c0448211015e 0x80400d80830146 0x20e01380110006 0x2904117877302c9) (w 0x163424281ab04e2 0x13c41b2842d106a 0xd1c1cf852d0e56 0x1fa40f784c90616))) (q (q (w 0x132c2a4854d0ada 0x12f44dd802b0b52 0x158c0418511017a 0x80400d85b903ea) (w 0x11a42af8003004e 0xbd2001c11d0022 0x4615582a90506 0x1b431c845d0419)) (q (w 0xaac0d686090232 0x21344d488cf04ee 0x1b4200dc5870402 0xc457c40038006) (w 0x259c07880fc804f 0x1fb420c402b841e 0x184a018c2eb063a 0x9c3f2408380aa))))) (q (q (q (q (w 0x198c2258670804f 0x17aa044c55f081a 0x1b3c0eb86270552 0x1fac0e082b50456) (w 0xd9c36e80a38506 0x157c22f89df0626 0x224054c003076e 0x7408740af8006)) (q (w 0x11542d6800f025a 0xce44ef832d06be 0x1e543e280d70492 0x1a200ec3b70abe) (w 0x7435140698512 0x1b540018089015e 0x540028082803b 0x161c2895704d2))) (q (q (w 0x1b74367807f0db1 0x1e94139802a802b 0x5436a402b8cea 0xa00ac0030112) (w 0xfd203fc6dd0112 0x682041caf1007e 0x962057c15b06ea 0x2bc1fb80630eca)) (q (w 0xa5412083f9068e 0x1b3c0ad837502a2 0x1432031c00301b6 0x23e423d89a10062) (w 0x123449680b30826 0x2ee313800312ba 0x10ec062808300c5 0xedc2af83db068e)))) (q (q (q (w 0x56c00183750482 0xfc01b80ae80c7 0xb0201bc30d07ea 0x40c134825f0062) (w 0xedc2af83c30202 0x4ac17940838006 0x6bc1188085010e 0x6143ab81f10732)) (q (w 0x11402a80af0d2a 0xfe403180370106 0x2ec36b815b052a 0x1adc31380db0c7e) (w 0x3ec1db855f0d9e 0x1fc36c80690006 0x5636a8015003a 0x24dc48181bf0a19))) (q (q (w 0xa9c0b38390803b 0xfd4070874d105e 0xedc2af851b0616 0x1e4c49940378006) (w 0x17a419981170f0e 0x163c35c86d880c7 0x109c14782b5054e 0x18c36e86d50d6e)) (q (w 0x54042c3eb05d6 0xc04483b70abe 0x59c01d84c2810f 0x384121882f054e) (w 0xedc2af81cd07de 0xdc1078003121e 0x70415580048177 0xa0c4de82bb0146)))))))) (q (q (q (q (q (q (q (w 0x1b7405d86a30d9e 0x144404483b70abe 0x1b54001890f074a 0xdf42304005810e) (w 0x1f2c03187c70436 0x277c1f584930f0e 0x157c043c0090f86 0x1400a8089076e)) (q (w 0x4fc08740158006 0xed416e807100de 0x27541968347001e 0x1e5406b824913ae) (w 0x1be1d283b7039a 0x193401d81310fd1 0x1534326403b8a22 0x55c251829b046a))) (q (q (w 0x243c03786a28177 0x26c0ac406f8006 0x74c18781b3052a 0x23340708a7907ea) (w 0xa9c01682b90372 0x36c1db855f0076 0x14402a80bb0006 0x18fc35b808301b6)) (q (w 0x1b7403786cf00d2 0x1400a890f0112 0x432002c6d50006 0x13e4248874702fa) (w 0xc241ba8322802b 0x168c2bf83f902f6 0xdb410585171152 0x117c0068089076e)))) (q (q (q (w 0x2f2016c5b90abe 0xc002802d074a 0x4600885d6800b 0xb602c839b0fe9) (w 0x38c2e681ad0099 0xb441d818d03f6 0x1e82016c20f0162 0x2a401b864d0afa)) (q (w 0x384044874d054e 0xfbc079800f01aa 0xc1db855f13be 0x59c0b88634806f) (w 0x96c01786af0026 0xa0c57c87e500d2 0xdc06080030786 0x1be2017c07f000a))) (q (q (w 0x4400240378892 0x212017c07f005e 0xedc2af802f121e 0x1b0a017c0030112) (w 0x1124357403b8892 0x14601d8751009b 0x1ada017c02f0da9 0x1b64034830b0c7a)) (q (w 0xfbc17580e10976 0xedc2af845f0f8a 0x1403f802f0006 0x179c31440558d46) (w 0xc400081c90186 0x18dc41d8083011a 0xf0c2af80690fea 0x125402c8003076e))))) (q (q (q (q (w 0x15400283db009e 0x6367807f005e 0xedc2af890f010d 0xc03f85830002) (w 0x1b72000c6d5005e 0x3843a682a70b22 0xbe00180010bde 0x35414e84490dad)) (q (w 0x133c00286f1001e 0xc60018001076e 0x15843f2866d11e1 0x41db80310d62) (w 0x1401780f50006 0x17bc07080051076 0x1b62017c0030002 0xb9447c86d7003a))) (q (q (w 0xaf417586f1001e 0xd1c2b0836710aa 0xf4c207843313aa 0x157c22f84cf0f96) (w 0x7600183b70002 0x290435886e90805 0x15843008563003a 0xaf43fb888d0dba)) (q (w 0x27541a382eb10aa 0x133c3e583d30866 0xbc1db855f08be 0x1b3c00180050002) (w 0x60018001001a 0x11b41a3840d0005 0x252a002c00108de 0x10341a3401d87be)))) (q (q (q (w 0x1600286dc805f 0xc5c36a87310145 0x14000846908b2 0xedc06b89d48063) (w 0x1be1d2897280ab 0x2ca03fc0550d45 0x1bc36c895d091a 0xe1410483d706c2)) (q (w 0x1adc20784130706 0x1a423b847904b2 0xc5c1a484590dae 0xd1c01882d9000a) (w 0xc000846f08da 0xc600084690daa 0x19cc0d482831619 0xd1c1a486070c72))) (q (q (w 0x11e41c2846f08da 0x116401884770826 0x1fc037c0050002 0x4237846d068e) (w 0x74027407f8006 0x11dc037809d081e 0xc1ed807f0fea 0x4236846f08b2)) (q (w 0x423486d50062 0x1ad447386a6803b 0xc5403d87ae8063 0x1fe00e86ce80df) (w 0x11bc236834700de 0x20e35180030002 0xde0688115006d 0x116401b889d0d75)))))) (q (q (q (q (q (w 0x4237846d068e 0xde0028003003a 0x1422c889d0075 0xd1c01b876f007a) (w 0xc000846f08da 0xc4004804c800b 0x11b41a3801d0d4e 0x14001800108de)) (q (w 0xf1c3b140058106 0xf4406d87cb0f0e 0x239c16a89d50816 0x15435380318f86) (w 0xc1db855f000a 0x11bc236834708d2 0xcda002c01d0002 0x2740818045062a))) (q (q (w 0x11e4207838307b2 0xb54002845908ee 0x4237846d068e 0x1b7201bc07f0006) (w 0x3841f8806300a2 0x283c1ec809d01fa 0xedc2af8477081e 0x239c00280fb08b2)) (q (w 0xd1c01b807f05aa 0xc000846f08da 0x14018807e800b 0x11a400183b70abe) (w 0x4237846d068e 0x11441f86c0800b 0x25435687af00c6 0x1437b806f062a)))) (q (q (q (w 0x11b41a38469003a 0xc6001800108de 0x290c207809d0efd 0x7f4473871d141e) (w 0x7437b88e70e3a 0x11bc23683470006 0xc40008469000a 0xc41ce801e8063)) (q (w 0x11bc00e80050dee 0x6001800108d2 0x1332002c451068d 0x198c3ac80ad08da) (w 0xd1a00fc40f003b 0x239408b85310f4e 0x1b6a018c3b7117e 0xa8437c4037849e))) (q (q (w 0x1bec19c846f07be 0x27415e82cb0fea 0x1b4433589990f12 0x103c01b841f0db6) (w 0x1ac201dc6db13a2 0x1b0a026c6c501a2 0xa8426e86af01a2 0x26643c482bd009a)) (q (w 0x1b6c01d86d10596 0xdc207841f084e 0x1c243bc87268077 0x1002026c03b081e) (w 0x1c82028c6fd08e2 0x36439380511366 0xec3938037081e 0xde02684210d8e))))) (q (q (q (q (w 0x1b72026c1350f51 0x7e01d8037003e 0x103c13740378daa 0x4444dd4037806e) (w 0x6c42dc836d073e 0x103c234803b9152 0x1c6c384800d076e 0x1a7a028c01f006e)) (q (w 0x84435286fd0252 0x103c02884690d66 0x14601b801f0e36 0x14409b846911d5) (w 0xdc207801f0e36 0x1d2408d846680a3 0x3401d40558b7a 0x1c9c2168709076e))) (q (q (w 0x14423486c700aa 0x103c01b801f0e36 0xd1c25e8338803f 0x6c445483a3073e) (w 0xc60738030806f 0x1e12017c663005d 0x1b6c2da889b04a2 0x1c942e1871e8077)) (q (w 0x1b742e086d680a3 0x226c017835d041e 0xbe165833909ba 0x14433180050039) (w 0x1c1c38f842503d2 0xbc16583390df6 0x1b0a002c09109ba 0x142c45e870502c2)))) (q (q (q (w 0x114451e82710386 0x198c00e834706b6 0xce426e85b50ab6 0x189436e401d8596) (w 0x1374017801d0dae 0xec4e880050122 0xff2002c01f0db6 0x1ac007401d8886)) (q (w 0xf436b401f80ea 0x1b6c16586d8805f 0x1461ae87b68077 0x16d44aa40558db6) (w 0x141a031c2cb0df6 0x1b4125406b88e6 0x93400740758486 0x1b6c26e86d680ff))) (q (q (w 0x116c22e81de8107 0x1b4c4708082810b 0x1601d8055000a 0x1bfa01dc57702a9) (w 0x18c37c803b0b86 0x16d42ab84dd13a2 0x1602a80050db6 0x71a01dc6e50e49)) (q (w 0x6f4075863f0b8a 0x40024055841e 0x1c42041c6d300c7 0x15404140878002) (w 0x4369402d805a 0x226000870c80ab 0xc92046c20f15fd 0x21740ed83b11256))))))) (q (q (q (q (q (w 0x2b34156873f0e7a 0x20c53b82f101d6 0x106a016c6a3005a 0x41c29985350ba6) (w 0x3b451c80b9029a 0x83c59182850f9e 0x26f2048c28d05e2 0x2be400b8a27042a)) (q (w 0x2561078b230fca 0xe242118b7b0641 0x24430e80b88137 0x159a048c2f1041e) (w 0x28e2dc865b016a 0x2a63e781530f49 0xec002841700a9 0x232056c6dd00c6))) (q (q (w 0x83c4b3827f04e6 0x6dc154808c8163 0x2c415d82b50f9e 0xae10789670056) (w 0x437a408d815a 0x19d414c8100815b 0x6dc0d38045137a 0x95415d814103ea)) (q (w 0xa0c002856315f2 0x21c05683b9011a 0x11a016c005005a 0x6f433a82a90142) (w 0xb40e089bd0506 0x1672015c02b011a 0x22a454f402d8846 0x1adc0f08443003a)))) (q (q (q (w 0xff417e866c803b 0x232023c3150012 0x12008c02b0022 0x2244345402b8006) (w 0x7e18a801f142a 0xc1c10487930279 0x1b7c00f82fd068e 0x2418a84bd0b72)) (q (w 0x4600886a2803f 0x26ea046c1dd0e29 0xe4c19a40a1838a 0x1bc1a340ad8f46) (w 0x1ec0568003097a 0xe940088005062e 0xb8c2fc40ad8e22 0x144417e83470716))) (q (q (w 0x27400184bd0aba 0x4400282830f4a 0x2b42c18711074a 0x23603186d5011a) (w 0x2861cb846b0141 0xe84056865b0b72 0x14000808d0e22 0xd1a044c0050112)) (q (w 0x222c0378301097a 0x14008800300f6 0x2742a787a0811b 0x144417e87e50716) (w 0x23436e84bd0aba 0xc04f83db074a 0x22600280890daa 0x4404e80d10045))))) (q (q (q (q (w 0x16e405080de8047 0x22436a83a1011b 0x1bc34480468113 0x22604486d8808f) (w 0x4407d80b702d9 0x2be405b87e50086 0x10e044801101f6 0x12c404f80a18dba)) (q (w 0x2b600280550786 0x4407d833d06f1 0x83c1138225002e 0xae056802a8163) (w 0x183c31c802d0291 0xaa40d6845d08b6 0x5bc14180270162 0x4407d896702da))) (q (q (w 0xf0c02180b7041e 0xaec0db80a8804f 0xcfc2fa8ae90f9e 0x259c1c480851592) (w 0x10e22d845d041e 0xd44035848d00ed 0x10c02d8321100e 0x2c8c00880fb08ba)) (q (w 0x10e178820f12ce 0x16c1f083890f75 0x1ca457d838d0762 0xec37f89670086) (w 0xac00880fb004e 0xee04f820f0786 0x4407d80910129 0x27c36e80890d9e)))) (q (w 0xa0201dc6d30076 0x29415d89bd036e 0x1e943e78017003a 0x284141820f0046) (w 0x9c36a83c3013e 0x1b4c04f86dd0076 0x4002802b0032 0x17800a)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1761401),(1,1736825),(2,983093),(3,139102650875956),(4,15369674953),(5,10201784453),(6,123709488275657),(8,1245237),(9,2550308883),(10,9076838541687196647464),(11,434216),(13,563003285574066193),(14,1013427027636813852),(15,76170850044910719456182312),(17,138552760508469),(18,117112150016204),(22,1837537373954220110),(23,117111478493284),(24,118211795820701),(25,8120885333),(26,391859351230578713),(27,15101296855),(28,1031410636598706216),(30,125908377215129),(35,9298172440177250869288),(36,14647174209518815985668),(38,7416298266895443984529),(39,8412152194057900466201),(40,2039848),(41,15101190334),(42,991318),(43,56629748113425),(45,31133049948873631759269904),(46,1139545961628622900),(48,48362825751357528080531601),(49,1761333),(50,136903425425480),(51,84121834545192),(52,8389402653),(54,53332421566486),(55,959379434061897768),(56,84121834528808),(57,16980304085),(58,29319661210446138681163798),(60,110511187370000),(61,110511187370024),(62,52291945363584463420923956),(63,8412674674293281439876),(64,16980386007),(65,704565),(66,31133566534280987074461769),(67,126451958202454),(70,127558852845793),(71,88520953921552),(73,8322211925),(75,55531914272813),(76,563017030543646797),(77,4612122909927340032060),(79,16980287575),(81,8523427210077901750313),(83,88520954478620),(85,17531121683041232512786438),(87,8449401510561984184360),(88,3468379745208492269596),(90,127008962502697),(96,68723033874473),(100,9445854452216728027188),(101,117107988783156),(103,86321931657268),(105,6936804518167793008680),(107,117108257234996),(109,117108525670452),(110,117107988668468),(114,1040432680737505320),(116,139103590604852),(119,47832111587335),(137,56631627317295),(151,623993719446414914264226988207),(153,1121520017173307552),(162,463926289976598566),(173,125905154768936),(174,1040457422299242536),(175,1044961022799355956),(177,47833655091225),(178,1026915284114505769),(181,25388807397082652425232390),(192,95668719894569),(193,126455515504681),(195,136351857418281),(198,2751668231),(199,1153060607727394868),(206,8560118007649551155240),(214,27112497196),(239,31133566502751391032377417),(241,16711360564),(242,127007486189734),(245,797231701709414441),(255,4026900497),(257,118478530792912891006222382),(268,12550823988),(276,936859236700463144),(278,116556286443604),(281,828760198978109492),(283,846777896022474804),(292,101715093651496),(299,1013427026496037017),(302,9298064345537507721318),(314,184663529318686726),(328,7416311777694326095888),(330,842263300809064500),(335,8560226109437932413063),(337,127558851551271),(353,463923544016363545),(357,2040039),(358,9187491968584946090036),(359,11953868503918762827785),(361,1044962122041843737),(366,120410818715796),(372,8412674679794329354372),(374,2535551290641667342254957390012441),(379,56630687506439),(382,1135034664748851407),(392,75566940487878873294815366),(394,15638011944),(396,990909030103982132),(402,274849892430316626941518749714),(407,47834259382294),(408,495452589698629695),(413,26296276637646806627688466),(422,131398552559657),(439,1153060609338220596),(442,15638241320),(445,9445804946159958565054),(455,1013427027301343385),(466,15638257704),(476,128108608430120),(477,2535541386214584808419358486347780),(479,9445768915713806368958),(484,8301994212603360124980),(508,12483698728),(516,9335160511064878801074),(548,959335446885081129),(570,224858516987950),(577,1013427027636887685),(580,1153045213960863904),(583,56628405936150),(593,1564845),(596,1067474072261730452),(602,495452590436966473),(608,9261337509272361509036),(610,463922444773285961),(615,123709488251015),(620,463918595274252313),(622,2040037),(631,9150634525732254580777),(636,15504023718),(646,3800484185632183631916),(654,8523413684433733386406),(692,1121531562246217780),(700,1677901829),(707,8388976681),(708,217711691661358),(715,6789122479188066500624),(717,15504023687),(724,140753462083774),(740,16711753912),(742,222652312633348),(747,68723637919785),(748,3252489),(749,3350793),(757,3320765255823988736044),(758,120960574447668),(759,123709488275606),(770,216057927548972),(772,217707194990636),(773,216060075294796),(774,222105241501740),(775,224854020571180),(787,68725986926665),(791,3252551),(792,436896997912944662),(793,3318087),(797,217709342736460),(800,385046),(803,1108012517094400166),(807,1031448024021835924),(809,15101280465),(813,1040457422366949576),(817,16980304079),(818,15504023750),(820,98530332314965985013850118),(829,139103322153108),(832,69218862368708617372147772),(879,127008694149296),(883,9187433413538822389784),(887,1013430326977044532),(896,7859141725703172726920),(913,53332153065545),(926,463922444504735766),(928,5838675988),(929,140753462083795),(931,127008962355252),(941,1135037413527888044),(944,140752992264399),(948,1135037413527748797),(951,959379434061930649),(957,689132662241525788),(966,959382182505422900),(972,828760199582089268),(975,1022418281489924148),(981,1026937826451808308),(982,7859141735599918260276),(985,7268863942936511954996),(988,1153058408234164276),(990,7859141735599247138868),(991,8389001245),(999,4026966052),(1000,7859159753297231028276),(1003,990909030104014900),(1010,8389042196),(1016,218254266122244),(1020,10133946406),(1040,8389115933),(1044,14361501719),(1045,1024059),(1047,3557081110),(1059,68723033915428),(1066,118211795779732),(1087,495452589698654246),(1090,14362534021),(1092,463926292795432998),(1097,68722228437009),(1109,117112149426308),(1114,46731190542344),(1118,60480052568105),(1121,56629546958889),(1127,68725986926609),(1130,47833453936665),(1133,25389360799403214108672004),(1136,463926292795433001),(1153,56631627382820),(1174,56631426293839),(1198,6913040431),(1199,563005485335814217),(1219,828750302635262087),(1232,8389361709),(1236,4161085457),(1256,2040009),(1279,68726725247029),(1280,8560329696078257004680),(1298,51682885287961),(1312,136351858229289),(1331,454914145738465353),(1338,47833453633555),(1339,463918595274121235),(1350,5838782483),(1381,990909029500002437),(1389,47830433603591),(1397,463922444504735785),(1415,463926292795170823),(1422,240189082819664412155060797484),(1429,98531217785703672605704233),(1441,47831507476487),(1448,123705863905296),(1467,217707530633260)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2752866 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (w 0x66369809f0db9 0xd4c193402780c6 0xf944ff834f1656 0xb403a81890316) (w 0x1174247882f0776 0x5ac0a3860f0c66 0xaac15481ad0162 0xa0c3f2884700d2)) (q (w 0x30400880fb0bae 0x20c00b820f01de 0x1b0a015c0270786 0x3c010838f0d02) (w 0x2940538987021e 0x1f3c0a0833b0116 0x8c22482ab0552 0x5c2eb82830fca))) (q (q (w 0x20c00886d50b06 0x9c00b8563030e 0x191a008c02b000a 0x5e36786d90aba) (w 0xa010c02f0d9d 0x1222002c0050022 0x4ec1d380118b72 0x9e04785968047)) (q (w 0x6436e800501d1 0x29dc03683248033 0xbc446a82ab0662 0x52015c0eb0c62) (w 0x166c2ae815d1156 0x57c1524015800a 0xbe00283750072 0xba010c4950041)))) (q (q (q (w 0x1ef43cf82370432 0x642c1815b0492 0x26a017c00501ae 0x19f4341860b08ea) (w 0x116c46182ab0a1e 0x2bac178887f08ba 0x11d4016403982e2 0x14ac278858d0b16)) (q (w 0x6042b684c103a6 0x14441b383770622 0x13e42cd80b50aba 0x132c3a3865b0cca) (w 0xf401c86d9000a 0x8400c805507b6 0x2d44008403b805e 0x1b62021c39700ae))) (q (q (w 0xf6c01e80430146 0x1bbc06b864f068e 0xec36a8021000a 0x1a8c36d802f00aa) (w 0x1aec14a83f88043 0x140ad8009015e 0x2b6c46d8a8d02ce 0x4042bc809d008a)) (q (w 0x641e1806901fa 0x14010805501d6 0x12c024863a805f 0x189c39181010af2) (w 0x64075806d0056 0xbe0108055005e 0x1bdc00a82c30e31 0x154010802f0012))))) (q (q (q (q (w 0x2600486ce802b 0xb0c1ba808d0db1 0x8402a84710012 0x19a2004c6db002a) (w 0xecc5468a75065e 0x56075862f0fe2 0x2d0c2c380590c12 0x404320882b0af2)) (q (w 0x8402a801901d6 0x2626e86db0012 0x6600284430fad 0x24010c0030db5) (w 0x24c369400989ba 0xee0018708805f 0x36a01ec0050465 0x140654043800a))) (q (q (w 0x12600280dc808b 0x1dea025c0050431 0x1418c4057800a 0x1ae00286e680c7) (w 0x1e62036c0050f19 0x143d54075800a 0x20e00288da80ef 0x1eb2027c005009d)) (q (w 0x143d94089800a 0x23600287b88117 0x1f42048c005031d 0x142f64093800a) (w 0x26e00282cc812b 0x1bba04ec0050791 0x142b440a1800a 0x29600280ce8147)))) (q (q (q (w 0x322053c00501ad 0x1414a40a9800a 0x2be0028248815b 0x78a03ec00500f9) (w 0x141b740b1800a 0x2d600280d28167 0x1a05bc0050339 0x1402e4007800a)) (q (w 0x1762ab80a2800b 0x6ca030c0a500c1 0x26c37e404b8096 0x124007409b8d4e) (w 0x1fe41f74045808a 0xc0c007404982e2 0x8a40318095004a 0x222007c06f1596))) (q (q (w 0xe9407280b70096 0x12e03a8164804b 0x52031c55305d1 0x56075818d0af2) (w 0x240a037c0af04ad 0x17340a58193059e 0x1d6307860d0c52 0xf6004804b0079)) (q (w 0x1c02025c0090dad 0x1b4a044c0af00f6 0x1ce36e809f00e6 0x2bc04980b500c5) (w 0x24420440638012 0x198c05985a1068e 0x157c00280070b62 0xbc00484b10926)))))) (q (q (q (q (q (w 0x1636e80730076 0x1b6a003c6050405 0xc0c045409180aa 0x3c1148337025a) (w 0x1ec16e8347072a 0x10c057876f0112 0x11d40ff400f862a 0x226209802d0bd6)) (q (w 0x22423b89a11639 0x20ac4ae892d119e 0x3c3514089891a 0x244007c0330076) (w 0x214262408b8d9e 0x22402d838503be 0x1a8a02dc48d12be 0x22c02d86d500de))) (q (q (w 0x244019803b000a 0x224013406f8096 0x16c35080af00ae 0x11a013c03300d2) (w 0x1cf2023c6a30b06 0x25c11f850d06e6 0x1adc3df882b1042 0xbc424684b51112)) (q (w 0x9c36a80470d9e 0xcc01d800500de 0x1622013c04b0122 0x17c2ed85d9005a) (w 0x4042bc802b0112 0x3ac246892d12ba 0x7436a402b85ee 0x1b3c08f802b0086)))) (q (q (q (w 0x2aa00ec02b0586 0x3f4089882b012e 0x1adc24682890f7e 0x9c07582f7003a) (w 0x12c00280330076 0x1d6c25440058122 0x760048769039e 0x1ada002c0050db5)) (q (w 0x7c36a400f801e 0x3c00286b100d2 0x7e001809f0dba 0xe8c36c83b91401) (w 0x1ec04e80a1068e 0x9c03486d4804f 0x1b74002800f003e 0x3e02a8003013e))) (q (q (w 0x94038806700fd 0x2400180a7015e 0x1adc00780050db2 0x194c293401f8d46) (w 0x1b642dc83a50a22 0x29c0508063003a 0x1b543518003013e 0x7c007800500d2)) (q (w 0xc02a809f0dba 0x289415183e6801f 0x3ac1d282d308b2 0x3c02a80050db2) (w 0x1722002c0510db6 0x3e01d86f300d6 0x7600080310df9 0x1e15582a9000d))))) (q (q (q (q (w 0x26a4070804d0d2d 0x5c40a28007048e 0x1e00286f5091a 0xa7c0c081e7025d) (w 0x21c26a81e50602 0xd9c1ca8517000e 0x1bd416e876f068e 0x7402185830e26)) (q (w 0xa42003c0050012 0x7608f808f0086 0xaa429b809900e9 0x38412382450556) (w 0x2a340a2801b003a 0x1b3c0028b0f02e2 0x76007804b000e 0x280200fc01b0009))) (q (q (w 0xe5436c807909aa 0x1dbc02182dd068e 0x1c00e801f0d9e 0x1e351800f0096) (w 0x1c36a80690d6d 0x1e36a800f00e6 0x1c4e880b10d4d 0x14b40f58380800f)) (q (w 0x128c03685090652 0x14c28b82fd0e86 0x11ac1d185b90046 0x14050809d068e) (w 0x15404f801d8012 0x7200fc6cf000e 0x7c04d80a70cf6 0x154c01e4007800e)))) (q (q (q (w 0x10c00c84831482 0x1c3514019800a 0x161c3044007801e 0x3ac4158641002a) (w 0x9740048005009e 0x4c175816702e2 0x2d0c2bc808314ea 0x1402780eb01fa)) (q (w 0x2d0c13a400f8012 0x13c07580fd001e 0x13c04f8009000a 0x1b540048005000e) (w 0x34369400f8d9e 0x1b2413a8740801b 0x545bb4013800a 0x5600280351056))) (q (q (w 0x1436b88bd002d 0x142c28c81830012 0xa9c36f837b0926 0xa243df82b503ea) (w 0x2d0c0098587002a 0x642dc800d013e 0x2400289d101f6 0x3da003c00f000e)) (q (w 0x1dc1db85ef099e 0x1c367400d8012 0x1c032803a800f 0x3e0b1804e800f) (w 0x104056854f0a39 0x1f40b282e9007e 0x1dc030888501f2 0x1a540028009014e))))))) (q (q (q (q (w 0x1adc36c801b011e 0xc5c00080390d46 0x15404f86dd00d2 0x600380050daa) (w 0x435180b10db5 0x2400780068003 0x600086d5000a 0x3e01d80b10d51)) (q (w 0x2400284d9009d 0x1c0c001822d001e 0x13ba000c0070002 0xbf4014800b0152) (w 0x1fc1a388550ec2 0x133c21f8433008a 0xedc2f78081006e 0x2400285b90da6))) (q (q (w 0xec02e86a88007 0x1adc4498b508017 0x194c0088005026e 0x27c36e86a30142) (w 0x1c00583170006 0x20a408040038002 0x16407d8317001a 0xc00386d1000a)) (q (w 0x841e180018002 0x1a8c02786d48007 0x141ed85b5011a 0x122003c0030012) (w 0x142d48743054e 0x260028469069a 0x1b1409c89a90d39 0x1ac437d8059116a)))) (q (q (q (w 0x2400280010596 0x4cc02e855b0096 0xb2c4e883bf054e 0xc00385b708d2) (w 0x264e88002800f 0x107c0258a670d9d 0x1c01786d30daa 0x1b4a005c0010012)) (q (w 0x2384002400d800e 0x3c00486ce801f 0xbb2007c00d0096 0x1c1d5802f058a) (w 0x2c02e86b10096 0x3400182cb001e 0x1bea000c001000a 0xb2c00780010012))) (w 0x6 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1.H1 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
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
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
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
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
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
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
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
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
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
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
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
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h15 h16 h27 h28 h32 h44 h52 h56 h58 h59 h63 h64 h79 h91 h108 h120 h122 h127 h188
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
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
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3961 u15 15) u79 79)
  have u81 := (R (R Z3962 u15 15) u79 79)
  have u33 := (R (R Z3967 u15 15) u79 79)
  have u97 := (R (R Z3968 u15 15) u79 79)
  have u53 := (R (R Z3975 u15 15) u79 79)
  have u117 := (R (R Z3976 u15 15) u79 79)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2752866 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u32 Z1199 32),(R u37 Z2290 37),Z3503⟩,⟨Z293,(R u32 Z1512 32),(R Z2483 u108 108),Z3823⟩,⟨(R (R (R (R Z590 u16 16) u28 28) u44 44) u140 140),Z1797,(R u120 Z2793 120),Z4114⟩,⟨(R (R Z983 u81 81) u91 91),Z2009,(R u121 Z3150 121),(R (R Z983 u81 81) u91 91)⟩⟩,⟨⟨(R u65 Z65 65),Z1296,Z2342,Z3633⟩,⟨Z462,Z1546,(R (R (R Z2563 u52 52) u58 58) u178 178),Z3918⟩,⟨Z677,(R (R (R Z1839 u44 44) u52 52) u164 164),(R u120 Z2899 120),Z4145⟩,⟨Z1038,(R u120 Z2053 120),(R u127 Z3257 127),Z1038⟩⟩,⟨⟨(R u65 Z129 65),(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155),Z2367,Z3670⟩,⟨Z481,Z1724,Z2642,Z3952⟩,⟨Z883,(R u101 Z1889 101),(R u121 Z2935 121),Z883⟩,⟨(R u21 Z1085 21),(R u121 Z2109 121),Z3317,(R u21 Z1085 21)⟩⟩,⟨⟨Z172,(R u21 Z1461 21),(R (R Z2408 u15 15) u63 63),Z3754⟩,⟨Z512,Z1755,(R u120 Z2686 120),Z4025⟩,⟨Z929,(R u101 Z1937 101),(R u121 Z3039 121),Z929⟩,⟨(R u21 Z1143 21),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3415,(R u21 Z1143 21)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u120 Z1227 120),(R u101 Z2310 101),Z3521⟩,⟨Z405,(R u32 Z1516 32),(R Z2487 u108 108),Z3867⟩,⟨(R Z613 u108 108),Z1801,(R Z2804 u117 117),Z4121⟩,⟨Z990,Z2022,Z3178,Z990⟩⟩,⟨⟨(R u65 Z71 65),(R (R (R Z1312 u28 28) u58 58) u154 154),Z2346,Z3641⟩,⟨Z469,(R u32 (R u27 Z1554 27) 32),(R Z2589 u122 122),Z3929⟩,⟨Z700,Z1847,(R u120 Z2907 120),Z700⟩,⟨(R u21 Z1046 21),Z2064,(R u127 Z3261 127),(R u21 Z1046 21)⟩⟩,⟨⟨Z149,Z1434,Z2371,Z3692⟩,⟨Z492,Z1728,Z2646,Z3959⟩,⟨Z898,Z1905,(R u121 Z2939 121),Z898⟩,⟨(R u85 Z1108 85),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3322,(R u85 Z1108 85)⟩⟩,⟨⟨Z176,(R u85 Z1481 85),(R u127 Z2414 127),Z3765⟩,⟨Z521,(R Z1761 u97 97),(R u120 Z2691 120),Z4040⟩,⟨(R u27 Z941 27),(R u37 Z1959 37),(R (R Z3101 u108 108) u122 122),(R u27 Z941 27)⟩,⟨(R u85 Z1157 85),Z2215,Z3427,(R u85 Z1157 85)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u57 Z1242 57),Z2330,Z3546⟩,⟨(R u1 Z415 1),Z1520,(R u121 Z2516 121),Z3872⟩,⟨(R (R Z642 u5 5) u15 15),(R Z1813 u97 97),(R u127 (R u120 Z2837 120) 127),Z4126⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),(R Z2035 u56 56),(R (R Z3183 u58 58) u190 190),(R (R (R Z1011 u28 28) u52 52) u148 148)⟩⟩,⟨⟨(R u1 Z102 1),(R Z1337 u122 122),Z2354,Z3647⟩,⟨Z473,(R (R u32 (R (R Z1627 u16 16) u28 28) 32) u160 160),Z2594,Z3933⟩,⟨Z720,Z1867,(R u120 Z2911 120),Z720⟩,⟨(R u85 Z1062 85),(R u57 Z2076 57),(R u127 (R u120 Z3292 120) 127),(R u85 Z1062 85)⟩⟩,⟨⟨Z156,(R (R Z1441 u91 91) u96 96),Z2375,Z3742⟩,⟨Z498,(R Z1735 u33 33),Z2677,(R (R Z3970 u15 15) u79 79)⟩,⟨Z903,(R u37 Z1910 37),(R u121 Z2943 121),Z903⟩,⟨Z1128,(R (R Z2164 u108 108) u122 122),Z3327,Z1128⟩⟩,⟨⟨Z181,Z1500,Z2435,Z3774⟩,⟨(R Z534 u15 15),Z1773,Z2753,Z4048⟩,⟨(R u27 Z945 27),(R u37 Z1970 37),(R u57 Z3112 57),(R u27 Z945 27)⟩,⟨(R u85 Z1167 85),(R Z2220 u108 108),Z3488,(R u85 Z1167 85)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u121 Z1268 121),Z2336,Z3603⟩,⟨(R u65 Z443 65),Z1536,Z2548,Z3909⟩,⟨Z654,Z1819,(R u127 (R u120 Z2841 120) 127),Z4134⟩,⟨Z1018,(R u120 Z2047 120),(R Z3205 u122 122),Z1018⟩⟩,⟨⟨(R u65 Z117 65),(R u27 Z1352 27),Z2361,Z3663⟩,⟨Z477,(R (R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64) u160 160),(R (R (R Z2618 u52 52) u59 59) u179 179),Z3944⟩,⟨Z818,(R u37 Z1873 37),(R u57 Z2926 57),Z818⟩,⟨(R u21 Z1078 21),(R u121 Z2096 121),(R u127 (R u120 Z3298 120) 127),(R u21 Z1078 21)⟩⟩,⟨⟨Z161,(R u21 Z1449 21),Z2382,Z3749⟩,⟨Z503,Z1751,Z2682,(R (R Z3974 u15 15) u79 79)⟩,⟨Z923,(R u101 Z1932 101),(R u121 Z3027 121),Z923⟩,⟨(R u21 Z1133 21),(R (R Z2169 u108 108) u122 122),Z3353,(R u21 Z1133 21)⟩⟩,⟨⟨Z185,Z1506,(R (R (R (R Z2460 u16 16) u44 44) u64 64) u176 176),Z3817⟩,⟨(R (R Z564 u79 79) u91 91),(R Z1787 u33 33),(R (R Z2777 u53 53) u56 56),Z4106⟩,⟨(R Z959 u17 17),(R u101 Z1986 101),(R u121 Z3137 121),(R Z959 u17 17)⟩,⟨Z1188,(R u37 Z2278 37),Z3495,Z1188⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R Z1205 u56 56),(R u37 Z2291 37),Z3505⟩,⟨(R Z298 u69 69),(R u32 Z1513 32),(R Z2484 u108 108),Z3825⟩,⟨(R (R (R (R Z591 u16 16) u28 28) u44 44) u140 140),Z1798,(R u120 Z2794 120),Z4115⟩,⟨(R (R Z984 u81 81) u91 91),Z2011,Z3158,(R (R Z984 u81 81) u91 91)⟩⟩,⟨⟨(R u65 Z68 65),Z1305,Z2343,Z3635⟩,⟨Z463,(R Z1547 u96 96),(R (R (R Z2565 u52 52) u58 58) u178 178),(R (R Z3919 u15 15) u79 79)⟩,⟨Z681,(R (R (R Z1842 u44 44) u52 52) u164 164),(R u120 Z2901 120),Z4146⟩,⟨Z1039,(R u120 Z2054 120),(R u127 Z3258 127),Z1039⟩⟩,⟨⟨(R u65 Z130 65),(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155),Z2368,Z3689⟩,⟨Z484,Z1725,Z2643,Z3953⟩,⟨Z894,(R u101 Z1891 101),(R u121 Z2936 121),Z894⟩,⟨(R u85 Z1104 85),Z2117,Z3318,(R u85 Z1104 85)⟩⟩,⟨⟨Z173,(R u21 Z1462 21),Z2409,Z3755⟩,⟨(R u27 Z515 27),Z1756,Z2688,Z4032⟩,⟨(R Z930 u81 81),(R u101 Z1938 101),Z3052,(R Z930 u81 81)⟩,⟨(R u21 Z1144 21),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3417,(R u21 Z1144 21)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R Z1229 u96 96),(R u101 Z2311 101),Z3522⟩,⟨Z406,Z1517,Z2488,Z3868⟩,⟨(R Z614 u108 108),Z1808,Z2806,Z4122⟩,⟨Z992,Z2026,(R (R (R Z3179 u58 58) u64 64) u190 190),Z992⟩⟩,⟨⟨(R u1 Z90 1),(R (R (R Z1314 u28 28) u58 58) u154 154),Z2347,Z3642⟩,⟨Z470,(R u32 (R u27 Z1558 27) 32),(R Z2591 u122 122),Z3930⟩,⟨Z711,Z1848,(R u120 Z2908 120),Z711⟩,⟨(R u21 Z1050 21),(R u57 Z2067 57),(R u127 Z3262 127),(R u21 Z1050 21)⟩⟩,⟨⟨Z150,Z1435,Z2372,Z3694⟩,⟨Z495,Z1729,(R u120 Z2674 120),(R (R Z3963 u15 15) u79 79)⟩,⟨Z899,(R u37 Z1906 37),(R u121 Z2940 121),Z899⟩,⟨(R u85 Z1109 85),(R (R (R Z2140 u44 44) u58 58) u170 170),Z3323,(R u85 Z1109 85)⟩⟩,⟨⟨Z177,(R u85 Z1482 85),(R u127 Z2416 127),Z3767⟩,⟨(R u27 Z522 27),Z1765,(R u120 Z2692 120),Z4041⟩,⟨Z942,(R u37 Z1960 37),(R (R Z3104 u108 108) u122 122),Z942⟩,⟨(R u85 Z1158 85),(R Z2217 u108 108),Z3428,(R u85 Z1158 85)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u57 Z1245 57),Z2332,Z3547⟩,⟨(R Z429 u137 137),Z1525,(R (R (R Z2537 u81 81) u97 97) u117 117),Z3896⟩,⟨(R (R Z644 u5 5) u15 15),(R Z1814 u97 97),(R u120 Z2838 120),Z4130⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),Z2042,(R (R (R Z3184 u58 58) u64 64) u190 190),(R (R (R Z1013 u28 28) u52 52) u148 148)⟩⟩,⟨⟨(R u1 Z103 1),(R Z1338 u122 122),Z2356,Z3649⟩,⟨Z474,(R (R (R u32 (R Z1628 u28 28) 32) u64 64) u160 160),Z2610,Z3937⟩,⟨Z723,(R Z1868 u108 108),(R u57 Z2923 57),Z723⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u57 Z2080 57),(R u127 Z3293 127),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩⟩,⟨⟨Z158,(R (R Z1442 u91 91) u96 96),Z2377,Z3745⟩,⟨Z499,(R Z1737 u33 33),(R u120 Z2678 120),(R (R Z3971 u15 15) u79 79)⟩,⟨(R Z906 u17 17),(R u37 Z1911 37),(R u121 Z2944 121),(R Z906 u17 17)⟩,⟨Z1129,(R (R Z2166 u108 108) u122 122),Z3328,Z1129⟩⟩,⟨⟨Z182,(R u32 Z1501 32),Z2437,Z3810⟩,⟨Z542,Z1774,Z2770,Z4103⟩,⟨Z946,(R u37 Z1972 37),(R u57 Z3124 57),Z946⟩,⟨(R u85 Z1170 85),(R Z2221 u108 108),Z3489,(R u85 Z1170 85)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u121 Z1271 121),Z2339,Z3604⟩,⟨Z455,Z1543,Z2551,Z3910⟩,⟨(R (R Z665 u69 69) u79 79),Z1822,(R u127 Z2849 127),Z4138⟩,⟨Z1020,Z2048,(R Z3206 u122 122),Z1020⟩⟩,⟨⟨(R u65 Z118 65),(R u27 Z1353 27),Z2362,Z3665⟩,⟨Z478,(R (R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64) u160 160),(R (R (R Z2619 u52 52) u59 59) u179 179),Z3949⟩,⟨Z821,(R u37 Z1875 37),(R u57 Z2927 57),Z821⟩,⟨(R u21 Z1080 21),(R u121 Z2100 121),(R u120 Z3301 120),(R u21 Z1080 21)⟩⟩,⟨⟨Z162,(R u21 Z1452 21),Z2383,Z3750⟩,⟨Z504,Z1752,Z2683,(R (R Z3978 u15 15) u79 79)⟩,⟨Z924,(R u101 Z1933 101),(R u121 Z3028 121),Z924⟩,⟨(R u21 Z1140 21),Z2170,Z3359,(R u21 Z1140 21)⟩⟩,⟨⟨Z187,Z1507,(R (R (R (R Z2461 u16 16) u44 44) u64 64) u176 176),Z3818⟩,⟨Z565,(R Z1788 u33 33),(R u120 Z2790 120),Z4107⟩,⟨Z968,(R u101 Z1987 101),(R u121 Z3138 121),Z968⟩,⟨(R u32 Z1193 32),(R u37 Z2281 37),Z3496,(R u32 Z1193 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u120 Z1215 120),(R Z2299 u173 173),Z3517⟩,⟨Z402,(R u32 Z1514 32),Z2485,Z3854⟩,⟨Z597,Z1799,(R u120 Z2795 120),Z4116⟩,⟨(R (R Z988 u81 81) u91 91),Z2016,Z3166,(R (R Z988 u81 81) u91 91)⟩⟩,⟨⟨(R u65 Z69 65),(R (R (R Z1310 u28 28) u58 58) u154 154),Z2344,Z3637⟩,⟨Z465,(R Z1550 u96 96),(R (R (R Z2567 u52 52) u58 58) u178 178),Z3922⟩,⟨Z690,(R (R (R Z1843 u44 44) u52 52) u164 164),(R u120 Z2903 120),Z4152⟩,⟨Z1040,(R u120 Z2056 120),(R u127 Z3259 127),Z1040⟩⟩,⟨⟨Z141,(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),Z2369,Z3690⟩,⟨Z488,Z1726,Z2644,Z3954⟩,⟨Z896,(R u101 Z1895 101),(R u121 Z2937 121),Z896⟩,⟨(R u85 Z1106 85),Z2124,Z3319,(R u85 Z1106 85)⟩⟩,⟨⟨Z174,(R Z1470 u157 157),(R u127 Z2411 127),Z3756⟩,⟨Z516,Z1758,Z2689,Z4038⟩,⟨(R Z932 u81 81),(R u101 Z1939 101),(R (R Z3099 u108 108) u122 122),(R Z932 u81 81)⟩,⟨(R Z1154 u151 151),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3418,(R Z1154 u151 151)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1235,Z2325,Z3524⟩,⟨(R u1 Z408 1),Z1518,(R u57 Z2490 57),Z3870⟩,⟨(R Z615 u108 108),Z1809,(R (R (R Z2827 u53 53) u56 56) u63 63),Z4124⟩,⟨Z995,Z2029,(R (R (R Z3180 u58 58) u64 64) u190 190),Z995⟩⟩,⟨⟨(R u1 Z91 1),Z1328,Z2348,Z3644⟩,⟨Z471,(R (R (R Z1600 u79 79) u91 91) u96 96),(R Z2592 u122 122),Z3931⟩,⟨Z713,(R Z1865 u108 108),(R u120 Z2909 120),Z713⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u57 Z2070 57),(R u127 Z3263 127),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩⟩,⟨⟨Z151,Z1436,Z2373,Z3696⟩,⟨Z496,Z1732,Z2675,(R (R Z3964 u15 15) u79 79)⟩,⟨Z900,(R u37 Z1907 37),(R u121 Z2941 121),Z900⟩,⟨(R u85 Z1110 85),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3325,(R u85 Z1110 85)⟩⟩,⟨⟨Z178,(R u85 Z1487 85),(R u127 Z2420 127),Z3769⟩,⟨(R u27 Z528 27),Z1770,Z2693,Z4042⟩,⟨Z943,(R u37 Z1961 37),Z3105,Z943⟩,⟨(R u85 Z1159 85),(R Z2218 u108 108),Z3445,(R u85 Z1159 85)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u57 (R u27 Z1248 27) 57),Z2333,Z3598⟩,⟨(R u65 Z434 65),Z1532,Z2541,(R (R Z3897 u15 15) u79 79)⟩,⟨Z650,(R Z1817 u97 97),(R u120 Z2839 120),Z4131⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),(R u120 Z2043 120),Z3199,(R (R (R Z1014 u28 28) u52 52) u148 148)⟩⟩,⟨⟨(R u1 Z104 1),(R Z1339 u122 122),Z2358,Z3651⟩,⟨Z475,(R (R (R u32 (R (R Z1629 u16 16) u28 28) 32) u64 64) u160 160),(R (R (R Z2615 u52 52) u59 59) u179 179),Z3938⟩,⟨Z814,(R Z1869 u108 108),(R u57 Z2924 57),Z814⟩,⟨Z1076,(R Z2086 u33 33),(R u127 (R u120 Z3295 120) 127),Z1076⟩⟩,⟨⟨Z159,(R (R Z1443 u91 91) u96 96),Z2379,Z3746⟩,⟨Z500,Z1749,(R u120 Z2679 120),(R (R Z3972 u15 15) u79 79)⟩,⟨(R Z908 u17 17),(R u37 Z1912 37),(R (R u121 Z2945 121) u122 122),(R Z908 u17 17)⟩,⟨(R u21 Z1130 21),(R (R Z2167 u108 108) u122 122),Z3351,(R u21 Z1130 21)⟩⟩,⟨⟨Z183,(R u32 Z1503 32),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3811⟩,⟨Z547,Z1782,Z2771,Z4104⟩,⟨(R u27 Z954 27),(R u37 Z1973 37),(R (R Z3129 u53 53) u63 63),(R u27 Z954 27)⟩,⟨Z1182,Z2222,Z3491,Z1182⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u121 Z1280 121),Z2340,Z3613⟩,⟨Z459,Z1544,Z2560,Z3911⟩,⟨(R (R Z670 u69 69) u79 79),Z1825,(R u127 Z2850 127),Z4139⟩,⟨Z1029,(R u120 Z2049 120),(R Z3207 u122 122),Z1029⟩⟩,⟨⟨(R u65 Z125 65),(R u27 Z1355 27),Z2365,Z3666⟩,⟨Z479,Z1712,Z2630,Z3950⟩,⟨(R (R Z824 u79 79) u96 96),(R u37 Z1879 37),(R u57 Z2928 57),(R (R Z824 u79 79) u96 96)⟩,⟨(R u21 Z1081 21),(R u121 Z2102 121),(R u120 Z3304 120),(R u21 Z1081 21)⟩⟩,⟨⟨Z163,(R u21 Z1456 21),Z2387,Z3752⟩,⟨Z505,Z1753,(R u120 Z2684 120),(R (R Z3979 u15 15) u79 79)⟩,⟨Z925,(R u101 Z1934 101),(R u127 (R u121 Z3036 121) 127),Z925⟩,⟨(R u21 Z1141 21),Z2181,Z3412,(R u21 Z1141 21)⟩⟩,⟨⟨Z287,Z1510,Z2476,Z3820⟩,⟨(R (R (R (R Z588 u16 16) u28 28) u44 44) u140 140),(R Z1791 u33 33),(R u120 Z2791 120),Z4111⟩,⟨Z969,(R u101 Z1995 101),(R u127 (R u121 Z3143 121) 127),Z969⟩,⟨Z1194,(R u37 Z2284 37),Z3500,Z1194⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R u120 Z1221 120),(R u101 Z2304 101),Z3519⟩,⟨Z404,(R u32 Z1515 32),(R Z2486 u108 108),Z3866⟩,⟨Z612,Z1800,Z2796,Z4117⟩,⟨Z989,Z2020,Z3168,Z989⟩⟩,⟨⟨(R u65 Z70 65),(R (R (R Z1311 u28 28) u58 58) u154 154),Z2345,Z3639⟩,⟨Z466,Z1553,(R Z2588 u122 122),Z3928⟩,⟨(R (R Z695 u16 16) u142 142),(R (R (R Z1844 u44 44) u52 52) u164 164),(R u120 Z2906 120),Z4165⟩,⟨Z1041,(R u120 Z2057 120),(R u127 Z3260 127),Z1041⟩⟩,⟨⟨Z146,(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155),Z2370,Z3691⟩,⟨Z489,Z1727,Z2645,Z3958⟩,⟨Z897,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R u121 Z2938 121),Z897⟩,⟨(R u85 Z1107 85),Z2135,Z3321,(R u85 Z1107 85)⟩⟩,⟨⟨Z175,(R u85 Z1475 85),Z2413,Z3757⟩,⟨(R u27 Z520 27),(R Z1760 u97 97),(R u120 Z2690 120),Z4039⟩,⟨Z936,Z1958,(R Z3100 u122 122),Z936⟩,⟨(R u85 Z1156 85),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3420,(R u85 Z1156 85)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R u57 (R u27 Z1239 27) 57),Z2329,Z3525⟩,⟨(R u1 Z414 1),Z1519,(R (R (R Z2511 u17 17) u33 33) u53 53),Z3871⟩,⟨(R Z617 u108 108),Z1811,(R (R (R Z2830 u53 53) u56 56) u63 63),Z4125⟩,⟨Z1001,(R Z2034 u56 56),(R (R (R Z3181 u58 58) u64 64) u190 190),Z1001⟩⟩,⟨⟨(R u1 Z92 1),(R Z1336 u122 122),Z2353,Z3645⟩,⟨Z472,(R u32 Z1608 32),(R Z2593 u122 122),Z3932⟩,⟨Z718,(R Z1866 u108 108),(R u120 Z2910 120),Z718⟩,⟨(R u85 Z1060 85),(R u57 Z2074 57),(R u127 Z3291 127),(R u85 Z1060 85)⟩⟩,⟨⟨Z155,Z1440,Z2374,Z3697⟩,⟨Z497,(R Z1734 u33 33),Z2676,(R (R Z3969 u15 15) u79 79)⟩,⟨Z901,(R u37 Z1908 37),(R u121 Z2942 121),Z901⟩,⟨(R u85 Z1111 85),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3326,(R u85 Z1111 85)⟩⟩,⟨⟨Z179,(R u85 Z1493 85),(R u127 Z2425 127),Z3773⟩,⟨(R u27 Z532 27),Z1771,Z2697,Z4043⟩,⟨(R u27 Z944 27),(R u37 Z1969 37),(R u57 Z3111 57),(R u27 Z944 27)⟩,⟨(R u85 Z1166 85),(R Z2219 u108 108),Z3449,(R u85 Z1166 85)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u57 (R u27 Z1251 27) 57),Z2335,Z3602⟩,⟨(R u65 Z437 65),Z1533,Z2547,Z3908⟩,⟨Z651,Z1818,(R u127 (R u120 Z2840 120) 127),Z4133⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),(R u120 Z2045 120),Z3204,(R (R (R Z1015 u28 28) u52 52) u148 148)⟩⟩,⟨⟨(R u65 Z116 65),(R Z1340 u122 122),Z2359,Z3661⟩,⟨Z476,(R (R (R u32 (R Z1630 u16 16) 32) u64 64) u160 160),(R (R (R Z2616 u52 52) u59 59) u179 179),(R (R Z3940 u15 15) u79 79)⟩,⟨Z816,(R Z1870 u108 108),(R u57 Z2925 57),Z816⟩,⟨(R u21 Z1077 21),(R u121 Z2093 121),(R u127 Z3296 127),(R u21 Z1077 21)⟩⟩,⟨⟨Z160,(R (R Z1445 u91 91) u96 96),Z2380,Z3747⟩,⟨Z501,Z1750,(R u120 Z2680 120),(R (R Z3973 u15 15) u79 79)⟩,⟨Z920,(R u37 Z1913 37),(R u127 (R u121 Z3026 121) 127),Z920⟩,⟨(R u21 Z1131 21),(R Z2168 u122 122),Z3352,(R u21 Z1131 21)⟩⟩,⟨⟨Z184,(R u32 Z1504 32),(R (R (R (R Z2458 u16 16) u44 44) u64 64) u176 176),Z3816⟩,⟨(R (R Z559 u79 79) u91 91),Z1785,(R (R Z2776 u53 53) u56 56),Z4105⟩,⟨(R u27 Z956 27),(R u101 Z1985 101),(R u127 (R u121 Z3132 121) 127),(R u27 Z956 27)⟩,⟨(R u32 Z1187 32),Z2276,Z3493,(R u32 Z1187 32)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1288,Z2341,Z3632⟩,⟨Z460,Z1545,(R (R (R Z2562 u52 52) u58 58) u178 178),Z3915⟩,⟨Z671,Z1831,(R u120 Z2888 120),Z4141⟩,⟨Z1037,(R u120 Z2051 120),(R Z3210 u122 122),Z1037⟩⟩,⟨⟨(R u65 Z128 65),(R u27 Z1358 27),Z2366,Z3668⟩,⟨Z480,Z1723,Z2641,Z3951⟩,⟨(R (R Z827 u79 79) u96 96),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),(R (R Z827 u79 79) u96 96)⟩,⟨(R u21 Z1083 21),(R u121 Z2106 121),(R u120 Z3307 120),(R u21 Z1083 21)⟩⟩,⟨⟨Z164,(R u21 Z1458 21),(R (R Z2406 u15 15) u63 63),Z3753⟩,⟨Z506,Z1754,(R u120 Z2685 120),Z4017⟩,⟨Z927,(R u101 Z1936 101),(R u127 (R u121 Z3037 121) 127),Z927⟩,⟨(R u21 Z1142 21),Z2188,Z3413,(R u21 Z1142 21)⟩⟩,⟨⟨Z288,(R u32 Z1511 32),(R Z2482 u108 108),Z3821⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),Z1796,(R u120 Z2792 120),Z4112⟩,⟨Z972,(R u101 Z1996 101),(R u127 (R u121 Z3144 121) 127),Z972⟩,⟨(R u32 Z1196 32),(R u37 Z2287 37),Z3501,(R u32 Z1196 32)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
