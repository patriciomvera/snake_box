import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1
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
private def s2752651 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3473761) (lf 155653) (lf 155653)) (lf 125906229502117) (lf 8412670170696942895236) (lf 59930162274341)) (node (node (lf 79791760605864921497911300) (lf 92369446043676) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 876591) (lf 1794243) (lf 140203773452495)) (node (node (lf 12013756563) (lf 125356405981236) (lf 12013756563) (lf 12013756563)) (lf 3557187603) (lf 14430150867) (lf 3252619)) (node (node (lf 156132597514252) (lf 15772418144) (lf 156132597514252) (lf 156132597514252)) (lf 12550824091) (lf 14967087323) (lf 3424565))) (node (node (node (lf 2483101701) (lf 3178861) (lf 2483101701) (lf 2483101701)) (lf 56628540203047) (lf 113812943986823) (lf 61029942616103)) (node (node (lf 9887797121270329483268) (lf 11275624488) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 7315267629) (lf 15906611405) (lf 811059)) (node (node (lf 46732801122309) (lf 16644489270) (lf 46732801122309) (lf 46732801122309)) (lf 169328347742228) (lf 119311307530389) (lf 3244301)) (node (node (lf 10805797015) (lf 17047683198) (lf 10805797015) (lf 10805797015)) (lf 69823216672815) (lf 1008927827197329612) (lf 3473729))) (node (node (node (lf 1105927) (lf 3375485) (lf 1105927) (lf 1105927)) (lf 8486285992611741450374) (lf 44535120453641) (lf 57731273498665)) (node (node (lf 11745239183) (lf 15301640227) (lf 11745239183) (lf 11745239183)) (lf 4228259887) (lf 16040845519) (lf 8523833435)) (node (node (lf 5838921751) (lf 1925315) (lf 5838921751) (lf 5838921751)) (lf 1396149973036711958) (lf 1540282755446358038) (lf 3293467)) (node (lf 15100813469) (lf 565315) (lf 123710025162959) (lf 3490121))) (node (node (node (lf 13355901063) (lf 98965710602256) (lf 13355901063) (lf 13355901063)) (lf 97318121824421) (lf 7969930299079227113608) (lf 13429720636300764741676)) (node (node (lf 7674566190327676371080) (lf 116559507521576) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 3288719401) (lf 123709085556937) (lf 1720444884832075838)) (node (node (lf 153933104447496) (lf 125358553464916) (lf 153933104447496) (lf 153933104447496)) (lf 136901614297257) (lf 136904298930391) (lf 3457321)) (node (lf 55528357437477) (lf 55531042021381) (lf 193520556818512) (lf 3539285)))) (node (node (node (node (lf 1204357) (lf 3375461) (lf 1204357) (lf 1204357)) (lf 8412526040113757855906) (lf 56630151028807) (lf 13134568224772871192612)) (node (node (lf 92918464454789) (lf 13087506460) (lf 92918464454789) (lf 92918464454789)) (lf 1417379) (lf 5436448837) (lf 9372022478413690945710)) (node (node (lf 1946329107) (lf 16644472884) (lf 1946329107) (lf 1946329107)) (lf 12282405043) (lf 14430134419) (lf 3350935)) (node (node (lf 103914386186389) (lf 15301697636) (lf 103914386186389) (lf 103914386186389)) (lf 103915996946589) (lf 16846151899) (lf 3359031))) (node (node (node (lf 4630814725) (lf 3285391) (lf 4630814725) (lf 4630814725)) (lf 88859811120685952352403462) (lf 127008023109831) (lf 13208364209916567371814)) (node (node (lf 112709673787525) (lf 12215148598) (lf 112709673787525) (lf 112709673787525)) (lf 11879686309) (lf 5436465223) (lf 2056403)) (node (node (lf 117110136283283) (lf 14227767363) (lf 117110136283283) (lf 117110136283283)) (lf 99517816152213) (lf 121510599237781) (lf 3457297)) (node (lf 14966595727) (lf 17114325179) (lf 53332690034775) (lf 3178821))) (node (node (node (lf 1543626759) (lf 3473789) (lf 1543626759) (lf 1543626759)) (lf 26940786663461) (lf 12101532530700077023300) (lf 893035)) (node (node (lf 13892968591) (lf 1925155) (lf 13892968591) (lf 13892968591)) (lf 4228243471) (lf 1712209) (lf 17114816699)) (node (node (lf 12282159251) (lf 17047249022) (lf 12282159251) (lf 12282159251)) (lf 101717107957927) (lf 122610110881991) (lf 3490077)) (node (lf 1335331) (lf 1614019) (lf 140202699612375) (lf 3244363))) (node (node (node (lf 1140924423) (lf 109960827043856) (lf 1140924423) (lf 1140924423)) (lf 97318121824393) (lf 972891882211803272) (lf 130307497500845)) (node (node (lf 7674638256168252833928) (lf 126455112319016) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 3288670225) (lf 123709085556881) (lf 17114816703)) (node (node (lf 1270046982634954770) (lf 16644735060) (lf 1270046982634954770) (lf 1270046982634954770)) (lf 136351858458792) (lf 136903762026697) (lf 3195179)) (node (lf 55528894341157) (lf 117111747322053) (lf 15101305041) (lf 3473751)))) (node (node (node (node (lf 1335431) (lf 3506533) (lf 1335431) (lf 1335431)) (lf 1368103) (lf 56630687948871) (lf 130307497435301)) (node (node (lf 756683911430455428) (lf 123155772080156) (lf 756683911430455428) (lf 756683911430455428)) (lf 1532079) (lf 5167947789) (lf 1941713)) (node (node (lf 1946329093) (lf 109963377180726) (lf 1946329093) (lf 1946329093)) (lf 12282388627) (lf 46734814781461) (lf 3482023)) (node (node (lf 88521223348365) (lf 15435915366) (lf 88521223348365) (lf 88521223348365)) (lf 103915929829532) (lf 9224371956933029675162) (lf 3506487))) (node (node (node (lf 11074084997) (lf 3359091) (lf 11074084997) (lf 11074084997)) (lf 100616656707719) (lf 8486466157489772093634) (lf 131407143526599)) (node (node (lf 95118293049477) (lf 13422362659) (lf 95118293049477) (lf 95118293049477)) (lf 11611185293) (lf 7449731143) (lf 1728691)) (node (node (lf 117110136283269) (lf 15033172035) (lf 117110136283269) (lf 117110136283269)) (lf 846777897163571364) (lf 990910679573217428) (lf 3375385)) (node (lf 14966841487) (lf 17114325167) (lf 69825498701903) (lf 3211591))) (node (node (node (lf 4765048839) (lf 3383707) (lf 4765048839) (lf 4765048839)) (lf 26940786647049) (lf 12101532530700077006856) (lf 1941739)) (node (node (lf 44531361882121) (lf 2031779) (lf 44531361882121) (lf 44531361882121)) (lf 12819226791) (lf 53331750395921) (lf 25502367852)) (node (node (lf 14429642887) (lf 125357748158536) (lf 14429642887) (lf 14429642887)) (lf 105015642742935) (lf 999917878962176150) (lf 3309861)) (node (lf 811043) (lf 1613893) (lf 14967038159) (lf 3211601))) (node (node (node (lf 1140924421) (lf 125353990062096) (lf 1140924421) (lf 1140924421)) (lf 6789194545579406164104) (lf 12175328519692063703106) (lf 69826438291503)) (node (node (lf 5570224147) (lf 139649252048936) (lf 5570224147) (lf 5570224147)) (lf 97318390276241) (lf 15101206673) (lf 2089209)) (node (node (lf 14698127515) (lf 126458199326806) (lf 14698127515) (lf 14698127515)) (lf 8254873627) (lf 1117015867454570696) (lf 3326251)) (node (lf 88255274414894044026257412) (lf 117111478853765) (lf 6913040483) (lf 3391835)))) (node (node (node (node (lf 873787397950718084) (lf 3424615) (lf 873787397950718084) (lf 873787397950718084)) (lf 30239321546759) (lf 98531217785703672605851654) (lf 1062975421309026468)) (node (node (lf 1155085) (lf 15771861020) (lf 1155085) (lf 1155085)) (lf 1053944579064430754) (lf 15906513101) (lf 1007715)) (node (node (lf 5704425477) (lf 125356540198966) (lf 5704425477) (lf 5704425477)) (lf 1387137825643986964) (lf 1531270608053633044) (lf 3383707)) (node (node (lf 8117414157133615939732) (lf 2031723) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 4228309039) (lf 123709890928845) (lf 3350935))) (node (node (node (lf 11074183301) (lf 3252619) (lf 11074183301) (lf 11074183301)) (lf 127005875364007) (lf 1646665) (lf 130857387704486)) (node (node (lf 918828892453707908) (lf 14362001443) (lf 918828892453707908) (lf 918828892453707908)) (lf 15906218125) (lf 16040730831) (lf 2056315)) (node (node (lf 3691175955) (lf 15435874371) (lf 3691175955) (lf 3691175955)) (lf 846777897163456660) (lf 1761367) (lf 3490073)) (node (lf 999903581619568782) (lf 21475344432) (lf 12913288357932669026382) (lf 3375433))) (node (node (node (lf 13355786375) (lf 3539327) (lf 13355786375) (lf 13355786375)) (lf 10920940892388331929636) (lf 119310502125705) (lf 1941613)) (node (node (lf 10035389090457605734408) (lf 100066832859176) (lf 10035389090457605734408) (lf 10035389090457605734408)) (lf 16040583343) (lf 123709085573321) (lf 3113068)) (node (node (lf 1543675913) (lf 16644636744) (lf 1543675913) (lf 1543675913)) (lf 855785096552431766) (lf 123709622509781) (lf 3309863)) (node (lf 1859747) (lf 55531042054213) (lf 1843297) (lf 3391829))) (node (node (node (lf 2751602697) (lf 16644177936) (lf 2751602697) (lf 2751602697)) (lf 828759099802173576) (lf 1925325) (lf 16040911055)) (node (node (lf 14161191059) (lf 109963242962996) (lf 14161191059) (lf 14161191059)) (lf 797232803100295312) (lf 5704933395) (lf 3162371)) (node (node (lf 14698373275) (lf 139652339056726) (lf 14698373275) (lf 14698373275)) (lf 16845873339) (lf 8255168603) (lf 3326257)) (node (lf 99517145063557) (lf 125907840311429) (lf 59930162520133) (lf 3342687))))) (node (node (node (node (node (lf 155655) (lf 3490145) (lf 155655) (lf 155655)) (lf 125905692565637) (lf 8412670172895966150788) (lf 13134568226422340206660)) (node (node (lf 92918464454791) (lf 98966515908636) (lf 92918464454791) (lf 92918464454791)) (lf 876603) (lf 1925339) (lf 140203773452463)) (node (node (lf 14161240211) (lf 126455917625396) (lf 14161240211) (lf 14161240211)) (lf 3959873587) (lf 14698586323) (lf 3260675)) (node (node (lf 156132597465100) (lf 16644833376) (lf 156132597465100) (lf 156132597465100)) (lf 16845856923) (lf 14832853203) (lf 3473717))) (node (node (node (lf 4630585349) (lf 3309933) (lf 4630585349) (lf 4630585349)) (lf 56628540137479) (lf 127008023060679) (lf 61029808365607)) (node (node (lf 9887797121271134789636) (lf 12080021539) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 3020201997) (lf 14832738445) (lf 679987)) (node (node (lf 83418980840616371454885892) (lf 139650191573046) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 103916265447603) (lf 121510330785989) (lf 3293453)) (node (lf 12819112091) (lf 11732696719070832541742) (lf 1008927827197329564) (lf 3506497))) (node (node (node (lf 1543577607) (lf 3391869) (lf 1543577607) (lf 1543577607)) (lf 8486322021408760414342) (lf 57729796874309) (lf 57731273269289)) (node (node (lf 13892722831) (lf 15302156388) (lf 13892722831) (lf 13892722831)) (lf 7449485359) (lf 14966972559) (lf 8523833403)) (node (node (lf 47832446984211) (lf 2031683) (lf 47832446984211) (lf 47832446984211)) (lf 1396146124410372118) (lf 1540278906820018198) (lf 3326235)) (node (lf 15100813457) (lf 581699) (lf 140202833862871) (lf 3539273))) (node (node (node (lf 13356032135) (lf 100065222246416) (lf 13356032135) (lf 13356032135)) (lf 101716168335525) (lf 936859236700815496) (lf 15906676941)) (node (node (lf 7674638247921714299016) (lf 117659019165736) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 3288719377) (lf 14027432137) (lf 1720444884831944766)) (node (node (lf 18790662152) (lf 126458065109076) (lf 18790662152) (lf 18790662152)) (lf 136901614280873) (lf 136903762043081) (lf 3506473)) (node (lf 29139809902597) (lf 97926090784102505085681668) (lf 23623114832) (lf 3359063)))) (node (node (node (node (lf 1335429) (lf 3391845) (lf 1335429) (lf 1335429)) (lf 8412490009117514285188) (lf 56630687899719) (lf 13134568226422339960868)) (node (node (lf 110510650499205) (lf 109961632350236) (lf 110510650499205) (lf 110510650499205)) (lf 1532077) (lf 7315529805) (lf 1958125)) (node (node (lf 3556941843) (lf 139650057355316) (lf 3556941843) (lf 3556941843)) (lf 12550840499) (lf 14698569875) (lf 3416479)) (node (node (lf 103914386186381) (lf 15772450916) (lf 103914386186381) (lf 103914386186381)) (lf 103916332548268) (lf 14967070875) (lf 3408183))) (node (node (node (lf 78582687194285503361908741) (lf 3309935) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 100617059377319) (lf 118211393151111) (lf 13208337187768711561254)) (node (node (lf 95118293082253) (lf 1597475) (lf 95118293082253) (lf 95118293082253)) (lf 12685025453) (lf 6376005711) (lf 2056371)) (node (node (lf 99516339626117) (lf 14228676692) (lf 99516339626117) (lf 99516339626117)) (lf 103916265447589) (lf 119311307415701) (lf 3277077)) (node (lf 12819062935) (lf 12819292335) (lf 69825498701915) (lf 3227973))) (node (node (node (lf 2617368583) (lf 3506557) (lf 2617368583) (lf 2617368583)) (lf 22542605918217) (lf 12101424440460528091144) (lf 909419)) (node (node (lf 927837190414786694) (lf 1335403) (lf 927837190414786694) (lf 927837190414786694)) (lf 7449600047) (lf 53331750412361) (lf 16846119099)) (node (node (lf 14429642899) (lf 116561655005256) (lf 14429642899) (lf 14429642899)) (lf 105015777091751) (lf 119311441649815) (lf 3522845)) (node (lf 303139) (lf 1630403) (lf 14967070935) (lf 3293515))) (node (node (node (lf 2751537159) (lf 116557896908816) (lf 2751537159) (lf 2751537159)) (lf 101716168335497) (lf 745549) (lf 1067481769849749676)) (node (node (lf 1204243) (lf 11275165736) (lf 1204243) (lf 1204243)) (lf 11215841098488869093392) (lf 14027432081) (lf 17114718431)) (node (node (lf 1270064576834265106) (lf 139652204838996) (lf 1270064576834265106) (lf 1270064576834265106)) (lf 1531963) (lf 136904298930377) (lf 3244331)) (node (lf 55528894275589) (lf 125907840344261) (lf 15101304993) (lf 3490135)))) (node (node (node (node (lf 1597575) (lf 3539301) (lf 1597575) (lf 1597575)) (lf 30239724216359) (lf 56630151012359) (lf 129757741859012)) (node (node (lf 900812293645844612) (lf 125354795368476) (lf 900812293645844612) (lf 900812293645844612)) (lf 1925295) (lf 7315496973) (lf 1941681)) (node (node (lf 3557007381) (lf 116560447045686) (lf 3557007381) (lf 3557007381)) (lf 12550824083) (lf 186922681647172) (lf 3514795)) (node (node (lf 103914654638229) (lf 15772467302) (lf 103914654638229) (lf 103914654638229)) (lf 1564735) (lf 123709890978005) (lf 3522871))) (node (node (node (lf 13221568645) (lf 3391859) (lf 13221568645) (lf 13221568645)) (lf 127005875314855) (lf 7896134315035445444742) (lf 127008828350631)) (node (node (lf 112710479093893) (lf 13423108168) (lf 112710479093893) (lf 112710479093893)) (lf 15906218149) (lf 7449862223) (lf 137454121795762)) (node (node (lf 810733704834072708) (lf 15033983072) (lf 810733704834072708) (lf 810733704834072708)) (lf 846777897163571348) (lf 972894631594852500) (lf 3408153)) (node (lf 855771900466610318) (lf 1144019321196298414) (lf 69825364451415) (lf 3227975))) (node (node (node (lf 79187223900077411688054791) (lf 3408255) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 57727649128485) (lf 110514274869385) (lf 1958123)) (node (node (lf 44533509398541) (lf 17046683683) (lf 44533509398541) (lf 44533509398541)) (lf 11745419407) (lf 53331750363153) (lf 3113082)) (node (node (lf 14429905047) (lf 126457259802696) (lf 14429905047) (lf 14429905047)) (lf 855785096552530086) (lf 972895731106496662) (lf 3326245)) (node (lf 1351843) (lf 46734412161093) (lf 17114587351) (lf 3244369))) (node (node (node (lf 2751537157) (lf 126453501706256) (lf 2751537157) (lf 2751537157)) (lf 828759099802173604) (lf 1695949) (lf 13503516619794991923246)) (node (node (lf 10134659219) (lf 100067638165556) (lf 10134659219) (lf 10134659219)) (lf 11879686313) (lf 1728595) (lf 2089185)) (node (node (lf 120407060603027) (lf 14362173526) (lf 120407060603027) (lf 120407060603027)) (lf 11585104751532957909018) (lf 1117015867454554312) (lf 3178801)) (node (lf 99517413531813) (lf 125907571875973) (lf 15504023779) (lf 3211615)))) (node (node (node (node (lf 1089541) (lf 3457383) (lf 1089541) (lf 1089541)) (lf 56628540153895) (lf 98531217821735768159698950) (lf 129757741613220)) (node (node (lf 15944059559941) (lf 16644276252) (lf 15944059559941) (lf 15944059559941)) (lf 1417261) (lf 14832738501) (lf 1007699)) (node (node (lf 5704687637) (lf 126456051843126) (lf 5704687637) (lf 5704687637)) (lf 169328347856932) (lf 186922681532436) (lf 3178761)) (node (node (lf 8117414157133615939724) (lf 2031851) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 8523341879) (lf 123709890928797) (lf 3375425))) (node (node (node (lf 13221666949) (lf 3449251) (lf 13221666949) (lf 13221666949)) (lf 127005875298439) (lf 44535120453701) (lf 127008761233574)) (node (node (lf 1216014783430647814) (lf 14362632278) (lf 1216014783430647814) (lf 1216014783430647814)) (lf 8707709976289488437388) (lf 14966972615) (lf 1040507)) (node (node (lf 5838659603) (lf 15436636262) (lf 5838659603) (lf 5838659603)) (lf 1499191) (lf 52232641470487) (lf 3522841)) (node (lf 999903581619536014) (lf 21475344432) (lf 12913288357382577635406) (lf 3408201))) (node (node (node (lf 11208351879) (lf 9663963152) (lf 11208351879) (lf 11208351879)) (lf 10920940888539839889416) (lf 114912455598217) (lf 7315693645)) (node (node (lf 97316510998665) (lf 11274838056) (lf 97316510998665) (lf 97316510998665)) (lf 16040452239) (lf 14027448521) (lf 2089087)) (node (node (lf 153933104447496) (lf 139651399532616) (lf 153933104447496) (lf 153933104447496)) (lf 855784546461073558) (lf 119311441764553) (lf 3375401)) (node (lf 1351717) (lf 46734143692805) (lf 193520556818512) (lf 3424597))) (node (node (node (lf 4899086345) (lf 139647641436176) (lf 4899086345) (lf 4899086345)) (lf 828759099802157192) (lf 1695939) (lf 16040911023)) (node (node (lf 10403111059) (lf 116560312827956) (lf 10403111059) (lf 10403111059)) (lf 1466419) (lf 6107619411) (lf 3187075)) (node (node (lf 981886983818403986) (lf 125359358771296) (lf 981886983818403986) (lf 981886983818403986)) (lf 12819325107) (lf 6376087579) (lf 3227955)) (node (lf 125906229469349) (lf 125908377182341) (lf 55531981545509) (lf 3375457))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3514795) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 125906229436549) (lf 1630279) (lf 13134568226422340206628)) (node (node (lf 110510650499207) (lf 100066027552796) (lf 110510650499207) (lf 110510650499207)) (lf 10994736881380318609442) (lf 1053962173398220994) (lf 131407143362735)) (node (node (lf 7748434236364146507923) (lf 12080472116) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 3691405331) (lf 14295916691) (lf 3293443)) (node (node (lf 88521223397525) (lf 139653010145376) (lf 88521223397525) (lf 88521223397525)) (lf 9224227824150620029082) (lf 16846135515) (lf 3506485))) (node (node (node (lf 2483200005) (lf 3342701) (lf 2483200005) (lf 2483200005)) (lf 88858040197222780681601030) (lf 118210990497927) (lf 61029808136231)) (node (node (lf 86321394720901) (lf 12080930868) (lf 86321394720901) (lf 86321394720901)) (lf 7315234853) (lf 8707854109071898083468) (lf 1666398938913718322)) (node (node (lf 99516339626131) (lf 13422362691) (lf 99516339626131) (lf 99516339626131)) (lf 101716973740197) (lf 117112149942421) (lf 3326221)) (node (lf 14966595739) (lf 12819325111) (lf 1008927827197264028) (lf 3522881))) (node (node (node (lf 2617319431) (lf 3416479) (lf 2617319431) (lf 2617319431)) (lf 8486322024707295297670) (lf 44535120437257) (lf 57731139051561)) (node (node (lf 11745222791) (lf 15435874339) (lf 11745222791) (lf 11745222791)) (lf 4228243495) (lf 16040714383) (lf 8255135803)) (node (node (lf 47832446984199) (lf 2031811) (lf 47832446984199) (lf 47832446984199)) (lf 1396149973036613654) (lf 1540282755446259734) (lf 3391773)) (node (lf 123705863938193) (lf 680003) (lf 15101321431) (lf 3162443))) (node (node (node (lf 7305658333200028598407) (lf 9664225296) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 92919941079177) (lf 972888033719779464) (lf 15906676909)) (node (node (lf 7674638256168252850316) (lf 123156577386536) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 3288703017) (lf 114912724066449) (lf 1720444884026638398)) (node (node (lf 18790645768) (lf 14227955796) (lf 18790645768) (lf 18790645768)) (lf 101717040857256) (lf 123709622493385) (lf 3522857)) (node (lf 55528894308389) (lf 97926681079912863791333380) (lf 15101321437) (lf 3408215)))) (node (node (node (node (lf 1597573) (lf 3424613) (lf 1597573) (lf 1597573)) (lf 8412526037914533249156) (lf 47833655336967) (lf 130307497681061)) (node (node (lf 110512261111941) (lf 116558702215196) (lf 110512261111941) (lf 110512261111941)) (lf 1925293) (lf 5436448781) (lf 1958097)) (node (node (lf 5704425491) (lf 12214362166) (lf 5704425491) (lf 5704425491)) (lf 12148170899) (lf 8043744303020015894674) (lf 3449251)) (node (node (lf 121506572230797) (lf 16644866148) (lf 121506572230797) (lf 121506572230797)) (lf 103916332548252) (lf 14698569883) (lf 3424567))) (node (node (node (lf 9463472261) (lf 3342703) (lf 9463472261) (lf 9463472261)) (lf 96218610196615) (lf 127007486173319) (lf 13208364209916567142438)) (node (node (lf 112710479126669) (lf 1335363) (lf 112710479126669) (lf 112710479126669)) (lf 11879686285) (lf 7449747535) (lf 1859795)) (node (node (lf 117108525670533) (lf 14362001475) (lf 117108525670533) (lf 117108525670533)) (lf 101716973625493) (lf 121510330671253) (lf 3293461)) (node (lf 12819062927) (lf 140200551833775) (lf 53332690001999) (lf 3293509))) (node (node (node (lf 2617434119) (lf 3539325) (lf 2617434119) (lf 2617434119)) (lf 57727649128487) (lf 12101532526851584983048) (lf 876643)) (node (node (lf 1187857) (lf 1925283) (lf 1187857) (lf 1187857)) (lf 11879702695) (lf 53331750412305) (lf 1144052309766652090)) (node (node (lf 118209782145171) (lf 117661166649416) (lf 118209782145171) (lf 118209782145171)) (lf 101717107859607) (lf 122609976533143) (lf 3178789)) (node (lf 319523) (lf 1728707) (lf 17114587355) (lf 3342667))) (node (node (node (lf 4899020807) (lf 117657408552976) (lf 4899020807) (lf 4899020807)) (lf 97318121808009) (lf 745551) (lf 1957999)) (node (node (lf 1543675923) (lf 15771959336) (lf 1543675923) (lf 1543675923)) (lf 11879702697) (lf 15101206729) (lf 17114718399)) (node (node (lf 10537361555) (lf 123159664394326) (lf 10537361555) (lf 10537361555)) (lf 4228341811) (lf 1008925627905638600) (lf 3260715)) (node (lf 88253503491431971867082756) (lf 112713432342661) (lf 8302034753247350751392) (lf 3539287)))) (node (node (node (node (lf 1335443) (lf 3359079) (lf 1335443) (lf 1335443)) (lf 25841275035655) (lf 56630687883271) (lf 129757741858980)) (node (node (lf 900812294115631238) (lf 126454307012636) (lf 900812294115631238) (lf 900812294115631238)) (lf 1532067) (lf 14027432133) (lf 1712305)) (node (node (lf 5704491029) (lf 117659958689846) (lf 5704491029) (lf 5704491029)) (lf 6863008549520194945170) (lf 186922681647124) (lf 3547567)) (node (node (lf 6936696433977169445004) (lf 16644882534) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 4228341815) (lf 123709890977949) (lf 3522875))) (node (node (node (lf 11074117765) (lf 3424627) (lf 11074117765) (lf 11074117765)) (lf 127004935774343) (lf 8486430125394151096454) (lf 131407143297191)) (node (node (lf 112711552966797) (lf 14227767331) (lf 112711552966797) (lf 112711552966797)) (lf 12684992653) (lf 14027448519) (lf 16711884985)) (node (node (lf 954848892909928580) (lf 15301640259) (lf 954848892909928580) (lf 954848892909928580)) (lf 828761849185206420) (lf 990909030104334484) (lf 3424537)) (node (lf 999887088542466190) (lf 21475344432) (lf 69825364418639) (lf 3293511))) (node (node (node (lf 10134560903) (lf 3441023) (lf 10134560903) (lf 10134560903)) (lf 57727649128457) (lf 119311039013063) (lf 1925347)) (node (node (lf 44533509398537) (lf 17046986878) (lf 44533509398537) (lf 44533509398537)) (lf 16040452263) (lf 12396576851988690042896) (lf 25502367852)) (node (node (lf 118209782145159) (lf 13422649416) (lf 118209782145159) (lf 118209782145159)) (lf 855785096552530070) (lf 999917878962077846) (lf 3211559)) (node (lf 1368227) (lf 55530505183301) (lf 17114587343) (lf 3342673))) (node (node (node (lf 4899020805) (lf 9664552976) (lf 4899020805) (lf 4899020805)) (lf 792726454291169416) (lf 1679555) (lf 13503584176538449985582)) (node (node (lf 10403094675) (lf 12080144436) (lf 10403094675) (lf 10403094675)) (lf 11879686289) (lf 5839167571) (lf 2040033)) (node (node (lf 12550627475) (lf 15772336214) (lf 12550627475) (lf 12550627475)) (lf 12819341499) (lf 1794139) (lf 3211569)) (node (lf 95119098552453) (lf 125908377247941) (lf 8634112179769926238370) (lf 3293535)))) (node (node (node (node (lf 872488965) (lf 3506535) (lf 872488965) (lf 872488965)) (lf 56627600613383) (lf 118211393167559) (lf 1892455)) (node (node (lf 42333143965709) (lf 139648446742556) (lf 42333143965709) (lf 42333143965709)) (lf 3288703013) (lf 15906480325) (lf 1007667)) (node (node (lf 46731190509573) (lf 12214689846) (lf 46731190509573) (lf 46731190509573)) (lf 169328347856916) (lf 121510599237843) (lf 3211529)) (node (node (lf 8117414155484147122316) (lf 17046683755) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 8523341871) (lf 123709890863261) (lf 3408193))) (node (node (node (lf 13221798021) (lf 3187075) (lf 13221798021) (lf 13221798021)) (lf 6715398561535624495238) (lf 57729259987013) (lf 130857387475110)) (node (node (lf 9731956871) (lf 15033172003) (lf 9731956871) (lf 9731956871)) (lf 1433647) (lf 16040714439) (lf 1007707)) (node (node (lf 3691175943) (lf 1925187) (lf 3691175943) (lf 3691175943)) (lf 34638307581975) (lf 52232641372183) (lf 3244315)) (node (lf 999903581216882830) (lf 2621488) (lf 123710025195735) (lf 3424585))) (node (node (node (lf 13355835527) (lf 10939924496) (lf 13355835527) (lf 13355835527)) (lf 10920940892388331929608) (lf 119310502109321) (lf 7315693613)) (node (node (lf 97317584773257) (lf 13087604776) (lf 97317584773257) (lf 97317584773257)) (lf 8781505959783715618958) (lf 114912858284177) (lf 69826438225983)) (node (node (lf 153933104447496) (lf 117661971955796) (lf 153933104447496) (lf 153933104447496)) (lf 101717107974313) (lf 136903762043093) (lf 3408169)) (node (lf 29140078370853) (lf 55530236715013) (lf 193520556818512) (lf 3473749))) (node (node (node (lf 40134926016521) (lf 10469269532) (lf 40134926016521) (lf 40134926016521)) (lf 385069) (lf 1794255) (lf 17114718415)) (node (node (lf 12013723795) (lf 117659824472116) (lf 12013723795) (lf 12013723795)) (lf 3691421747) (lf 5839151123) (lf 3195139)) (node (node (lf 1286173) (lf 126458870415456) (lf 1286173) (lf 1286173)) (lf 12819325083) (lf 8255135771) (lf 3375413)) (node (lf 125905424130181) (lf 7822338331541218279556) (lf 59930430971973) (lf 3408225))))) (node (node (node (node (node (lf 1106053) (lf 3539297) (lf 1106053) (lf 1106053)) (lf 6641602578041397330052) (lf 47834058006599) (lf 13134550210374361710628)) (node (node (lf 110512261111943) (lf 10469531676) (lf 110512261111943) (lf 110512261111943)) (lf 1433773) (lf 1679437) (lf 140203773255855)) (node (node (lf 1220629) (lf 15772057652) (lf 1220629) (lf 1220629)) (lf 92484965266054652776169490) (lf 14698602707) (lf 3326211)) (node (node (lf 103914654638235) (lf 126459138850916) (lf 103914654638235) (lf 103914654638235)) (lf 103916399665309) (lf 14967070931) (lf 3522869))) (node (node (node (lf 4630683653) (lf 3211631) (lf 4630683653) (lf 4630683653)) (lf 88859811084653856798556166) (lf 127007083520135) (lf 13208364209916567371846)) (node (node (lf 95117487743109) (lf 12214255651) (lf 95117487743109) (lf 95117487743109)) (lf 7315234829) (lf 1695823) (lf 2056419)) (node (node (lf 117108525670547) (lf 13423370312) (lf 117108525670547) (lf 117108525670547)) (lf 103915996995749) (lf 121510599237829) (lf 3211535)) (node (lf 12819112087) (lf 140200551866551) (lf 1826911) (lf 3547567))) (node (node (node (lf 4764803079) (lf 3441021) (lf 4764803079) (lf 4764803079)) (lf 1384489) (lf 57729796874249) (lf 1925227)) (node (node (lf 13892706439) (lf 15436374118) (lf 13892706439) (lf 13892706439)) (lf 7449468967) (lf 8781650092566125265038) (lf 17114816731)) (node (node (lf 10256777044238822162438) (lf 17046683715) (lf 10256777044238822162438) (lf 10256777044238822162438)) (lf 11437260579116744491030) (lf 119311441748167) (lf 3440925)) (node (lf 123156108116112) (lf 811075) (lf 15101321423) (lf 3195211))) (node (node (node (lf 1122313) (lf 13087408144) (lf 1122313) (lf 1122313)) (lf 101716705222823) (lf 972891882211819656) (lf 15906480301)) (node (node (lf 7674638256168252850312) (lf 125355600674856) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 3288702993) (lf 15101206733) (lf 17114816735)) (node (node (lf 1269787) (lf 15772319828) (lf 1269787) (lf 1269787)) (lf 136351858475176) (lf 136904298930389) (lf 3162411)) (node (lf 55528088969221) (lf 97926681115943859833552900) (lf 15101321433) (lf 3424599)))) (node (node (node (node (lf 1204359) (lf 3457381) (lf 1204359) (lf 1204359)) (lf 8412526040113556504708) (lf 56629748359175) (lf 125909316706469)) (node (node (lf 110512261177481) (lf 117658213859356) (lf 110512261177481) (lf 110512261177481)) (lf 1433763) (lf 7315497029) (lf 1958065)) (node (node (lf 46732801122323) (lf 13087719478) (lf 46732801122323) (lf 46732801122323)) (lf 12550856883) (lf 1744981) (lf 3457285)) (node (node (lf 121508719730843) (lf 139653278580836) (lf 121508719730843) (lf 121508719730843)) (lf 103916332482716) (lf 16846119067) (lf 3473719))) (node (node (node (lf 10000343173) (lf 3482023) (lf 10000343173) (lf 10000343173)) (lf 127005338443943) (lf 127008023044231) (lf 13208364209366475784230)) (node (node (lf 112711552868493) (lf 1597603) (lf 112711552868493) (lf 112711552868493)) (lf 12684992677) (lf 6375989319) (lf 1859763)) (node (node (lf 117110136348821) (lf 14362894422) (lf 117110136348821) (lf 117110136348821)) (lf 103915996881045) (lf 990910679573217476) (lf 3277079)) (node (lf 12819030159) (lf 17114325175) (lf 69825498701911) (lf 3342661))) (node (node (node (lf 4764917767) (lf 3359103) (lf 4764917767) (lf 4764917767)) (lf 57727112241161) (lf 12101532530700077023240) (lf 1007723)) (node (node (lf 26939175837705) (lf 2031651) (lf 26939175837705) (lf 26939175837705)) (lf 12819243183) (lf 53331750395977) (lf 25502367852)) (node (node (lf 12282159239) (lf 123158724870216) (lf 12282159239) (lf 12282159239)) (lf 105015642841255) (lf 999917878962176198) (lf 3227941)) (node (lf 417827) (lf 1859779) (lf 140202699579599) (lf 3178833))) (node (node (node (lf 40134925950983) (lf 123154966773776) (lf 40134925950983) (lf 40134925950983)) (lf 101716168319113) (lf 876623) (lf 69826438291535)) (node (node (lf 1812127763) (lf 16644374568) (lf 1812127763) (lf 1812127763)) (lf 11879702673) (lf 14027399313) (lf 1148555359906676926)) (node (node (lf 12550643867) (lf 125358687682646) (lf 12550643867) (lf 12550643867)) (lf 4228341787) (lf 1117015867454570708) (lf 3309867)) (node (lf 88255274378863047984037892) (lf 125908377215173) (lf 1859683) (lf 3359067)))) (node (node (node (node (lf 1597587) (lf 3408231) (lf 1597587) (lf 1597587)) (lf 56628003282983) (lf 98530627489893313900199942) (lf 125909249589412)) (node (node (lf 900812294115631236) (lf 10469859356) (lf 900812294115631236) (lf 900812294115631236)) (lf 1925307) (lf 14832771277) (lf 130857723101360)) (node (node (lf 3556941829) (lf 123157516910646) (lf 3556941829) (lf 3556941829)) (lf 1482805) (lf 1531270608053633044) (lf 3358983)) (node (node (lf 8117288054694580748428) (lf 139653412798566) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 8523341883) (lf 121510733455517) (lf 3277119))) (node (node (node (lf 13221601413) (lf 3539315) (lf 13221601413) (lf 13221601413)) (lf 100617059360903) (lf 8486466157489704943750) (lf 130857387704518)) (node (node (lf 918828891648401540) (lf 14228414548) (lf 918828891648401540) (lf 918828891648401540)) (lf 15906349229) (lf 14966989007) (lf 16711876792)) (node (node (lf 1237015) (lf 15302418532) (lf 1237015) (lf 1237015)) (lf 846776247694688404) (lf 990910679573102740) (lf 3473689)) (node (lf 999903581619568790) (lf 2621502) (lf 12913153249393756520526) (lf 3342663))) (node (node (node (lf 11208302727) (lf 3506559) (lf 11208302727) (lf 11208302727)) (lf 10920688686960707141640) (lf 114912455614601) (lf 2056427)) (node (node (lf 10035244958226898321416) (lf 98967321215016) (lf 10035244958226898321416) (lf 10035244958226898321416)) (lf 12819226767) (lf 12396644407632502292496) (lf 25502367852)) (node (node (lf 963870385950048390) (lf 15772221512) (lf 963870385950048390) (lf 963870385950048390)) (lf 828762948696850582) (lf 999917328870719638) (lf 3227943)) (node (lf 1466531) (lf 42336097181701) (lf 9371954918371161194702) (lf 3375445))) (node (node (node (lf 40134925950981) (lf 15771762704) (lf 40134925950981) (lf 40134925950981)) (lf 828755251310133384) (lf 1794253) (lf 17114718439)) (node (node (lf 12013707411) (lf 13087703092) (lf 12013707411) (lf 12013707411)) (lf 11879653521) (lf 6107603027) (lf 17047683296)) (node (node (lf 14698111123) (lf 16644751446) (lf 14698111123) (lf 14698111123)) (lf 12685107355) (lf 6376087635) (lf 3309873)) (node (lf 125905692598437) (lf 117111747289221) (lf 1876069) (lf 3318163)))) (node (node (node (node (lf 1409359877) (lf 3539303) (lf 1409359877) (lf 1409359877)) (lf 30239724199943) (lf 127007486189767) (lf 61029942616135)) (node (node (lf 42334217805837) (lf 11274616867) (lf 42334217805837) (lf 42334217805837)) (lf 3288702989) (lf 13758931085) (lf 811091)) (node (node (lf 46732801187861) (lf 15772074038) (lf 46732801187861) (lf 46732801187861)) (lf 1387137825643986964) (lf 119311307530437) (lf 3178765)) (node (node (lf 8117414157133615890572) (lf 17047576702) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 69823216705591) (lf 121510330736797) (lf 3440961))) (node (node (node (lf 7231862348606289805445) (lf 3219847) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 8486322024707362447522) (lf 40136939708425) (lf 57731273498697)) (node (node (lf 96216999387271) (lf 15033720928) (lf 96216999387271) (lf 96216999387271)) (lf 3288719399) (lf 13893165199) (lf 1007675)) (node (node (lf 5838659591) (lf 1597547) (lf 5838659591) (lf 5838659591)) (lf 1396149973036711974) (lf 1540282755446358086) (lf 3277083)) (node (lf 10805813393) (lf 1597507) (lf 15101321435) (lf 3457353))) (node (node (node (lf 11208417415) (lf 92368640737296) (lf 11208417415) (lf 11208417415)) (lf 10920940892388331913224) (lf 972891882211819716) (lf 7315497005)) (node (node (lf 6493974569610265067656) (lf 109962437656616) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 1450033) (lf 14027448465) (lf 1720444884832075870)) (node (node (lf 18790662164) (lf 123159530176596) (lf 18790662164) (lf 18790662164)) (lf 136901614297269) (lf 123709622509769) (lf 3424553)) (node (lf 24741763391493) (lf 55531042086981) (lf 23623114846) (lf 3490133))) (node (node (node (lf 4899282953) (lf 10940022812) (lf 4899282953) (lf 4899282953)) (lf 483373) (lf 1925327) (lf 17114718383)) (node (node (lf 14161207443) (lf 123157382692916) (lf 14161207443) (lf 14161207443)) (lf 3959857203) (lf 6107586579) (lf 3227907)) (node (node (lf 156132597514260) (lf 15033262176) (lf 156132597514260) (lf 156132597514260)) (lf 16845889723) (lf 12765696389844703002650) (lf 3391797)) (node (lf 99517413499013) (lf 8412634141899923931268) (lf 59930430971941) (lf 3440993))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x14fa4d1c40b0a7d 0x1ffa4d2c4110b5a 0x26a639a89a79076 0xe2419c49ab8bbe) (w 0xd524d6c12b03fe 0x7e419c49af8612 0x1aec37149b18256 0x26d627a85409367)) (q (w 0x26de367869b0a25 0x202a4dcc69b0dc5 0x1f8c2a249bb908a 0x58c4dec7310e32) (w 0xbf408d831c937f 0x270e2e7854e9383 0x1ee44e2c8510fc5 0x27264288788938f))) (q (q (w 0x211442149cb8e62 0x1b3c4e7c7fd139b 0x196c4e9c5df13a3 0x127c24d819c93ab) (w 0x1ac039800493af 0x276e16d80ca93b3 0x57a4eec6af0c71 0x271439849df8282)) (q (w 0xd024f1c54113c3 0x1e444f2c6e30d3a 0x1fac386871310aa 0x1a8c2a049e78fce) (w 0xec093801893d3 0x14524f5c52f0a62 0x214442749ed89ea 0x6524f8c84113df)))) (q (q (q (w 0x15524f9c16d024a 0x14ca4fac5c1083a 0x27e609889f787e2 0x1a8c4fdc1130639) (w 0x27fe1b186b693fb 0x23ea500c5f10c4d 0x280e48488f90ad2 0x1ff43a2c8450e89)) (q (w 0x1f8c42887d6940b 0x1e0441d8746940f 0xc6618c81831413 0x1f1a505c8450f39) (w 0x21443fd4a0d907e 0x1a92508c84f141f 0x1e02418c7191062 0x174c2a84a139076))) (q (q (w 0x206c41787e8942b 0x28661d78358942f 0xd5250dc69f0c0d 0x21143ec4a1d875e) (w 0x1f8a510c7fd143f 0x20144014a0f941e 0x1dfa512c7a31447 0xdc40b54a279416)) (q (w 0x108c2a943718afa 0x28a641d87da8afb 0x1d1e0c185190e8e 0x14ba515c69b0dbd) (w 0xc2450e4a2d87d2 0x28c62128554945f 0x192519c39b0dc5 0x21443cd4a35846a))))) (q (q (q (q (w 0x28e64288840946f 0xa6251dc9c90f35 0xfa429b4a3d83e6 0x29063c4833e947f) (w 0x1d22521ca3b0775 0x1fdc3e54a458e26 0x291e14284710ede 0x2926329867f0531)) (q (w 0x4a4525c30d0665 0x293e0948018949b 0xce2528c4250031 0x1c243b84a5383e6) (w 0x14042984771850a 0x295e4dc853e94ab 0x121252cc6a10c0d 0x119a52dc5970b3e))) (q (q (w 0xa6252ec465092a 0x21143bf4a5f8552 0x23444a2801894c3 0x298e4028784928b) (w 0x20bc3ee4a658fbe 0x181c28b8a67901e 0x29ae51085e294d3 0x18f2536c4250aa5)) (q (w 0x8ac1ac4a6f8466 0xe9e1d3829894e3 0xef2539ca37109d 0x1a8c28c4a75944e) (w 0x29ae535851a94ef 0x294253cc8050fbd 0x214440a4a518796 0x29f636086e294f7)))) (q (q (q (w 0xa1253fc6b106ad 0x8d413c476f8ede 0x2a0e25e86889503 0x2a162c0849b0909) (w 0x2a1e28581730b21 0x7540eb83571151 0x10a420f894c9513 0x1e241cd83449517)) (q (w 0x1df4377871912b6 0xc54089831d06f6 0xdee17d891111f2 0xd0c51dca3b076d) (w 0xb44377895b0736 0x3f41bd8363047a 0x161444586b305f6 0x14cc24d84850b2e))) (q (q (w 0x255c10881d50a62 0xdee1a68911026e 0x2a3638c87890685 0x23e417e831d0efa) (w 0x41c07980190262 0x4dc1a6891106f6 0x140410881d50aa2 0x284c423437b8d6e)) (q (w 0x44c369831d1427 0x27ae52d89ea951f 0x1aec52dc5d312b5 0x211a548c2fd151e) (w 0x284c3694a939076 0x1ae454ac3211427 0xd2446f86b303ca 0x2a46548891106c2)))))) (q (q (q (q (q (w 0x23e4527c131149d 0x14cc4a881071522 0x1214250849b0c26 0x27ac44586b70b02) (w 0x2a5e0ea89570a02 0x12141fa8a9112a1 0x3dc47c86b30b12 0x41c01d80190252)) (q (w 0x222c54b85310a5e 0x140435b837b13d6 0xf2c4ab84331296 0x18cc31a806303aa) (w 0x2a46378897886f7 0x1e7454bc3b70736 0xbf418e877f0e16 0x1b4a54cc233122a))) (q (q (w 0x1bc44bc8a9b8d76 0x1e043868847153b 0x2a6447181e50642 0x140c25084849533) (w 0x81c01c85330a6e 0x184c30b82630566 0x44c54c896f07de 0x1adc4ba81d511fa)) (q (w 0x11a401883369533 0xfa429b8497071e 0x140c28284850032 0x16143594a9f8d62) (w 0x64242830d1543 0x14cc29883f107d2 0x14da54fca4f153e 0x642cf83e9025a)))) (q (q (q (w 0x27ac2818505090a 0x2a962cf8a3e9547 0x1a5a553c503090a 0x1aec5484aa98cd6) (w 0x2ab632c86969557 0x2a162998a850a61 0xa442c486e70d99 0x18544b04aaf8526)) (q (w 0xfec1fb8aa89563 0x52c00c81310a66 0x2102559c5010796 0x1bc44b54ab59392) (w 0x1b4c55a833e956f 0xcfa55ac6bb0736 0x1e6c1db4ab98736 0x282e50588429577))) (q (q (w 0x20ec3cf4abd876e 0xfbc30b4abf8ebe 0x2b0e36586b29583 0x2b161f484e308d1) (w 0x2a7c4f5812f154d 0x2a7e11e82870522 0x2a7a553ca130635 0x1adc0ea836306be)) (q (w 0x1a8c18e4a9f8ad2 0x2b263fd85de958f 0x14fc565c7e30e32 0x62567c5af159b) (w 0x14c42a8803b01e6 0x14042c285890a5e 0x11c4506882695a3 0x21043694ad38ce6))))) (q (q (q (q (w 0x14fc3f1871915ab 0x10cc28089ea95af 0x2b6603181d50796 0x295a56dc3650d6d) (w 0x1c3438988550fd6 0x16bc19f878d0f22 0x20ec3f34a578736 0x2b7e29f885515bb)) (q (w 0x295c34e86a31466 0x20ec3de4a578b5e 0x113c571c7ff15c3 0x1e32573c5e115cb) (w 0xcfc3c6c8551076 0x20e437f4ae98dc6 0x2bb6002876b15d7 0x1f22577c83b0ebd))) (q (q (w 0x11c40028aeb95d6 0x2bce32c86d095e3 0x1acc1aa837f0d99 0x1aac3774af58622) (w 0x1c2c42186d295ef 0x2bee4e786d295f3 0x28f419a4afd8bc6 0x2bfe17e831a947b)) (q (w 0x1f22580c8430da1 0x2bac2384b039072 0x2c1634c860495d7 0x14fa583c3090669) (w 0x21143dd4b098b5e 0x28842894b0b8fb2 0x2c3e044827a961b 0xeea588c30b0531)))) (q (q (q (w 0xbf419f4b138736 0x2c5e0df81ba962b 0x1b8a58cc1e50c0d 0xdf41d94b1b9422) (w 0x1c1a1bec1bb036a 0xc3408247078e12 0x1854349827a8e13 0xcc258ec36303f6)) (q (w 0xa6418586b306f2 0x1b4a58fc27b05e6 0x1f6442185130d36 0x2c8e3dd8b218e16) (w 0x2c96289869f0c05 0x2c9e38587d91016 0xccc1d282af0531 0x2ca618489af066a))) (q (q (w 0x1aca595c1250031 0x1ff42ef4b2d861e 0x2cc64e28840965f 0x1e44599c8050fd5) (w 0x2cde0458468966b 0x962525c1251495 0xc3c14c4b3983ca 0x1aec27a8ad69677)) (q (w 0x2cf608f851495af 0x181a4e7c9cf0bc5 0xeda59fc1e50c8a 0x144a5a0c5df144a) (w 0x198c3094b438d46 0x2d1e55e86d2968b 0xc74513ca27076d 0x2bee57d85de9693))))))) (q (q (q (q (q (q (w 0x8f25a5c1bf01cd 0xa625a6c2cd04ce 0x282c3684b4f8d92 0x2ad25a9c3bd16a3) (w 0x2cd41a14b5585fa 0x50417e854516af 0x1c2c5804b598b5e 0x1b644e687329603)) (q (w 0x1f025aec16516b7 0x2d7e3b187c1900a 0x7945584b61889e 0x1c2c3bf831b03b6) (w 0x2d4c1de86590f3a 0x1cee38a873a96c7 0x172c2a84b6582ca 0x2da609b816296cf))) (q (q (w 0x2d863228b6104b5 0xf6448a84231221 0x2dae28a851b09ea 0x220a5b6c3d90a25) (w 0x13242f14883822a 0x2dc6514884696df 0x19641e886cf0a36 0x14525b9c6150c2e)) (q (w 0x1f7c5bac6d30d36 0x1e143868713108e 0x2dac48c47df8f02 0x1c0437f800496d7) (w 0x290638c8a4096ef 0x1a8c38687db0a29 0x1f7c369831d108e 0x2dee399816496f3)))) (q (q (q (w 0x4125bec9ab02c9 0x1acc00c86cd0b1e 0xa44192832d040a 0x19142264b7f8526) (w 0x2e0e0b781b69703 0xcfa5c2c07902c5 0x1c343c487db1686 0x2d0e42088470e32)) (q (w 0x8145c3c49507f9 0x1b3c32c86150d2e 0x143c1e88b431713 0x1e2409b83449717) (w 0x2104283871916fe 0x196433186cf090a 0xe6c5c586130c2e 0x2e2e14986bb0db6))) (q (q (w 0x1c2c5bf873316d1 0x1b3c24288430a0e 0x184c30b86590cc6 0x2dfe14986bb0db6) (w 0x4dc2d384f30aa1 0x1f6c0b185df0a26 0x1c2c38687330ffa 0x2e245c6c843108e)) (q (w 0x244403f8b7f07a2 0x8f41b28b8b11b2 0x143c35d821103aa 0x1a5c01e8b8696ff) (w 0x141c5614b878c2a 0x198c14c84851587 0x184a5c4c6510cca 0xd245c48b8b970e))))) (q (q (q (q (w 0x143c0ea8b7f0472 0xaa401e820696ff 0x8f430a861306be 0x7545bf82cd0d26) (w 0x1fc5c04b7f8d6a 0x1c3442386d2971f 0x2e4e2898b918fb6 0x2e5647c83d91201)) (q (w 0x177a5bcc11b16f1 0x154438685a70ffe 0x2e4c22684f30f7a 0x2e541a6807f0c8a) (w 0xd9446b88f91202 0x2dba5cbcb79080a 0x196438686970ffe 0x2e3422686cf0f7a))) (q (q (w 0x2e66202807f0c8a 0x23625cdc7711059 0x2e343694b9d956a 0x2e3635d8b9d00fe) (w 0x1b3c5cfc4c91559 0x1ff44238ba18bc6 0x1f643ed870b0e1a 0x2e3455a89108fb7)) (q (w 0x1aec3ed85130d46 0x1cc409b815e971b 0x1e242d387190aa2 0x2dac1cd833f15d2) (w 0x144627986a30a22 0x2dae3fd88411741 0x14413883f0df9 0x4f42d8864b0ce6)))) (q (q (q (w 0xd1451986e1039e 0xf644884ba3867e 0xe6c5d14ba59232 0x1c643c4884f174a) (w 0x1454086811916d6 0x1f6c5c683c10a22 0xd7c11e82bd059a 0x18741e58b7f172e)) (q (w 0x18d4031821103aa 0x10a421186bb0c66 0x185c5ca45118d6a 0xcfc351851307a2) (w 0x2dac1cd87190f12 0x98c13388f30fb6 0x2de4288823306c6 0x1aec31986350422))) (q (q (w 0x123c36745118846 0x2e3657c879c96ff 0xb7c1dd4b978776 0x2e9e3cd8b6b1747) (w 0x1a5a5d4c6bb172d 0x200c5d04bab8992 0x1e8c38587131086 0x2ea416f83b70f3a)) (q (w 0x2cec1aa4ba18d76 0x23625d6c1d50472 0x7ec221844504b6 0x178c5d688f31222) (w 0x210c385875d0ffa 0x19642a581db0d9e 0x199435b86170ca2 0x108c31982110c26)))))) (q (q (q (q (q (w 0x152c35b4baf87a2 0x2ebc5ca8ba5135e 0x2de45d083930736 0x2e8621186bb0c6a) (w 0x8e45d6834f1711 0xd3e328866503aa 0x146c185811b11e5 0x19945c487db0532)) (q (w 0x2e1a5d7c91f0d26 0x2ebc309861504c2 0x2e1e28781d5045e 0x112c2698b1710c5) (w 0x1b3c421870b0f76 0x4544428b8b0cb2 0xb3403f87db0a36 0x8f446c82d305a2))) (q (q (w 0x10141e58911170e 0x18cc31a806303aa 0x143c21484230d76 0xb34130823c962f) (w 0x1b3c32c86151716 0xf2c58b839b1686 0x18d4031821103aa 0x143c21186bb0c66)) (q (w 0x11dc23c8af4962f 0x185401e801907fa 0x2c5c1a78af58c26 0x1adc2a4854b0a8e) (w 0x18cc03181d50796 0x1b6c28784290846 0x132457e4b179742 0xdfc14c4b878d2e)))) (q (q (q (w 0xc2435989af0cae 0xcc25d7c2a90412 0x2e4428d4bb18612 0x178c4d3875e9767) (w 0x1fc4d3c4d304ba 0x240446b88610c8a 0x2ec45d9811b11f2 0x2ece16f82f50556)) (q (w 0x2eb4187837f0d65 0x2ed611c81d50532 0x1acc5bc8309120d 0x2ebc5d98bb50cae) (w 0x7542a58547170e 0x108c31986350422 0x1d925d7c2390466 0x1f0c12e87658e2a))) (q (q (w 0x1fc5cc844d05be 0x23e448088d70c8a 0x1c543c94b99880a 0xe6c3e1833f0f27) (w 0x1fc32288f3089a 0x2e6446b86a3175e 0x18d410884051726 0x240421188f91742)) (q (w 0x2e6635d8b79162e 0x1c2c16f879d0775 0x1a8c28987d90fb6 0x2e9c38c8789067e) (w 0x2e6411988f30736 0x2de45d086350422 0x9a458f4b998d76 0x112a134c1d504c2))))) (q (q (q (q (w 0x6258fc5e315c6 0xccc4d88bb3861a 0x247c1348b86976f 0xe6c5a186d284d3) (w 0x1aec108822f04d2 0x244403f844a84d3 0x1ffc38687bd1572 0x1a8c3c485e3173a)) (q (w 0x1a5c28987190992 0x8f416687db16d6 0x1adc2a38baf04d2 0x8440ea84051732) (w 0x1aec319863500c6 0x9a658b8ba10846 0xe1c3dec22f0531 0x191419c88d90712))) (q (q (w 0x2214304860303b6 0x2e1e0ea89111232 0x152c5c382391651 0x2e1e21181d50d6e) (w 0x8cc301864511ad 0x2e1c47988f91202 0x4543c4880d1572 0x1c3434f86a3020e)) (q (w 0x211c289851b0e32 0x1a4c36787db16d6 0x2de413486510cb2 0x8442888ba1162e) (w 0x9a621186bb0c6a 0x1adc2a5854715e9 0x1c543c345118796 0xf841ed89508a8f)))) (q (q (q (w 0x2bb657682848e2b 0xff257ac2011761 0x185430b8033093a 0x144258bc1fb163a) (w 0x1b34148823d06be 0x142418684770d66 0x185401e801907fa 0x18c0ea83cb0c26)) (q (w 0x2dae1af8b068a23 0x14425c3cae30bc5 0x7ec1fe84790de2 0xf2c3098615007a) (w 0x41c09b81048a23 0x12142c7816502c6 0x256c478807f0cc6 0x210c38587330de2))) (q (q (w 0xc3435986b90d9e 0xf2c10280190a12 0x1964328806303aa 0x21ec2698b1e8b1f) (w 0x256c47880e300fe 0xb4c16686f10d22 0xec01b8b6b047a 0xf4424e83fd0066)) (q (w 0x144458b858f0c2e 0x18c0ea84050796 0x163e3ef831c8a23 0x1f7e5bc811b0d3a) (w 0x1bc44854b1791ae 0x9a428887df163f 0x10a4211850f0c66 0x2de63b582848a23)))))))) (q (q (q (q (q (q (q (w 0x14525ccc6a1067d 0x2e863678b9d96e2 0x210428a869b0d9d 0x1a8c5d04baf8fae) (w 0x1a643014bb98d3a 0x1a5c3ed86591777 0x1fc22388f105ee 0x21ec399880f02ca)) (q (w 0x1324269870b0e22 0x146c53587d90fba 0x1bc44ad898f07b2 0x1132388c4230c6a) (w 0x1f242384bbd80fe 0x144413487108f93 0xe241c382988e23 0x2ede1b18bb7177f))) (q (q (w 0xce419981f91765 0x2f06378899e9767 0x2efc5e1c6f11139 0xde451e4bc59782) (w 0x2eca51ec6570d56 0xf2c1178363178a 0x21ea5e2c06303aa 0x2c8c2264bc789a6)) (q (w 0x23c41ec864500fe 0x1014378895b131e 0x178c57184489647 0x108c5e28b229793) (w 0x9a458f8115020e 0x9a628887df0e22 0x1734288c1710b21 0x211439947118d8e)))) (q (q (q (w 0x26ec3dd4b238efe 0x2f2e08a888a978b 0xcca5e6c9bb0eb9 0xc40494bcf8072) (w 0x2f4e157833297a3 0x2ae25eac11b063d 0x1efa521c39b1486 0x2f5e39b87bf905e)) (q (w 0xc52441c11b1105 0x2f5c0b241018202 0x2f665858516862b 0x213c55c869d1465) (w 0x1fec5edc7190f12 0x6fc42f4bdd8bc2 0xd7c5d84bdf8376 0x2f8e3cf83ba97c3))) (q (q (w 0x2f9603f807b10bd 0x5945f3c9a90bc5 0x2fae1af89ae97d3 0x2ae45f6c69d0dc5) (w 0x2fc64e5816297df 0x145c5f9ca1f0e65 0x1bec37c800497eb 0xccc01c8b2a8df3)) (q (w 0xc241af8bbf17c2 0x2cae07f86b28df7 0x1cdc3b0c82f0ec1 0x2fe64f0854297ef) (w 0xbf45abcb570a85 0x16bc56b4bfb8282 0x2ff609b854495af 0x2f525ffc3af0ddd))))) (q (q (q (q (w 0x295c58f4bd58a8e 0x1a743694c0191e6 0x21043c883431807 0x1f8c3f587190e26) (w 0x1c4e27a81410a86 0x301609b839317d5 0x1ccc3ce815f076e 0x14543ec870b180f)) (q (w 0x2d3e32b8b4e9813 0x1bec44e81151811 0x267c48589230472 0x10141e587130de2) (w 0x13d4031821103aa 0x14545f9815e8e27 0x302e5f985149813 0x1c4e2028ad70e25))) (q (q (w 0x1b1c606c5cd0ddd 0x1c4e3ef8712981f 0xe6c55c89c9174d 0x2c4a55cc6f112f2) (w 0x1c2c16f89790f3a 0x19643ec86970de2 0x2ae43518bb90a2a 0x1adc2b684551556)) (q (w 0x18d410885d906c6 0x1c4c3ef88fd0a1e 0x1f6c28a445584d2 0x2cba3edc69d0d46) (w 0x1bbc555c70b0b4e 0x1aec28a89790fb2 0x1f6c55c869b0d72 0x115411e82d1059a)))) (q (q (q (w 0x18c10881d5122a 0x115613487130c6a 0x1c2c3ec884316e9 0x23f422a8c070fb3) (w 0x115613487130fbe 0x1bee0ea82390df5 0x1f6e0ea8bb70479 0x1e7438588431539)) (q (w 0x4f40b14a9d952e 0x1bec54e89149573 0x23f422a8115111e 0xf2c38989750fbe) (w 0x1cd2134c26900c6 0x1bee3cf84559076 0x13d4604471382be 0x2c4e0ea8b4c953b))) (q (q (w 0xb2c33983971735 0xc7a597c6df0dc6 0x5925a6c1651646 0x28dc3f14b9b80ea) (w 0x7945b04a37877a 0x151460289b896c3 0x16bc3f1884f1612 0x2ede4f08162974f)) (q (w 0x2a7a5dcc1bf033d 0x18cc03183cb083e 0x30162b486b6953f 0x301e3fd8851174d) (w 0xc3429a80330031 0xaac19a827b0d62 0x30465278bb303e6 0x1acc0fc85050031)))))) (q (q (q (q (q (w 0x30445888a4f066a 0x11f423f87db0b4a 0x15742b4843308e6 0xd8c5d986b7147a) (w 0x293c3198233045e 0x1f6e1e581d500c6 0x1bbc2798acf11e1 0xa641bc83750d66)) (q (w 0xc245b58333055e 0x18c0ea8405047a 0x2c4647686330c6a 0x1f9c38688551465) (w 0x1ec5a5885e8fcf 0x2d2e38c873102c6 0x1e225d9c1410fc6 0x150c35183431696))) (q (q (w 0xcd45e8838f1766 0x237c1e58a4f080a 0x15125a5c8d90282 0x1f9e35d85af0fce) (w 0x2d2c35586ef11e2 0x12ec25a84bf080a 0x23640a083cb0866 0x2b2c2a24b4b91c6)) (q (w 0x1bbc47885af1597 0x5045a583330d56 0xb44166823911b2 0x12ec58882870522) (w 0x1adc2ae88e30866 0x293c31a8211080a 0x2a7c1e581d500c6 0x2c462ec87db11da)))) (q (q (q (w 0x2d2e2a186a30685 0x295c5d9c6f111e1 0x23c25e8c40511c6 0x1acc37782fb156a) (w 0x14cc24d84850b0a 0x10a42808a850a62 0x18cc31a82110796 0x23641688bd111da)) (q (w 0x2c4435a835f047a 0x7540318a4f0422 0x2c462ec87db0796 0x11f45e8c6f10d99) (w 0x304603183cb0866 0x2aa4609c3fb0c2d 0x1acc2828c158032 0x18d4191832b1822))) (q (q (w 0xa4414381d50c66 0x10cc25a8473059a 0x18c1498a9f0796 0x30461868c148647) (w 0x12d42398a4f066a 0x2aa260ac3cb0866 0x305e00c8aa9840a 0x12d423986b30a0a)) (q (w 0x305419383cb0866 0xa4c1668a9f0646 0x18c31a8633050e 0x1f8c5a5432383aa) (w 0x2f441914c158f12 0xf2c219847d0522 0xc8e0318293153e 0x157428089eb071d))))) (q (q (q (q (w 0x7541e583230852 0xa4c148828700c6 0x178c2648ab28647 0x58c39a870d0ffe) (w 0xdec2a8807f026e 0x10a42ae8501150a 0x18c52782690c6a 0xa1c58883cb03aa)) (q (w 0x2ace1498a9f059a 0xccc19c830d182d 0x30461928c1097a3 0x14cc308c6110d2d) (w 0x2aa400c820b0a0a 0x2f4435a8c11066e 0x75452786330c6a 0xb3414385d90fb6))) (q (q (w 0x10cc25a84730646 0xa4c54f83cb1566 0x1bec0b1432380c6 0x253403f8a9f877a) (w 0x2ace55f82569553 0x2f464ad83bd00fe 0xef2608c07f02c5 0x2f445d387190f36)) (q (w 0x19ac34b82df1552 0x141409b8019040a 0xdd437786b317d6 0x12d425d829906f2) (w 0x15a4219847308fe 0xccc0ed82af0aba 0xd7c1848b6b0d6e 0x1f6c5888323047a)))) (q (q (q (w 0x176420283cb149e 0x18d4031821103aa 0x301c2ef43238c66 0x25ac52b85af1226) (w 0xe4c5a3447f8de2 0xd7c35b854b17d6 0x2d1a3edc96b0d76 0x1f6c4898a4f8736)) (q (w 0x2574378896b0d76 0xc8c108840508fe 0x1aec527432384d2 0x2ac23edc96b08ff) (w 0x2d6455b4a4f83b6 0x2aa608b816494af 0x1c3400289d90e6a 0x178438087ff0dfe))) (q (q (w 0x2cbc14284ad0ed6 0xe5c1ce8b6305ca 0x22d430e89b30dbe 0x25ac35d89651252) (w 0xb7c5cf46ff8de2 0x21041de85e10da2 0x1bfa380c79b0ff6 0x151435184fd027e)) (q (w 0x1c643f1884f0a7e 0x25ac35d85af0e02 0x244c11988e10de2 0x18d4108840514ae) (w 0x9a419188fb0c66 0x13245b089608dff 0x10141e586971716 0x191412d476b9296))))))) (q (q (q (q (q (q (w 0xd245c44a5783ca 0x4dc52b8961069e 0x1c2c399875d02c6 0x75432c86d11086) (w 0x25ac35d807f0422 0x95a1a7c2390de2 0x1c343af8a57149e 0x1dac16f83bd0f3e)) (q (w 0x25ac5aa8913069e 0x8441e5807f0de2 0xc8c47d86330c6a 0x2574211894b0852) (w 0x25aa1a7c2690dfe 0x8cc48986f116aa 0x84447d834f11c2 0x15421a7c32304d2))) (q (q (w 0x1bfe2ef81370b4e 0x1c2c39987fd02be 0x221408986d31086 0x2d54280891f13d6) (w 0x18c10881d50796 0xd3c21486bb0aba 0x27ae1088b548ed7 0xf2c21985691545)) (q (w 0x1aca527c06303aa 0x6f40b786cd0202 0x293c23e84bf0976 0x4dc1c98a8f110a) (w 0x15144d984f30d46 0x1c643f1884f1612 0x247c48a85af0e02 0x1b6c3b586bb13d6)))) (q (q (q (w 0x18cc31a81d5080a 0x392080c34f0646 0x300c18e476b8156 0x1c2c3bf884313d7) (w 0xbec1c98b489547 0x140c36386b30dde 0xe4c3ce83b69563 0x1dfc377870b1623)) (q (w 0x44c547831d0d72 0x2d54555877e96ab 0x2b62555c113063a 0x2b6652784230aba) (w 0x4045aac6f11245 0x2d865e08ad896b3 0x1b44556c2df1559 0x1e6c4208b63877a))) (q (q (w 0x50434d8c150e32 0x10a4378897917f6 0x8442028b61096a 0x2d64080834f0c6a) (w 0x2d840808bc296c3 0x140437f834296c3 0x25e43c487fd0aba 0x1dfc5fd87190e16)) (q (w 0x2a3c18e869b0efa 0x10145b081131556 0x4041a786350422 0xc72080cb5905fa) (w 0x178237fc73914c6 0x58a3c4c545141e 0x1a8c5674a6397ae 0x392547c6bb151e))))) (q (q (q (q (w 0xfec29b4aab85ea 0x169c35c8afa96b3 0xd341a485510d66 0x18cc2ae85010d6e) (w 0x175a5b0c101069e 0x1b9e25d86e70b12 0x210c033870b16f5 0x125c08386d308d2)) (q (w 0x1aa41f4852f0a66 0x1ff42f04b7b8d72 0x1b7c3bf84ad0e16 0x7944278321165e) (w 0xfbc38088930e32 0x14bc2d7829b020e 0x161444e82990a62 0x2dec24286c70d96))) (q (q (w 0x21f444b88810ad2 0xf2c5278433111e 0x1aa432b806303aa 0x3d40de47018d72) (w 0xf2c298803b0032 0x2f7a527c06303aa 0x178c19080d504a2 0x1ff43c08165077a)) (q (w 0x1c2c38687330f3a 0x16943698843108e 0x293c2974b7b8bb2 0x1adc1a6834b16f6) (w 0xa2c37486cc949f 0x1aa432b8bb506aa 0x1e7c5b14b7b8d56 0x1cd4385870d1086)))) (q (q (q (w 0x2dec09b815f0e66 0x1aa43198a4f0d6a 0x11cc2ec86e70d72 0x1c0425a84bf08fa) (w 0x404119823916c2 0x1b9e30e8635069e 0x19aa527c6b90da5 0x1bc434b86cd0516)) (q (w 0x2e261fd8b638cae 0x38c351854310d9 0x185c0ed80350636 0x2e242f180d516c6) (w 0x19c16f81490032 0x1ff43c08163077a 0x1c343f187330f3a 0x210c42387190e16))) (q (q (w 0xf2c09b8a4f1082 0x41400c4719880a 0x2d8c36683fb0706 0x1aac35486570de2) (w 0x1e741de82df0f03 0x14cc36988430e16 0x41c38c8b7b0d6a 0x11f425f84b50dce)) (q (w 0x1aa435c870108e6 0x18c0ea861d0796 0x8cc1a786330c6a 0x1b9e5b081010472) (w 0x794380c617131d 0x1aec18d88f103b6 0x1a5c32c86d10d3a 0x1e6c42083bd05be)))))) (q (q (q (q (q (w 0x6fc43d47198efa 0xef41c982e90376 0x76c3804a4f876e 0x1dfc3af831b14ae) (w 0x1e743cf870b0e1a 0x1a742a18137149e 0x22743098af30d36 0x59452b8113131e)) (q (w 0x20ec42187350ebe 0x1fc3ce879f108a 0x39c01680188e03 0x293c0df814901ca) (w 0xef4174887b05be 0x22740898b5c8e17 0xb7c34b86590e16 0x25e403f8701077a))) (q (q (w 0x75410888f112b6 0x1c0638c88510fc6 0x2a3c0b2807f1299 0x4dc0dd470b8226) (w 0x223c03f81bf02c6 0x177a386c94d10da 0x210c42287fd0b5e 0xba4385870c8e33)) (q (w 0x10a425f84bb080a 0x210c4228733083e 0xb7c34b86590da2 0x238c35d8635096a) (w 0x1a5c32c86d10e32 0xedc1de839305be 0x107c08087010d76 0x12ec25a84bf0852)))) (q (q (q (w 0xf2c03186330c6a 0x1fc52b470b880a 0x1aec5c6870a8e1b 0x18c1e584050e02) (w 0x12d425d86350c66 0x40420f8429097e 0x16bc47847018de2 0x16bc4ad470b91c6)) (q (w 0x21c239ac41f1516 0xfec019803701c6 0xbec35985050032 0x41c12987810636) (w 0x58c0b2844d026e 0xba439a807f171e 0x21343d387870e16 0x1bc434b86590db2))) (q (q (w 0x1ff41de85df05be 0x7543ce87330f76 0x18cc03183cb080a 0x11f4239834f0c6a) (w 0xf4421484bf096a 0x2cfc4c747358e02 0x1854478895b0ebf 0x196418d81db0de2)) (q (w 0x1b6434e86990d76 0x1dfc40588430da6 0x107c3198735108a 0x1aca380c70107a2) (w 0x2bea39ac5050622 0x1e062d7877f8d76 0x49c3c3c16d0209 0x210e28283111017))))) (q (q (q (q (w 0x23f437887811215 0x1c0621483230e02 0x23f2527c3a90ddd 0x8cc080c1011802) (w 0xc8c20282110e02 0x2d9440347018852 0x2a145aec5df020e 0x235c2a8807f0b4e)) (q (w 0x15742808361069a 0x241c03183cb0866 0x2d8e23f8b1e950b 0x2d845428b6591e6) (w 0x10cc2ae86b706f6 0x1c0413483230796 0x2c7a134c063069e 0x844080437b8b5e))) (q (q (w 0x9a42118323080a 0x196435d86d48203 0x13bc37886971216 0xef416f82e910c2) (w 0x200c40287a31096 0x23f446b837b0bbe 0xd8421183230c6a 0x9a42b486b70202)) (q (w 0x1e144f5437b869e 0x2bac4ec46d59096 0x1c2c4ce88d3128e 0x11a41f484851562) (w 0x123426485a70b5a 0x177c033813b0af6 0x57c0bf81830bc6 0x1ce43a4880302ca)))) (q (q (q (w 0x2a6454786d5100a 0x18cc1e584050226 0xd8421183230c6a 0x15a435b87010202) (w 0xc8e1bd834f04d2 0x1acc2798acf1785 0x2b6419186e7111e 0xd242118633080a)) (q (w 0x15a435b87010202 0xc8e1bd834f04d2 0x1acc2798acf1781 0x1014191865712ea) (w 0x4041a484230c66 0xd3c13485690d6e 0x9a651285e28203 0x662191c8510eb5))) (q (q (w 0x47c2c7434982e2 0xdee513831a869f 0x1aca2c7c5010aa1 0x1fca1c0c3830702) (w 0x16ec1c1c471141a 0x1b9e1bb838a8c67 0x32a380c6c9149d 0xba41de474985a6)) (q (w 0x200e59a85428fe7 0xabc1c74347868e 0x27ae07f850c93b3 0xe361c6828b0721) (w 0x18521c8c5c50bd9 0x1132506c617093a 0x1fc1ec825d16be 0x293e37a8984944f))))))))) (q (q (q (q (q (q (q (q (w 0xc42344a858202 0x1c4e38983bc951f 0x202254cc5010a65 0x1bc45424ab190a2) (w 0x5240ba81bc950b 0x157435b4ad9874a 0x2cd603f825c95d7 0x19544a089eb0d65)) (q (w 0x189a4f5c6570906 0x22125afc5430d3e 0x4544f64b61822a 0x2e2606080e696f7) (w 0x2152427cab1109d 0x17cc31d4b8b9076 0x2e9e5858450973f 0x1b44549ca931019))) (q (q (w 0xc245e78be0976b 0x2f462848552979f 0x5344a24bd7829a 0x2fee19187e297bf) (w 0x30064da8a070a29 0x21a603f807910d1 0x20520aecc0b02b9 0x2e743694a399472)) (q (w 0x150a603c6bb173b 0x28e43134c0b942e 0x18403183569473 0x305e158819e982b) (w 0x30663378671148d 0x11a260dc69f0c55 0x271c2264c1d89da 0x30862f98638983f)))) (q (q (q (w 0x150a611c2110c51 0x13d420589ed140e 0x201440e862a984b 0x150c1a387eb0d42) (w 0x1b5e5b886d68fd7 0x14661ef865b0a32 0x180a406c83b1019 0x2e2c40c4a6794ce)) (q (w 0x206e417881a9717 0x182a191c3231029 0x20bc4074815976a 0xccc1ba89d8901f) (w 0x4dc1aa49d9866a 0x8e41a94c278726 0x30ae60d85429853 0x1182616c16f0709))) (q (q (w 0x15642c74c2f87a2 0xd4402f823c8b1f 0x2ac43f14c3185a2 0x102c1ec85430c0e) (w 0xb3c52f47e38be2 0x2ac602c863a94bf 0xcd2619c6af0661 0x1c1c0024c358d5e)) (q (w 0x30de11d83568e0f 0x39a61cc0c10375 0xeb41d34c3b817a 0x30f6148838e874f) (w 0xd4a61fc2050669 0xb441ab4c4185aa 0x18a2621c309135e 0x2f4c19a4c458be2))))) (q (q (q (q (w 0x311e37989a097a7 0x1e92624c3790d65 0xe9c4d747a58f4e 0x313627880e89897) (w 0x18aa627c035033d 0x2ca2628c40b0be2 0x30c2634b299886 0x15c02d80de98a7)) (q (w 0x315e07c86b298ab 0x3c62cc0070269 0x317602f835298b7 0x184a40cc83b1031) (w 0x18da62fc66307d6 0x13d46004c618be6 0x318e35d86e09803 0xf942388b030f55))) (q (q (w 0xd4158820a9607 0x276e26289da98cb 0x30c23a4c05b0e91 0x74c6324c3183aa) (w 0x90e0ea824298cb 0x1b3211fc1d5047d 0x194c34446cd8cae 0x10de1e584368d13)) (q (w 0x10d2218c3cb0861 0xf3c2fa44358796 0x10ce1e584328beb 0x100a286c3cd0a19) (w 0xf241fe44038792 0xffe1e483fe87fb 0x27d2200c3c90801 0x75411e49f58abe)))) (q (q (q (w 0x9160ea8244847b 0x19aa120c1d50481 0x74c105466b8ca2 0x81e0e982068417) (w 0x83a106c1d30419 0x74c104420f83a6 0x2a0e3298a828413 0x198252fc1d314bd)) (q (w 0x73411246618c92 0x8a60e68228844b 0xc1a113c1cd044d 0xf041f34307839e) (w 0xf961e083e487cf 0x106a20bc3c3082d 0xf0c20c441b8786 0x7b60e581ec8833))) (q (q (w 0xf8a33ac64b0ce9 0x192c33943e38782 0x7be0e581ee8ce7 0x2a020f8c1cb03e1) (w 0xd7c5e74c67810e 0x314631f8c50979f 0x1ada634c3610d6d 0x12045684c6b8ac6)) (q (w 0x289e3228a2695a3 0x1260cc64b1831 0x1bf400247058e0a 0x1638180048dfb) (w 0x14a015c70f0055 0x1d9c14240538e2e 0x1c3e3b482848e07 0xc1a142c76d0509)))))) (q (q (q (q (q (w 0x1e541b943078ef6 0x1c5e3e2847086e7 0x11c23b3c7c708e1 0x1f3423847698f96) (w 0x1db63f7857e88e3 0x1a922bfc7f10afd 0x20d4352477b9066 0x1a9641b86a48f2b)) (q (w 0x1db2029c85100a5 0x21142bf476d90a2 0x1dee422877a8aff 0xaa394c82f0e51) (w 0x20ec3ca402b905e 0x1ce640287388f2b 0xdca3a5c7a70e95 0x20f438143738f4e))) (q (q (w 0x1c5e41e87168e07 0x1c3a37ec83f0df9 0x20fc3b3470f907e 0x1d3e41c874e8ecf) (w 0x1eaa3abc8390ead 0x20e43d947a79072 0xc1e41c83068f57 0xa12002c8290009)) (q (w 0x1fdc39142859052 0x1cb63fb872c8e47 0x1eb23a0c7f70e81 0x1fdc3da47ad8fee) (w 0x1ed63fb87f48f67 0x1da2382c7f70e09 0x1e643a947698fee 0x1d0e3cc87428ea7)))) (q (q (q (w 0x1de2392c7990e49 0x250400c47798f32 0x11ee23d80188f33 0x621e6c3cd0031) (w 0x22ac00c43c98792 0x1f1e49f80188f8b 0x621dfc3bf0031 0xf3c00c43cb8796)) (q (w 0x11d623a8018879f 0x62240c4810031 0x24dc00c47cb91ba 0x1fbe49380188f9b) (w 0x623f8c92b0031 0x24bc00c47f59292 0x201648780188fef 0x62414c93b0031))) (q (q (w 0x23dc00c482f9266 0x20d643380189067 0x121200cc8890031 0x22bc2424017802e) (w 0x360068484906f 0x20da009c0130909 0x23343cc4485919a 0x17d60ec85f48f33)) (q (w 0x1f1a3e2c1c90f89 0x22b41df47c79196 0xf3e0ec83ce877f 0x1f323e5c8a10f95) (w 0x22cc3f747cd9186 0x1fc645b87f08fdf 0x1fda3fac8d50fe9 0x22a440247f79176))))) (q (q (q (q (w 0x20a64638828900b 0x20ca417c8bf105d 0x217441a4833914a 0x6643f8018906b) (w 0x1f8a41bcbad06b1 0x296418d47e38c7e 0xbfc576483983ca 0xc740f1883b8602)) (q (w 0xfbc234483d8642 0x26ec41c483f89da 0x5c4a2483994c2 0x21164cd800d0026) (w 0x214627683f308d1 0xd0242ec2330c75 0x21fe42c88678f26 0xcca444c9d906a5))) (q (q (w 0x1b24455cbd3071e 0xe9c1aa48ad8d56 0xa842478a46915f 0x237630286070c92) (w 0x23de47c840b1205 0x243e4c783d912b5 0xf32493c1f90669 0x1d1a495ca7f0462)) (q (w 0x26d2497c3e10136 0x8cc31c493393ce 0x55462a8356926f 0x24fe17d83409277) (w 0x1b3a4a0c7a907c5 0x26ec4e686050d32 0x13e427b8af09293 0x29fe08a851a94b3)))) (q (q (q (w 0x594578cbf30a35 0x114262ac115175b 0x1e7c1de4b87970e 0x2962636c16508aa) (w 0x169c2ab4c6f80d6 0x287c53b831c98e3 0x8745764a7794c2 0x4e45bb4217842e)) (q (w 0x29f62d58a7c95db 0x592639c1250fe1 0x86c6224c758222 0x30b61858c2c98ef) (w 0x31e60b1833d04b9 0x31ee284814b0209 0x31f6092816d061a 0x31e63b2873b18f1))) (q (q (w 0x51e0a380050e5d 0x59428a807318dd 0x4f4383472f822a 0x5940b18119021a) (w 0x4e4086815e98df 0x1cc035870698ff 0x320e63f8c6f1903 0x29f4642ca110bbd)) (q (w 0x4e41a04c878b56 0x84c3b887070606 0x9740f381e10432 0xc141a04c8984be) (w 0x32046444c8b8272 0x16ac2ef4c819916 0x27bc4dc85149913 0x177c3fe87fb143e))))))) (q (q (q (q (q (q (w 0x323e2e48844991b 0x2512648c6a30681 0x143954c93824a 0x1cae24f80b8800b) (w 0x325609c810902bd 0x18aa64bc7a50779 0x4bc2984c998436 0x270e20e89c29937)) (q (w 0x1c1264ec1310a61 0x2940744c9f8212 0x328e09b85509943 0x329603f83d908a1) (w 0x267c00680130fe9 0x29404580e8994f 0x30ee0428c3a9953 0x2252576c13d15d9))) (q (q (w 0x1fd2655c88b0846 0x5445184cad82aa 0x27964f789e49463 0x14c2657c64f0d9d) (w 0x18ca658c12f0ab6 0x29b2659c6d30d7a 0x1afc3694a6d82a2 0x32a461d8944996b)) (q (w 0x52c0a88944996f 0x2f7e0aa8bde9973 0x32ee16082c30dc1 0x32f61e283c10a25) (w 0x154a65fc10702c9 0x9c3054cc182a6 0x1c5e38b87ce8c17 0x108c2a747cf89aa)))) (q (q (q (w 0x14042ad85509987 0x331e0138164998b 0x33261e183c1171d 0x2de2665c64d0c09) (w 0xd12183c36d060e 0x96a1b6c2c1057e 0x19246574ccd83ce 0x7340e5825a995f)) (q (w 0x334632e86d8999f 0x2c9e32d83df164d 0x12245ddcbbb0d9d 0x140914cd38cb6) (w 0x3356027862a800b 0x335e16182bf1889 0x1cc66cc11902c9 0x146c1ef8a5899b7))) (q (q (w 0x1cc266eccbd0a2a 0x12cc313405380a6 0x1cc6634cdf895e 0x33560268cd4998f) (w 0xcfa670c6a10681 0x17c43014ce38726 0x182e0f3860a99cb 0x11b6236846b09a9)) (q (w 0x1b7a673c15306b5 0x1b8a674c64f0c96 0x18da675c3970d86 0x3352676c6770846) (w 0x140429a4cef8be2 0x33ce03f844e99e3 0x16c42f084ad0dbd 0x332e3248cca99eb))))) (q (q (q (q (w 0xeda67bc65d0da1 0x14046584cf9872e 0x33ee2e989229963 0xf22002c0ed0009) (w 0x17c44184cfd807a 0x340603f816499ff 0x33da681c4d308a1 0x1ac55c4b05960a)) (q (w 0x96012825a9573 0x3c608680f10a29 0x3400b80130f99 0x341e15086d89a0b) (w 0x97a684c6770ddd 0x15f2685c1e700e6 0x57a686c5010ab6 0x1d8412e4d0f8e72))) (q (q (w 0x2fdc12f4d118e6e 0x19dc31e4d1382ca 0x345e34c8cf49a2b 0x1f4a67ec1d319f9) (w 0x337426a810d16ee 0x1f4e65e806b00f2 0x144c2bc86010d9d 0x1345bb8a590f92)) (q (w 0x58c12f825d01e2 0x32f466d8caf0fa6 0x1c943ea47d38956 0x346624680a109aa) (w 0x346e324864d0c05 0x169268ec6c30dc1 0x35a68fc5330936 0x32a42014d218146)))) (q (q (q (w 0x34960a583ca9a47 0x349e06184df01c9 0x137c33c8429098d 0xf2a694c5d10186) (w 0x122c4db4d2b802e 0x208c3304d2d8912 0x343e64d2f8ed2 0x34ce4d481629a63)) (q (w 0x169c09b8d358bbe 0x1dba69bc54f0aa6 0x18e269cc2e105ca 0x1fda69dc67b0472) (w 0x25d400b800d0026 0x178457184509a7b 0x34fe3d28cf895c7 0x35063cd89ef0dc5))) (q (q (w 0x31f465bc1bf196d 0xba443c82df09de 0x331c07681229a87 0x32945c3816302ca) (w 0x5f46a1895900fe 0x2b84403873b062e 0x32d469c872d0ffe 0x26642f187fd139a)) (q (w 0xe8c1db4123919e 0x32d414287970e5b 0x201c3fe87a5139a 0xb844cc88cf0bc6) (w 0x1cbc4b44d4585ca 0x54c39d8a29198a 0x1af4369884d108e 0x250c4cc88cf0c66)))))) (q (q (q (q (q (w 0x34e2397c5a712ee 0x6041b785bb0f6a 0x21343d2874b076e 0x11ac32d848d0db2) (w 0x325c403446b8956 0xe8a3dac5e30b77 0x1ab431b43a38f2e 0x351e21186770aae)) (q (w 0x156c66289f917bd 0x334c3e989690a02 0x26ec4e6845515de 0xef43ce879f143e) (w 0x169c4bb88cf12b2 0x1ed23e9c9210f6a 0x11ac3974d459a8a 0x26644678d431136))) (q (q (w 0x1e52397c4ab12ee 0x51c027844d0bf6 0x3b412d830703ce 0xedc0b181650422) (w 0x1cec3b28ae106b6 0x211c0a983af0f4a 0x15dc35e86d3109a 0x256403f84cf0c66)) (q (w 0xc5c17082e50e5e 0x25dc4a18999119e 0x12ac4d089210612 0x2734659404f9a8a) (w 0x1f4c1de84cf0f3a 0x26646a284ab009e 0x1cb2027c98d1286 0xa143cb88070f4a)))) (q (q (q (w 0x1ff44e68cb505c2 0xb9446789990bbe 0x201c3d283bd009e 0x291a027c04f0bbe) (w 0x1e94593830799f2 0x2c922fdc8070ffa 0x1b3c4238a29101a 0x178c3e7865b0912)) (q (w 0x256466289690bf6 0x1aec4a18999119e 0xf543d283068bf7 0x16c42f18b87100e) (w 0x282c67c43078b56 0x133c183472d996a 0xb942fd8a4700fe 0x266446782e905c2))) (q (q (w 0x16c42d3872d1286 0x2afc12e43078b56 0x213454d45fb8776 0x1e564e68a9a8e5f) (w 0x1f4e1de87978f3a 0x24844bb8153060e 0x263402786bb15f6 0x5ac088817e809f)) (q (w 0x34e435e87410e0a 0x2ae464a8cb50da6 0x1ff439d874b139a 0xc0c1b94307900e) (w 0x1b4c387884d072a 0x135435e857b0fa2 0x178c255846b0c66 0x25646a1889b060e))))) (q (q (q (q (w 0x25dc4a18999119e 0xdce17282e105d2 0x178c09183071135 0x48e4a18999119e) (w 0xcf45bc8ccd16ed 0x2ae40b183950272 0x1e9439d8765076e 0x1af4235c6d3109a)) (q (w 0x48c25584cf0c66 0xb84172837300fe 0x13c4a18999119e 0x32ca1b9c98d12ee) (w 0x1e744dd89cd19a6 0x16ec2f184ab077a 0x17ea592c9431332 0x2c9264ac2130732))) (q (q (w 0x15fa1b9c98d06e6 0x5a40f38cc71436 0x1da409c86bd16ee 0x256403f84cb02c6) (w 0x334c3a0889b1a86 0x48c69c830716f2 0x266446782e105ca 0x1cec55c89bb1286)) (q (w 0x1ff44e68cb5100e 0xdcc2ef85bb0bbe 0x48e0278977131a 0x79c039860b0055) (w 0x178c5bb8489091a 0x20345118c8b1572 0x212442587930e76 0x196c367884d108e)))) (q (q (q (w 0xb841728b79148e 0x320432d84708057 0x27244e68aef0d9e 0xeec3cd879d0f3e) (w 0x1aec2d885ab0056 0x28ca015c72d0736 0xc1e35d802b190a 0x2664467804f0246)) (q (w 0x1bba027c98d1286 0x18dc61881238d4e 0x108c33b8d151a8e 0xdce12389a10ba6) (w 0xdcc2bfc6db0ded 0x256432089950bb2 0xd121b9c98d0c8a 0xdcc02745bb8f26))) (q (q (w 0x5542a9404f92ee 0xfa42304373884a 0x172402a884509c6 0x14044e1854f0aa6) (w 0x1e941db460b884a 0x30c62808556964b 0x18aa572cae50bc5 0x35041db4c81843a)) (q (w 0x3336108825a998f 0x144a675cceb148d 0x1e7c1db4d4189ee 0x41c18a4d4388aa) (w 0x351637d8164862b 0x51a6a3c9ef0dc9 0x1cec28a815f09f2 0x177c3fe8a1f100e)))))))) (q (q (q (q (q (q (q (w 0x352e39d8cda9a93 0x27926a6c7051a71 0xc8c12e49e59392 0x1cdc3df84508647) (w 0x35460b184d31a9f 0x2c16150829d1609 0x96a6a9c3dd0899 0x17c410d8607179a)) (q (w 0x355e10d825a9aab 0x180a5f8cbf10689 0x196c24486cf1526 0x31dc258862a9ab3) (w 0x356e10d85f10c82 0x330e2ad85011985 0x356c31587b7082d 0x1fec39d8a7b1906))) (q (q (w 0x357610d85f1100e 0x201c6ae873b1571 0x108c2334d5d8bbe 0x136c27188449abf) (w 0x1a342d184a49ac3 0xec00680a70cb2 0xf345d086370256 0x13cc35685090a0e)) (q (w 0x40411d82990aae 0x2ca41ab83a5020e 0x54c6948beb1886 0x1bc44a5895b0d76) (w 0x22cc43485d915d6 0xd7c184807f12ae 0x1b341bc8bce814f 0x5540a68ad10796)))) (q (q (q (w 0x1bc42a8854f0d66 0x168e18485010aba 0x4d40df80ab1275 0xa64007800705ea) (w 0x2ca41ab83a50482 0x168c0a98beb1886 0x21a412380a70bea 0xc2403f89571166)) (q (w 0x41c64640a786be 0x2fac594895b0726 0x2bac4a58153143a 0xc241af80a70b4e) (w 0x29e03f89571166 0x14c4299849b07fd 0x21a600481290b47 0x137c2d281bf01c1))) (q (q (w 0x2a6a49dc47d0186 0x11fc4ad4abd957a 0x24445d0c6f115a3 0x359632d86ce9ac7) (w 0x273428985fd0d9d 0x290c3ce86a3143e 0xe6c12a824f0776 0x32144d9424f8d76)) (q (w 0xe6c127802b1acf 0x35a625585de849f 0x320c4e5c9cb1915 0x320e3e4847116ee) (w 0x358e03f8d63009d 0x33e41dd8c8b1a99 0x26cc42c87a50f26 0x29c6b14d4d8736))))) (q (q (q (q (w 0xd7c57540a7809e 0x35ae6a181649ac7 0x2ca41c98d6d820e 0x255c459815317d6) (w 0x1e726b7c91106be 0x18f26b8c3b71642 0x1adc2a58d738cf6 0x35de6a181629aeb)) (q (w 0x2ca26bccd450775 0xe4c4b38d6d9ada 0x96a6bdc35f17d6 0xf646b84d7d97ee) (w 0x35ec6b8cbeb0726 0x35b26bfc1531ac6 0x2a241c98d7f1316 0x35b61af815317d6))) (q (q (w 0x1efc29983d10899 0x58c1e587370262 0x153c09b8151080a 0x14042ae88690aa2) (w 0x78432e88149aff 0x13dc5868c88902b 0x132c2678815148e 0x1aec1cb839d170e)) (q (w 0x243445386f11246 0x1fea586c645123a 0x13dc64481690eda 0x1dbc52387410b56) (w 0x205408684cb099e 0x191435d8bad170e 0x2c34027416998aa 0xb845d4476d9232)))) (q (q (q (w 0x2434453872d02d2 0x2fcc2894169923a 0x1bc40b48922961b 0x35fc4898ba50eda) (w 0x35b448c88a90c8a 0x5a602780a71ade 0x358c45b81531af5 0xb842678cea8edb)) (q (w 0xeec2f08c89095a 0x27bc3cf87ff0dca 0xa6c0b2873108aa 0x263c5948299020e) (w 0x262c4c488c1126a 0x310c1c983a51ae2 0x169c0a98beb1512 0x35bc378876d06be))) (q (q (w 0x2a265ae85328edb 0xffa5aec01319f9 0x14cc24d8d6d801a 0x1dfc67d4d6f8a62) (w 0x13c0b4876d0b4e 0x19146bf4169814e 0x23723b6c95b11aa 0x92467a86070782)) (q (w 0x1a841818213049a 0x29f41dd81cf0d3a 0x1db41cd8341068a 0x27bc4e487331376) (w 0x11543ff879f0e62 0x15742a8813702c6 0x9341dd476d8a02 0x263c6bf839b068a)))))) (q (q (q (q (q (w 0x27243b688c312a2 0x58c22a879f0e62 0x14042ae8551026e 0x1a9c31c476d8de2) (w 0x29f63c9881e9187 0x1da267dcb51076d 0xaa6b8c5b10b56 0x32143714d7b8c8a)) (q (w 0x24a44b288b51af6 0x3252642c6bb0736 0x16ac3e44c9585c2 0x272c0b14d7b8b62) (w 0x25aa4e5caed16ee 0x252c4b086f1190a 0x5a4053804f0eda 0xf841ef8c828edb))) (q (q (w 0x46432d8c82990b 0x1aec5d68b430d9e 0x321c5f8813d190a 0x36062438c829aff) (w 0x24944aa88b11afd 0x1cec66d8d4c9aff 0x2f7425686e510b2 0x2fc409e8d7f0b62)) (q (w 0xe6c49289551162 0x18f25eec6f112b6 0x3532545c6791516 0xac6a6cc8d0232) (w 0x9345cb402b8736 0x2f7410c86bb0056 0x2494378895b0736 0x2052015c8b112aa)))) (q (q (q (w 0x1c1c3b784710d7a 0x133c08681190e0a 0x19145c38bad0996 0x2bb40b1481587b2) (w 0xe641ca8814972f 0x133c6a0876897bb 0x9746528d390996 0x1cdc50f87610f7e)) (q (w 0x35fe1ec86450e66 0xe546bf8ab917b9 0x360e378899c97bb 0x1bc44694d858736) (w 0x2f7437889469b0f 0x2f761cd8d851b0e 0x325440a86bf08d5 0x17ec172846b8c8a))) (q (q (w 0x36265f8813d0c8a 0x36226c5ca410eb5 0x287c65e4d8997ba 0x106a6c6ccc90f76) (w 0x31bc22687b7188a 0x204439d8a7b0f82 0x192c68d88131012 0xf643228d8908de)) (q (w 0x36345ee8bf1027a 0x2f365e6860688df 0x7460e581d1199e 0x1c3c69c81e104bd) (w 0x132c20d87b10f66 0x1d843df8ca5089a 0xe5419e81630e6e 0x86c32283d903a2))))) (q (q (q (q (w 0x11aa19ec2190426 0xf640e8881504fe 0x46464147b38c8a 0x2e1c5d684cb099e) (w 0x5c6534815990e 0x1efc5c74bdd933e 0x84c3d94ca58fba 0xf640e8846f0432)) (q (w 0x9243034ccf8c8a 0x1eec3d289bb0776 0x36261e38cc90f86 0x744237833d199e) (w 0x267219ec64507b2 0x202437889ef0dc2 0x193c3258d1b1b0a 0xac32283d9067a))) (q (q (w 0xcf66be81628057 0x34c2237c6f1131d 0x263a667c98b0026 0x1fea698c6f108fe) (w 0x2b9c2f084b11a8e 0x272c6418d7b0996 0x2054643871507a6 0x254449a88c11312)) (q (w 0xac69847158736 0x5a4053876d009e 0x14042ae8a888057 0x20562e9896a8edb) (w 0x154c3df84051701 0x11d40b281510e6e 0x35bc6b681070262 0x23544cf85cb0ba2)))) (q (q (q (w 0x1db44348a5b0ba6 0xe6c40a85010aba 0xc546b749cb8b4e 0x101425d85cb171e) (w 0x174c2a9895b133e 0xc5640a85010aba 0x2a264e489ef17dd 0x2e06280855d0a61)) (q (w 0x263a544ca891591 0x2fbe1cd8ac98ba6 0x169c3b683d11395 0x20561cd881517de) (w 0x17443fa81311add 0x21a418a81510b96 0x1db41e885010aba 0x11bc2e9899f0b4e))) (q (q (w 0x27bc4d94315956e 0x205455e83148edb 0xac0b480a7009e 0x20564dd8d1a862b) (w 0x289c5c78d390f76 0x31bc38287b70836 0x74455c8c7f19b6 0x35fa20dc3d90c8a)) (q (w 0x74420d8733102a 0x11aa20dc3d90c8a 0xa0c1ca8bf1027a 0x19140e8841b04fe) (w 0x174c4ce427f87b2 0x35fc5cb8b788507 0x7461ec864503a2 0xe545f8813d0f65))))))) (q (q (q (q (q (w 0x79c0f0828303a2 0x3254265827f1aaa 0xf646c6864515c6 0x177a0e8c5a714b6) (w 0x174c4a3427f944a 0x84c52d82830f66 0x74656481d10432 0x2a22141c4cf0bb9)) (q (w 0x353220dc5a70736 0x169c1cd8955124a 0x20563228d8888d7 0x1ecc68d884f19d1) (w 0x11ac1ec8645102a 0x84c0e685a70736 0x132c641446b8432 0x288c66d85e10506))) (q (q (w 0xeec3cf87a308aa 0x24d44a88715049a 0x73410c846b1312 0x7441cd8c870836) (w 0x5a401583150b4e 0xc8c315402b814e 0x29e32085f10436 0x58a0b4c1531439)) (q (w 0xa0e12e81d197ee 0x38218ac4bd0ddd 0x178a0d7c1af034e 0x74c198432389a2) (w 0x4c400c441b83ae 0x1c560a8846b825e 0x1ece20e84251a55 0xd0240ac2ef01c9)))) (q (q (q (w 0x1a74427c79b1392 0xf2a4e5cb47076e 0x14044fc4a258252 0x13941f68468944f) (w 0x2a2635c86ce94b7 0xef2564c6bd0d9d 0x1bc40274a0b9416 0x10742e8854e95c7)) (q (w 0x162c1f487b2972f 0x4142998cc50aa6 0x140418681290296 0x29b44024bef944e) (w 0x247c2808a2717de 0xc2c19b4bf79152 0xbbc67e8299177e 0x4ac654846905ea))) (q (q (w 0x22a448f88050116 0x2142334c6f89de 0x13bc637842518ff 0x2974201846498df) (w 0x6fc63e8c6e9907 0x5940358cdc98df 0x16c439d8a2919b6 0x2a6c57d884d108e)) (q (w 0x454453891d0d76 0x2fdc4898c6f110a 0x158c491891910c6 0x2b8c027835f0056) (w 0xfa424283c898df 0x172c0a587150a66 0x2e5c513854f0aa6 0x4a423547158a02))))) (q (q (q (q (w 0xf2c2cb848488d7 0x22645f740198032 0x6244cc01518fa 0x11ac2998b8107d2) (w 0x14045cb8a270e2a 0x2aea00cc5631132 0x52c3fa839b13ca 0x153c2a985a7026e)) (q (w 0x226623f87f48e2b 0x33142c584790b49 0x52c0828bef1702 0x226400a830d0252) (w 0x640be8a270bb2 0x662b1850114da 0x19040ea863b118d 0x13bc22f83070792))) (q (q (w 0xf3c3e283bf0f8e 0x162e3e687f5106a 0x297427788770019 0xe6c4f24bef88ce) (w 0x58c43d873113cb 0x4dc5f780670116 0x153c2a985a70b96 0x22c2334bef972e)) (q (w 0xb5411e4c8789de 0x21ca64ac63b0c6e 0x3254439c3070c82 0x21c443d886510ea) (w 0x2fbc3568c8710b6 0xc1a2c5c2470b16 0x1f1c4148bef8c82 0x1f343fa87c5077e)))) (q (q (q (w 0xbbc5df8194990f 0x346e0df8ca902e2 0x2c4b3888d001a 0x346c6534d2b89de) (w 0x13bc005889d133e 0x93c16f80a69a63 0x232449e89930d2e 0x351e32986470ca2)) (q (w 0x9345f1c45517c5 0x93c1838bf102c6 0x16ec3f0424d8736 0x93e49c8cbd0436) (w 0x2644657821b1685 0x6fc16f8ca88b77 0x7340e7887d1486 0x93c2dd824c9687))) (q (w 0x172c2a881370736 0xfb41e88d47001a 0x13bc5a1808b08d2 0x224c68d8cce849b) (w 0x34ac698824d1316 0x11a41f6803b006e 0x93600584ef0116 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1703885830509216145508482672541700),(6,1053962173398220933),(9,1053962173398220935),(11,1053962173398220947),(12,628948803522303519243683766327),(18,89464347758918367367462917),(21,68916704718804995852124201),(39,9150611980787290652713),(41,84929621543246900267909127),(83,31133566412661804285370376),(120,186922681163795),(128,1121523314164293729),(145,1148548762098712766),(163,212945636025510543657585917956),(174,382851049779789832),(180,1148536114828992690),(215,7674705805214861066376),(232,19931512840),(246,10773132750418941878276),(247,10773348923201055662084),(248,10773348927599370608644),(259,810742502202318980),(260,1026919682631073957),(261,1026915284316102788),(262,1026919682362613892),(263,1026919682631049348),(267,17614360195764927671581866039235985412),(274,10846928735012546469894),(275,10847144907794660253702),(276,10847144912193109417990),(286,819750800968704134),(287,1035927981531660455),(288,1035923583082487942),(289,1035927981128999046),(290,1035927981531652230),(294,856072934644836585222182956890071457415237374011643504527055673171996),(308,21542740048),(319,21542740062),(321,3837138962656239206408),(322,14794766160564486242338),(387,2576128494387888633628278829424674),(394,9408965499558397796542),(396,1955580071587736616972),(401,193520556679185),(414,3837107435809445953544),(419,215426352397781691466688806934),(420,8117553784115428565140),(423,46732801359901),(438,1396146124343336982),(440,155039394127890),(441,7969961829224622252167),(445,34088417640484),(446,76774980719648480066453646),(448,124258908332187),(449,12950091770787864870978),(454,12685050012),(456,8302025743849005645984),(465,14757962747159199006766),(467,9408893424920318804130),(479,80273342496835),(484,887298196832829572),(485,896305396087570564),(486,950348591616016516),(487,124804368744580),(497,11953868503918762827780),(498,11953940561512800755716),(499,11953940565911115702276),(510,954875284611965060),(511,1026932878649892996),(512,1026937276696404100),(513,1026937276964839556),(523,12027664488512367419398),(524,12027736546106405347334),(525,103366442524835),(536,1035945575865450695),(537,963883583378350214),(538,1035941177416278150),(539,1035945575865442438),(554,3449113),(565,959366236432547868),(566,1513259508011958288),(567,136904499511396),(568,15053020595190753755202),(570,923326993851793540),(573,932334193106534532),(575,1040439),(576,986377388634980484),(578,119860593524899),(646,981902380739747986),(648,9224371956933029675165),(652,4501460464282242752532),(675,3547445),(702,8523368657784919367830),(703,16644833407),(709,23203881071620408416853793438748636559130652647440),(711,1013431976379195542),(721,68916741670855888258367620),(762,128658297356515),(765,3837202016899514548232),(773,77078171558388901132968071),(776,8781681617762845589669),(793,311992929939422362203222278210),(816,1639370194458083372),(821,130307430383788),(825,1648378493358686254),(826,1648386740299874350),(836,1144045712428351662),(850,1945622115810689074),(870,139654822838458),(874,28723027988),(875,22885122156),(883,103915929829531),(892,14351864145614343290884),(893,2629913),(894,14499438098204019703812),(895,154484940881940),(896,140203706269883),(897,14352044302795457003554),(898,14942159955973048942596),(899,15089733908562725355524),(900,7748447747163028619411),(901,9371909852130196578344),(902,10920927395334150496294),(903,14499618255385133416482),(904,1148538865957093533),(905,3221405716),(906,628938829884278186101689057335),(907,12433582936723997425730),(908,209465488711767),(913,3318029),(914,3350797),(916,3481873),(917,887303695062114436),(918,1040443),(919,3539071),(922,1126024165952250003),(924,3514649),(925,3547417),(928,3318043),(929,3350811),(930,3416349),(931,3136315825085409820684),(932,113260906021007),(933,3547421),(935,3252517),(937,3350821),(939,3252519),(943,7221166761353372383038208198746153),(944,3481897),(946,3547433),(947,14499618272979467206722),(948,14942340130748496445506),(949,62870636653085369849487502),(950,227057674731582),(951,14905446625006743552034),(952,15089914065743839068194),(956,3350833),(957,1878068121400131634),(959,8523620446),(960,8523620439),(963,7748434238013413949587),(964,3579091736498750930966),(966,3137847),(969,3547447),(970,3416191),(971,2629759),(972,129202415255684),(978,3547457),(979,3252549),(981,3252551),(982,3318085),(985,579421832775745762476176982148),(986,6510215216),(990,70730683680981960566825122),(991,3481929),(992,3514697),(994,80273342496803),(995,80273342496875),(996,14610298737421724516418),(997,756685010740740136),(998,1026900988382969956),(999,262470492148165809933201719312),(1001,1040432),(1004,27985092628),(1005,139652204494903),(1007,696373),(1009,255046176679849925894545375254),(1011,4685909891719534927894),(1013,2109625640725028670359478737354774),(1015,900800198816596040),(1016,954843394345042004),(1017,21475172369),(1018,1143994578694602878),(1019,963850593599782998),(1025,1400667318371532822),(1026,819735405523927094),(1029,7859258829189088985235),(1030,3449189),(1031,3481957),(1034,7674633752568625479820),(1036,3449191),(1037,3481959),(1044,1035908187637710950),(1047,1008886589873487968),(1048,1860053722890649650),(1049,810728206269186100),(1050,657604719426961424),(1051,70730683699002957085638806),(1052,15385052987364913618985),(1053,2150098842092411620113824656441348),(1054,51177427936561353333940236059832123398),(1055,8449622214436684636296),(1057,959367336481177747),(1058,136354073264332),(1063,1445689568937787414),(1064,8449622214435878797445),(1070,1040455772025577641),(1075,1950092727203282966),(1076,68916741670855888258637971),(1081,313083706247316008353063462711392370704400),(1087,1724912745834758166),(1089,98966516178965),(1092,55617340025853319962656916),(1100,1143994578694602807),(1109,6863017557269138342036),(1110,9408969982265559056532),(1111,631420148985217471730276384918),(1121,138004683088038),(1134,3969674219586581375372662935562599130225475618),(1147,8486403092793753395252),(1159,9371972920119111884869),(1171,6789217068525546537093),(1173,522466313918402277334697787524),(1175,30528513261073030990405637),(1177,38386863152510234679238678),(1179,1071983720075288745),(1181,67708000291657096189018248),(1183,1396214294936739862),(1184,14315051745353585434628),(1186,136349240836228),(1188,1878060425221546020),(1233,12618036868861838114889),(1234,12618036870511105556559),(1235,257520847315925582022751428616),(1236,2892057),(1237,18858385502),(1238,828761848849604741),(1239,855785096552554646),(1240,6936804533563372576901),(1241,210015244501054),(1242,1540282755446382614),(1243,1711554782625964100),(1244,1720444882952806462),(1245,3416421),(1246,1265563178176659478),(1247,423386198426435592),(1248,169330495381557),(1249,9408812373322977894601),(1250,3383639),(1251,2810185),(1252,3383607),(1253,4161200150),(1254,3416445),(1255,25569271888),(1256,23690428524),(1257,67077457846366),(1258,549494686386733133),(1259,7564052382712138514580),(1260,7047484998006233858196),(1261,131401304367238),(1262,130857387319462),(1263,153937466810388),(1264,2810137),(1265,1265563178176757782),(1266,1860056471401062422),(1267,12655038443398636167190),(1268,1540282755446104086),(1269,1058463574404776087),(1270,186922815889428),(1271,3383679),(1272,3137917),(1273,6936791011218812985484),(1274,1013428127551529110),(1275,7969952822025367224453),(1276,7969952822025367494789),(1277,169328347856925),(1278,169330361147421),(1279,136903694655657),(1280,13208364209916567396422),(1281,977380080823631924),(1282,2892061),(1283,2810197),(1284,2531613),(1285,3121200),(1286,125909249663140),(1287,2892119),(1288,3137889),(1289,2531450),(1290,1148536666665402518),(1291,2941271),(1292,1148519072331514006),(1293,13134550210373355077668),(1294,1148519072331612310),(1295,3416405),(1296,2892117),(1297,3514721),(1298,64382642513860942950875268),(1299,7969961830873889677445),(1300,3449173),(1301,1720444884026638419),(1302,8117540287063797637321),(1303,1148519072331636886),(1304,999917878962102407),(1305,1720444884831944759),(1306,69822771754588833749991559),(1307,2809904),(1308,14056914437307206746182),(1309,2547774),(1310,621503028255454755554388623508),(1311,8117540287063462060180),(1312,1860020734655873062),(1313,571987392601653286),(1314,3514653),(1315,2150158270771006118241827568320546),(1316,1148549309102653602),(1317,846777897163399315),(1318,959370087072440467),(1319,139654687866976),(1320,7933005284632488460420),(1321,6936804533563641110676),(1322,990910679707459732),(1323,89464237222577360865640456),(1324,2150145892881844370974053398265860),(1325,7969916788276787740805),(1326,972890232944377992),(1327,1053947328648847525),(1328,3416373),(1329,22078996488),(1330,2793781),(1331,12581165904211053658180),(1332,257522057164249056065618214932),(1333,436895898468384788),(1334,972895731106521223),(1335,1071983718196240553),(1336,7010591510958125162646),(1337,3137857),(1338,2531376),(1339,1878047778421514260),(1340,3514709),(1341,3383655),(1342,2941239),(1343,186922681532445),(1344,8523224521153614774407),(1345,1144045712428294318),(1346,1121523314164293758),(1347,9224371956933029240979),(1348,25503424620),(1349,1040445324516835400),(1350,1860016886029533206),(1351,7969930299079092641925),(1352,136903559987286),(1353,3121509),(1354,67073766359060),(1355,1441288784318218295),(1356,972895731307806868),(1357,3113087),(1358,47834460241940),(1359,3221405704),(1360,1017935026519163058),(1361,27984830484),(1362,7969952819276588228756),(1363,67073766473764),(1364,153935184723973),(1365,7674624745369370738828),(1366,130855843242033),(1367,16846151855),(1368,1040455769877717127),(1369,11843025890646184722440),(1370,69822679760934),(1371,136903425769556),(1372,153935319212039),(1373,3375166),(1374,1040446),(1375,2629929),(1376,1031448573777617060),(1377,1017933926738911410),(1378,972894631259349128),(1379,169330361147412),(1380,25502253147),(1381,436900846740488214),(1382,436900846740586566),(1383,572010484829143110),(1384,139651399090231),(1385,274854729019115366590001463342),(1386,3375226),(1387,572010484829167686),(1388,999901933895573646),(1389,1121515066686341288),(1390,3449175),(1391,1724930340168548422),(1392,3449161),(1393,9408866397819224375337),(1394,3837359660480806305800),(1395,31435650401713008532832264),(1396,38387896201690914952200230),(1397,136903627808952),(1398,14647012062339642089476),(1399,3449129),(1400,154487088513044),(1401,25503309946),(1402,8449455563656272453805),(1403,1148548761762906291),(1404,3416186),(1405,8188076126),(1406,8188076112),(1407,169328482099236),(1408,27985395820),(1409,2150183033198643116711202311913476),(1410,14021128834667986165805),(1411,828762948898160788),(1412,12618144956902162448454),(1413,2793801),(1414,154487088627780),(1415,6789194545579271790725),(1416,3408063),(1417,833265998501306502),(1418,1396149973036736550),(1419,98967321485352),(1420,107598235323386771133603881),(1421,1589840495638200382),(1422,9187509997278986576008),(1423,136901278285876),(1424,27985092676),(1425,2531609),(1426,3547198),(1427,1878058225996832845),(1428,70728949673533180319285396),(1429,1126024163603177619),(1430,1126024165750956215),(1431,7748194942241065255946334895439906),(1432,3121495),(1433,3514711),(1434,10920940906132697063462),(1435,7969930299079092478085),(1436,89464348029142593159110694),(1437,8633900483645847994530),(1438,1531270608053510173),(1439,107598124629397786098835497),(1440,6510329918),(1442,125909249663172),(1443,999486),(1444,34088417640468),(1445,103374594950228148538884118),(1446,238718270457413640),(1447,1148555905367113890),(1448,21542944876),(1449,8188166192),(1450,136901412503606),(1451,26297162157928486757777430),(1452,8449599696438547349637),(1453,2302060),(1454,70730204155725630730969234),(1455,886468435344661454830246084630),(1456,819740899793092629),(1457,136901277704244),(1458,136901412945972),(1459,986407080080064662),(1460,18791718920),(1461,1121496924677243028),(1462,1531279404348096585),(1463,23624032353),(1464,3121493),(1465,8449626689442901827604),(1466,208930026987540),(1467,14647012050793696116740),(1468,14610298719827390726178),(1469,186922815889437),(1470,53332622344200),(1471,208915397189701),(1472,1121517267924459668),(1473,8191210155471317213334),(1474,153934379532305),(1475,3837359660480806289416),(1476,7674638264415596716168),(1477,3137895),(1478,2629754),(1479,12101519016052702871593),(1480,2793594),(1481,67075914219588),(1482,8412616116498780954676),(1483,972895731106570441),(1484,1396170314471628838),(1485,153936526999557),(1486,67075914219540),(1487,127008962560166),(1488,136902620020791),(1489,21476286526),(1490,8412616117598292582454),(1491,12581147876616525348872),(1492,8523333680),(1493,130857722839121),(1494,46733807747080),(1495,226506643775508),(1496,846777897297813668),(1497,136900472979496),(1498,23958863980),(1499,23018520584),(1500,8117414155483744444556),(1501,14021128836867211173956),(1502,12101532526851584983081),(1503,8633927506343123763357),(1504,16712032382),(1505,136899667673116),(1506,2924873),(1507,9371594577066536345673),(1508,3837359660480806305860),(1509,900805693085909013),(1510,10957834409676634619940),(1511,1121499673590669445),(1512,972895730300797075),(1513,828761849185280148),(1514,1950105371452784676),(1515,972895730301067411),(1516,1481731012152557588),(1517,1860056471401062438),(1518,1144034165945630846),(1519,1117010917370028164),(1520,1121499673590669476),(1521,18858098736),(1522,92368641007625),(1523,18858385488),(1524,53331682820104),(1525,1121500773102297238),(1526,1720444882952634419),(1527,2576128494085657178724621535748130),(1528,279253416017051656),(1529,2793753),(1530,1265558230038773780),(1531,65289927318518904305131574),(1532,1265559329550417942),(1533,2810153),(1534,1540314091997552710),(1535,1148555359906676919),(1536,423386199433068564),(1537,3113011),(1538,136903493492920),(1539,69824693288980),(1540,46734747287572),(1541,1616840100485316630),(1542,1148555359906652350),(1543,140203706245310),(1544,153936527171606),(1545,1031448573777313925),(1546,896317493198864519),(1547,66497856833789775383339156),(1548,2576140873485644109582156943425570),(1549,13208337187767704928294),(1550,1013428676904648840),(1551,12654934849062871531528),(1552,130857387729062),(1553,13208620918393929523298),(1554,3800421139085892173844),(1555,828762948696006679),(1556,8523251547150365376687),(1557,886468435123296013548869959702),(1558,9224227824150620053661),(1559,7969930299079226622021),(1560,999917329072046230),(1561,1022420481855627428),(1562,1022418282630906004),(1563,8523224525002509566087),(1564,8191210148874247389329),(1565,7674750854956036792455),(1566,103915594285212),(1567,8449437547608159715461),(1568,8818399452329718202543),(1569,828762948898250902),(1570,13208364209916567396390),(1571,16644841598),(1572,1017928977191755954),(1573,631420148985217473379543826582),(1574,8301827554674377588872),(1575,66497856797758229383905413),(1576,13208332683068834390054),(1577,8781650092566125265041),(1578,46733807820808),(1579,1126024163603161235),(1580,954848892909928583),(1581,116558702747783),(1582,7010591510958326341767),(1583,125909249663177),(1584,130857387729094),(1585,210015244632126),(1586,125355601207437),(1587,8523301086745796616327),(1588,136903694672041),(1589,136903627710648),(1590,3221389320),(1591,4624921759768970885605908583620624),(1592,968389381894357087),(1593,64079746868077093224218708),(1594,153933574111237),(1595,108202919607636520111366185),(1596,130870057179807956064346120),(1597,968371786755506323),(1598,118209647976595),(1599,7969930299079226695815),(1600,108202698242201285109817351),(1601,68916741666347340694356100),(1602,1182076984553898236176748768102776922093928454),(1603,5152301560659754333467365916205097),(1604,193522570109019),(1605,170428463505427),(1606,4685909895568832315412),(1607,9408956492909435797708),(1608,1396161518378606614),(1609,9150400298414154760324),(1610,8523413684433464918150),(1611,3547184),(1612,108202698242201285109932073),(1613,8117540287063797440669),(1614,8117540287063797440645),(1615,122406174359337265258348548),(1616,62870636594536924620849285),(1617,999917878962176023),(1618,12581134361969151213609),(1619,9371927887426608054398),(1620,62871559003799854209179781),(1621,7932996253789706584092),(1622,76774722469722402436710526),(1623,3113067),(1624,8117535783463566090397),(1625,940872514931344502617597902914),(1626,3113019),(1627,74961075566961964667256977),(1628,136353871487108),(1629,1720444884831576111),(1631,18791702536),(1632,972895731106496695),(1633,1040453574143418569),(1634,999917329072070806),(1635,69827176415294),(1636,1477236208014221353),(1637,1603340298196131876),(1638,10921224649951181832200),(1639,8412697195593711370340),(1640,25502195757),(1641,14021128834667986427981),(1642,13208337187768711176199),(1643,13208337187768912715823),(1644,153937332207621),(1645,153937332477957),(1646,6896281739058409687821725311483908),(1647,13208337187768711766095),(1648,1396170314471628822),(1649,1396220891536703526),(1650,13134568226422474448964),(1651,968378385771675814),(1652,210015244607582),(1653,519972560299795235629690440237427221430306),(1654,1148544913740849353),(1655,13208337187768912502791),(1656,990910129817288852),(1657,12101532530700077023273),(1658,14094897809210108289103),(1659,208915397386285),(1660,21475876923),(1661,8188166206),(1662,108312969494662),(1663,15237560100670256332850),(1664,153936527171604),(1665,99135754568056224505536520),(1666,8634103167071704154212),(1667,25501769773),(1668,1148555359436914878),(1669,10920940921525859852293),(1670,1040449725718405270),(1671,28789882900),(1672,10367538570177045381128),(1673,3837138962656104972296),(1674,140203236311206),(1675,14094897809208564785231),(1676,24483625863555102978187268),(1678,1720444884026376251),(1679,554663938795137382185669197972),(1680,45199187730642313031055823870435065860),(1681,37887298265750795507885342006801834129),(1682,7932996257091530309764),(1683,932341890627543180),(1684,127008023109777),(1685,288593678907956544350756656396399264038940),(1686,1711554781082427469),(1687,269902968788186869195566759980),(1689,23689609224),(1690,53332622360584),(1691,7969961829224420220936),(1692,14905446625006944854050),(1693,127008761110703),(1694,981902380337037398),(1695,29059178555),(1696,186923084324932),(1697,2302014),(1698,21542109192),(1699,39050737845412187114916997884990119977),(1700,16118796208346227081944160602710654980),(1701,238049972002821),(1702,172881056634407379548416874915467217879046),(1703,10367538587771379154952),(1704,31435650307130815865298952),(1705,99135754586070623149162501),(1706,257522661737762751783578664968),(1707,89464348038150891455676424),(1708,4501473983878291660877),(1709,13208332683068297371689),(1710,1159778963442234903281643795001657905889222690),(1711,8523368657784785150088),(1712,136354073288905),(1713,1121514519010926773),(1714,208915397386317),(1715,69825498693694),(1716,193520556712015),(1717,4160913416),(1718,70730573144651400432124101),(1719,4746648413806832134428326526255252),(1720,122408425186410819356295234),(1721,127006881996966),(1722,75264155635147806638129303),(1723,4160929800),(1724,34088081850376),(1725,119688342092277903713206338),(1726,10367538566328553340936),(1728,2285970677528502500451129248120822996003766276),(1729,16711139435),(1731,16711139363),(1733,1337603177880895526)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2752651,get4 s2752651 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2752651 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x21ec432887510e5 0x934127c85b10e2 0x2f746a38d2a849b 0xec01b800d199e) (w 0x13bc045846907da 0x321c1268507049e 0x162c2028423083a 0x22745f78caa849b)) (q (w 0x224c44b888710fa 0x14240a58c7d0aa6 0x296a126c439049a 0x158c126424f8116) (w 0x2972126c01906be 0x21ec65385bb810a 0x16ec0094871801e 0x119a2ddc96710d6))) (q (q (w 0x3532439c08509de 0x216c43288750736 0x21c42dd804110e6 0x155428385a70ba2) (w 0x158c212815114da 0x2428487148b77 0x162e2dd85630b16 0x13bc2718877002d)) (q (w 0x146c03383d108d2 0x1ff439d8a1f02ca 0x169c2e585df100e 0x1c56284814b0aa2) (w 0x2f746678d470019 0x4dc2d385510a0e 0x1cec3fe815f0bbe 0xf4428d87e1143e)))) (q (q (q (w 0x13bc045824f08d2 0x216c23f887a90b7 0x1f6c08a87151132 0x162c2028423083a) (w 0x16ec12685bb0ac6 0xac5718c6f0032 0x17d2126c04f06be 0x244641458b8caa)) (q (w 0x119c019845e8b77 0x2fdc37880188beb 0x1f4c49140198ac6 0x934174804f0de2) (w 0xeea38ac04f06be 0x1f4e1cd89e50f36 0xe6c10d86410bf5 0x264a42dc96b12c6))) (q (q (w 0x191c464893d17de 0x32545ee8ccf001a 0x91c69b86ad0a0e 0x136c271800900f2) (w 0x33412385bb0bea 0x16ee42d8960819b 0x234c4cb86411ab9 0x1db43cd485b928e)) (q (w 0xe6c432c3bb0edb 0x21c442d898e90e3 0x216e03c82e90b76 0x1ab402b85a70c76) (w 0x5445368c830aaa 0x33621c80cd000e 0x21c64c780a7132d 0x26444628c850a25))))) (q (q (q (q (w 0x333a053c0a71272 0x262446089351b02 0x13cc2848507014e 0x2ae466d81370aa2) (w 0x1e7c50f845502c6 0x16c42d583bb0f3a 0x16ec2d388710736 0x107403c82e910b6)) (q (w 0x1bc406684050846 0x6438a85630872 0x13c015835f049a 0x29e4e483448033) (w 0x17ea066c1290a65 0x288428a424d8436 0x27bc37045bb8bbe 0x158c00c86b68e2b))) (q (q (w 0x1b3200cc04f0056 0x5542aa402b8b0a 0x14241e6485b884a 0x177c50886de90e3) (w 0x21f635d86de90eb 0x67a443c30902d1 0x3040724897815a 0xeac614493585de)) (q (w 0x4bc5df83329313 0x2fac39d8b6893cb 0x2d1c54d8393109a 0x19141834a218d76) (w 0x253403f8a20860f 0x6448a8ae312f2 0x24b445c8307009e 0x25e44b7894d12e6)))) (q (q (q (w 0x2372183c01915c6 0x25c415e83bd0be2 0x40412087a5101a 0x213442385b10b56) (w 0x1b4c57d846306a6 0x76c6328cfd035e 0x2ca45b5814f0292 0x24b445c88bb12ea)) (q (w 0xd7c39686bb0612 0x334c3e741af92de 0x203c3fe88470bc6 0x33743ee8a1f1452) (w 0x41c6a485b10b56 0x30144ae84ef035e 0x25cc49688b9048e 0x1bc44bc835f0872))) (q (q (w 0x13c4b78307122a 0x21b4035807300ce 0x223a0d7c01900f2 0x4dc5df8713022a) (w 0x22ec4ba8b290666 0x325c3f0472d8612 0x41c6a485b119ba 0x25c44ae89890e5a)) (q (w 0x6bc12a8641180a 0x24b445c807300d6 0x25e41af830912e6 0x25bc18389150de2) (w 0x25e45108019009e 0x13c00c89150de2 0x64571897908fe 0x13e03d8d028033)))))) (q (q (q (q (q (w 0x58a0d7c1150a29 0x335c1dd43078882 0xf5432d86028e5b 0xbcc17682989443) (w 0x153a52dc6970e02 0x8d413a4ae3880a 0x112e202844a9687 0x296a5f7ccdf0bc1)) (q (w 0x14420b4a5b8cee 0xf943d68822882f 0x29e42894bf78cc2 0x180c34d8c299022) (w 0x31be244865b1ab2 0x287c32d83df136d 0x35a42f149b7939a 0x321e0388cd8990b))) (q (q (w 0x329e1cc8221067d 0x2bb4655c2230685 0x32f63b78b790e0a 0x333e25684a90c4d) (w 0x209c33a4bef97de 0x39c01680e499a7 0x337e17383bc99b3 0x18aa681c22b06a5)) (q (w 0x153a209c4130446 0xa940f64d1b8b92 0xf8408c851a9a57 0x1bbc33686289a63) (w 0x34de36986b90d32 0x18dc6a3ca850c71 0xdfc3664d498db6 0x208433046e98dd2)))) (q (q (q (w 0x35661f7820a9a9b 0x2e26aec4d30bc1 0xb607280e7005a 0x6dc0da82d70195) (w 0x35fe3bd88529ad3 0x2ac26c0c4bb086d 0x198c30d4ab180ae 0x362634d85409b0b)) (q (w 0x36362ef8a0f0a81 0x1aec57ccaf910a5 0x364634d8afa9b1f 0x364e2a884bb0869) (w 0x36326cac5090aa6 0x35626cbcafb0d36 0x30d430b4d5987e2 0x1be43d483e49b33))) (q (q (w 0x273e4e786d887cb 0x268a6cdc0ab01d1 0x80430a4c1b9836 0x40431c4d9d8cca) (w 0x17cc30a4d9f8c6e 0x368e2f986129b43 0x154a620c2d91881 0x356429b4da58a02)) (q (w 0x4a43e54da78ad2 0x8ec5cf4da98262 0xc2462e8bea9b57 0x36b61ec8a7e98bb) (w 0x367a6d7c05f0481 0x285c3154db18be6 0x158c211845e9b67 0x36de280852e9b6b))))) (q (q (q (q (w 0x14ba6dcc3d914d1 0x29526ddc56507de 0x29ec5af4a558ab2 0xb341204b5f938a) (w 0x36fe5c586e09b7b 0x30fa57ac38915e9 0x5546d24dc18256 0x37161ec851a9b87)) (q (w 0x371e2d484fb1b19 0x14526e4cd070779 0x5042a14dcb8aee 0x373e2f986b29b9b) (w 0x1e126e8c2fd0639 0xec2984dd39a1e 0x1a4430d4dd58a5e 0x2bc40af4dd788d2))) (q (q (w 0x376650f851295e3 0x57a6edc73b02bd 0x1bd44984ddd8226 0x16bc1cd89e69bbf) (w 0xf141e18dcc9bc3 0x4b41f885369bc7 0x379e20f86369bcb 0x3240dd4de98d02)) (q (w 0x37b608f831c9bd7 0x14d26f7c2b3040d 0xfbc2994df187f6 0x37ae2e38dea9be7) (w 0x37d621184ed0be9 0x2c626fbc42308c9 0x204a6fcc3c70782 0x12ec2a94dfb8a8e)))) (q (q (q (w 0x15742a84dfd8aa2 0xc74504817e9bff 0x38063bd878a9413 0x380e298849b0a65) (w 0x14c2702c2f704f1 0x213c1db4d1f9a3e 0x382635d8a329c0f 0x382e40e87c1171d)) (q (w 0x1542706c5990a6d 0x1552707c54f00c2 0x383a708c1510856 0x4a709c5010aba) (w 0x154c2aa84b70a0e 0x17c2b1846714ba 0x5442ab4e1580ae 0x38661fe86169c2f))) (q (q (w 0x352270dc669040d 0x215c7044d498cee 0x1ec0b14e1d9666 0x388621585569c3f) (w 0x28c2711c4db08d1 0x13842f64e258b8a 0x389e282853089c3 0x18f2714c5f30c2d)) (q (w 0xe6c1a04e2b8846 0x325470a863a9c5b 0x251a70ac5f30846 0x243648686f108fe) (w 0x38be27580ad01d1 0x117a486c90d1285 0x10d42a74e3187de 0x36de1f78db69c67))))))) (q (q (q (q (q (q (w 0x15425b3c50716cd 0x37bc3094e358a0e 0x38de3568def8c2e 0x38e630984a10b49) (w 0x184a71dc6650c35 0x8cc1ab4e3d8d16 0x390617d831c9c7f 0x8a2721c68b0c29)) (q (w 0xac41034e458eae 0x142c0b981049c8f 0x3926332861482e7 0xcca725c3af06b5) (w 0x7ec5834e4d86ba 0x14ac30b4e4f86ba 0x19b457b8e4a9ca3 0x2bde31586270422))) (q (q (w 0x30b2729c08b08c1 0x2d3c5df8c2d8752 0x395617a82ef0532 0x15542a8842f10e1) (w 0x10bc05e8a3490e3 0x7ec1858330946b 0x8bc17682789caf 0x12f402c84369cb3)) (q (w 0x113272dc45f08d2 0x92e628840b0496 0x81a72ec6bb13a5 0x184c1578e5f807a) (w 0x9ec16682769cc3 0x18ac16382249cc7 0x137462942258c4e 0xd7c097833498a7)))) (q (q (q (w 0x1aec43a4e658612 0x43c090870690eb 0x14140948708821f 0x5044f483408243) (w 0x9c2733c9c51392 0xc72734c039005e 0x141c68d483b9076 0x7d417882749a37)) (q (w 0x19a430c4e6b8112 0x28b62cc8a2c8cd3 0x298418d82a50db1 0xa441c54e6d939a) (w 0x73c18d4e6f850e 0x7245944e718396 0x13d43f14e739192 0x314450b85448fc7))) (q (q (w 0x4dc7394e758816 0xd7c0b28163020e 0x39de2d78afa9ce7 0x57a62bc37f18ad) (w 0x41c09b8e799a86 0x39ee1af8c5d0726 0x361a734c2ab1cd1 0x1f643994d878f02)) (q (w 0x4c445a815f1cfb 0x41c0798e7b0f8a 0x302c31548b5826e 0x3fc1bc8b2c9817) (w 0x17cc11c87c50532 0x231462e8353040a 0x191432183931182 0x1d843d1825b076e))))) (q (q (q (q (w 0x1fc0b187370e72 0x72c46481c9039a 0x2dac184833317a6 0x72e09b88b506be) (w 0x9e422a80671ce5 0xdd41db8a5f0f3e 0xc2446483530726 0x162c59548c186be)) (q (w 0x8ac11987c5147a 0x393c0fc88c100be 0xccc0e481cb113e 0xc241af88b516d6) (w 0x158c6c388b88393 0x22f40e488b10d6e 0x234a0e4c35f0dea 0xbc13d41cb943a))) (q (q (w 0xe4c55e81ca8f8b 0xd7c0e48beb0612 0x1e41748d788393 0x39c0c880e28397) (w 0x227e09889268323 0x289a0e4c1c9119d 0xbc13b48b18ab6 0xeac1ac48b583f2)) (q (w 0x11a245ec22b1173 0x8e461048c189de 0x23265158540918b 0x592493c5f319d9) (w 0x1ac419a4a2780f2 0x2cae10283fc9457 0x3086280855b1be5 0x28d26bcc6ad1581)))) (q (q (q (w 0x2ad44694a358106 0x229c0e781cd0de2 0x12741fe41c98392 0x1bbc3548556839b) (w 0x229e2028c70839f 0x1b7a638c10716e5 0x178a6c3c6bb0b5e 0x8bc6b94e7389a6)) (q (w 0x7260e488ce9ae7 0x39ee31c84bd0865 0x234a73fc3ef0a69 0x151c42686f11536) (w 0x72445188cf1ce2 0x1014264845e8393 0x12a434d8b089147 0x151c39748cf99ea))) (q (q (w 0x33d601e83fc91a7 0x37fa62ec35f18b9 0x157c7124dff8a02 0x36de2ad8db69c4b) (w 0x28d241fc565107d 0x3c6ca4a3582a2 0x182e2ad860a9b2b 0x3552497c11d125d)) (q (w 0x11cc49d4d558c82 0x25400380969277 0x25e3208c76812b 0x21e2434c50510d1) (w 0x251263bc8ef011e 0x2f42738c8ef010e 0x127c0cd4bd181e6 0x17c458c419b8936)))))) (q (q (q (q (q (w 0x7240888c9e9633 0x2d7600b8b5c993f 0x3a0617e85470635 0x335c1658d8b04b1) (w 0x335e04b821b0c82 0x9c66a80ed0e09 0x272418f86070686 0x1d743ad8a611376)) (q (w 0x17c419d890d05fa 0x72410d864103ca 0x1af427c86a49b17 0x10fc247870507c6) (w 0x181c30288dd0046 0x9640238e811026 0x1dbc3d68d8b04b6 0x18ac6ad833b121a))) (q (q (w 0x335c2f8821b0c82 0x25c32581e505fa 0x13fc35247ad8392 0x296435244ff8d8a) (w 0x1f243d386bf07c6 0x25021f1c1c9091e 0x13fc35286f909ee 0xa843d683e30d8a)) (q (w 0x181c302843f091e 0xcec4868e811026 0x96404b864b1ab6 0x1904315825b008e) (w 0x25e0e485f10436 0x144a1f1c1eb063d 0x10fe27a83d9174e 0x13fe10e806b04b5)))) (q (q (q (w 0xc821f2c1c907c9 0x162c35946a594ca 0x203c12586068d8b 0x1f5c3ee8a7b0f7e) (w 0x92e2f884f516da 0x1eb627e813b0a85 0x37ec30349418816 0x27844da4a65863e)) (q (w 0x1a743518b9c93c3 0x2e665cc8628973b 0x17c45d3c40b0c4d 0x356e0a0816099af) (w 0x1502682c98b1a09 0x102c2a14d8b8276 0x314453e83429bf7 0x28960988a249d03))) (q (q (w 0x3a0e0a183050685 0x273450f8b7f0a25 0x3a1614e81f096ff 0x1bba73ac1371ce9) (w 0x283c4da4e878d06 0xc247264a0f8bb6 0x213e42783b49c9b 0x3a2602a80590aa9)) (q (w 0x1062729c3f11ca5 0x16d452347b78f6e 0x14d2745c1c90b66 0x7245974e8d8d5a) (w 0x30660e48c18965f 0x85a41ec1c91079 0x72446e42178392 0x1be60e486f891bb))))) (q (q (q (q (w 0x296237ec1c90df9 0x7243834a598392 0x2dde0e48b768e0f 0x1dba382c1c90e09) (w 0x7243b8476f8392 0x2de60e48b788ee3 0x1c3a381c1c90e05 0x724142470f8392)) (q (w 0x33760e48cdc850b 0x33aa0a3c1c9028d 0x7245234ceb8392 0x34e60e48d38948f) (w 0x2bb2002c1c90009 0x72465e4aed8392 0x20ee0e4883a997b 0x89a087c1c9021d))) (q (q (w 0x1dba0e4c7050eb2 0xb9c52342278e0a 0x17cc49b4e8f8f9e 0x108c1a6863c926f) (w 0x7944714e919a1a 0x3a446354e9392de 0x3a5634486969d23 0x1a5a74bcb2510b1)) (q (w 0x1c6a74cc2b30552 0x323238dc0810df2 0x16a42dd4e9b8b5e 0x36e62f88db89d3b) (w 0x5c0068013105d 0x2be46c34e9f9302 0x11c2750c6bb15f3 0xe5469c4ea38e0e)))) (q (q (q (w 0x1122752c3b7077a 0x18a2753c4cb080e 0x3aa653d83430d42 0x5342a84eab8f26) (w 0x6940cf4ead8a12 0x79418f41a5833a 0x9e401882729d5f 0x46c089888c9d63)) (q (w 0xae415b819e9d67 0x1ef60ea87bc8573 0x2ec21d1c2850745 0x10bc31d4eb586ba) (w 0x16a43e44eb7846a 0xb0c3394eb98b5a 0x2cee1158b3a9d77 0x3af61b0835906aa))) (q (q (w 0x22be1ac8b3b115d 0x3a8a59dc3a70ddd 0xd7444f4ebf87a6 0x3b0e09885349d83) (w 0x3b1635386af0709 0x3b1e17e81410681 0x11e43098cf50c29 0x10ca23cc6550ca2)) (q (w 0x18c31b4cf580b2 0x10bc70b4ec98c72 0x306660c86e09c2f 0x11e2765c73b02c1) (w 0x14047194ecd95d6 0x36bc1aa4e339c26 0x1c1c3db4daf86a6 0xd6c2028bfc8f6f)))))))) (q (q (q (q (q (q (q (w 0x185472f861297fb 0x1954328828d1cbf 0x3b4637a89809d9f 0x3b4e32a86531b3e) (w 0xdf6030805d06f9 0x1f4e2d781410fa5 0x21da769ced31335 0x32446e6487785ee)) (q (w 0x3b5637a899a9923 0x11a276bc69508c5 0x1bc44cd4ed98d2a 0xc244f583569db7) (w 0x21de027887693d7 0x2b844ab863f07b2 0xeec4ba879f0ac6 0x3b4c4c982df0fa6))) (q (q (w 0x158c23c4edd8736 0x1f4c76e89751316 0x3b764b3898105be 0x18fc3cf8ae110ed) (w 0xd6243bced31326 0x21dc1dd839302a6 0x15b4766898b07b2 0xd844b382df12ae)) (q (w 0x3b6c4cf8edd123e 0x21de76a89811336 0x4dc1ac83931919 0x16bc483811b1802) (w 0x21dc2b1897513d6 0x247c1b089671302 0x3b6c4cf8ed51dba 0x28dc2a248779336)))) (q (q (q (w 0x28de16f8359026e 0x27144f789b91345 0xe4c1dd879b191b 0x1f4c48f8361146e) (w 0x25d44ab85af0816 0x260443b855d0ad2 0x3b4c4c982df1daa 0x21de76d899f1336)) (q (w 0x267c16f839b1751 0x3b6c43b8c69123e 0x1f4c00c48779336 0xb7c1b286f51302) (w 0x2ea635b88ed0676 0xf3423c842510e5 0x1f4c4ba85090a02 0xc9435986f51302))) (q (q (w 0x185476786b7007a 0x233432b8ba90c26 0xbe416f86550ca2 0x85a17cc293051a) (w 0x342c12c82ff0602 0x19745308aef0636 0xef45a9879d0f3e 0x262c35d864103ca)) (q (w 0xb7c49e86471d9e 0x241c4768ed31326 0xbe448f825986be 0x35ea17cc8770d6e) (w 0x1fc2fd447996ee 0x191e3ef89068bf7 0x157476689670032 0xe4c43248cd92ea))))) (q (q (q (q (w 0x16bc205891f146e 0xb7c4ab88cd0fa6 0x23b435a8ed31326 0x191a432c87705f2) (w 0x25d43e9891f13d6 0x21942b4856312ce 0x3b4417c86b505be 0x4dc1ad42f99336)) (q (w 0x102c60d47d38726 0x10540a28c2a90cb 0xbe476d899e90ef 0x24f603f825e85f3) (w 0x90411f80631b85 0x271453d886493d7 0x1944130861490cb 0x27aa51bc2f90caa))) (q (q (w 0x18c21a4ba98ab6 0x1e64095838e9837 0x2f845b586b301f2 0x195c14682450612) (w 0x3b4c32a82970526 0x1e6617c899b04c2 0x267c4ba85d30369 0x624389847f0282)) (q (w 0xa5c146838f0326 0x247c02d805f05be 0x41c17c87990462 0x84416f8a428313) (w 0xbec3cc8231123e 0x99c13081890662 0x6264cd8bc105f2 0x84416f8a431781)))) (q (q (q (w 0xbec3cc8231123e 0x9841338189066a 0x207a0c4c99b05f2 0x9866288193992e) (w 0x259c0c4c1890c8d 0x266c17c826715d6 0x15a41308956851b 0x264c16f818912ce)) (q (w 0x262c17c82111da6 0xa344ba899b146e 0x99c35b899a8313 0x92a0c4c18905f2) (w 0x23344c0424b8c86 0x14e437a86b718d6 0xd7c18486b30a1a 0x195c28787df120e))) (q (q (w 0x3c47686550906 0xa4c0c4823f0482 0x9864cd8ed305f2 0x16bc12e88650eb5) (w 0x255c466864300fe 0x84416f8c050d6e 0x1bc44cf86f51302 0xbe413089671326)) (q (w 0x624476899b1da6 0x266c378899f04b2 0xbe41498189047e 0x15744f541899da6) (w 0x96651d8ec6847f 0x37844f4887f0dc9 0x9862d781410736 0x1d62133c9c51bf5)))))) (q (q (q (q (q (w 0x1ff2146c2250e0a 0x1324149c5e30f2a 0x62432886530d2e 0x62676886f1133e) (w 0x1f9c4f4862515d1 0xe6c13085af1bc2 0x1a7c5d342618282 0x215456e88191346)) (q (w 0x144a14bc5af1b0e 0x2f1422442f989ea 0x9fc1de44838c06 0x279c4f4887e84ff) (w 0xe6c323c1411c12 0x194e5b88b6c8ca3 0x79418d46558d9e 0x9361cd824c8caf))) (q (q (w 0xef43accabf04bd 0x17602e84348f33 0x57a432c3d90a2d 0x34ac301487f8272) (w 0x42c75146038c0e 0x23b617f831a919b 0x1b7a483c303067d 0x33ca48fc5b10cde)) (q (w 0xf6453b4957880a 0x15642f649678236 0x7b24bac59b0b8a 0xf646a049818ea2) (w 0x13ec2d9853e9317 0x1c0c41049938816 0x267e3828d389043 0x7860f082e504bd)))) (q (q (q (w 0x202a26bc71709ad 0x1c5e28283110292 0x1dd2405c4cf0bc5 0xbac03a806d0dfa) (w 0x27ae1cb8d1c93cf 0x2dda1c8c55f0721 0x4fc3834a3789fa 0x1afc3684a3b8276)) (q (w 0x29de1ae89ae9487 0x50402380451695 0xe741cb876e95d3 0x1d263a481ba9697) (w 0x2d625bfc4f516fd 0x122c36c4b59825a 0x2dda615c5e31783 0x92458a4c97828a))) (q (q (w 0x88c43b4b15876a 0xb14165862890ef 0x3b1e01983fc9a57 0x286a766c3110f0d) (w 0x266a50dcb6d07b2 0x4fc0b041898312 0x10542a1499b80d6 0x144a767ca3b0e0e)) (q (w 0x12c443e4ed187be 0x10da258c5b50a7e 0x118c07384bf017a 0x118c276856e9da7) (w 0xafc1144ed588ca 0x1b82114c25b04be 0x3a1412e4edb8736 0x7941904e8584b6))))) (q (q (q (q (w 0x1aec5bf84709dbb 0xc8276fc5b30b6a 0x101c7514ee183d2 0x39145bc4ee387b6) (w 0x3b9611d863a9c8b 0x8a2012c01f0049 0x1b042384ee78eaa 0x3ba633b8c608d83)) (q (w 0x60205dc2c90175 0x1a743674eeb86de 0xf4c2068ee29ddb 0x391e01a8e469dc7) (w 0x3bbe0eb81d506a5 0x1b64778c48f0cc1 0x3bd633b86389de7 0x1bc2264ef78be6))) (q (q (w 0x86c316406f881a 0x106610d84189df3 0x20da14cc1890531 0x62459448378312) (w 0x2efe0c48bbe9653 0xe9a52fc18914bd 0x62462543a78312 0x360c4800c9897)) (q (w 0x5a009c1890025 0x6246b740178312 0x35b60c48d6c9adf 0x296a4f2c18913c9) (w 0x6243d94a5b8312 0x38560c48e148f67 0x2d7272ac1891ca9 0x62475e4b5d8312)))) (q (q (q (w 0x2cee0c48b3a9d7b 0x22ba3dec1890f79 0xc0c41841898312 0x7c615281f09063) (w 0x20ca418c6bf1061 0x53c1ac48af801a 0x3bf61cc876e9df7 0x3bfe00680171009)) (q (w 0x3400b80131051 0x3c0e1d783529e03 0x308e139866d1845 0x37ea782c4050a85) (w 0x7ec6cc4f07940e 0x5c00988ae9b33 0x3c260fb8e48915f 0x1b6271dc1f71c75))) (q (q (w 0x3c3630d8f0b8cb2 0x1f2a0c4c3af0311 0x1812787c00d002e 0xec414c4f118be2) (w 0xc2c52486ee9e27 0x33541124f158d56 0x3c5e052803e844b 0x23fa78cc69d0635)) (q (w 0x3c643694f1b8236 0x3c7620685429e33 0x3c7e0eb81d30669 0x3a1a790c5f10c0d) (w 0x51478e4e878762 0x3c8e0fd8e289e3b 0xeb41d38bbf14a5 0x3c96034816294a7))))))) (q (q (q (q (q (q (w 0x3c9e17682f30531 0xa62794c1fb1d69 0x3ad21d2c3ab074a 0xf845bb4eb583e6) (w 0x3cb60f4831a9e57 0x3bfa787c0131e1d 0x1abc42e4eff8026 0xc2471f4f2f9c7e)) (q (w 0x3cce79382789e63 0x20ba75fc3db1d7d 0x1c1a79ac149029e 0x19ca79bc10d0232) (w 0xc3c79942cb8596 0x8cc7978e3f08b2 0x1b8475d83b49e5f 0xe945c182989d77))) (q (q (w 0x75c71f88c69e67 0x39365df8e4c918f 0x2342444c3091111 0x3ce60e988a516d6) (w 0x2f4c5df83a51a05 0x2512681c3090666 0x314279dc14f0292 0x242250bcdfb142e)) (q (w 0x3ce46818f3d8dea 0x39ec31d4f3f820e 0x3d062b586b69cf7 0x20a27a1c1151135) (w 0x8cc3f787cd142e 0x4dc0a781490422 0x2ca44448f4103f2 0x220c7278f4316d6)))) (q (q (q (w 0x13d40838f391e7e 0x3d1608a88909e7f 0x3ce479f88ff1a06 0x393279fc5af020e) (w 0x268452983530456 0x2422529c6f50612 0x3ce46818e4d963e 0x3d2608a889c9e8f)) (q (w 0x3cfc7a38f430de2 0x3ce46814f3f820e 0x26d43ca87e49a07 0x41c79c8b29026e) (w 0x3d3679e8f4b9e7e 0x3cfc7a6877f11fd 0x36344c24f4b9e96 0xd4c09b83ad14a6))) (q (q (w 0xccc5df822b1886 0xf32529c30909ea 0x3d362c586b301fe 0xe9c62e83530466) (w 0x7e47a488ad1896 0x294c7a18b6b17a6 0x294e08383091c9e 0x39327a7c56d0d6d)) (q (w 0x3ce479f8f4b14a6 0x2efc75a4a53820e 0x301a75ac3ab074a 0x3d2e5298f3f89ea) (w 0x169c53d884b1a6d 0x145460087d714f2 0x844119899509ea 0xc2409b83af06a6))))) (q (q (q (q (w 0x294c7a589a1143a 0x3ad41a94d378612 0x3d461848bbf0456 0x4474d86f5105d) (w 0x4947a88eef0726 0x16bc5074f538256 0x3d042318f350992 0x9944148db90fde)) (q (w 0xf2c3e683530466 0x13d40a783a519fa 0x7cc18481db026e 0x3d4c5f08f290836) (w 0x294c68181250256 0x75475a4a0f9a6e 0xc245078beb06ae 0x8ac5a74a0f9a6e))) (q (q (w 0xf3c1e683530d66 0x340e0a783a50fea 0x340a6dcc68f0c79 0xc247a88be103e6) (w 0x3bba681c12b024a 0x340e68188d5075e 0x1fd45f081f31895 0xd5c0ea8231177e)) (q (w 0x4940958d031886 0x34dc1848a0f1e8e 0x8cc51e8f4c941f 0x39a41d24a3d8456) (w 0x28f44444d0386a2 0x7e418483331c9e 0x297c13c488996d6 0x3174118805506ea)))) (q (q (q (w 0x3ce45b583331112 0x340c09a48898612 0x7cc1d34a3d81e6 0x28f45e78be10fea) (w 0x28f6079830906a6 0x3b5a681c50f0269 0x27142a1827b080a 0x145461287d712b6)) (q (w 0xec37884f5132e 0x4dc1978d03005e 0x222451e823301e6 0x34dc5078f4b14a6) (w 0x2f3c6814a3d8a1e 0x283c44480f3147a 0x3cc62c4a3d9a6e 0xa541c7841a984b))) (q (q (w 0x22246128a3d0512 0x22265078d370a1e 0x1cfc31482c30509 0x1b4c65a83710d32) (w 0x29ec42583b902fe 0x1f5c53c87a50e96 0x22744cb85150fc2 0xebc14d839309ea)) (q (w 0x1ae467f428581d6 0x1acc6828b9d0fae 0xf2441485150c32 0xf3c240847508f6) (w 0x8c40ea84f51256 0xadc14287c506ae 0xcbc1ba82990556 0x7544ec82111e62)))))) (q (q (q (q (q (w 0xc245f58c4306ae 0xa6462b87f4850b 0x3ca40f9858b0312 0x27641428bcf17c2) (w 0x310c1ab81d50462 0x3d2c4448f3117d6 0xc245298d37141e 0x23fc2d78c008313)) (q (w 0x4dc0c48a531e7a 0xa160c48909163e 0x3ac21b8c0b10329 0x1bd447f473f85da) (w 0x242447b8ad70f8b 0x3cbc67a82789113 0xb6425e829905e6 0xd644ee885d0d6e))) (q (q (w 0x24ae1ab830f0d5e 0xe4c5298e9b0f89 0x624484828506b2 0x283c50c890a941f) (w 0x2222142c2850312 0x23fa444c1890466 0x1aec4448f411cee 0x2c7c14281891212)) (q (w 0x24220c4c1891212 0x624142c36106ba 0x22263298a9a8313 0x9dc079805502ad) (w 0x3c7479b4a0f8672 0x287c76f8b330a2e 0x28f627a878b0f22 0x294e7938e7104f1)))) (q (q (q (w 0x2344123816f01f6 0x315e0478e04984b 0x6540cc84a3016e 0xb440dc40b7984a) (w 0x3d0c6034c5985a6 0x16bc70e89b499eb 0x76c0838a6899ff 0x2562681c3310666)) (q (w 0x35da444c4f51112 0x2efc176827900ce 0x66c2014d0591a2 0x39c403084630337) (w 0x7cc05b80f302ae 0x34144d88a0f184a 0x70409b824709da 0xe6c2fb85390a1e))) (q (q (w 0x31645df40b79242 0xc3407980fb0666 0x169c05b805f02ae 0x222446881c10ca2) (w 0x13d467a89210a72 0x248409b8cff1306 0x19ec31c40b78312 0x22262ca88448807)) (q (w 0x19ec4e28f050c79 0x1f8c30389951012 0xf6427a827303b6 0x340c4688bbf05da) (w 0xd1417d86a10422 0x5043288a3d0682 0xe6c27a895907b2 0xb4c16881ba8683))))) (q (q (q (q (w 0x1f8e4688bbf1a0a 0x91c0b7816d14a5 0x4947384a0f91a2 0x26c4123833904ee) (w 0xdf40cd8ed4947b 0xccc0928e71128a 0x6dc16b83b30616 0x7041238a0f036a)) (q (w 0x17dc29c850f1362 0x19442d387e30db6 0x24841cd81c10282 0xc1479585168337) (w 0x17c420a877b1e6e 0x251216bca1f09ea 0xb5c4ca82351496 0x3b7c59987c90a86))) (q (q (w 0xd143c58791164e 0x1f8c4d8819b0422 0x19442d385b30b6a 0x13d40e083410282) (w 0x24841cd86bb121a 0x260c0a08cfe8337 0x2dc0c489210336 0x30b205bc4f519ea)) (q (w 0x230a0cdc299169e 0xb5e1178e870d06 0x277a182c0b7188d 0x13d428b834197e6) (w 0x18c1e88ed486fb 0x494122837d1ce2 0x143c19c8a3d020e 0x26c449082470a72)))) (q (q (q (w 0x373418385e286fb 0x1f94183c7fd0282 0x25641ec8b210e66 0xece4c1892109ea) (w 0x2c9c3d18dc9148d 0x1ccc39c8395139a 0x8440b18bf10d07 0xaf4731827300ce)) (q (w 0x36cc6e6477b85da 0x320c10884050fc7 0x1a0c68248c384f2 0x230c033826502c6) (w 0x143c176877b03f2 0x2efc15e85f709ea 0xb5c4ca85f111a2 0x169c6e388d1177e))) (q (q (w 0xaf627a8d8d0b5a 0xce41be8c671925 0x23440cd81f305e6 0x8b413c437d9362) (w 0x2514738837d05da 0x50415e89b11496 0x2434123850f0ade 0xecc4c185391242)) (q (w 0x2dc4d08189060a 0xaf61a08514816f 0xee2182c4f51e86 0x291c1a0c39905c6) (w 0x201c3fd87a51062 0x132427785e310f2 0xece1108a4686fb 0x62449080b70609))))))))) (q (q (q (q (q (q (q (q (w 0x1a0e2e38844816f 0x21123bdcf431811 0x3c1c5b645cd8b9a 0x19c5f848c389ea) (w 0x28f61cd8c46941f 0x9ec1398211141e 0x283e4688bbf05da 0x9ec13980571289)) (q (w 0xce44d88f27024a 0x7ec4688a0f1cae 0x260c4c68921060a 0x3c52507c9210282) (w 0xcd45df83890762 0x363408385a70672 0x33fc4d083051812 0x5040fd88d109ea))) (q (q (w 0x26340c48921141e 0x194c36940b7816e 0x194e37a80b6860b 0x27c636989f11c11) (w 0x21ea507c6f11309 0x21dc3834a5385ee 0x185243bc9a508e2 0x2ddc75c4c25839a)) (q (w 0x30a66148606985b 0x3d3a62cc6f5129d 0x2dc29c850f0ca6 0x1f84350886698cf) (w 0x324e02887b690cf 0x1e4c4e283451b9a 0x340e0a088131012 0x30a2682c1411a1d)))) (q (q (q (w 0x30a679b847107be 0x732687cecb0fd9 0x73630b86150076 0x1fae20a82230fd5) (w 0x1b0c1818d7f1a39 0x27c635d89f09a3b 0xe744d94d378b5e 0x35fe3c089169aef)) (q (w 0x387672c84591ae5 0xce418581f30531 0x1ada72bcbbf0666 0x1e2c49f4e639c3a) (w 0x3cdc0ed8edf066a 0x13d42f887eb1852 0x50449985b30b6a 0x398c4be493f820e))) (q (q (w 0x41c7a28e57127e 0x1e44645493f917e 0x3cfa682c7071a0a 0xe6c67f897b127e) (w 0x6244868d7f0282 0x24fe32980b718ce 0x39a60c480b716aa 0x1faa74dc6f1132d)) (q (w 0x3ae45238b77072a 0x3ad62d6865d0cb6 0x31bc4e28a7b10ed 0x13d436c89cf1082) (w 0x36346e38eb50be2 0x2604614487789ea 0x9f41cc87eb0e0a 0x46408685f110ee))))) (q (q (q (q (w 0x13d46c685ad1b8e 0x395c5e1427d8282 0x91c13e8e9b1cc6 0x41c78f8115121a) (w 0x194c49f8a0f1cd2 0x11bc0c480b718ce 0x36ca13ec0b7127e 0x194e76784150446)) (q (w 0x302243bc4110f11 0x39a40a084f504fa 0x30d422e8b1c84fb 0x117635b81fb1b32) (w 0x41c27a82bd122d 0x26063c08b54927f 0xaf437a845d127e 0x62422e810709ea))) (q (q (w 0x2de13e80b718ce 0x3cf213ec7c51211 0x41c603445d816e 0x24fe53385128f8b) (w 0x5044848cff163d 0x23fc0c48a0f91e6 0x194a05bc0b708ba 0x20c460c445d8be2)) (q (w 0x1f5c32e865b13de 0x1aec2f88513127e 0x11c479b8d048ca7 0x16d432983df07c2) (w 0x5043f589330b66 0x248448684f50736 0x194e05b83630312 0x19cc3cd821f014d)))) (q (q (q (w 0x29e1cd86e11d76 0x2b741a280511b99 0x14642c88550f26 0x29a10fc6bb1721) (w 0x20ac02886bb0282 0xf7c23887691e6e 0x13d410f85130a2a 0x24cc2d985b5121a)) (q (w 0x62449081410736 0x263432980b706c6 0x260a028c0b706c6 0x87e4d080a78de6) (w 0x14605b805106c6 0x13d45b68a071e39 0x144c43386068ca7 0x17e41be8a5a8ce7))) (q (q (w 0x33821bec8d10cb2 0xdf44a486050f16 0x66c14d81ed0ce6 0x256468182d7177e) (w 0x2ddc22e89950ca6 0x243475c84710e9e 0x26844c6877b11a2 0x4640868dc719fe)) (q (w 0x36342d685a71812 0x91c490814109ea 0x1440c480b706c6 0x1e2c670893e83db) (w 0x7b4593865b07be 0x624490814109ea 0x7b605b8363131a 0x1f3c42687a519bd)))))) (q (q (q (q (q (w 0x197432989cf0db2 0x371c75c8a4716ee 0x16b46048119021a 0xb5e0a084f51b1a) (w 0x1a641bec84b0d9d 0xf7c289893f14f2 0xe6416b445d8cb6 0x248448681ed072a)) (q (w 0x2634028845d0312 0x14627a80b706c6 0x7b678e806d176d 0x3c3216bcbe302c5) (w 0x1f84426851307a2 0x117627a81fb164a 0x248422e839b043d 0x271418345f986c6))) (q (q (w 0x1f843eb8a1f0e76 0x144c0f68ebe860f 0x13d46c685ad060e 0x32f43db41ed8282) (w 0x37346018dc915d2 0x1cec4e2884b02c6 0x1f5c53c87a50f26 0x273a183c1410fc2)) (q (w 0x144c5818489091e 0xe541cc81ed060e 0x43408c85ad08ba 0x17e46e38c091b1a) (w 0x24840a0890d09ea 0x1bba0f6c5f706c6 0x7b402843078d0e 0x3732028c0b70312)))) (q (q (q (w 0x14413e40b7983e 0x9f66a7816283db 0x283a22ec7bf089d 0x1460f6818900a2) (w 0x186a0c4c59d1111 0x17320f6c66307d6 0x17cc6a445cd8baa 0xa643de84028bf3)) (q (w 0x11a425a84368ca7 0x19b431e467388ca 0x1dee119892a8d0f 0x1fae0fe83f30c35) (w 0x3af2433c2331cf5 0x12bc6494889874a 0x13d42a189b50686 0x24fe6df8c449267))) (q (q (w 0x18aa503cc150795 0x20843304a0f8a7a 0x296e1d48b829043 0x3a2a533c3ab06b5) (w 0x30041cb839d05ce 0x219a592ce790e26 0x5c40cb4867829e 0x2e0e0fa83a4964f)) (q (w 0x2ede0e981d504e5 0x8cc42e845904f1 0x10542088ea288b3 0x1a1e20286869787) (w 0x89a5f1c0210899 0x38b260cc3950732 0xe5477e4c1f85fa 0x311620182989853))))) (q (q (q (q (w 0xe941ad86af061e 0x1dee1b0877a98cf 0x18dc108840516ad 0xf0475f4c6f8c72) (w 0xb5616a83589927 0x11c2670c66d1b3d 0x19e431e4cff8b66 0x341606282989a07)) (q (w 0x353e1f982050c2d 0xc826ccc05f0c75 0x107c6814db39646 0x1d6617487589a07) (w 0x36fe33b867917b9 0x379a5c4c2ef1711 0x19047884de78cf2 0x2fb65398bec9cc7))) (q (q (w 0x367a734c2110d0d 0xea47894eb59b7e 0x3aee69d82988753 0x20da75fc3a50375) (w 0x13342f04837874a 0x3b5603581629d97 0x299a76bc2ff148d 0x1fc6364edf8472)) (q (w 0x37b617e8dec98db 0x14325f6cbed1691 0xe14081c1030b1a 0x1caa2c6c30f165a) (w 0xc24760472b806e 0x3bbe1ae8f309d83 0x25d258cc6411631 0xf1452c49758382)))) (q (q (q (w 0xf961e083e494b3 0x1eda719c55d1c65 0x2efc0cd47b78786 0x395e78f8e568337) (w 0x2c0a77ecf1f1651 0xf0c7714b038782 0x2f0e1e18bc29dc7 0x347274ec4fb1d39)) (q (w 0x79404b439f873e 0x2cbe6748b2e812f 0x335a499cde31265 0xf641254cd78c7e) (w 0x34760eb8f148497 0x356a6f1cc151b55 0x1bd448b4d5b80fe 0x3c1e25a86369e0b))) (q (q (w 0x118a786c56d18d1 0x1ec0b24f118842 0x3c56355835a9e27 0x3cca341c5bf0d05) (w 0x18aa61cc3a51872 0x13d42dd4a7d94fa 0x17543408c529e3b 0x2a36546873098a7)) (q (w 0x2d5a5f6cbed076d 0x1f8e0a087e30d42 0x118a16bc07905ad 0xc1a78fc16300ce) (w 0xd12183c5d50762 0x2ba40b14f2b8f1a 0x1e7c4e489c508aa 0x1abc1aa4f2f8f36))))))) (q (q (q (q (q (q (w 0x17cc7308da09e63 0xd6c1c986e49cc3 0x18ec31e86af0cda 0x2c242a08405026e) (w 0x1b962d789c513de 0x235279cc14f0fe9 0x3bd60ea81d91dea 0x4c00b800d079d)) (q (w 0x3d061d2835a9e7b 0x3d1646b86451201 0x2d3603f81e51699 0xc7a4f1c9e302bd) (w 0x374e180813b1ba6 0x278e27e813b13c5 0x57a3c3c5050f0d 0x7ac41d49bd937a))) (q (q (w 0xeda770cee10642 0xb845234f479696 0x26a64d4815e9e97 0x304c7a6c0390a6d) (w 0x7541ab4f5187f6 0x20de41b8f5383ae 0x171e2e380c30375 0x24aa7aac5f31581)) (q (w 0x8cc30e8361118e 0xb3e1678298918f 0x1cda495c0671a89 0x1f4c1db445d88ba) (w 0x304a3e9ce4102be 0x2ff26a2c5f303fa 0xe4c336863d13ba 0x1b9434d89b90dbe)))) (q (q (q (w 0x1b964f789c50b5e 0x26e61e783cb10b9 0x20ca5fec0230c0d 0x49c4a24e41824e) (w 0xc8414e83bc9eaf 0x4c00b83c89eb3 0x3d6e1fd83f5090a 0x35b400b83cd0a69)) (q (w 0x35b62428013001a 0x3d761e183c50a7d 0x26fa7afc06106b1 0x1eda7b0c06d081a) (w 0x1bf47734047808e 0x3b5609f8ed49dcf 0x2c227b0c13f1ec1 0xf2a7b1c3c3078a))) (q (q (w 0xfa42828503090a 0x14c420f842707e2 0x3d962b4846708d2 0x18ec55881d50799) (w 0xcc22986ad0a0a 0x15a47b285310a6e 0xedc1cb8d389ecb 0x16b40234f67877a)) (q (w 0x18da023c5410a86 0x13ec2a04f698d4e 0x3db605e80e09ed7 0x14ba7b7c31106b5) (w 0x2c8c6e84f718a06 0x27a418e4f7382be 0x1ccc3988a61138a 0x1a7c29f4f7582be))))) (q (q (q (q (w 0x3de60a08b849eef 0x25627bdc73b1709 0x39d27bec87900f6 0x39d61a983550422) (w 0x59222ec45d02c9 0x3dfe0898db39b66 0x57a531ca63089d 0x1bfe17e81130dfe)) (q (w 0x2d5c1a1869f14f9 0x2d5e03d887a94fb 0x1f8e3f186a314f9 0x19140f383dd0c0d) (w 0x3e0626d846694fb 0x1f8a7b9c1411ee5 0x3e0e10d87e38282 0x3e1610d840b0fc5))) (q (q (w 0x3dfa7c3c0f30265 0x102c4be4f8983ca 0x121624283cc9f17 0x27244e284051921) (w 0x58c10887310c7a 0x3e127c6c14117e2 0x133c75c4f858c86 0xb27c8c5df1f1f)) (q (w 0xeea7c9c28705de 0x3e5e1cc8f9585c2 0x3e527ccc3f11d85 0xad40164f95873a) (w 0xe4c58d402d81ca 0xbbc14c4b1b8bbe 0x3e7608383209f37 0x22927cfc0c30371)))) (q (q (q (w 0x30ec3e5441b8836 0x28ea61dc1bf1952 0x1cc63a4fa180e6 0x3e8e0398aa898eb) (w 0x27bc4e288cf0bc1 0x3e4e0608f92919f 0xef27d2ca3b1059 0x38dc2974fa785ca)) (q (w 0xb2e16586de9f53 0x3c3a3d4c6f90f51 0x3c7a26ec4e509ba 0x11c278fc4050a7a) (w 0x50c64b4fab899e 0x192c66b89908287 0x1d9c1638cd2992f 0xb1e64b8cd718a2))) (q (q (w 0x113c224802307cd 0x37760a08ddc992f 0x3eb608b810b0e0d 0x3ae42f084410a89) (w 0xfbc2314faf9016 0x2aa40f58bfc9f63 0x3ece09487f497fb 0x1f4a79cc1491e71)) (q (w 0x76456047d38226 0x102c5de4fb583a6 0x307e0a08c1e977b 0x117a388c5030e21) (w 0xd6a7dbc46900b2 0x50c6554fb9829e 0xe546148b790e0a 0x136c271800c8287)))))) (q (q (q (q (q (w 0x354e03a8d529957 0x3eee09f84150a89 0xa326c5c4fd1b15 0x2e9a146c40b1282) (w 0x9bc2344b8b9716 0x18e40318432974f 0x2e6c3824fbd8c6e 0x8ec7dc4b9b993e)) (q (w 0x271453d828c9f7f 0x1b403a87fb1f83 0x3f0e2058ae70bc2 0xbac3b9c7030ee5) (w 0x3f1e27d8acc9f8b 0x3f260888a3b08e2 0x36223f3c1410fcd 0x16bc0a082611bc2))) (q (q (w 0x3f2e1cb8a469b13 0x23627e6c2371289 0x3cb27e7c8f10736 0x29d617e82e714ea) (w 0x212c1db8dc91851 0x3f463a28a450f3a 0x29a27e9c4230c75 0x19141ec8a650d46)) (q (w 0x360c4cc4a6983ca 0x7945da8cca9b07 0x30fa665c64f0c92 0x19e46304fd58262) (w 0x3f6637a89989faf 0xd527edc1530b1d 0x3f7e1c98fdd82a6 0x3f86325864f0dc2)))) (q (q (q (w 0x259408389ef175d 0xd7c6b18b291fc2 0x266418488cb0c92 0x51a465c97302a6) (w 0x1f7c4b24baf89f2 0x3f8656385149ac7 0x169c0a98dff1ac5 0x19244e94d63920a)) (q (w 0x193e4cc8d630c9e 0x193a4e9c11b02bd 0x360c7ec897f1196 0x10da465c91d12e6) (w 0x11f42c084811d5a 0x11a42d28059005e 0x1a446f9852f08be 0x7b430d81d90d5a))) (q (q (w 0x358e1f78f551582 0x14dc35685031c71 0x3a626c1c3ef1be6 0xa1c23984e30d12) (w 0x13bc0e38d689c73 0x11f42c086891d32 0x19946d18e390b4a 0x3cc07a852f050e)) (q (w 0x4cc71b8207001e 0x1adc1b28d630072 0x358e6c183ef0de2 0x16146ff8dcf086d) (w 0x14bc2d2847d0b02 0xf2c28280f301ee 0x117c234808d00b2 0x360c1f786910cc6))))) (q (q (q (q (w 0x15426b4cfb50dea 0x138c00b84370b02 0x3cc2328469096a 0x14bc099826f001e) (w 0x186c35681fb0d6e 0x35a43f58da30c26 0x1fae37a8d8307de 0x186c35b832d1ac5)) (q (w 0x1fac37a8d8307de 0x358e3788a4e8fd7 0x3dda249c4930141 0x10ca6b4cccf0956) (w 0xd5c33c854b182a 0x24fa6c1c6390c76 0x1aca1d0c3a10442 0xd6a49fc1d703b2))) (q (q (w 0x10742a74f7780c6 0x295c15f825e9fb3 0x339215fc1e500fe 0xac472f4fe387b2) (w 0x157c7ec4fe58c2a 0x17d41e64fd98b82 0x10747ec885b1d5a 0x13662e0855f09b2)) (q (w 0x146a699c07f1a65 0x1cec08c81650046 0x3f663fe8a1f100e 0x186a388c5970e21) (w 0x10a431b4fe787de 0x5341e44fe98d02 0x1a1c29f4feb82aa 0x7c0af468790fa)))) (q (q (q (w 0x10543f1401f82c6 0xb943cc4fed8446 0xc8c0228ea28f33 0xd142d6801f02c6) (w 0x399c22a8a231916 0x1e6c3cf87a31392 0x399e0a08dc7076e 0x3fbe6e48cb516f1)) (q (w 0x3fc627782f501d1 0x33727f9cc29109d 0x34c40af81650086 0x3ba40318ef699bb) (w 0x3fde3588e029feb 0x3fe61028c351825 0xe3a7fdc175071d 0x3ff60c7837786ee))) (q (q (w 0x1454021802314b1 0x3ffe0af81650a36 0x2952800c2e30f9d 0xf342a74a55825e) (w 0x19b475050038796 0x338443e50059b3e 0x401e2698ae699c3 0xb1a56ac6bb15a9)) (q (w 0x29ec5108dfb0aee 0x1cc425589bb138a 0x26fc0b18a630e66 0x102c31f85f10c3a) (w 0x40261af86b68aef 0x3bf2805c6f512bd 0x58c0b28137020e 0x403e17983a4a01b)))))))) (q (q (q (q (q (q (q (w 0x2bcc30d50119d62 0xc8418e81db0d3a 0x11cc24a8e9495e7 0x27144fe8dfa9d2b) (w 0x57c399873114c2 0x1a7c43250138226 0x76431d501594d2 0x22ec211901783aa)) (q (w 0x173c2e488aea033 0x40763458638a037 0x2ad617e821b1569 0x7640ea80111cf5) (w 0xe0e1c185b6a03f 0x16de0ec81d30c29 0x112666784090891 0x73a270c59d09c1))) (q (q (w 0x73e0dd84bf098a 0x1316111840f0c59 0x2b8a316c4f90a29 0x12d421a4ae38b4e) (w 0x7640e98a0c999f 0xe6c673880483b3 0x4400581d7002a 0x1b32506c39303aa)) (q (w 0x46c80a502188fa 0x18a420b8626a02b 0x170e2e1858e882f 0x106c19a812f071d) (w 0xa540e981d70512 0x54c7254289914a 0x106e2cd8a54871f 0x381a52ac1531871)))) (q (q (q (w 0x464382502385fa 0x15742995025821a 0x40a62ac852ea04f 0x1aca815c0ab0329) (w 0x15a4297502d8612 0x356c5f98864a05f 0xabc60b486589ea 0x3f0a15cc2b90c32)) (q (w 0x14ee34f853b0282 0x3a9260bc69b0a85 0x1ab46cf4fc38f46 0x15a47b285310d1a) (w 0x40c608586fc9ecb 0x1cb62f88d2b0e59 0x1b62695c0851ed9 0x3c62819c79d139a))) (q (q (w 0x300c32b4f19939a 0x3c62601ca61139a 0x7946e94f1994c2 0x354c14650358216) (w 0x271453d87c11b9a 0x102c2f888091022 0x16a453d82c6851b 0x26fc26584cf0e62)) (q (w 0x18fc30e8a6302c6 0x381443d47c18816 0x8443e0806700f6 0xd8c4a381410fc6) (w 0x18fc2b389851216 0x15744bc840b131e 0x20264b5856912b6 0x3f0603a806d1f81))))) (q (q (q (q (w 0x40de46a8f391111 0x202640490399246 0x58a702c3631c09 0x5044c2903b97ce) (w 0x2c142218608a07b 0x27241b682eb0cba 0x1ccc39889bb139a 0x11c454f877902c6)) (q (w 0x40f426584cf1b8e 0x5044c28947133a 0xd0c1088e7a8887 0x91c22186a10bde) (w 0x256c0b187311392 0x2a02221c9790282 0x3ae457d47798106 0xd0c614869d013e))) (q (q (w 0x288c7d7409f868a 0x60404f87911666 0xdac44e8fd102d6 0x8443de89e50e7a) (w 0x9e472c8b770e0a 0x110c033806d00ea 0x371c3bc87f501d6 0x251c4ce88d505ee)) (q (w 0xd8c43d89790282 0xc9c4ad89851342 0x263c0f981f903b6 0x15742b3856903f6) (w 0x381204fc9a113fe 0x29343fa8083046a 0xd8c0fc887b013e 0x1ec81d409f9342)))) (q (q (q (w 0x40e40a0809f09a6 0x26144bc8809132e 0x15a42b3855d12b6 0x7ec0fc81f313fe) (w 0x27e4d0890b12d6 0x3a921b5c1412075 0x132c2678dc70ed2 0x58c39c87a306d6)) (q (w 0x25e403f836b8282 0x159c2ae895b130a 0x251c4ce86b70ad2 0x110e478832b1342) (w 0xe943b08ccd06a5 0x235432281630e6e 0xc9c19582af03b6 0x1cf609b88f100fe))) (q (q (w 0xde462e87350fe9 0x31044f2829913b2 0x263c10285f31b62 0x256c19382af0e7a) (w 0xcbc46a8b29180a 0x268422189230656 0x1ada193c9a1149e 0x1f044c744438656)) (q (w 0x2ca409b8f391ff2 0x190c2058f831246 0x15744ad897900fe 0x251c46a84430ad2) (w 0x265c37a898511e2 0x2684195832f064e 0x1acc35c8b46864f 0xe4c1d282010b16)))))) (q (q (q (q (q (w 0x293429087f518ba 0xc241af8bcf0666 0x190c2058f831246 0x15744bc88d50c3a) (w 0x110e478856912b6 0x248c39ecd7d13bd 0xd5a3bcc2110476 0x305c36947c19e72)) (q (w 0x2372540c1411013 0x18ec2f78dc7196a 0x10142038b9f131e 0x26ec4e689c51502) (w 0x344c39987310426 0x248c4ef81410e7a 0x26144a387790f82 0x1cf6478895b00fe))) (q (q (w 0x36c43bcc68b1b45 0x1fd439e8645131e 0x4c4295832d0652 0x23c40ed81070252) (w 0x159c4c2856912b6 0x26fa194c55d12f2 0x202a39ec5ad080e 0xdac49148dd900e)) (q (w 0xca435a83330612 0x159c4c28947133a 0x256c03f855d12f2 0x110c4cb88f10ad2) (w 0xdae2148fd68653 0x31f42e88e130fe9 0x1acc2c28d1f1eb6 0x140410285330c1e)))) (q (q (q (w 0x23c44bc80191702 0x6fc7cf44438bb2 0x177c26985a710f6 0x1cec0b788070bc6) (w 0x1b3468f86e91eb6 0x1acc03f858502c6 0x3564307852312b6 0x256a540c5d911e2)) (q (w 0x10142108f830c86 0x4c4cb80c7098e 0x1a4434586631b3e 0x363430987f50b4e) (w 0x13cc35685050a06 0x5044788a810a66 0x265c6df8db09503 0x58c39889c51bf6))) (q (q (w 0x140c1fa895b00fe 0x14c429b8da709e6 0x23c410082051502 0x38a540c4430282) (w 0x134c558887b017a 0xffc13e84951d2a 0x263c21c807f0c8a 0x19c233427d87a2)) (q (w 0x2d746aa84db0842 0x256c7b283e9132e 0xa1c15482b304fa 0xf4401e87f50416) (w 0x14dc35685050a06 0x263c47881db0a62 0x16b4747427d98ca 0x32d42ef85e30cb6))))) (q (q (q (q (w 0x26ec4e688070c12 0x2a7c399873b05c2 0xaa60a08dc702c6 0x13bc74c863108cd) (w 0xaa4033807910f6 0xac35985ef0b16 0x82c1ff828b0872 0xf4401e849b0a46)) (q (w 0x23c40ed8947133a 0x13bc43d42a9931e 0x1256033807908d2 0x201c2a188a30bc5) (w 0x58c398873b138a 0x3d2c12f4495892a 0x25243b08cb50cb6 0x1e643998737139a))) (q (q (w 0x256c03f864502c6 0x13cc6c685ad092a 0x263c13e82a90a66 0x76c4a3899d1502) (w 0x248c0a08dc711e2 0xc94196844306be 0xaa67c2895a84fb 0x25ac485832904f9)) (q (w 0x9f419486b684fb 0x2684485809f064e 0x27e4d08a4f12d6 0x124a13ec3ef0419) (w 0x1fac38f820d0036 0x1964170836f0e06 0x1fcc1de8fa7076e 0x23c418b899d0db2)))) (q (q (q (w 0x151c4268a610f3a 0x1e14522818302fe 0x227408981db0642 0x6ec6548f38864b) (w 0x177c2d381bf0186 0xb7c2778c0506ca 0x1fcc1de839310f6 0x3c643ce87fd076e)) (q (w 0xc942cb859f17ba 0x2614478831703b6 0x12ec5ee43258dea 0x165c2cf85531bfe) (w 0x3dfc0b1889d026e 0x3c6403f87330a02 0xc944ad88f103b6 0x76c78c43279342))) (q (q (w 0x110e7c885e28653 0x2aa4085813f16ee 0x1ccc3fe816502c6 0x267419389790652) (w 0x256c478807f128e 0x268437a8985064a 0x14bc6ea827c864b 0xc9e01e8f4c84fb)) (q (w 0x9f4194c3ef1c6d 0x2aca13ec327041a 0xd6c3f982e90422 0x6fc0d181a110f6) (w 0x3dfc44e819d033e 0xc5c358852506ca 0x41c6d941a191e2 0x68438fc531092b))))))) (q (q (q (q (q (q (w 0x256c03f86b71f52 0x81c13e82af0562 0x76c1928327041a 0x6864d088f1062e) (w 0x256c03f81db0929 0x2c42192c8f10ad2 0x1ad43098f311e32 0x265c7c289231e72)) (q (w 0x15744bc81db1b46 0x1256159856912b6 0x1f0c43d87a50fe5 0x256c3218bbd037e) (w 0x367c0b88dbe9147 0x22744c288a3132e 0x6744ad807f1efe 0x149c30783f5033e))) (q (q (w 0xabc158849507a2 0x25e437a8317040e 0x3dfc44e83250aba 0x15a44ad807f03b6) (w 0x1d643f9449591e2 0x30c26f80e08c1f 0x190c307887b037e 0x198c0068eb5132e)) (q (w 0x14d474685030c26 0x1d661fd895b00fe 0x343f9893b10f5 0x3c642cb859f0f3a) (w 0x3dfc44e89850eb2 0xc401a895b00fe 0x76c19286f5092a 0x3224ac8f10ad2)))) (q (q (q (w 0x1d662cb859f1276 0xc4307887b1772 0x8241068645055e 0x227424a898f18ca) (w 0x1bd418b81db1efe 0x23c42b4895b00fe 0x2c8c0b14209864a 0x682106c14115fe)) (q (w 0x37ca0d0c9a10412 0x9a43f942098652 0x32ac234426989a6 0x213460b86ce864b) (w 0xca63be8547138a 0x23543e08b8306a5 0x288c5f78674892b 0x1df43c28a7b16be))) (q (q (w 0x884382882b15fe 0x18fc2f88e811fda 0x183e205814105fa 0x20ae2d684cb0f11) (w 0x88c451ca8d02c5 0xb0c317494980da 0x1e3c427869f1036 0x8846538399068e)) (q (w 0x140481342c38282 0x213e0a58b66868f 0x2fbc33a8fa50aed 0x18fc66b8fc117fa) (w 0x248c1b08c0512b6 0x17c453d8247128e 0x183c53a871a9503 0x7c574810b0286))))) (q (q (q (q (w 0xbf40a0820d02be 0x91c4a3899d1502 0x722307c9c51392 0xd0c00f8ae90216) (w 0xbf40a0820d02be 0x1dec7588f3894eb 0x29d449183610466 0x23544bc860f132e)) (q (w 0x27144e48247128e 0x52c0a887f48c1f 0x169c6ae895a94eb 0xbac53a8dff0afa) (w 0x83c14d870f0eea 0x2a06280855d133a 0x140401e8039204d 0x2a0c5d585e09567))) (q (q (w 0xacc6ff85530b4e 0x83c53a8a81050e 0x31a449183951566 0x76c307855d0a02) (w 0xb7c4c78247062e 0x1e741db83bd0582 0x298440787391446 0x293c3be87830f0a)) (q (w 0x25ac4d0809f0342 0xbf46348922841f 0x2f747018107063e 0x29d46ff85d10b96) (w 0x76c2ae85011566 0x8c417d84948c1f 0x227442187f50636 0x76c1b083210226)))) (q (q (q (w 0x76c57f89231e72 0x301450b895a892b 0xd4c1088233132e 0x4dc18d82fb0d46) (w 0x248c1b083a51d7a 0x25e424a81f515fe 0x23544c7820f0c1e 0x268404f81a103b6)) (q (w 0x1a6c6fd420f92d6 0x337c15080810da2 0x72437e81430e3a 0xef4040c10b15d2) (w 0xd0c0af8163003e 0x271439c879d109a 0x1e1453085471392 0x9641cc8aff0efa))) (q (q (w 0x267409b8a7512f2 0x20224ac2fd128e 0xd0c0af8163003e 0x27144e482fd0282) (w 0x21343c287390efa 0xedc1de82c10a8e 0x2f72040ca610f3a 0x37fc70185810ba2)) (q (w 0x183e2ae85011702 0x251c4ce808115fd 0x11a46d18d948103 0x167c24b84a10266) (w 0x172c5ee8f5b0a5e 0x37fc307826f0ba2 0x25e42ae850115d6 0xc5c0ed84950102)))))) (q (q (q (w 0x7dc81b8923048e 0x27c0d0820f03fa 0x3d6a040c9a112d6 0x21c42a985810976) (w 0x13042a7409f8a02 0x1fc6ab41a18c6e 0x1b40268162841f 0x183e0a68cac892b)) (q (w 0x295a37ecd991929 0x320e8c07f03a2 0x3a238ec59f0b2e 0xc820d4c0e30352) (w 0x141406648438226 0xbac1ca8772819b 0x4fc79282ea8ee7 0x1dbc38787050eea))) (q (q (w 0x1dd61de83b70582 0xef41db82c10745 0x177c25584d4942f 0x15942f64a818bc6) (w 0x65c373819e9507 0xf9e24483e68dcf 0x3d6a574c5bd1c69 0x165c2984b058b96)) (q (w 0x37cc35686169623 0x3c5a594c56907de 0x166c5414b3387f6 0x141409485309507) (w 0x1fc24883e496bb 0x60c28d80f100d6 0x29e40af8c7502ca 0x3c608a8739148a))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,207993875794555024665588318212),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,1026920227353051177),(15,18790662149),(18,10920940888539839766533),(21,139654822863034),(22,515044718533180521813973803150),(35,56826565865771390820551685318968942596),(39,12101532540045925842961),(40,6235476935654773530676),(41,84929621543246900267909127),(46,1035941177416278159),(55,99135754523020228232028167),(64,139649050722388),(74,109962438246537),(75,7261835529744121302002566739337220),(79,38386103597323469354081110995491799172),(83,17114792032),(91,257517825333530544712203034632),(93,1216014784571498502),(102,972894630655205523),(120,1932099221427920925),(128,1121523314164293729),(129,117661972979867),(135,15089819494550180372486),(144,959366236768223379),(145,1148548762098712766),(161,3456759802611396243639982158753626492445540356),(163,25994340335139282386731012),(174,382851049779789832),(180,1148536114828992690),(185,8080475631340185878675),(196,1117016417478754461),(200,62870636581021727692275848),(201,2940976),(205,9408654724793481052317),(208,69823804983961882663182534),(210,8228238752157111845004),(212,8228184702363708260488),(215,186922681647133),(228,252559716987521837668862312452),(229,34087612088337),(230,8449626715836416032917),(231,77077212323189069018562710),(232,3726571094801937383446),(236,15369609379),(240,10920940921525658525704),(246,125907840344228),(247,10773348923201055662084),(248,10773389486384832880644),(259,810742502202318980),(260,567041827846181653771925487748),(261,1026915284316102788),(262,391843407708061704),(263,89464348038160787999891492),(267,2150190453584585897409895756611588),(271,16644030560),(274,7261830578286269596025549368918039),(275,262463237744553761983627837444),(276,6004321182859828938078344638955526),(286,819750800968704134),(287,75264118741675602070536359),(288,1035923583082487942),(289,1035927981128999046),(290,1035927981531652230),(293,3800484190580992712745),(294,38387232159432809294143496),(295,972890232943943813),(300,47832917008437),(304,4686022490508124414007),(307,15237474523479968129046),(308,53331213230097),(318,66498890031621680764616869),(319,6510329904),(321,3837138962656239206408),(322,101717107875892),(324,117110337724468),(326,59318908937546827281892890726535331846),(329,8523620432),(331,38387453524891685003911241),(332,102266259734690),(340,76774168810668620150923305),(348,567044850418962585529831628948),(350,391859902328791060),(351,89464348029153588610981929),(353,3800421130838347235375),(355,487322567291501352247799435107966036549698),(357,945896811412547758550583722047),(359,860289795288826018),(362,8818399452329718177942),(363,279249567927681041),(380,186922815889476),(386,549494685581328457),(387,140204511453359),(394,9408965499558397796542),(396,1955580071587736616972),(401,193520556679185),(402,8043753304170949574789),(403,990910679572848773),(404,1391671664324427798),(414,3837107435809445953544),(416,175925551816721),(419,1121514519011033236),(420,8117553784115428565140),(423,46732801359901),(437,127008962699471),(438,1396146124343336982),(440,56825896815999337094086789),(441,7969961829224622252167),(443,103915392827547),(445,34088417640484),(446,28723593324),(448,124258908332187),(449,262472306053458114634320543810),(454,12685050012),(455,1148536114761842854),(456,8302025743298780012704),(463,4685968444562810036279),(464,314473646274736963223181254703),(465,38085074311363111413989420),(466,105015642783906),(467,1148522920622260386),(468,140200551743650),(473,17614360255192095367082413535133007911),(479,80273342496835),(484,887298196832829572),(485,896305396087570564),(486,950348591616016516),(487,124804368744580),(497,11363649242107861958661),(499,11953940565911451246596),(510,954875284611965060),(511,1026932878649892996),(512,1026937276696404100),(513,127008761045158),(521,108202698242201285713911815),(523,7261909808262209505806627541467208),(524,807160482324201356930176049158),(525,1013428127954018461),(536,1035945575865450695),(537,963883583378350214),(538,1035941177416278150),(539,1035945575865442438),(543,31435797944143150066507784),(545,119696643127111072474538050),(548,886464203882927368394676707396),(549,12101960372664677203976),(554,3449113),(556,571996610465446166234165280937),(558,3837283095438648573960),(565,959366236432547868),(566,1513259508011958288),(567,136904499511396),(568,15053020595190753755202),(570,923326993851793540),(572,2576128492272046993798198600974340),(573,932334193106534532),(575,1040439),(576,986377388634980484),(577,267426484283635819374929559620),(578,65894242622850078675615876),(585,9887945740058032709636),(586,153936527155207),(600,14094852773211485651023),(610,108202919607636518232317959),(619,262472305868950137102397882384),(620,8302003220902126739618),(622,8043721778971679006760),(624,68010268680581851062206621),(639,10920940922624901677063),(646,981902380739747986),(648,9224371956933029675165),(652,4501460464282242752532),(669,17282053273579747290263394208086032407),(675,3547445),(699,311992023466405062169342427144),(702,8523368657784919367830),(703,16644833407),(709,15436906723),(710,619038331847659695132846284983),(711,1013431976379195542),(721,68916741670855888258367620),(731,15839568035),(733,436900846606368788),(737,1148541614467752086),(739,8301967182756507205777),(742,140204377366732),(762,972891882211819653),(764,140204444541157),(765,3837251564192466804774),(769,7221260807318735326679160785797124),(773,9408956488511255027847),(775,9371914363979785339006),(776,8781681617762845589669),(790,186922681139219),(793,311992929939422362203222278210),(803,572008835561537591),(807,968374537279070305),(808,69825297309751),(809,8523413677835724071074),(810,4501491998275928735817),(811,1387164214124494889),(816,1639370194458083372),(820,8449626711987856973988),(821,130307430383788),(825,69521204585161854402232454),(826,1648386740299874350),(833,136354543165644),(835,945889561694751010234621943890),(836,1144045712428351662),(850,187470289600532),(864,123315119627687931564097602),(866,1126026365982359730),(870,139654822838458),(874,28723027988),(875,22885122156),(882,124830114095222515898785879),(883,66497561681378247422673036),(884,16846110911),(892,1751936540138848260),(893,2629913),(894,8523413684433464918167),(895,30240126771222),(896,140203706269883),(897,1751958533056086060),(898,1823994134176776196),(899,1842008532686258180),(900,7748447747163028619411),(901,9371909852130196578344),(902,10920927395334150496294),(903,1769972931565568044),(904,140202431127709),(905,3221405716),(906,1860056473280561214),(907,117110270566547),(908,209465488711767),(909,178283314408939000453610389508),(910,995412629462950021),(911,66498890031626620043034632),(913,3318029),(914,3350797),(916,3481873),(917,108313439338637),(918,13209309965838315200559),(919,3539071),(922,1126024165952250003),(924,3514649),(925,3547417),(926,3579060206902842671112),(927,828758550046359685),(928,3318043),(929,3350811),(930,3416349),(931,3136315825085409820684),(932,67102983902946036691419280),(933,3547421),(935,3252517),(937,3350821),(939,3252519),(940,554663938610404191682465693829),(943,7221166761353372383038208198746153),(944,3481897),(946,3547433),(947,14499618272979467206722),(948,14942340130748496445506),(949,62870636653085369849487502),(950,176480139853886),(951,1819512527466643500),(952,1842030525603495980),(953,262462330939522098469628346384),(954,53174799168555242284179674804726677508),(956,131407143542980),(957,75264155630643656852258966),(959,8523620446),(960,8523620439),(963,7859114702455671259283),(964,3579091736498750930966),(966,3137847),(969,3547447),(970,3416191),(971,2629759),(972,468399103009914888),(978,3547457),(979,3252549),(980,1463706163987136516),(981,3252551),(982,188022327394323),(985,65894390187793823386845316),(986,6510215216),(987,30830486416546749686530052),(990,1040433780048076967),(991,3481929),(992,76773578771604677193662590),(994,81922139791442),(995,80273342496875),(996,14610298737421724516418),(997,756685010740740136),(998,1026900988382969956),(999,262470492148165809933201719312),(1001,96725430024628251178475549),(1004,27985092628),(1005,139652204494903),(1007,696373),(1009,3837386685926659776550),(1011,572010484829044791),(1013,75264340165656533253300380),(1015,900800198816596040),(1016,954843394345042004),(1017,21475172369),(1018,1143994578694602878),(1019,963850593599782998),(1025,1400667318371532822),(1026,819735405523927094),(1028,1711555880728182806),(1029,193520556679241),(1030,3449189),(1031,3481957),(1034,7674633752568625479820),(1036,3449191),(1037,3481959),(1040,32947139744644019507281964),(1044,1035908187637710950),(1045,3579060206902843064342),(1047,1008886589873487968),(1048,1860040527677186103),(1049,810728206269186100),(1050,657604719426961424),(1051,1040432681274671254),(1052,15385052987364913618985),(1053,6247244621162274576897000062631940),(1054,6247244621162274576897001472032774),(1055,1031448024021803144),(1057,169328347742237),(1058,136354073264332),(1063,120411020517523),(1064,8449622214435878797445),(1069,8191327264457543311495),(1070,1040455772025577641),(1074,30528587061584316315541524),(1075,69823804974946435258982551),(1076,8412688192242479177875),(1080,69823657410009289765077124),(1081,972888033719361671),(1082,69826371133534),(1083,31133418946813199999688726),(1086,210015244632158),(1087,153935319040019),(1089,98966516178965),(1091,1148536114828992693),(1092,9187302802008508219542),(1099,66498484090639526938181777),(1100,1143994578694602807),(1103,7859141737249454235781),(1105,247725469846388744),(1107,968389378672681031),(1109,6863017557269138342036),(1110,9408969982265559056532),(1111,981897982156111924),(1112,968391031363379333),(1114,6789217063577542893701),(1116,828762948495523990),(1118,828762948495548566),(1120,972888033585143944),(1121,3800484190580992712726),(1122,1071983720276615343),(1123,9187518997881305768086),(1124,115465033918161135642271766),(1125,7181353014),(1126,2150158270771006118239077111218180),(1127,124834577955048839111696463),(1129,2531455),(1134,237501021790281),(1142,169328750534692),(1147,8486403092793753395252),(1155,1396149973305188390),(1158,1491011),(1159,9371972920119111884869),(1167,14093884496543895789647),(1171,1148544913942175945),(1173,21543067668),(1175,3726625153939578953733),(1177,465557787601701690339607770583649765965828),(1178,936844940499099788),(1179,1071983720276615337),(1181,8265136754348713410696),(1182,10920940906132697063460),(1183,16778936483),(1184,1540287703248609299),(1186,136349240836228),(1188,3800358072196891066375),(1195,12101960385859286540329),(1203,1878056575655551029),(1210,1013428127954239645),(1216,1121496369283653686),(1220,1040432681274720431),(1221,1531279404750774345),(1225,12618144960200965808201),(1229,1261055727171174407),(1231,262463237744567271133242507268),(1233,12618036868861838114889),(1234,12618036870511105556559),(1235,257520847315925582022751428616),(1236,23689609236),(1237,18858385502),(1238,828761848849604741),(1239,855785096552554646),(1240,6936804533563372576901),(1241,210015244501054),(1242,1540282755446382614),(1243,229254953082957),(1244,69822218352273219801628804),(1245,3416421),(1246,423386198426435604),(1247,423386198426435592),(1248,169330495381557),(1249,9408812373322977894601),(1250,3383639),(1251,2810185),(1252,3383607),(1253,4161200150),(1254,3416445),(1255,7248552016),(1256,23690428524),(1257,153937332576278),(1258,549494686386733133),(1259,7564052382712138514580),(1260,7047484998006233858196),(1261,131401304367238),(1262,130857387319462),(1263,153937466810388),(1264,1265563178176782358),(1265,51682885140499),(1266,64382089111547529435299997),(1267,1480779323962796200058799742124041),(1268,1540282755446104086),(1269,210015244632123),(1270,186922815889428),(1271,3383679),(1272,8523595831),(1273,6936791011218812985484),(1274,1013428127551529110),(1275,7969952822025367224453),(1276,7969952822025367494789),(1277,169328347856925),(1278,169330361147421),(1279,136903694655657),(1280,13208364209916567396422),(1281,977380080823631924),(1282,2892061),(1283,60150848751903525773131908),(1284,238718269987700756),(1285,3121200),(1286,118208439771199),(1287,886396504000112941366606348311),(1288,3137889),(1289,2531450),(1290,1148536666665402518),(1291,11806483719005170745388),(1292,1148519072331514006),(1293,107606942200102011332534308),(1294,1148519072331612310),(1295,3416405),(1296,13134550210374361784393),(1297,3514721),(1298,7859209291242790887558),(1299,153934379515921),(1300,3449173),(1301,950360688592978068),(1302,8302007727800893153481),(1303,1148519072331636886),(1304,999917878962102407),(1305,1720444884831944759),(1306,1040449722765156487),(1307,14647106653327127003140),(1308,14056914437307206746182),(1309,1842020080779714564),(1310,136354541854775),(1311,8117540287063462060180),(1312,1860020734655873062),(1313,25502253115),(1314,3514653),(1315,262470492037476332793191841836),(1316,1148549309102653602),(1317,846777897163399315),(1318,959370087072440467),(1319,139654687866976),(1320,7933005284632488460420),(1321,1144011623473594384),(1322,549710363957796167558135783569),(1323,89464237222577360865640456),(1324,32039670540121858879045636),(1325,9408839379524223475862),(1326,972890232944377992),(1327,105015844151461),(1328,3416373),(1329,3837283095438648590344),(1330,257522057164172478927826354196),(1331,824256600089084054),(1332,30528992889953937791459348),(1333,436895898468384788),(1334,972895731106521223),(1335,1071983718196240553),(1336,7010591510958125162646),(1337,3137857),(1338,1144032512986611838),(1339,855784546662424726),(1340,3514709),(1341,3383655),(1342,13134536697924534214661),(1343,186922681532445),(1344,12988021090697735634960),(1345,68010268667072701447536797),(1346,1121523314164293758),(1347,9224371956933029240979),(1348,25503424620),(1349,1040445324516835400),(1350,1265541735216627734),(1351,7969930299079092641925),(1352,136903559987286),(1353,3121509),(1354,67073766359060),(1355,1441288784318218295),(1356,972895731307806868),(1357,3113087),(1358,47834460241940),(1359,3221405704),(1360,1017935026519163058),(1361,27984830484),(1362,7969952819276588228756),(1363,67073766473764),(1364,153935184723973),(1365,7674624745369370738828),(1366,130855843242033),(1367,16846151855),(1368,127008760733831),(1369,1121514519010779269),(1370,572013781216305193),(1371,136903425769556),(1372,153935319212039),(1373,3375166),(1374,1040446),(1375,2629929),(1376,1031448573777617060),(1377,1017933926738911410),(1378,972894631259349128),(1379,169330361147412),(1380,25502253147),(1381,436900846740488214),(1382,436900846740586566),(1383,572010484829143110),(1384,139651399090231),(1385,274854729019115366590001463342),(1386,3375231),(1387,572010484829167686),(1388,999901933895573646),(1389,1121515066686341288),(1390,3449175),(1391,1724930340168548422),(1392,3449161),(1393,972895731105652807),(1394,3837359660480806305800),(1395,31435650401713008532832264),(1396,1013430327178879126),(1397,136903627808952),(1398,1787965339640979460),(1399,3449129),(1400,46733807763476),(1401,14020912730611724492820),(1402,8449437548707872874653),(1403,59488125375526724659727937540952178758),(1404,572024230268117079),(1405,8188076126),(1406,8188076112),(1407,169328482099236),(1408,27985395820),(1409,262473514794756239832910438404),(1410,8449613206687674122437),(1411,828762948898160788),(1412,12618144956902162448454),(1413,2793801),(1414,154487088627780),(1415,6789194545579271790725),(1416,8080646798916378140820),(1417,833265998501306502),(1418,96725502829749450922336293),(1419,98967321485352),(1420,13134545706772720951337),(1421,860257356004204638),(1422,9187509997278986576008),(1423,136901278285876),(1424,27985092676),(1425,2531609),(1426,2576128489249363509880151741726737),(1427,8117553768722064375948),(1428,9187509990133503131796),(1429,69218825511269061470101669),(1430,1126024165750956215),(1431,115457101795687044351639596),(1432,3121495),(1433,567040919343837847599174451333),(1434,10920940906132697063462),(1435,7969930299079092478085),(1436,89464348029142593159110694),(1437,77078245444448234050519202),(1438,1531270608053510173),(1439,107598124629397786098835497),(1440,6510329918),(1441,8523188488507969568903),(1442,125909249663172),(1443,999486),(1444,34088417640468),(1445,1819524075560099884),(1446,3726571094802541387796),(1447,1148555905367113890),(1448,21542944876),(1449,8188166192),(1450,136901412503606),(1451,1143993478645620745),(1452,8449599696438547423365),(1453,2302060),(1454,990910679572979859),(1456,819740899793092629),(1457,136901277704244),(1458,136901412945972),(1459,120411020517526),(1460,18791718920),(1461,1121496924677243028),(1462,1531279404348096585),(1463,23624032353),(1464,3121493),(1465,8449626689442901827604),(1466,208930026987540),(1467,1787965337157812228),(1468,1783483730447679532),(1469,186922815889437),(1470,53332622344200),(1471,1878068120661958733),(1472,1121517267924459668),(1474,153934379532305),(1475,3837359660480806289416),(1476,936844940499099784),(1477,115758705980227952252215369),(1478,2629754),(1479,12101519016052702871593),(1480,2793594),(1481,67075914219588),(1482,8412616116498780954676),(1483,972895731106570441),(1484,886458763938104537795170590758),(1485,122414069741461539915972614),(1486,5704671252),(1487,127008962560166),(1488,136902620020791),(1489,21476286526),(1490,8412616117598292582454),(1491,65289669010055928265121957),(1492,69521167687170105879625895),(1494,46733807747080),(1495,212951379493209001652161396740),(1496,846777897297813668),(1497,136900472979496),(1498,23958863980),(1499,101166882300067),(1501,14021128836867211173956),(1502,99135754595085519187116073),(1503,851279847053607069),(1504,25502031949),(1505,262474421489161483201370275844),(1506,2924873),(1507,9371594577066536345673),(1508,3837359660480806305860),(1509,900805693085909013),(1510,10957834409676634619940),(1511,1121499673590669445),(1512,972895730300788883),(1513,828761849185280148),(1514,1950105371452784676),(1515,972895730301067411),(1516,1481731012152557588),(1517,1860056471401062438),(1518,1144034165945630846),(1519,1117010917370028164),(1520,1121499673590669476),(1521,99135754459968184181366789),(1522,92368641007625),(1523,18858385488),(1524,53331682820104),(1525,1121500773102297238),(1526,572008833883742228),(1527,108211847831768195333365839),(1528,279253416017051656),(1529,2793753),(1530,1265558230038773780),(1531,32946918275626545650696196),(1532,1265559329550417942),(1533,2810153),(1535,1148555359906676919),(1536,423386199433068564),(1537,229254952820777),(1538,136903493492920),(1539,69824693288980),(1540,46734747287572),(1541,257522661627167870579594543126),(1542,1148555359906652350),(1543,140203706245310),(1544,153936527171606),(1545,1031448573777313925),(1546,896317493198864519),(1548,262463237929061735117369688068),(1549,1035941177416278183),(1550,1013428676904648840),(1551,1396185709312139317),(1552,1031442526463664276),(1553,7261694429063158140929909499682914),(1554,69219342056131922356371588),(1555,828762948696006679),(1556,1819512527802261548),(1557,208930832392269),(1558,2150175607069896720337864199553028),(1559,7969930299079226622021),(1560,999917329072046230),(1561,1022420481855627428),(1562,1022418282630906004),(1563,8523224525002509566087),(1564,549700692145365843807141281937),(1565,515043811359164434478686937128),(1566,103915594285212),(1567,8449437547608159715461),(1568,1076461478293684399),(1569,828762948898250902),(1570,8523413677835724046498),(1571,16644841598),(1572,1017928977191755954),(1573,77075810226509984157679766),(1574,8301827554674377588872),(1575,66497856797758229383905413),(1576,13208332683068834390054),(1577,9408879922918737887377),(1578,46733807820808),(1579,905324691513983121),(1580,136902620217416),(1581,116558702747783),(1582,1121500773102297223),(1583,125909249663177),(1584,130857387729094),(1585,210015244632126),(1587,8523220015354763034774),(1588,136903694672041),(1589,136903627710648),(1590,40135395975188),(1591,589329282504243935254789111830),(1592,8449626689444714070101),(1593,64079746868077093224218708),(1594,153934379589637),(1595,1117003217700716560),(1596,130870057179807956064346120),(1597,968371786755506323),(1598,118209647976595),(1599,7969930299079226695815),(1600,108202698242201285109817351),(1601,68916741666347340694356100),(1602,23623114831),(1603,153937332281349),(1604,193522570109019),(1605,170428463505427),(1606,124826276812127629019258942),(1607,9408956492909435797708),(1608,103374594950228149008785430),(1609,262470492295739760873408970758),(1610,8523413684433464918150),(1611,6653432566578965862614287772098630),(1612,108202698242201285109932073),(1613,8117540287063797440669),(1614,8117540287063797440645),(1615,1823994134915096582),(1616,62870636594536924620849285),(1617,999917878962176023),(1618,12581134361969151213609),(1619,1396172513025081391),(1620,62871559003799854209179781),(1621,119860794826885),(1623,3113067),(1624,8117535783463566090397),(1625,940872514931344502617597902914),(1626,3113019),(1627,74961075566961964667256977),(1628,136353871487108),(1629,1720444884831576111),(1630,421967749342159459622661963987299036446724),(1631,18791702536),(1632,972895731106496695),(1633,1040453574143418569),(1634,999917329072070806),(1635,69827176415294),(1636,1477236208014221353),(1637,481942341511716905),(1639,1035942826683719814),(1640,25502195757),(1641,1765480330611507246),(1642,13208337187768711176199),(1643,13208364209366677250121),(1644,7674638256168252850309),(1645,153937332477957),(1646,102769025321361848742297620),(1647,21475205137),(1648,115461603292201560801288286),(1649,1396220891536703526),(1650,13134568226422474448964),(1651,968378385771675814),(1652,210015244607582),(1653,63473212927221098099327446318045315116),(1654,1148544913740849353),(1655,13208337187768912502791),(1656,990910129817288852),(1657,12101532530700077023273),(1658,1116978478018371666),(1659,208915397386285),(1660,21475876923),(1661,8188166206),(1662,108312969494662),(1663,1010197459362780702218998349890),(1664,153936527171604),(1665,127007486189734),(1666,837764099563708551),(1667,25501769773),(1668,1148555359436914878),(1669,10920940921525859852293),(1670,1040449725718405270),(1671,188567720722440),(1672,10367538570177045381128),(1674,140203236311206),(1675,14094897809208564785231),(1676,24483625863555102978187268),(1677,1148538315999994054),(1678,9408839381174900383916),(1679,67707889651730002742575252),(1680,45199187730642313031055823870435065860),(1681,37887298265750795507885342006801834129),(1682,7932996257091530309764),(1683,932341890627543180),(1684,127008023109777),(1685,7674750846158937096327),(1686,1711554781082427469),(1687,269902968788186869195566759980),(1688,186923755413509),(1689,194068701585430),(1690,53332622360584),(1691,69825498636343),(1692,1819512527466668073),(1693,127008761110703),(1694,981902380337037398),(1695,29059178555),(1696,186923084324932),(1697,2302014),(1698,1040457422299537541),(1699,9187550532427432124542),(1700,140204444541154),(1701,238049972002821),(1702,1747456585514975276),(1703,1031448572972146821),(1704,31435650307130815865298952),(1705,12101532542244949114885),(1709,10330568534580795875348),(1710,1585320401457192977),(1711,8523368657784785150088),(1712,136354073288905),(1713,16711139424),(1714,208915397386317),(1715,69825498693694),(1716,886468435123296013549608493126),(1717,4160913416),(1718,564567156877952006079993413780),(1719,564566552341255224669725327508),(1720,122408425186410819356295234),(1721,127006881996969),(1722,75264155635147806638129303),(1723,210015244501039),(1724,1031441426817818788),(1725,119688342092277903713206338),(1727,1008906380612657206),(1728,1035950524204638342),(1729,571996610465441662634537926822),(1730,125907840303268),(1731,1720444884026662999),(1732,572013784035156023),(1733,188022797295635),(1734,436900846740586518),(1735,3137663),(1736,6510329939),(1737,569517707998579934010404946054),(1739,53332622893078),(1741,62870636653085369849487496),(1742,125909249466541),(1743,1121527164602957921),(1744,129757876101284),(1745,129757876101316),(1746,972895731307823254),(1748,7859128219301800099880),(1749,1040457421293019271),(1750,1531279404348022813),(1751,69520245219352135872135336),(1752,1121527164602982497),(1753,29139474219016),(1754,9187518998432739565764),(1755,1031445275377049801),(1756,127006882013350),(1757,8449622216635707965641),(1758,1035925232349929606),(1759,1076487319165960318),(1760,8449437547608159789189),(1761,7969961830873688367239),(1762,1531279404348022804),(1763,53332421566486),(1764,25503989805),(1765,1531276106215890964),(1766,1540278906820018231),(1767,1126026915805282482),(1768,169328482099220),(1769,391842307055452179),(1770,990910679573217413),(1771,8449581673792559939720),(1772,229253879316548),(1773,29058318356),(1774,1261055728110968861),(1775,16710893635),(1776,12655038445049581330454),(1777,8523427187535832825991),(1778,8117540287063193264261),(1779,127008761307337),(1780,1148544913740783817),(1781,8301967182757513920662),(1782,1387155418165714973),(1783,8449626707038980866180),(1784,8449599694789078581381),(1785,8449581680390569533588),(1786,8523409190731657060485),(1787,8523368657784315347080),(1788,13134550210372281212969),(1790,972895731106570390),(1791,1121518367436087446),(1792,1400686560898859058),(1793,972894631594926228),(1795,34088551858198),(1796,210015244501047),(1797,13245217148622695071785),(1798,8302007727800557535380),(1799,999917878962176135),(1800,999917878962151559),(1801,1121518367436087431),(1802,75264155698215245596508328),(1803,1040453574143393927),(1804,69219342056134121580953732),(1805,71637304344289428509073540),(1806,8523373153686220300457),(1807,153936527015953),(1808,8191322758109539254407),(1809,972891332455989384),(1810,123709488177287),(1811,990910679572709523),(1812,127008962543780),(1813,1071983719337238694),(1814,1396185707164614678),(1815,7563957791726800871560),(1816,8449581680390435315910),(1817,75264118773201901591314632),(1818,999919528296767638),(1819,8449559153044570308740),(1820,9371981930072179581093),(1821,125907236135081),(1822,131407009300676),(1823,8523224525002509721750),(1824,64381941429492603098791988),(1825,131407009300644),(1826,262474118076966323544475885574),(1827,98967322140813),(1828,125909249400996),(1829,1148518522240155798),(1830,12080627764),(1831,1031424932129874068),(1832,8449626718586067517589),(1833,65289853509024612403519621),(1834,9408654726442077364369),(1835,6789217066326523355284),(1837,72241804197143180798927044),(1838,69826236915806),(1839,8707894651362471149736),(1840,8707903660211597377704),(1841,13134568225872583925796),(1842,9187437916045448609949),(1843,32040113279987428408877073),(1844,127001042673703),(1845,779215655408902277),(1846,229251731570733),(1847,12685050031),(1848,9150490364358582894632),(1849,193520556646417),(1850,3854113441943198152676959230550089),(1851,69827176439895),(1852,4160929812),(1854,18858287124),(1855,8449599694789079015572),(1857,1396163716931960851),(1858,6004316231099598000573751083728900),(1859,1148555359436914863),(1860,999917878961578119),(1861,2576128491667288936085707345477676),(1862,1022438075987951764),(1863,17614096561584327188257083268694155310),(1864,75264413961639477590433975),(1865,8412679160296561352741),(1866,76775497444672370961154222),(1867,3137598),(1868,130855843766437),(1869,136904633729126),(1870,436899197473169428),(1871,1008926177124515936),(1872,69826371133527),(1873,262470492037476332790507159556),(1874,1819630178432114729),(1875,99135754568063921825587268),(1876,1022632168259496368033604354070),(1877,1072180899670766655730818007062),(1878,999917878961954963),(1879,11363649242107862130708),(1880,828759099802173573),(1881,116558701961237),(1883,1040455773166313607),(1884,119687567288493311217205314),(1885,8523413677836462293154),(1887,67102135271651103980306574),(1888,959367338091946117),(1889,8117526774614708363397),(1890,1022421581635739802),(1891,954875284611965065),(1892,130857387704455),(1893,1585320401457242129),(1894,7748456756011550802067),(1895,1012738319093439253098075930628),(1896,1531279404348096589),(1897,4665484110048257434146167671890056),(1898,153937466695687),(1899,2150158270771006118239079124811820),(1900,972888033585406088),(1901,1720444884832075831),(1902,1387164214124421140),(1903,1040432131183337622),(1904,762603104460553606615871422470),(1905,262470492369558262365773406226),(1906,1040455772025577607),(1907,402911604467305548626650698080924291088388),(1908,140203236565190),(1909,1279056932749156364),(1910,25502253107),(1911,1040432131384615062),(1912,1639370194458026028),(1913,1711567976228495404),(1914,15503483006),(1915,140203236565158),(1916,108202919607636518030991401),(1917,855785096552431751),(1918,828762948898046100),(1919,981897982156128310),(1920,1035947774888738918),(1921,1148519072331612326),(1922,136901412257846),(1923,1071983720075501775),(1924,125909249401001),(1925,3113197),(1926,75263897376242569917685929),(1927,981897982156013608),(1928,7674777890300112208007),(1929,153936526999569),(1930,1130507972356915350),(1931,59243416400319521383055493),(1932,27984830500),(1933,1008905279020638229),(1934,436900846740611092),(1935,84632482123889989019951175),(1936,13134550211474074664996),(1937,1040457421158785193),(1938,153933104422919),(1939,102266461036706),(1940,1031427681043259561),(1941,1724912745834659862),(1942,1387164214124494893),(1943,1445703312832905223),(1944,1022421581367271574),(1945,549700692219197857197966205078),(1946,1008906931979452512),(1947,1842018981268070406),(1948,1144014920800567422),(1949,136351724003460),(1950,124809201172684),(1951,69824827531284),(1952,6752310066280509227158),(1953,136349911523349),(1954,8412526037910505988148),(1955,1819630179841818668),(1956,1144000075715485717),(1959,9187487472685860585656),(1960,8449626720235536687237),(1961,101167352012950),(1962,1040457422299799716),(1963,9150544413602230616196),(1964,1441321209106374676),(1965,1031444175731146949),(1966,188022797295683),(1967,7342659926432953974919),(1968,51682885574663),(1969,1540300898059345987),(1971,1819630179841818665),(1972,138004683088070),(1973,1540282755714834454),(1974,7674566190327542120583),(1975,855784545655636115),(1976,990912329042010308),(1977,47832447229972),(1978,423386197285584916),(1979,7342659925882862485639),(1980,1261055728110870545),(1981,238047019057169),(1982,136352864796681),(1983,29139474292744),(1984,972891332456005768),(1985,3837386685926659776553),(1986,463918595274367017),(1987,810733704968315012),(1988,454892702174257160),(1989,8486511133005321936967),(1990,8781690558432586162184),(1991,980480551227337205491681534018),(1993,7674764365205163180177),(1994,175930383654953),(1995,175925551816745),(1996,8117526774615043907717),(1997,837766849014022289),(1998,169334790332452),(2000,15089828501748629823497),(2001,153935184994309),(2003,21475205161),(2005,1010191112170163810792387452994),(2006,1842008535035191302),(2008,8449568166842304348296),(2009,76774648673737808026828926),(2010,125908377215139),(2011,972891882211803271),(2012,855784546461073543),(2013,1540287703718486023),(2014,8781690634858846077128),(2015,1040435979809603719),(2016,68623504908040331697814292930874376201),(2017,1927762748977373225),(2018,32038674262801896899411984),(2019,436900847009062982),(2020,144295842370688728500380171103282193948693),(2021,2576128490155799620174094440710188),(2022,9150409315510222209156),(2023,1144014372185038888),(2025,1040455773166575782),(2026,8449568153646822473861),(2028,23690125317),(2029,1013431976379195575),(2030,968378385838825650),(2031,968375087236792383),(2032,1531393203801333780),(2033,107598382910852910686052425),(2034,8707894651362471116941),(2035,1062975420436652196),(2036,1148544913740849359),(2037,7932987261437885997188),(2039,1783634381123698734),(2040,7416370328337436999816),(2041,122105418738546643587923990),(2042,140203236565127),(2043,972894631259168916),(2044,8449568153646822228101),(2045,851274898043265171),(2046,121508719853723),(2047,102769025321353052179496980),(2048,2150158271677774314972788484874287),(2049,67103352950414751847989380),(2050,9187519004474616848471),(2051,31435650401709160040374280),(2052,136903694672053),(2053,136903425523796),(2054,1261109063015899144),(2055,860288146021359778),(2056,57732997112669319889961093),(2057,3800421132487480287254),(2058,12544240880419003080745),(2059,15503769763),(2060,127007083225174),(2061,9408843898519966613556),(2062,130307631890598),(2063,127007955943587),(2064,139654822748346),(2065,34088551882774),(2066,1824004582758588422),(2068,8302025743299115630788),(2069,56825896815999337094086801),(2070,1126024165750923445),(2071,9187469457737461080260),(2072,14499438108649581494276),(2073,2629740),(2074,454911394677334035)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2752651 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x31821f2c29d0641 0xf2a248c5f31a8e 0x9fa5afc03901ee 0x35c43b74b839d72) (w 0x11f42d24bab9f2a 0x10740064bb988e6 0x125c45747b38f66 0x178225bc581096e)) (q (w 0xfd47064bfd9a66 0x318681983bc982f 0x2db2632c07f18a9 0x288c4084cad8d46) (w 0x134c5f38f129023 0x5440a59002999b 0x1c0994d1390e2 0x351e0a988f29a67))) (q (q (w 0x2e663c988191731 0x18aa6aac15306c9 0x355e2f886431c16 0x11325b8cb711b59) (w 0x169c57d4d59881e 0x36562178dc29afb 0x36664268eab1081 0x2152081c1030701)) (q (w 0x2e6637088591732 0x27b2323c5af0c8d 0x1aca6d3cd5b17e6 0x3cc07b85510b12) (w 0x27c07e86b29bf7 0x37ec29885330b0a 0x368a04fc5f30a02 0x38167ad8dfb8cc6)))) (q (q (q (w 0x330c21184b708bd 0x26a64d485e2896f 0x2dda705c1530aad 0x10ca706c07500da) (w 0x213272ccee91fea 0x23fa6edc6d31bb6 0x14042a74e7b8bd2 0x1a643694e818aba)) (q (w 0x1bc454d890a9d57 0x13242f187fd139a 0x351a73dc9091cf6 0x17444574eb588fe) (w 0x3e044574ebd8b96 0x38d27a5c8a50f66 0xf4c2894f4d82a6 0xb2e16586e29ecb))) (q (q (w 0x176a371c1bf14a9 0x29562d885db8996 0x144a650c0891941 0x154a7c0c11914b2) (w 0x5341ab4f91885e 0x10847d84f9f8622 0x28dc3e44fa5810e 0x28de2d7866f1346)) (q (w 0x380c297859f0265 0x3c2aa8ebd07d2 0x14042ad8425000e 0x2b9a7d4c8f902a2) (w 0x154c2a884050b4e 0x18ac32e83b29f5f 0x29ec6728a21196a 0x1ff43fd89bb139a))))) (q (q (q (q (w 0x177a1d9c5f10c7e 0x380a7d8c8ff0b4e 0x235c75e807f197e 0x27bc70488f318d2) (w 0x3ec440387fb0e76 0x169c37a850111f2 0xd6c5578ba8997f 0x3dc39a839318d2)) (q (w 0x27c40998b4711e6 0x11a42a6859f005e 0xfa4271845f0a5e 0x162c35d85011c06) (w 0x39022a6ccbf0b4e 0x153475e49f1825a 0x21841d98e728a9b 0x16ac0a9893b11e6))) (q (q (w 0x168c01980370efe 0x22bc3d984a711f2 0x23fc452890511ea 0x380c20289010dea) (w 0x1404298853307a2 0xfc407e88328767 0x11f42c28e330d66 0x140429985310766)) (q (w 0x384c740858b1206 0x38ca1d9c54d1bfe 0xbc73d8bb908d2 0x27c47c38dd50076) (w 0x15347098dff0766 0x38d21d9c6f50a02 0xbc2d28f870b02 0x39ec3f584690942)))) (q (q (q (w 0x36dc1f78fa913e2 0x153637a84391842 0x384c6ff80f30795 0x31a446b47eb9d02) (w 0x594519807f11e6 0x201c3fd873b13de 0x2ee2519c6bb0bbe 0x169c7098e3313e2)) (q (w 0x1bd447f81071466 0x15361d9854d11f2 0x3a047098d251bfd 0x14cc1fd8ebd114a) (w 0xecc280854d1c06 0x1fac1fa8ebc8a9b 0x15346ea8b810a5e 0xece28088a50766))) (q (q (w 0x153628081511f21 0x3e1c6868a3311f1 0x14046ea854d13e2 0x41c1d986f511fe) (w 0x12dc47c49f18b4e 0x169c4f8852d1466 0x41c1d986f511fe 0x12de75a8dfe8767)) (q (w 0x3af425b43b38766 0xece28083b31c06 0x144225bc1c30bd9 0x3c69945118b2e) (w 0xece1d989088bdb 0x319a4f8c597164d 0x31ea519c2331cd6 0x15744844b2782ee)))))) (q (q (q (q (q (w 0x2f407243b38766 0x2ea61fd8cf081cb 0x15746ea87eb1701 0x292459d4c7b8a02) (w 0x24241d98b1e9493 0x47c5638b3c997f 0x1ff450f88070a8e 0x15262a486ee958f)) (q (w 0x2cf64dd89cd1775 0x2eee1f88feb1a19 0x127e01b849f07f9 0x9bc31d84531c51) (w 0x40c2692c5f304d6 0x12a46b44d33822e 0x233e2d788ce8953 0xb3e1ba82ab059d))) (q (q (w 0x8cc1ae88b516d5 0x1394695435d83f2 0xb1e30e82c689cb 0xf7427d8cef146d) (w 0x288430389a30a8a 0x21544dd8add1032 0x102c2f885af10a6 0x2f8a45ac63f052e)) (q (w 0x13427d8a3707ba 0x268c66b85451442 0x102c45a863f18a2 0x2b7442989bb0b5e) (w 0x17c442a881915c2 0x21560a98e3e9033 0x151429f869f0449 0xc52112ca7b138a)))) (q (q (q (w 0x129218ac4330976 0x3b92054c3f70152 0x142c55048b5884e 0xccc1a687089543) (w 0xb641ad4be38612 0x10ca628c239118a 0x12f466bc01718be 0x142400785f30c76)) (q (w 0xd2c1994cef8a16 0x5a1a5c30906ea 0x12741fe8d2b9bce 0x26bc19586170c2a) (w 0x1aa400485f30b1a 0x142c07f85090a0a 0xd2c677863881ff 0x3e62f980f901fe))) (q (q (w 0xd6c25e814d19ad 0x1b2c007863b0c72 0xc2407c86b306fe 0x127469540ff8be6) (w 0xcb40e686170c2a 0x2f8c09480f3135e 0xde4365837f01fe 0x17cc07c86b30702)) (q (w 0x367414c40f98612 0x3e400a85f30472 0xa641968e4881ff 0xc240798c5106ae) (w 0x17cc07f80f9002a 0x185415b83368697 0xd2c62283798402 0x17cc00a80f901fe))))) (q (q (q (q (w 0x143462440f98612 0x199423e83370532 0x353c30a8433039a 0x8ec1e58007040a) (w 0x18e431b88c503aa 0x3fe07c83090be6 0xec0e688b50791 0x17cc10083790c2e)) (q (w 0x38f20e6c0f90612 0x1acc286847707fa 0x18ec030835b06fe 0xc242f988b50476) (w 0x38f21a5c0ff01f2 0x3e42f9834b0792 0xd2e0e6829901fe 0x17cc1a582051c85))) (q (q (w 0x353c219434b81fe 0x314431d80610796 0x17cc1a582390d0a 0xd2e07f80f90612) (w 0x3fc1a581d31c85 0x3ed480f40ff8be6 0x3d6c5a280128697 0xd6c1bf86b30a06)) (q (w 0xc2431a843300c2 0x17cc69d8d9d0532 0xde633c80ff0696 0xdfe30b8c130791) (w 0x8ec1bf8cfd1c79 0x3e42f983790c76 0xdfa1bcc0ff0696 0x18dc11d83cb040a)))) (q (q (q (w 0xd2c07c85f30c72 0xfbc71e450b81fe 0x17cc07f850b06f2 0x184c345863681ff) (w 0xdfc1028cfd0796 0x16da1bcc5f301f2 0x17cc1bc81d5203a 0xdfe2178ee486f3)) (q (w 0xf241fc86790019 0x73414c8ac31c7a 0x18ec31b90170472 0xdfc1bc80f90612) (w 0x3aea285c5f301fe 0x185c1fc800d1586 0xc240e683cb040a 0x17cc1bf837901f2))) (q (q (w 0x3e607f850b0852 0x2c0e981d91c31 0xde4285842301f2 0x3e62f980ff06fe) (w 0xe8a01fc12b007d 0x80433440ff85c2 0x7660aa8c36839b 0x47e1a7811f1739)) (q (w 0x17b21a7cf5b0c25 0x1ac47fb852f0b3e 0x14bc2cb85ec86f3 0x38a2285c5030a66) (w 0x17cc7ad834f1c36 0xd6418483688a1b 0xc3c52f458d86b6 0x367c35685328b6f))))))) (q (q (q (q (q (q (w 0x13bc3468091005e 0x19a62b4845f08ca 0x1a161e583c908c9 0x1b64160848b148d) (w 0x372465a83bd076e 0x2d16089816494bf 0x2f8e63a8ed516ed 0x242c7618fb30a69)) (q (w 0x3e0428d4c4592d6 0xed415086d09893 0x1a96352851698a3 0x335e2c985991089) (w 0x13d40a088030689 0x33be0b781b89007 0x3f6a249c2a70925 0x74c5af4d2b8b8a))) (q (q (w 0x171e0e185c696bf 0x28b26b4c1311ff1 0x15a47184a2d8aca 0x144628185109b6f) (w 0x9f20e7c5d5039d 0x4b4599427d8ad2 0x68621481a09667 0x25a5dec6431779)) (q (w 0x6fc61c409785fa 0x127624e8e949873 0x83a415c4071055 0x2c519420f8c86) (w 0xb5e17482d69467 0x40026e9c10b1ba5 0x45454e42818502 0x252609e8948953b)))) (q (q (q (w 0x3a3a704c07f1f81 0x32bc7f742818502 0x14ee1e2853a9c33 0x28fa52fccaf14bd) (w 0xabc0cf4e1b824e 0x31ba157ce470dce 0x37ea637c14105fa 0xf2c7744e3187d6)) (q (w 0x2f7400b8013001a 0x5ce18881729c7b 0x1a9c5a782cd0c71 0x3c8c0fd8c249c7f) (w 0x16cc1654c258be6 0xb2e360882d08e2 0x31aa360c2871879 0x1af43694c3d86c6))) (q (q (w 0x58c09e8f369c83 0x11c47068e4382ca 0x21fa724c5b11af6 0x1d403687071e6e) (w 0x199c2524e439c86 0x5046c640b5816a 0x39ee14e86049cd7 0x3b6a272c0ad09c9)) (q (w 0x389a747c39b1d2e 0x40947524e27824e 0x1cec3d28ed513be 0x1cc08c81609d2b) (w 0x205627888149d2f 0x29c475acf090531 0xc3c75a4a719e62 0xc3c5384eb58d5e))))) (q (q (q (q (w 0xf9c2264a7186aa 0x38346ac43e7889e 0x13e422487c914b2 0x324c226444989ee) (w 0x356603c8282889f 0x29847578117012d 0x1e3c40d87610f16 0x2f645de40978686)) (q (w 0x1a845ea478f89ea 0x79480a8a690fc2 0x1ea41f34a698236 0x2f561af8efc8f53) (w 0x2f6628185931b75 0x2c526ddc68b0ddd 0x360a58ac7930f4a 0x233a22cc23308b2))) (q (q (w 0x360e398873b100e 0x2c0a757c0ab1fe1 0x352c3f04ebb8912 0x26245df4d4b9476) (w 0x50a75ec3331313 0x1a4422f4143994e 0x3e063458da09dcb 0x58c608810d008d)) (q (w 0x50427a8e9702be 0x10540a28c0a9d2f 0x155c70586fc9817 0x11827d4c5070b96) (w 0x31f44554cab9956 0xc34284870902ea 0x13dc27c8c9282eb 0xd5a384c51b0a2a)))) (q (q (q (w 0x110453548ab8612 0x25b437a89769927 0x17dc53488fd0032 0x35c15180a29f63) (w 0x126026804904ae 0x3b52051c07f16f9 0x3cdc51d806b00a6 0x352c60440538232)) (q (w 0xb1416480530a2a 0x1da45238d390776 0x16a42d684f508e2 0x177c2d78e4c80a7) (w 0xb1650f87fd0547 0x1ff45bf86bb1c99 0xb1428984890bc6 0xb1647d88fd09ea))) (q (q (w 0x1dbc164cf951c99 0x1cec6e48ed5204a 0x145447a89050f4a 0x23f447d8cb509ea) (w 0x2df440382a296fb 0x30b42ef42a391fa 0x1cec5118ed516fb 0x464151884d1096)) (q (w 0x23d44828515021a 0xb1447d88fd09ea 0x11c479b815e8547 0x14c2d685a90a7a) (w 0x372476a85df196a 0x1e9439d87fd1096 0xa8c3f08a1f14f2 0x23d448288fb058a)))))) (q (q (q (q (q (w 0x3e840b2405391fa 0x33e458f42a382be 0x242465a884d0f4a 0xb9432e8c60858b) (w 0x17fc56487ce8a7b 0x58c12b825d0092 0x45479b806b042a 0x177c2f184ab19ba)) (q (w 0x11543948a231a62 0x287c4e689b715de 0x1e743cf87a10f46 0x1c943b882e10592) (w 0xb1429e88f5120a 0x97c03c846c8093 0x3bc430085fd1316 0x34b42388ac91a82))) (q (q (w 0x1f542ef85e30956 0x1e744e68a1f104a 0x1e8c511879f15de 0xb2665f88fa842b) (w 0x2ffa236c5af1aed 0x109c63f46018d72 0x14e28780528e4b 0x381a32ac65b0ca9)) (q (w 0x50479747718606 0x27244e28c9098ff 0x352e1fb85369923 0x36ba6bbc88318d9) (w 0xbd47cd4c419882 0x39366aa85509b5f 0x1cca778d0250edd 0x3e6e7218f2f9642)))) (q (q (q (w 0x2d8e5b18c6911e5 0x1fae28087eb0b45 0x169c37a8afb11fd 0x3e862e9890b0d76) (w 0x2b6a7d9c10d042d 0x3d2a56dcb630676 0x3ab441983ed1e9a 0x10947d08adb11e6)) (q (w 0xfb47a5442588a6 0x141c1b28feb0066 0x10942a785550d6e 0xfb67d08b63114a) (w 0x10962718a8f03d9 0x2d8c30b86ad1c99 0x355471a4a8f9f42 0x109454780311e96))) (q (q (w 0xd94756885b1066 0x2d8c1f68fa118d6 0x201c09b8f7a884b 0x1ecc2f188611c6a) (w 0x119426484e309de 0x3e8446b88a508d2 0x1bd447f8b6307da 0x216e5d58b1e87db)) (q (w 0x26dc3d188070bbe 0x58c39987390e76 0xb2429e88f5120a 0x1dfa547c6f511fe) (w 0x218417482151756 0x1bc404584871216 0x38d428483cd0f66 0x2a3c09b85510aaa))))) (q (q (q (q (w 0x14f41f680671d12 0xb1421289010092 0x23d448288a50592 0x2d8c21c8fa111ae) (w 0x2db2024c6f511fe 0x15542798405194a 0x12842d042158aa2 0x141c30b8613055e)) (q (w 0x3cbc0b142c58d5a 0x24045ca8215026e 0x3e8465f88fb00fe 0x2d8c46b804911f2) (w 0x32d46e4885a842b 0x1ff442585df1016 0x1f8450f8a790f4a 0x1bd447f88f5120a))) (q (q (w 0x2d8c46b804911f2 0x40432189028593 0xe94269835b15ca 0x185c0df820310c2) (w 0x220c1e88e37058a 0xb2428a8513020e 0x1ac427986ad080a 0xd946aa85510aaa)) (q (w 0x32fc47d82150d6e 0x3e8402488f900fe 0x23fc4528b6311ae 0x2b3c58f40498dea) (w 0x4ec5f18eb8842b 0x59460880051f92 0x23fc47a89051daa 0x35e2162c07f0dea)))) (q (q (q (w 0x2b0213ed02f04fa 0xb263568e370062 0x33ac5238d3f10b1 0xb945058cf687db) (w 0x1bd43c088fe884b 0x3e54539846c8b43 0x1e8c51188ce90b7 0x168447e48838f36)) (q (w 0x1e62024cb1f0092 0x291c51b81df83be 0x3eec3218ae7099e 0x233e58484fb0b5e) (w 0x242a51bc39b076d 0x23fc47e8d49200a 0x27bc6704a738dea 0x1bd447f85df0ff6))) (q (q (w 0x2b3e3fe880a951f 0x3e7c1798eb11065 0x54c1b082331112 0x390c2384adb914a) (w 0x2164429873b136e 0x23d448288f31db6 0x2d2c55e4b098d76 0x2e1c2678d7116c7)) (q (w 0x235c7a2807f0a7a 0x19b4584837f15b6 0x24142fb83d91b3e 0x16ac2d888fb11ea) (w 0x23fc024855d151e 0x9a44304b098dea 0x2d2c6bb829b0dc6 0x363c4f586e11a72)))))))) (q (q (q (q (q (q (q (w 0x23d448288a51ae2 0x1aec024855d11f6 0x235c37a88ff0b4e 0x3ea4570844a93d7) (w 0xf4c40588af0ffe 0x1bd447f8487099e 0x112e024855d11f6 0x27ac6c78edb11e5)) (q (w 0x1aec46b807f0896 0x23fc6d8866d151e 0x2c24480836b0dea 0x322c4058e488897) (w 0x215c3c9873b1446 0x23cc1cd8edb10b2 0x16ac35d88f5120a 0x112a3ffc6f511fe))) (q (q (w 0x19b43ff837f15b6 0x2a3c37a88ff1b62 0x2404024855d11f6 0x29cc47c890b1612) (w 0x101c573444b9a92 0xfb61f688578996 0x168647e85a1163d 0xe6c47981531e61)) (q (w 0x29ce3338696915f 0x1bc448588af1579 0x2a3e1c98abc915f 0x242c02486b5115e) (w 0x112e22585a10de2 0x16860a98a8f06a9 0x23ca457c9b7159d 0x16ac23885a11f36)))) (q (q (q (w 0x15b4457877f0b62 0x23d4482850f172a 0x1bd447f88f90092 0xe4c73a45a19202) (w 0x16bc40c88f31366 0x23ec1d988fd1a6e 0x23fc47a89050b42 0x112c48188f90dea)) (q (w 0xece02486b51202 0x168626584091791 0x103c79b8c931759 0x1ee453d82c69033) (w 0x180c27e828c959f 0x11346a9806d1c1a 0x24143e48acf177a 0x18fc2d085f111ea))) (q (q (w 0x120a146c6f511fe 0x3f1a241c4cf0cb6 0x1d4c1464acf8b52 0x24142d0848308e2) (w 0x2b3c31f85f111ea 0x1fea146c6f511fe 0x177c0a08ae51c12 0x17c42d6882b0996)) (q (w 0x206c16344838c7e 0x38342bb47e98fd2 0x1f2451d87e91282 0xf541ee848308e2) (w 0x23d44828acf051a 0x3122146c6f511fe 0x2e1c3fe806d143e 0x11245b644838bc6))))) (q (q (q (q (w 0x46450f8a7b0f7e 0x2bc439987310e6e 0x112631f85f11822 0x177a1d9c3b3163d) (w 0x1efc3fe8b8f114e 0x355a3f4c7dd143e 0x1fa4624840f009a 0x18fc2d08449026e)) (q (w 0x11345e28602809b 0x11c4036840f0ea6 0x2414698898b1892 0x168445785f111ea) (w 0x112637a88ff0c7e 0x76c34b86b51845 0x203c67286070cb2 0x11243eb87dd14f6))) (q (q (w 0x218402688d705ee 0x168424184c909a6 0x157447d8b95115e 0x23fc02488f5120a) (w 0x240431f85f10dea 0x1ac4225890311f2 0x2a4c672404d8766 0x23fc3c0828c8767)) (q (w 0x13447e88f70dea 0x23e4480844b1206 0x5940138bbc809b 0x1fc39887b9058a) (w 0x32341cb88ce851b 0x133c265828d138a 0x190c42d8ae7052e 0x23d448288d700fe)))) (q (q (q (w 0xa3637a88ff0b5e 0x23fc4528b1b14e1 0xb161b086bb0dea 0x7f443082f7161d) (w 0x5243c4883309a6 0x16bc1628137029e 0xa341b086f511fe 0x242c35d826111e6)) (q (w 0x23dc2b6850f0de2 0x23fc47c80490a72 0x13422589030dea 0x1274763827a84c3) (w 0x22240fb8e3b05e6 0xa361b08153117a 0x242c146847f11e5 0x1574026844b114a))) (q (q (w 0x1bc4024826111fa 0x23ec4f587fe851b 0x2af2162c0490aba 0x242c3bf82c50dba) (w 0x190c57284cf0de2 0x23e414688d700fe 0x112c48186f511fe 0x3122146c26111fa)) (q (w 0x103c267843b1722 0xa4e14986bb0812 0x212c5648dc90cc1 0x29e441284710f4a) (w 0x10ec62488190fc2 0xb16204840f099e 0x209423886611591 0x329c6a385568893)))))) (q (q (q (q (q (w 0x3d9480d86a309e6 0x40943b78449090e 0x1c2465a8dc91e6e 0x1e943c98a1f139a) (w 0xb142f188070ffa 0x242c204840f080a 0x17dc2ae88fb0526 0x23d437a88ff0092)) (q (w 0x98447e828d120a 0x23e42258903009a 0x2b5c30f8874809b 0x235c0288b1f0b5e) (w 0x280c37a88ff00a6 0x1342b188fd0872 0x852028c9050092 0x23f421c8a0309ea))) (q (q (w 0x23fc024804d0ac6 0x3a8448542158dea 0x1abc33683530dda 0xd84119885d14de) (w 0x240c10a840516ca 0x23f402988d700a2 0x13421c85631406 0x12637a88ff0092)) (q (w 0x1bba026c0ab1555 0x178a028c5570c6a 0x372450b405394be 0x7c5e14215996a) (w 0x141473f42618a8a 0x1260248908851b 0x912149c3990e05 0x1d422842c580ae)))) (q (q (q (w 0x1b2c78486528897 0x12fc02e44518be6 0x120e25a8d3c80bb 0x17cc6ce44998932) (w 0x30cc7288338896b 0x6e40c589348c6b 0xffa0c5c0c1037e 0x1bb629885350ad2)) (q (w 0x37842d789e91c0d 0xd262cb83488e07 0x2bfa3f4c6f51319 0x323a3ffc547162a) (w 0x22b402445cf8b9e 0x206e09689f69033 0x124204bc21b012d 0x1a8c60448338cee))) (q (q (w 0x21d66e8891490c3 0x210a444c5af1e39 0xbf404b48a591a6 0x17245438a50812f) (w 0x123c5fb48a78d8e 0x17262e48e34891f 0x117a456c599147d 0x321466e48bd8842)) (q (w 0x6dc26181b2919f 0x235e21185f48987 0x23ce02b805506b1 0x5347f583cb08bd) (w 0x159445648f582aa 0x8dc05f82dc915b 0xa961528320817f 0x634049814f0985))))) (q (q (q (q (w 0x30c69380e719b2 0xbc23d418d89be 0x23e62f98f0891ef 0x10bc4f78d871229) (w 0xc4c18d88050efa 0x140c5cf86b305f6 0x35140ed826308a2 0x19e44898615069e)) (q (w 0x367c3ef866d0d16 0x1bd43298923122e 0xd8c02488f90de2 0xc4e35b88a90be6) (w 0x245a329c0f10f45 0x1bc437a8923200a 0x3e4247cc5f3122a 0x143247dc42f0dfa))) (q (q (w 0x27c77f8f5b019a 0x23ec0d088a9100a 0x27e2f983130a02 0x17cc04f8ab31825) (w 0x1a2c6cf8916813f 0x18540d0c5f30dea 0x68472f450d8be6 0x17cc28682050406)) (q (w 0x367c78241a18626 0x69468942038be6 0xd94442832d0656 0x126c46c88a918ca) (w 0x18541e8849f07fa 0x684101868b0c26 0x3854488809f1226 0xc4c35b85f311f2)))) (q (q (q (w 0x6863ef8048813f 0x367c345861503f6 0x69648985f31e0a 0x373c02482fb0635) (w 0x147c0ed81fb08a2 0x184c30a834f0a8e 0x361c33c868b10b2 0x367c33688a91246)) (q (w 0x157448a85f31e0a 0x696378809f034a 0x248a101c1171199 0x2c2c28d43139066) (w 0x248c2f9900487fb 0x244a228cf050bf2 0x24542ae849b8fbe 0x114604f804908a2))) (q (q (w 0xe1c286c16f13ad 0x31945d68885020e 0x2b0c77f8dfb07a2 0x19ec6ce82990616) (w 0x2444489807f0cf2 0x27c45485630aba 0x23642f98f051b3e 0x248a04fc451034a)) (q (w 0x367c3368d4915f2 0x27c48a85f31e0a 0x27c35d8312813f 0x2edc75a8458813f) (w 0x17cc69d83610d1e 0x8ec7af8daa834b 0xdec67e83930627 0x3e402482fb0622))))))) (q (q (q (q (q (q (w 0x1c543cd445183b6 0xd541c983b70bf3 0x11446f183c90292 0x185401e80810d76) (w 0x19b434586b50c26 0x1f7c2f98d9f1a92 0xd2a228c0f90092 0x1f7c22888b70aba)) (q (w 0x1c7a1a5c0f90092 0x1fc7bf888f0b2e 0xfbc1a7894d0a06 0x18540ed895d11c6) (w 0x16262c486cc88a3 0xc442848dcf0aa2 0x11441bf8feb19fa 0xa2c3ef80810f02))) (q (q (w 0x185472f81d3007a 0xd2c634868b0c26 0x3e40248d490cf2 0x231a1a5c5f31b3e) (w 0x3c643fe445190ce 0x158c6fb47158bbe 0xd2e1a5809e8e3f 0x33f418885091b9d)) (q (w 0x31a2419c5f306fe 0xd342a941a5834a 0xfe61fc800c90cf 0x185418e86591dd9) (w 0x29e40ed85471096 0x13d428b86a50fc2 0x4141e445178236 0x319c18783810476)))) (q (q (q (w 0xc4a082cd3b0532 0xabc0ce882f0346 0x1ad47bf88910e2e 0x18547308fe503b6) (w 0xfec79a81050cca 0x22fc29585270a3e 0x23942b4894f00fe 0x159c07c80490be6)) (q (w 0x6fc3ac86e6820b 0x22443d287f310de 0xc43688f7f109a 0x19940ed8e470072) (w 0x368c7148def0cb2 0x253c35d807f020a 0x159c2b488e5130a 0x17cc6a480f90092))) (q (q (w 0x1b2c2c18dce820b 0x68e3ef895e833b 0x12408282af8dea 0x1624438410581f2) (w 0x185401e88331fd6 0x352414586650c26 0x2b0c74f43138be6 0x397c14c8663061e)) (q (w 0x34ec07c836b0626 0x41437a88bf0be6 0x161c61c838c8627 0x5e43658b2d070a) (w 0x40a1c0c30f074a 0x2b640de882f1ea2 0xe0474f84bb097e 0xd343d287f310de))))) (q (q (q (q (w 0x18e431b8fbf109a 0x198c345830f0da2 0x397c14c83a50cb2 0x239445f85f31a76) (w 0x234c7ce438181f2 0x4c2818531070b 0x389c4178dab085a 0x253c03f8f7f1122)) (q (w 0x145c4af83ef07ea 0x18541e881db007a 0x1adc1c086650c26 0xc4c4b686bb11ca) (w 0x1242f98d49130a 0xf608286f501f2 0x257c17d85230d65 0xf440ed85170636))) (q (q (w 0x199401586130c2a 0x2a6c42685470516 0x6fc0c64105930a 0x67474f85a5083e) (w 0x1a2c349830f0c6e 0x397c14c83a50cc6 0x1e943f9886f020a 0x25b401e8a9b109a)) (q (w 0x22fc47289850626 0x17cc6a48d3b0dea 0xd2c04f80f90092 0xf40d28936807b) (w 0x152c228403d813e 0xd4c1ac86af10ba 0x27e634823306c2 0x30da082c1db16d5)))) (q (q (q (w 0x636184835f029e 0x3b544058aa916f9 0x69635d8aa6833b 0x29e43c1880f1435) (w 0x1ff40ce428b8f0a 0x374c03f8c030e66 0x300c3ce419d83ca 0x383441587c88627)) (q (w 0x298a1a5c10b02b2 0x3ebc09b8bfd15c6 0x4042a9438180fe 0x12ee00c804888a3) (w 0x21cc27785f5105d 0x29843ce87f310de 0x108c2b18bd70642 0x794534811b129e))) (q (q (w 0x6a401780928a2f 0x3a7c6b780af09d6 0x34a46338dff1f22 0xb7c108815316ce) (w 0x1fcc49e825b10de 0x1fc601879d0eba 0x79445f84390c8a 0x257c2ae8501048e)) (q (w 0x245c01e897b0a2e 0x3a443468db48353 0x257c0d4894f1776 0x25ec48b88bf0a2e) (w 0x3c643ce41a9807a 0x21bc17484eb877a 0x147e4a784ef0a2f 0x152e08988d31db9)))))) (q (q (q (q (q (w 0x1c9441783f1166d 0x152c44887170a2e 0x68c2b486f1130a 0x79448b894f0a3e) (w 0x1fca28bc03d12f6 0x1f412f87610f42 0x25ec32281e505d2 0x12c432a82ca8a3f)) (q (w 0x1bc4c2810f0d76 0x1eec3f288530de2 0x13d41ec86a51072 0x7944bf89310c3a) (w 0x34cc532410f8c8a 0x18ec3aa82ff0bde 0x1bc20282291c8a 0x84415f861d171e))) (q (q (w 0x19140f2807f04b6 0x266c09d8ee68597 0x3a3431d416182c2 0x29469384330e3a) (w 0x42c7738041105e 0xf441ee8161020e 0x8440df87170596 0x24f412d81e105be)) (q (w 0x1874399875d0f76 0x7944bf8931122e 0x1fc4b686450872 0x147c43781e51e32) (w 0x25b44bd810f12be 0x224428b803d0352 0x79428b807f1efe 0x26e2087c03d12f6)))) (q (q (q (w 0x21bc51a81531466 0x3c6c4b387331e26 0x253a0b0c317117e 0x3e7c4af816118d6) (w 0x5861b0823315d6 0x24c478d85191649 0x13d435d831712fe 0x301462b895f10de)) (q (w 0x1bc44c28233129e 0x1dec09b896d06c2 0x245c01e897b02c2 0x6a608788e5117e) (w 0x10e404f90111e69 0x22fc0b0877b0352 0xd84119803d12f6 0x43e48b810f11ca))) (q (q (w 0x8cc31c868f08b1 0xd7479a8eee82c3 0xb2e79a89168353 0x1cca219c1071bb5) (w 0x145e0af84598f2a 0x1fc19e4519826e 0x257c602894f0c8a 0x84409b8519022a)) (q (w 0x261444889d906a6 0xd7c0d488e50de2 0x26245b581db0612 0x4dc1658bcf0866) (w 0xf44bd8309117e 0xd7c37889850d76 0x6a648b810f0092 0x6a41af8a8f135d))))) (q (q (q (q (w 0x43c02486f1130a 0x52c402410f922e 0x43e37a810e8353 0x1240f2828b0635) (w 0x191435184f50032 0x43c35d8b931232 0xf448c891307b2 0xb9459c42cb96aa)) (q (w 0x12c43438b2f0422 0x300c3ae87e510a6 0x18745aa86bb0b5e 0xf448c8645021e) (w 0x10ce1b28aea867b 0x91c18b833d122a 0x260425d42cb8596 0xb2e01e810f0596))) (q (q (w 0x16bc42d89d507d9 0x1fc5aa84250c8a 0x243408784bb09f6 0x1a6c01e8919123a) (w 0x6945aa433d8596 0x24640f282cb0d46 0x24520d2c33d007a 0x244c57582cb8f02)) (q (w 0x3284402433d8fbe 0x31f402082f7037e 0x2d842648a5910c6 0x2db46988e7314aa) (w 0xf64457851b0bc6 0x1c6448a8aeb1226 0x211c4258a291446 0x2d5419e8049123a)))) (q (q (q (w 0xcf454d8b54867b 0xf448c81a511b2 0x2604087433d821e 0x22a46be8d1287db) (w 0xbdc044827489f7 0x134c74088630202 0x2acc57d8afd0b4e 0x1bc449186bb09f6)) (q (w 0x244c1f689150aba 0xcf41b180490fbe 0x69608781a511b2 0xcf626d84e31dfd) (w 0x20120d4c0550351 0x154c35685091562 0xcf46af88d70352 0x24542b184230b96))) (q (q (w 0x357a0d4c1a51222 0x1bf47e9833d04d6 0x153c35b86ad0a0e 0x158c21181a90aaa) (w 0x26040d28911122a 0x202c6b841a5821e 0x3d9c19ec5df0353 0x43c080886687db)) (q (w 0xfb41d144fb834a 0x201c47682bf076e 0x1cec53087610f46 0x1e6439987370e72) (w 0x3b9a15fc64500fe 0x1fc3228a57092a 0x1d7453088ec892b 0xef424a82c10746))))))))) (q (q (q (q (q (q (q (q (w 0x1e641898aa9076e 0x1c746ea4313857e 0x43c2ec8f0c8a33 0x3ac41e5451f834a) (w 0x367c42e837f0d1e 0x6941b08f9f021e 0x1ab46f3871c8a97 0x238a2a7c81b1bca)) (q (w 0x25bc28f894d1f62 0x12ea28fc50f007a 0x28a465645838fbe 0x1b4c14588470636) (w 0xa2e322804903ca 0x1a7c08381050c0d 0x28a44068b6d1b8a 0x191414586d3108e))) (q (q (w 0x2faa082c3d9034a 0x2af41c9828b82a6 0x6940828b170b0f 0xf3c0b041058d76) (w 0xc241ae8c6903b2 0x6941b082331f3e 0x2154357854a82c3 0x152e0b081a083b3)) (q (w 0x152c082858311cd 0x41601e810f0a3e 0x152c082858311bd 0x416087803d0a3e) (w 0x54c5b383851add 0x12446f8a8b03ca 0x15741af836109f6 0x25344a5850115d6)))) (q (q (q (w 0x4140d2803d12a2 0x1eec6648494870b 0x13ee0f287330eba 0x1d8451187a107d9) (w 0x37e415f84950ec6 0x42c08b84fb1376 0x1fc32281e51b66 0x54c6be855087db)) (q (w 0x258424ac55d0a02 0x187400c804907da 0x1aec46581a5007a 0x238228fc10f020a) (w 0x694087851f092a 0x12561c281050d76 0x25bc47183ed0975 0x43c01e861d092a))) (q (q (w 0x26e21c2c3851196 0x5240a7809f2022 0x8cc1b088bb0ef6 0x22dc0ec43ed834a) (w 0xd8411983ed15d6 0x4161c28105034a 0x4140ecc781021d 0x1fdc1ae88e2820b)) (q (w 0x25740a4814f0b06 0x43c01e8afb0b5e 0x6941af8c050d76 0x160c4ae4385820a) (w 0x1dec57d85af0e16 0x43c01e83851ea6 0xd7c60286bb0de2 0x31ca1c2c105034a))))) (q (q (q (q (w 0xe121f6c88d0256 0x4140d2835f18d6 0x12563b683b6870b 0x1f7c35d8e7712b9) (w 0x1ab42d38ce08a3f 0x54c4f7857d0aaa 0x43c35d86d31082 0x4142118563034a)) (q (w 0xe14024810f0a3e 0x40645dd86688a3f 0x43c29c84231b2a 0x69460283610ad2) (w 0x19b42fc87f28a97 0x109c439863d10da 0x22d43578fbf0726 0x1c5c2a787f70476))) (q (q (w 0x3a4c35d88a5111e 0xe14024803d11c6 0x69460283610ad2 0x764082851f0a96) (w 0x76647a857c820b 0x1ab41c2cab10fe9 0x152c2be8bd71906 0x414307803d0846)) (q (w 0x23c228fc6f1034a 0x1f7c2c1804902c2 0x1bc4082810f007a 0x7946d941618a72) (w 0x124083854b80fe 0x31a41af85a311e2 0x5844b58aeb0a02 0x263c0d2851f12b6)))) (q (q (q (w 0x5863788105007a 0xe4c09b81011edd 0xedc0af84670fea 0x1e7439984ef0e4a) (w 0x19c03c8c0310f6 0x6744ad81e51b66 0x1244ce8c6911e2 0x25e40d286b706be)) (q (w 0x263c087894702c2 0x40608286f1007a 0x8ec1a68ecd0fe9 0x380c2cb8bdd1a06) (w 0x4140d286b70a62 0x22d43fa423b8de2 0x227411d86ad0a0a 0x256c08081070226))) (q (q (w 0x23c41af8049033a 0x263c0d28c690d6e 0x43c4ce8947007a 0x1bc4082816112f2) (w 0x1e7442682148203 0x7944218c030a8e 0x300c07684fa82c3 0x1fc15f81631b66)) (q (w 0x58444e854f12b6 0x31a400d88f103ca 0x18743ef896b0202 0x251c01e898f021e) (w 0x6948048049133a 0x267a076c6f1020a 0x212c1dd8cdb196a 0x4ec09f87a50e76)))))) (q (q (q (q (q (w 0x27b460487e114f2 0x26bc77e8393020e 0x4063ef804909ea 0x30240838ebd1e91) (w 0x1241848101026e 0x6943ef858309ea 0xf44ce89471dea 0x41408780ed0d6a)) (q (w 0x148462241018de2 0x2dac0c6852b0a52 0x25ac04081a5062e 0x3b437881050202) (w 0x79481a831282c3 0x1fc32281610092 0x15a42ae895b12f2 0x251c30e810112d6))) (q (q (w 0x3b401e898f133a 0xf608786f1020a 0x15a4139900f013d 0x1ad477a896b0102) (w 0xf4478823301da 0x27e0d286f1020a 0x124184835d0f81 0x23c4119809f0fbe)) (q (w 0x41407686b5007a 0x395a01ec1a50de2 0x302444e81071c3a 0xf40a084f5153a) (w 0x1241b187df0092 0x17642b6409f8fbe 0x293c4bc809f0a1e 0x3b64ff81a0813f)))) (q (q (q (w 0x3e3c21f409f813e 0x2ddc37a89851b2e 0x2dc08c810d081a 0x263c487864510ca) (w 0x13d44ce833b121a 0x2de4ad807f0282 0x185408189d71655 0x1a2c14c8bbf0c26)) (q (w 0x3d242f98d9d0cf6 0x124428788d5020e 0x25e404f88f1016e 0x23c44ad8da7007a) (w 0x2de01e8979013e 0x119a080c7790921 0x41602b81038d1a 0xf419d8b9f192a))) (q (q (w 0x37643f2410f8be6 0xf4408784050a86 0x27c27a84910202 0x2dc01e89790282) (w 0xcec4868e948203 0xf4087c7ed133a 0x58604f88f112f2 0x325431d81050c6d)) (q (w 0xcec0b08dcd080a 0x25e404f84f5007a 0x3a5c1e88b0c820b 0x1bd4346898508be) (w 0x23c427a803d0c3a 0x3bb20b0c979013e 0x1da469c825d0bfa 0x1d8402389330a26))))) (q (q (q (q (w 0x27344db89c91062 0x1cdc08c810d143e 0x16a460487330e62 0x84437a89851d2e) (w 0x150425781610c7a 0x267419d890d0c3a 0x50404f88f109ea 0x101421c803d12f2)) (q (w 0x27c478803d021e 0x4142f7898f12f2 0x150a05bc0b70202 0x50405b8101821e) (w 0x23c44bc84f5007a 0x36fc24840b7813e 0x4161e8890f1bf6 0x27c47884f50201))) (q (q (w 0x40601e89790282 0x37242f18d2d148d 0x27344038399072a 0x86463f8bf1143e) (w 0x1edc02387330e76 0x12bc08c810d1d2e 0x39ac6048dc7021e 0x187421c856b130a)) (q (w 0x13d44ce833b121a 0x25e40a0809f11e2 0x7c45644047807a 0x34e47718751127a) (w 0x4640869025087a 0x369c5b68513196a 0x1cdc50f89cd0ec2 0x267419d890d0e66)))) (q (q (q (w 0x144a087c40d09ea 0x5864bc84f5020a 0x58453c884b1c81 0x3cdc3fc85b90aea) (w 0xcec486810f1ab6 0x27c478803d062e 0x25e44ad840d080e 0x404023856d0bb2)) (q (w 0x3b8a087c0b70a1e 0x43428981610aea 0x1f9439d8a1f1ab6 0x256c08789b50fda) (w 0x26740a08101008e 0x23c405b897909ea 0x11e0d0803d013e 0x243a04fcf810921))) (q (q (w 0x143205bc3d11b46 0x4146fd8bad020e 0xa641858ac31c7a 0x36741b5867b177e) (w 0x17cc4ad807f11aa 0x11c29c80190922 0x1bd44c287df0092 0x9e40338bac8203)) (q (w 0x18f4199868f020e 0x8d475b842f0d5e 0x4164d88a4b0fea 0x9cc3fa832f02e9) (w 0x1cfc1768d75085e 0x2efc1c387bd1ae6 0x11c46a81050712 0x23c43ef804906c6))))))) (q (q (q (q (q (q (w 0x3c8c48741058202 0x404478810507a2 0x2c72080c7df0092 0x17cc6128f230066) (w 0x2dc3458490820b 0x414478807f18aa 0x256c3ef80490a1e 0x14a05bc101113a)) (q (w 0x212c2f184cb1c82 0x287c53c87a50ffa 0x2dc4c78dad0fc2 0x1bd44c28101113a) (w 0xf419d890d12b6 0x2dc2b180ec816f 0x160c47840ed808e 0x14e407686f5130a))) (q (q (w 0x349408140ed808e 0x3b424886b71c2a 0x11c05b85630846 0x29d2023c03d0676) (w 0x25ac686871f07e2 0x16045ee40b7808e 0x2f4426085311c06 0x23413587f50c7a)) (q (w 0x140421180b7010e 0x25ac2b48c051986 0x71c0dc40b7808e 0x3b62cb85810b26) (w 0x3e1c2df81c70365 0x3b43768e270b22 0x3b6282847702ee 0x3d45ee84c10379)))) (q (q (q (w 0x14c471383e91f0e 0x117a080c5050a5e 0x4046df83e9092e 0x18f435389db01da) (w 0x9ac0408f550c76 0xe4c04680870fea 0x2dc4bc808f04b2 0x30142b489ff0092)) (q (w 0x40601e804712d6 0x56c081c7390da9 0x4042298533020e 0x21c04687f50a0a) (w 0x25e401e814100ce 0x15a44ff8049016e 0x3482080c04712d6 0x196c39180450096))) (q (q (w 0x1b640f58ff30392 0x39b4394834313f6 0x272453089cd1e32 0xe643cd879d0f42) (w 0xcec4868259077a 0xb7c529814105fa 0xf430e8a8504ea 0x2047aa898f133a)) (q (w 0x2dc4bc8049048e 0x3ac080856913fe 0x3b2022c04712d6 0x32c5ee8f690726) (w 0x136c277868d04b2 0x11452e84671ae6 0x3d5401e8009001e 0x12405b89790102))))) (q (q (q (q (w 0x11c4b5856913fe 0x1a545a140458202 0x119c23283f10d0a 0x9d41f88ed88097) (w 0x12c2138a850d0a 0x15a404088d5008a 0x116080804712d6 0x12e19d8b5d06c9)) (q (w 0x2a7a05bc33b06c9 0x19aa065c07905d2 0x18c434b40eb856e 0x119c20f8bdd1542) (w 0x406065887a81db 0x261400c84ef0282 0x30a464841058bd2 0x1c4c3cd8c7f193e))) (q (q (w 0x165c44e83bd0a7a 0xb7c4bc8bdd0282 0x3b42028423083e 0x380c075810508ce) (w 0x2dc1868129066e 0x14144ce833b121a 0x263c02288f10096 0x30142b480811eaa)) (q (w 0x3b601e804712d6 0x14a082cb131b71 0x1e8c40385df0b5a 0x1ccc39c873b139a) (w 0x642ba814102c6 0x1bd434b89851b7e 0x116c22980eb020a 0x243409480cd1c06)))) (q (q (q (w 0x19c282800f0676 0x15a402288f101da 0x2047aa803d180a 0x2f72075c04712d6) (w 0x8f42cb859f1a06 0xcec0758e6f071a 0x15a4022804b001e 0xf4023896b180a)) (q (w 0xc3409483368097 0x11405b8c0481d7 0x25ac040804b01d6 0x1fd2025c03d008e) (w 0x299205bc08b010a 0x21ca076c2fd03ca 0x11c4b58569084e 0x1a141f888c0820b))) (q (q (w 0x25ac2b488d5020a 0xd92082c04b008e 0x2612087c5370262 0x17a40b0c4c90f6a) (w 0x109c342810f02eb 0xba446a846908ca 0x5820bbc8f110f6 0x119c478887b05d2)) (q (w 0x5dc1f88685084e 0xcec6028045020a 0x15a446a804b007a 0x41637a804712d6) (w 0x43c3568ab10799 0x301401e833b205e 0x235422d81750ad2 0x21ec174804712d6)))))) (q (q (q (q (q (w 0x23c40258105016e 0x504065410f808a 0x23c401e8db512f2 0x41405b887b008a) (w 0x23c2087c10f0096 0x2dc43d80450196 0x15468689790282 0x25ac08783f10fea)) (q (w 0xf4082804b008e 0x15ec1b78a46808b 0xedc17085e30956 0x202c1de85df02fe) (w 0x1d143d188071f4e 0x59439987390e76 0x2434097889d00fe 0x11c4b5899d0676))) (q (q (w 0x41c4c2804512b6 0x1a64553404b807a 0x256c32281e501da 0x3b601e82fd008a) (w 0x124076809f131d 0x41c02380810096 0x25e422882748097 0x19c09b814105be)) (q (w 0x1e740b2815f077a 0x37443c28a610e72 0x27fc024803d0102 0x12c47880ed808e) (w 0x25ac083852b0a4a 0x12e4c283d1008e 0xf3411a8ab104e9 0x31bc3478dbf07ee)))) (q (q (q (w 0x1ab428285030092 0x235429889ff09e6 0x12c5c089790102 0x41601e804712d6) (w 0xb7c17b8b57153d 0x19c10888a2821f 0x43c0b0c27b04e6 0xe120bac14105fa)) (q (w 0xaac3de41778066 0xc340bb827704f6 0x30d419a83390616 0xf435a81750092) (w 0x11c022895b0102 0x6360a0810e82ef 0xef4085829d0ee9 0x1e6c6e8831b003e))) (q (q (w 0x1e444e48a610e72 0xe5419d890d0f16 0x68617e81411c0e 0x25e447881770209) (w 0x11c4b5804b1702 0x3a944058768820b 0x1cf44ce833b121a 0x1cec40387390f46)) (q (w 0x1144ad807f02c6 0x25ac5c089790282 0x3daa0bbc03d008e 0x1cc44e281770b52) (w 0x41403f814102c6 0x26140258b8112f2 0x256c023896b007a 0x1d7a025c6f5008a))))) (q (q (q (q (w 0x1b4c32c86991b42 0x151c407884d0db2 0x41617e831d0f06 0x291c5bb83991915) (w 0x16a475c8cb500de 0x6432281e10036 0xcec486898f0b46 0x27c4ad807f133a)) (q (w 0x201c2f184cb099e 0x27344e487610f7e 0x1ccc39887370e76 0x12403f80a302ca) (w 0x261407688f1020a 0x256c040803d0dea 0x148c29383d1008a 0x11c4b5804b0a5a))) (q (q (w 0x11c040809e81db 0x1ce43b48fc2813f 0x2e1c6088dc7099e 0x1fc00c81410e7a) (w 0x267419d890d0092 0x2cfa00cc98f0c8a 0x151c407884d1d56 0x6417e86570f06)) (q (w 0x30a47034019931e 0x1af43e4876915da 0x1b64369865d0cb6 0x41617e833b121a) (w 0x3cb473983990ee5 0x151c51183b7077a 0x414426884b0f4a 0xbf444e871d094e)))) (q (q (q (w 0x23c44ff80490226 0x263c2d1801b0032 0xf437a8985013e 0xf44022895b133a) (w 0x12c29685230a4e 0x66076804712d6 0x6e280855d0a5d 0x30a469c82130bf5)) (q (w 0x32d44058769148e 0x2734403853d1b8e 0x191460887330e76 0x263c4ce833b121a) (w 0x12e4ad81411056 0x1ccc0f589cd0209 0x9d40338163041a 0x6840c683430422))) (q (q (w 0x153204fc04905fa 0x3b6023896b0aba 0x177c403854713f5 0x49c024889d05fa) (w 0x261407687f510d2 0xf43f585a70bca 0x204714804511aa 0x157400c83470036)) (q (w 0x1b52076c04712d6 0x5de2ef81059446 0x37fc2d385e5130a 0x63409b86fe831b) (w 0x124096889d007a 0xd1c08380ed0262 0x11c4b580190036 0x91c4ff809e81db)))))))) (q (q (q (q (q (w 0x64714898f133a 0x50441580470102 0x2614022895b007a 0x27e07689790dea) (w 0x27c025c04b11e1 0x20400c8e29007a 0x25e437a8985008e 0x261204fc04501da)) (q (w 0x27c01e85670096 0x3b44bc896b008a 0x11c04080191c52 0xc2c79381608033) (w 0x8d4139404b85f6 0x227c09487f5021e 0x12446a804b066a 0x204022895b02ea))) (q (q (w 0x25ac04f81410d6a 0xf40768979008e 0x377200cc6f10032 0x168a022c1130206) (w 0x1c746a540478a32 0x1e8c6e4404b801a 0x27e3998739139a 0x344a076c3950ee1)) (q (w 0x1bd44b6410f8ba6 0x6623f801882c3 0x2c420bac7ff0e5d 0x107c629418d8a06) (w 0x5d61cd81748343 0xdea0d2c1670301 0x23820e4c2fd03ca 0x6e20f8c8df07b2)))) (q (q (q (w 0x40aa0dcc0c10762 0x5b40dc819b177e 0x2ac0cd423b824a 0x121212cc1b9032a) (w 0x6401e426b801a 0x1fdc3f38ef48033 0xf620283cb105e 0x3a3a155cbe713bd)) (q (w 0x1aec1cd8f8d0cda 0x4c41938a2a856f 0xab405c4313993a 0xe0a05cc0e701c2) (w 0x336c11340e18966 0x33e47ca8c8b1572 0x24343d287930e76 0x9aa113c39b0676))) (q (q (w 0x15744a6426b8026 0x194c1de42ad8ad2 0x237c2b188e2864f 0xd0e7cb876e865f) (w 0xab44a5856312b9 0xdbe50f870886bb 0x1d45548b2307c5 0x8640e8437b822e)) (q (w 0x169c6ff41d1827a 0xe0e3ef895c8433 0x178a1c2c5cb1d3d 0xe360b2851b088a) (w 0x74408587991831 0x19145a681e50392 0xdec19d890d00fe 0x42c70641c985fa))))) (q (q (q (q (w 0x38340b141d182c6 0xec637a897e86f7 0xf8e60f87950f15 0x2d4a1b1c3630091) (w 0x52c2a8440d8d76 0xe6c811442f8a12 0xbf41cd8b48887b 0xfac5d381ec888b)) (q (w 0xe54149445189c6 0x114e2028c2e8527 0x354222dcdaf19b1 0x14ba242c85f17ca) (w 0x41c4ef44919eb6 0x167c2ad8e1a8967 0x13ee35485328983 0x3bc2284c2210689))) (q (q (w 0x333a286c2210446 0x2ac3b580df00b2 0x27c46b6405980ba 0x2946788ba907ee) (w 0x297a06fc1bf0e3a 0x106c02443f79c82 0x4be09780488837 0x1b1228cc3f511cd)) (q (w 0x306c14881ed0d9a 0x76c17d835b047e 0x1cbc2a38321063a 0x37fc2d38bed0726) (w 0x111446c81531b4a 0x23c423b84730032 0x140470181070de2 0x1f7c470423f8aba)))) (q (q (q (w 0x11fc46c423f847e 0xe4c1458fce8523 0x23c411f8049157a 0xd7c517423f8de2) (w 0x177c46c81370e16 0x288c145c9df02be 0x238c3cf87a308aa 0x201c2d685de8a3f)) (q (w 0x371c39d809f148e 0x23640a083950966 0xef41c982c118ba 0x41c6d4851f076e) (w 0x12447188eb11b6 0x147e2b48aa48967 0x4dc0a08bd511b1 0x27146c582608a43))) (q (q (w 0x177c40387fb0e76 0x12cc2908dc711d6 0x644748049090e 0x1bc4385426191c6) (w 0x2022130c23f04c2 0xfd457944b38816 0x1ccc0f58a6111ce 0x383408b8aa91b66)) (q (w 0x236c23887c91476 0x14620f5c48711d6 0x13cc29d85350c7e 0x12cc0f589a50996) (w 0x147c46f89410b3e 0x259c01911d2 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,207993875794555024665588318212),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,2040039),(13,1121517267924459716),(15,18790662149),(18,10920940888539839766533),(21,139654822863034),(22,515044718533180521813973803150),(30,571996005891846866384056254519),(31,59244043621148172366184581),(34,47832447229981),(35,564565947767651439914572292244),(36,1474612),(37,65894427121817113412665477),(38,7674624745370176069774),(39,12101532540045925842961),(40,5172633488774476053746941877870742),(41,114860940812422876234367042),(44,569512871704852527901645709457),(46,126457260597391),(55,99135754523020228232028167),(64,139649050722388),(74,109962438246537),(75,3800484172986658922518),(79,2301997),(81,436900845800726548),(83,17114792032),(84,71334740884036637108084869),(90,8117504253867792375965),(91,9371851293243634425982),(92,515044717463179285298995593348),(93,1216014784571498502),(95,71938096854073946101915783),(101,2751643665),(102,972894630655205523),(111,532378599793567361825581965445),(112,274854728797776962301364633666),(114,7674638256168252833927),(117,959370086870974611),(118,3959873558),(120,1932099221427920925),(124,127008962437301),(127,311992928758686608703602655273),(128,1143993478645358614),(129,18858024980),(130,23689863188),(135,9408879927867479441540),(143,5704687645),(144,959366236768223379),(145,1148548762098712766),(151,117108525670452),(161,421967749342211455522458759613479662010372),(163,25994340335139282386731012),(174,382851049779789832),(176,136903559741526),(180,1148536114828992690),(185,8080498149338322731155),(186,69822679785513),(187,53332622614548),(196,1117016417478754461),(197,67103057689934427164221585),(198,986407079945412756),(200,62870636581021727692275848),(201,2940976),(205,9408654724793481052317),(206,262473817284506091269113946153),(208,1148544912465666193),(209,123159530176565),(210,156141053255692),(212,1002837821979234539651082035266),(215,186922681647133),(220,9408839372927153684625),(228,3911164647324655198249),(229,34087612088337),(230,8449626711987857039533),(231,9408807865323961450646),(232,119996218102232283177205781),(236,4685771473528018525867083314774148),(239,468399103009685509),(240,10920940921525658525704),(245,4237431542362310096120044076725934688175317010),(246,125907840344228),(247,10773348923201055662084),(248,7822320299544079278120),(257,262470492037476332792856092678),(259,810742502202318980),(260,567041827846181653771925487748),(261,1026915284316102788),(262,391843407708061704),(263,10920936402533539455012),(266,1711543788717817910),(267,2150190453584585897409895756611588),(268,1121514519010656351),(271,16644030560),(274,8377363106487111451337596602859560),(275,130870905923706623824855081),(276,6004321182859828938078344638955526),(285,631416522096983577911708770449),(286,819750800968704134),(287,1121514518473932840),(288,1035923583082487942),(289,1035927981128999046),(290,1035927981531652230),(293,3800484190580992712745),(294,38387232159432809294143496),(295,972890232943943813),(300,42373645526096368761749253812720402577),(304,75263491507316355492118568),(307,15237474523479968129046),(308,53331213230097),(309,981900731069595794),(318,616563358684819084086921822376),(319,6510329904),(320,2150158271677774314972788484948017),(321,3837138962656239206408),(322,101717107875892),(324,117110337724468),(325,58491711505784144649432988195714564116),(326,8449599694788474601619),(328,100066833457192),(329,1751958533391704108),(331,38387453524891685003911241),(332,102266259734690),(337,15090697708023262289940),(338,1387168612170965012),(340,76774168810668620150923305),(341,436896997979906068),(342,1121515618521759816),(343,136903425523765),(347,1040401338749870088),(348,567044850418962585529831628948),(350,391859902328791060),(351,46691283537456364193105533715465183268),(353,3800421130838347235375),(354,1035927981531652233),(355,59485508650031222213458178638443257922),(356,567040921078029975302104744073),(357,963870384339034166),(359,105016045478050),(362,8818399452329718177942),(363,34087612104721),(380,186922815889476),(386,549494685581328457),(387,140204511453359),(393,8117540287062052610181),(394,77078245336349749439611014),(396,1955580071587736616972),(401,193520556679185),(402,8043753304170949574789),(403,450406695202791453),(404,1391671664324427798),(407,9187455922191244787752),(414,122416726315824528765820994),(416,175925551816721),(417,122113314174698170788184105),(419,1121514519011033236),(420,8080633274370245238932),(421,17614238560737193540185532362572079113),(423,8707894651365021622478),(430,1121515609998917704),(433,136901614182452),(437,127008962699471),(438,1396146124343336982),(439,126034427787417572067147782),(440,56825896815999337094086789),(441,7969961829224622252167),(443,103915392827547),(444,65289853495511063534657671),(445,14647975842557651501074),(446,28723593324),(447,1040455773166428295),(448,534855084482189503725503586345),(449,117661971955765),(450,8265145765950108827744),(454,106398017173118717551779860),(455,1148536114761842854),(456,8302025743298780012704),(463,4685968444562810036279),(464,314473646274736963223181254703),(465,38085074311363111413989420),(466,105015642783906),(467,1148522920622260386),(468,140200551743650),(472,16710983776),(473,14056905430107952029764),(479,80273342496835),(484,887298196832829572),(485,896305396087570564),(486,950348591616016516),(487,124804368744580),(497,69824827285557),(498,1387137825576951828),(499,6653432566578965862610439078215684),(502,7822234720708013490204),(507,1711543785697689666),(508,1031444175261311109),(510,180875367579668),(511,1026932878649892996),(512,1026937276696404100),(513,127008761045158),(518,8523710512),(521,108202698242201285713911815),(523,7261909808262209505806627541467208),(524,807160482324201356930176049158),(525,1013428127953821748),(530,67076987658281),(535,122060287959187),(536,1035945575865450695),(537,9187446939737445007528),(538,1035941177416278150),(539,1035945575865442438),(542,69822679785494),(543,31435797944143150066507784),(545,119696643127111072474538050),(546,69822679785492),(548,1010273923920893840564498743340),(549,12101532530700077006853),(551,446468079780808867878660240621650149703686),(552,8449581675991918911657),(553,7969930299075065339973),(554,3449113),(556,2302079),(557,62871005538427247334113413),(558,3837283095438648573960),(565,959366236432547868),(566,1720444883154165807),(567,136904499511396),(568,15053020595190753755202),(570,923326993851793540),(572,2576128492272046993798198600974340),(573,932334193106534532),(575,1040439),(576,986377388634980484),(577,8043744301370278731862),(578,415991378366753555648574980118),(583,4021840607618468773892),(584,69219120722233432773116110),(585,1207024624592855044),(586,8523595838),(588,8744738593318865789014),(589,116560446799925),(590,9371981930071911170222),(591,116561655931021),(596,108211478896886720404004943),(600,14094852773211485651023),(601,34714477652994525350847164437064935151880494293032),(602,127008962420909),(603,8302034753247350751377),(605,1026874047126208553),(608,7933059331129169125523),(609,932349587209011350),(610,108202919607636518232317959),(619,262472305868950137102397882384),(620,8302003220902126739618),(622,8043721778971679006760),(624,68010268680581851062206621),(626,7564070381717485133959),(629,3557163044),(637,1130522268021588116),(639,10920940922624901677063),(644,11437445230550092996630),(645,8080646798915438805127),(646,2150190459327278751542655389589525),(648,1126021967331893405),(651,8523005972),(655,9187437928141418635412),(656,75262310749051456080642071),(670,6778363945),(675,3547445),(676,77078245444445487419154622),(677,454903698095939604),(699,311992023466405062169342427144),(703,16644833407),(705,1026874047126478889),(707,1121514516997644415),(709,15436906723),(710,9150440845105727586454),(711,1013431976379195542),(720,3837386691424822042692),(721,68916741670855888258367620),(731,860288146155643045),(733,436900846606368788),(737,1148541614467752086),(739,1013423728363749521),(740,1148538315999994006),(742,140204377366732),(743,1148554259388358860),(749,1585320401457242185),(758,98966516703367),(762,972891882211819653),(765,3837251564192466804774),(768,1148548761762848891),(769,7221260807318735326679160785797124),(773,9408956488511255027847),(776,8781681617762845589669),(790,186922681139219),(793,311992929939422362203222278210),(794,69219010019235597269770404),(803,572010484828979255),(807,968374537279070305),(808,69825297309751),(810,4501460464282242752585),(816,1639370194458083372),(825,69521204585161854402232454),(826,1648386740299874350),(833,136354543165644),(836,1144045712428351662),(864,12685009052),(874,28723027988),(875,22885122156),(881,67103315912816914985099409),(882,124830114095222515898785879),(883,66497561681378247422673036),(884,16846110911),(892,1751936540138848260),(893,2629913),(895,30240126771222),(896,140203706269883),(897,4685909891718998056982),(898,1823994134176776196),(899,1842008532686258180),(900,102762605759835960454053894),(902,10920927395334150496294),(903,1769972931565568044),(904,140202431127709),(906,53332622614564),(907,117110270566547),(909,178283314408939000453610389508),(910,995412629462950021),(913,3318029),(916,3481873),(917,108313439338637),(918,13209309965838315200559),(922,1126024165952250003),(924,3514649),(925,3547417),(926,3579060206902842671112),(928,3318043),(929,3350811),(930,3416349),(931,3136315825085409820684),(932,67102983902946036691419280),(933,3547421),(935,3252517),(937,3350821),(939,3252519),(944,3481897),(946,3547433),(947,14499618272979467206722),(948,14942340130748496445506),(951,1819512527466643500),(954,53174799168555242284179674804726677508),(959,8523620446),(960,8523620439),(963,7859114702455671259283),(964,3579091736498750930966),(966,3137847),(967,31133049971391631775309844),(969,3547447),(970,3416191),(971,2629759),(972,468399103009914888),(978,3547457),(979,3252549),(980,446467747392665424327541270107945043017732),(981,3252551),(982,188022327394323),(985,8043748802220925706402),(986,6510215216),(991,3481929),(994,81922139791442),(995,80273342496875),(996,14610298737421724516418),(997,756685010740740136),(998,1026900988382969956),(999,262470492148165809933201719312),(1001,96725430024628251178475549),(1004,27985092628),(1005,139652204494903),(1007,696373),(1009,3837386685926659776550),(1012,15302664292),(1015,900800198816596040),(1016,954843394345042004),(1017,21475172369),(1018,1143994578694602878),(1019,963850593599782998),(1025,3210116313280856645670),(1026,819735405523927094),(1029,193520556679241),(1030,3449189),(1031,3481957),(1032,2924897),(1034,8301823051074750234764),(1036,9408969982263881269300),(1040,32947139744644019507281964),(1044,1035908187637710950),(1045,436896997912944662),(1047,1008886589873487968),(1050,657604719426961424),(1051,1040432681274671254),(1053,6247244621162274576897000062631940),(1054,6247244621162274576897001472032774),(1055,1031448024021803144),(1057,169328347742237),(1058,136354073264332),(1063,120411020517523),(1064,8449622214435878797445),(1067,31435650401716857226207240),(1072,46732666912788),(1076,8412688192242479177875),(1081,972888033719361671),(1082,11364158219786671005716),(1083,31133418946813199999688726),(1086,210015244632158),(1087,153935319040019),(1089,1445725305884565583),(1091,1148536114828992693),(1092,572010484829167636),(1099,66498484090639526938181777),(1100,1143994578694602807),(1106,69822545428509),(1107,5172559208745083154613084496306308),(1109,828762948898177174),(1110,1013427027905683604),(1111,454916894383251529),(1112,968391031363379333),(1116,828762948495523990),(1118,7969930302377963323527),(1121,3800484190580992712726),(1122,1071983720276615343),(1124,115465033918161135642271766),(1125,7181353014),(1127,871612556682229075378531115028),(1134,237501021790281),(1142,169328750534692),(1145,855785096552194183),(1147,7637681711578803675270),(1155,1396149973305188390),(1158,1491011),(1159,9371972920119111884869),(1167,14093884496543895789647),(1171,1148544913942175945),(1173,21543067668),(1175,3726625153939578953733),(1178,936844940499099788),(1181,8265136754348713410696),(1183,16778936483),(1184,1540287703248609299),(1186,136349240836228),(1188,463910897484972039),(1195,12101960385859286540329),(1210,1013428127954239645),(1216,1121496369283653686),(1221,1531279404750774345),(1225,12618144960200965808201),(1229,1261055727171174407),(1233,12618036868861838114889),(1235,257520847315925582022751428616),(1236,53331682836500),(1237,18858385502),(1238,828761848849604741),(1239,855785096552554646),(1241,210015244501054),(1242,1540282755446382614),(1243,229254953082957),(1245,3416421),(1246,423386198426435604),(1247,423386198426435592),(1248,169330495381557),(1249,9408812373322977894601),(1250,3383639),(1251,2810185),(1252,3383607),(1253,4161200150),(1254,3416445),(1255,7248552016),(1256,23690428524),(1257,153937332576278),(1258,549494686386733133),(1260,7047484998006233858196),(1262,130857387319462),(1264,1265563178176782358),(1265,51682885140499),(1266,64382089111547529435299997),(1267,1480779323962796200058799742124041),(1270,186922815889428),(1271,3383679),(1272,8080633258976881049740),(1273,6936791011218812985484),(1274,1013428127551529110),(1275,7969952822025367224453),(1276,7969952822025367494789),(1277,169328347856925),(1278,169330361147421),(1280,13208364209916567396422),(1282,2892061),(1283,60150848751903525773131908),(1284,238718269987700756),(1285,3121200),(1286,118208439771199),(1287,886396504000112941366606348311),(1288,3137889),(1289,2531450),(1290,1148536666665402518),(1292,1148519072331514006),(1294,1148519072331612310),(1295,3416405),(1296,13134550210374361784393),(1297,3514721),(1298,7859209291242790887558),(1299,153934379515921),(1300,3449173),(1302,1013427028241260745),(1304,999917878962102407),(1307,21475876919),(1308,14056914437307206746182),(1309,1842020080779714564),(1310,136354541854775),(1312,1860020734655873062),(1313,25502253115),(1314,3514653),(1315,262470492037476332793191841836),(1316,77078245372370848803291298),(1317,846777897163399315),(1318,959370087072440467),(1319,139654687866976),(1320,7933005284632488460420),(1322,1585336894332985417),(1325,9408839379524223475862),(1327,14020966697383477493826),(1328,3416373),(1329,3837283095438648590344),(1331,824256600089084054),(1332,454910296507981865),(1333,436895898468384788),(1334,972895731106521223),(1337,1071971074282225837),(1338,1144032512986611838),(1339,855784546662424726),(1340,3514709),(1341,3383655),(1342,13134536697924534214661),(1343,186922681532445),(1344,12988021090697735634960),(1345,68010268667072701447536797),(1348,25503424620),(1350,1265541735216627734),(1352,136903559987286),(1353,3121509),(1354,67073766359060),(1355,1441288784318218295),(1356,972895731307806868),(1357,3113087),(1358,47834460299286),(1360,1017935026518900883),(1361,27984830484),(1362,7969952819276588228756),(1364,153935184723973),(1366,130855843242033),(1367,16846151855),(1369,1121514519010779269),(1370,572013781216305193),(1371,136903425769556),(1372,153935319212039),(1373,3375166),(1374,1040446),(1375,2629929),(1376,1031448573777617060),(1377,1017933926738911410),(1378,972894631259349128),(1379,194069506990109),(1380,25502253147),(1381,436900846740488214),(1382,436900846740586566),(1383,53332421566534),(1384,139651399090231),(1385,274854729019115366590001463342),(1386,3375231),(1390,3449175),(1391,1724930340168548422),(1392,3449161),(1394,3837359660480806305800),(1395,31435650401713008532832264),(1396,1013430327178879126),(1397,136903627808952),(1398,1787965339640979460),(1399,3449129),(1400,46733807763476),(1402,8449437548707872874653),(1403,59488125375526724659727937540952178758),(1405,8188076126),(1406,8188076112),(1407,169328482099236),(1408,27985395820),(1409,262473514794756239832910438404),(1410,8449613206687674122437),(1411,828762948898160788),(1419,98967321485352),(1420,13134545706772720951337),(1424,27985092676),(1425,2531609),(1427,986406527840714899),(1428,9187509990133503131796),(1431,115457101795687044351639596),(1432,3121495),(1433,69218862224589580804358277),(1434,10920940906132697063462),(1437,77078245444448234050519202),(1438,1878060425221546052),(1440,6510329918),(1442,153935184896008),(1443,999486),(1444,34088417640468),(1445,1819524075560099884),(1447,1148555905367113890),(1448,21542944876),(1450,136901412503606),(1452,8449599696438547423365),(1453,2302060),(1454,990910679572979859),(1455,896314743211597958),(1456,819740899793092629),(1457,222109872504876),(1459,120411020517526),(1460,18791718920),(1461,1121496924677243028),(1463,23624032353),(1464,1715926989070213149),(1465,8449626689442901827604),(1466,208930026987540),(1467,1787965337157812228),(1468,1783483730447679532),(1469,186922815889437),(1471,1878068120661958733),(1472,1121517267924459668),(1473,119687567288488912432414768),(1474,153934379532305),(1475,3837359660480806289416),(1476,936844940499099784),(1477,115758705980227952252215369),(1478,2629754),(1483,972895731106570441),(1484,314473646274736963220564008998),(1485,122414069741461539915972614),(1486,5704671252),(1488,136902620020791),(1489,21476286526),(1490,8412616117598292582454),(1494,46733807747080),(1495,212951379493209001652161396740),(1496,846777897297813668),(1497,136900472979496),(1498,23958863980),(1500,123160135065756),(1502,12101528030948740333609),(1503,851279847053607069),(1504,25502031949),(1505,262474421489161483201370275844),(1507,9371594577066536345673),(1509,900805693085909013),(1510,10957834409676634619940),(1511,1121499673590669445),(1513,828761849185280148),(1514,1121496924677128340),(1515,972895730301067411),(1516,1031448024424554697),(1517,1860056471401062438),(1519,1117010917370028164),(1520,1121499673590669476),(1521,119996218165282677155143698),(1523,18858385488),(1524,53331682820104),(1525,1121500773102297238),(1526,572008833883742228),(1527,108211847831768195333365839),(1528,279253416017051656),(1529,2793753),(1530,1265558230038773780),(1532,1265559329550417942),(1533,2810153),(1534,3579091732649990234134),(1535,1148555359906676919),(1536,423386199433068564),(1537,229254952820777),(1538,136903493492920),(1539,69824693288980),(1540,46734747287572),(1541,257522661627167870578587910151),(1542,1148555359906652350),(1543,140203706245310),(1544,153936527171606),(1545,1031448573777313925),(1546,896317493198864519),(1547,8449622214436684669076),(1549,1035941177416278183),(1550,1013428676904648840),(1552,1031442526463664276),(1555,828762948696006679),(1556,1819512527802261548),(1557,208930832392269),(1558,2150175607069896720337864199553028),(1560,999917329072046230),(1561,1022420481855627428),(1562,1022418282630906004),(1564,67102135271651103778979985),(1565,515043811359164434478686937128),(1566,1121514518205604009),(1567,8449437547608159715461),(1568,72241804080033096134967464),(1569,828762948898250902),(1571,16644841598),(1573,77075810226509984157679766),(1574,8301827554674377588872),(1575,66497856797758229383905413),(1576,1711543788449021997),(1580,136902620217416),(1581,116558702747783),(1582,1121500773102297223),(1583,125909249663177),(1584,884784),(1585,210015244632126),(1587,8523220015354763034774),(1588,136903694672041),(1589,136903627710648),(1590,40135395975188),(1592,8449626689444714070101),(1594,153934379589637),(1595,1117003217700716560),(1596,130870057179807956064346120),(1597,9187478468785342161058),(1598,118209647976595),(1599,176477455179783),(1600,108202698242201285109817351),(1603,153937332281349),(1604,193522570109019),(1605,170428463505427),(1606,124826276812127629019258942),(1608,15237402456538739040278),(1611,6653432566578965862614287772098630),(1612,108202698242201285109932073),(1613,8117540287063797440669),(1615,1823994134915096582),(1617,999917878962176023),(1620,62871559003799854209179781),(1621,65894427067769522454855813),(1623,3113067),(1624,8117535783463566090397),(1625,940872514931344502617597902914),(1626,3113019),(1627,74961075566961964667256977),(1628,136353871487108),(1629,1720444884831576111),(1630,421967749342159459622661963987299036446724),(1632,972895731106496695),(1634,999917329072070806),(1635,69827176415294),(1637,481942341511716905),(1638,53331213058065),(1639,1035942826683719814),(1640,25502195757),(1641,1765480330611507246),(1642,13208337187768711176199),(1643,1117016417478811854),(1644,7674638256168252850309),(1645,153937332477957),(1647,21475205137),(1649,1396220891536703526),(1651,968378385771675814),(1652,210015244607582),(1654,1148544913740849353),(1655,8191210155471317213326),(1656,990910129817288852),(1657,12101532530700077023273),(1658,1116978478018371666),(1659,208915397386285),(1660,21475876923),(1661,8188166206),(1662,108312969494662),(1663,1010197459362780702218998349890),(1664,153936527171604),(1666,837764099563708551),(1667,25501769773),(1668,1148555359436914878),(1669,10920940921525859852293),(1671,188567720722440),(1672,10367538570177045381128),(1674,140203236311206),(1675,14094897809208564785231),(1676,24483625863555102978187268),(1677,1148538315999994054),(1678,9408839381174900383916),(1679,67707889651730002742575252),(1681,37887298265750795507885342006801834129),(1683,932341890627543180),(1685,123709488275639),(1686,1711554781082427469),(1687,269902968788186869195566759980),(1688,186923755413509),(1689,1769950940997263366),(1690,53332622360584),(1691,69825498636343),(1692,1819512527466668073),(1693,127008761110703),(1696,186923084324932),(1697,2302014),(1702,1747456585514975276),(1703,1031448572972146821),(1708,3837138962656239206417),(1710,1585320401457192977),(1712,136354073288905),(1713,16711139424),(1714,208915397386317),(1715,69825498693694),(1716,1031441425005715589),(1717,4160913416),(1720,122408425186410819356295234),(1725,119688342092277903713206338),(1727,1008906380612657206),(1728,1035950524204638342),(1729,1265581320789745743),(1730,125907840303268),(1732,572013784035156023),(1734,436900846740586518),(1736,6510329939),(1737,569517707998579934010404946054),(1739,53332622893078),(1740,115154243070420634778779670),(1741,62870636653085369849487496),(1742,125909249466541),(1744,129757876101284),(1746,972895731307823254),(1748,7859128219301800099880),(1750,1531279404348022813),(1751,102266460979345),(1753,29139474219016),(1755,9187509990133973196998),(1757,1148555359839568062),(1758,1035925232349929606),(1760,8449437547608159789189),(1761,7969961830873688367239),(1763,53332421566486),(1764,25503989805),(1765,1531276106215890964),(1766,1540278906820018231),(1767,1126026915805282482),(1768,169328482099220),(1769,47832312872979),(1770,990910679573217413),(1771,8449581673792559939720),(1775,16710893635),(1778,8117540287063193264261),(1780,1148544913740783817),(1781,8301967182757513920662),(1782,1387155418165714973),(1784,8449599694789078581381),(1785,8449581680390569533588),(1786,8523409190731657060485),(1788,13134550210372281212969),(1790,972895731106570390),(1791,1121518367436087446),(1792,1400686560898859058),(1793,972894631594926228),(1794,8523427206229543993549),(1795,34088551858198),(1796,8376892688969767052955846305038345),(1797,999917328870719671),(1798,1787969188669833225),(1799,999917878962176135),(1800,999917878962151559),(1801,1121518367436087431),(1803,1040453574143393927),(1804,217728806289454),(1807,153936527015953),(1808,8191322758109539254407),(1809,972891332455989384),(1810,123709488177287),(1811,990910679572783251),(1813,1071983719337238694),(1814,1396185707164614678),(1815,7563957791726800871560),(1816,127008962617545),(1817,75264118773201901591314632),(1819,8449559153044570308740),(1820,9371981930072179581093),(1823,77078282337941328869294242),(1824,3113051),(1825,15090697706924220629047),(1829,1148518522240155798),(1831,1031424932129874068),(1833,65289853509024612403519621),(1834,9408654726442077364369),(1836,9408879935014238273736),(1837,72241804197143180798927044),(1838,69826236915806),(1841,13134568225872583925796),(1842,9187437916045448609949),(1843,32040113279987428408877073),(1844,127001042673703),(1845,436900846740586551),(1846,229251731570733),(1848,9150490364358582894632),(1849,193520556646417),(1852,4160929812),(1853,107598382910851810972803117),(1854,18858287124),(1856,1121518367436087494),(1857,1396163716931960851),(1858,6004316231099598000573751083728900),(1859,1148555359436914863),(1860,999917878961578119),(1861,2576128491667288936085707345477676),(1862,1022438075987951764),(1866,130870131074887135841935401),(1868,130855843766437),(1869,136904633729126),(1870,436899197473169428),(1871,1008926177124515936),(1873,262470492037476332790507159556),(1874,1819630178432114729),(1875,99135754568063921825587268),(1876,1022632168259496368033604354070),(1878,999917878961954963),(1879,7416370328338242347144),(1881,116558701961237),(1884,119687567288493311217205314),(1885,262473514794769751731304177668),(1887,67102135271651103980306574),(1888,959367338091946117),(1889,8117526774614708363397),(1890,1022421581635739802),(1891,954875284611965065),(1892,130857387704455),(1893,1585320401457242129),(1895,1012738319093439253098075930628),(1896,1531279404348096589),(1897,4665484110048257434146167671890056),(1898,153937466695687),(1899,2150158270771006118239079124811820),(1901,1720444884832075831),(1903,1040432131183337622),(1904,762603104460553606615871422470),(1906,1067471872433111236),(1908,140203236565190),(1909,1279056932749156364),(1913,1711567976228495404),(1915,140203236565158),(1916,108202919607636518030991401),(1917,855785096552431751),(1918,828762948898046100),(1920,1035947774888738918),(1921,1148519072331612326),(1922,136901412257846),(1923,1071983720075501775),(1925,3113197),(1927,981897982156013608),(1928,7674777890300112208007),(1929,153936526999569),(1930,1130507972356915350),(1931,59243416400319521383055493),(1932,27984830500),(1934,436900846740611092),(1935,84632482123889989019951175),(1936,13134550211474074664996),(1938,153933104422919),(1940,1031427681043259561),(1941,1724912745834659862),(1942,1387164214124494893),(1944,1022421581367271574),(1945,549700692219197857197966205078),(1946,1008906931979452512),(1947,1842018981268070406),(1948,1144014920800567422),(1949,136351724003460),(1950,124809201172684),(1951,69824827531284),(1952,6752310066280509227158),(1953,136349911523349),(1955,1819630179841818668),(1956,1144000075715485717),(1959,9187487472685860585656),(1960,8449626720235536687237),(1961,101167352012950),(1962,1040457422299799716),(1963,9150544413602230616196),(1964,1441321209106374676),(1965,1031444175731146949),(1966,188022797295683),(1968,51682885574663),(1969,1540300898059345987),(1971,1819630179841818665),(1974,7674566190327542120583),(1976,990912329042010308),(1977,47832447229972),(1978,423386197285584916),(1979,7342659925882862485639),(1980,1261055728110870545),(1982,136352864796681),(1985,3837386685926659776553),(1986,463918595274367017),(1987,810733704968315012),(1988,454892702174257160),(1989,8486511133005321936967),(1993,7674764365205163180177),(1994,175930383654953),(1995,175925551816745),(1996,8117526774615043907717),(1999,968375087236694163),(2001,153935184994309),(2002,69218862422775455957721223),(2003,21475205161),(2005,1010191112170163810792387452994),(2006,1842008535035191302),(2009,17614360242809067532587891706348871684),(2010,125908377215139),(2011,972891882211803271),(2012,855784546461073543),(2014,8781690634858846077128),(2015,1040435979809603719),(2018,32038674262801896899411984),(2021,2576128490155799620174094440710188),(2022,9150409315510222209156),(2026,8449568153646822473861),(2028,23690125317),(2030,968378385838825650),(2031,968375087236792383),(2032,1531393203801333780),(2033,107598382910852910686052425),(2035,1062975420436652196),(2036,1148544913740849359),(2042,140203236565127),(2043,972894631259168916),(2045,851274898043265171),(2046,121508719853723),(2047,102769025321353052179496980),(2049,67103352950414751847989380),(2051,31435650401709160040374280),(2052,136903694672053),(2053,136903425523796),(2054,1261109063015899144),(2057,3800421132487480287254),(2064,139654822748346),(2065,34088551882774),(2066,1824004582758588422),(2068,8302025743299115630788),(2070,1126024165750923445),(2071,9187469457737461080260),(2073,2629740),(2074,454911394677334035)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2752651 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f2451d8e0d1551 0x16b42ed451988e2 0x1f2428c837a8a47 0x212c39d8a230a46) (w 0x236c4a084b3109a 0x102c567848711d6 0x64474851f11be 0x57c1a5816286f7)) (q (w 0xd2c09d81ea8697 0x1cec4e687fb0a46 0xdec3f687e5138a 0x147c46f840b159e) (w 0x23a424388eb11b6 0x745bb41eb8032 0x60c09f813b1d72 0x29140af81650bbe))) (q (q (w 0x2a8c36a87330ffa 0x137461d434b8226 0x2ddc46f807110be 0x3db21bdc8db1c1a) (w 0x35442f80ad037e 0xdec75c85e10992 0x121c47588db05be 0x19c09d804108ee)) (q (w 0x1376551879c8967 0xc741f282ff16f1 0x12cc1bd88070a8e 0xedc1de82df0582) (w 0xd2c440847709ba 0x10446d88eb090e 0x40c0af81650276 0x41c09681270f96)))) (q (q (q (w 0x236c1a5888103d6 0x238c130848711d6 0x1e045d941eb847e 0x1a426a426191c6) (w 0x1fec0b185e31c1a 0x1fb44e287d10e76 0x3ae45bb85430ece 0x4640868bc30b5a)) (q (w 0x14846048dc71b1a 0x121c47588db162e 0x238427a801911d2 0xbfe11f88e303d6) (w 0x1f8439d828b162d 0x238c4f68a1f0ffa 0x7ac47082ff020e 0x172c78741eb847e))) (q (q (w 0x161c148423f9bfa 0x1f7c02486f111e2 0x140411f8dfe8517 0x236421e8048847f) (w 0x4dc0a881531b52 0x36a4219423f847e 0x174c6ff8e1302a6 0x23840f5823f11e2)) (q (w 0x2fac024423f8516 0x6f40c281ba8517 0x16ec7ec8bae830b 0x2e8c0c842918bbe) (w 0x3c3c3f084df0f4a 0x155c27985070a2a 0x15c02d82910b4e 0x9040208c5b182a))))) (q (q (q (q (w 0xc241c988ab1886 0x236c19d8beb06be 0x98429c81070032 0x64609b88e1162e) (w 0xa4646c847f1765 0x41c666885f0322 0x8fc2ae8539065e 0x2c020c8c1eb04c2)) (q (w 0x132c399809f1a5e 0x57c34d84f703e2 0x6446048af11352 0x158c08388eb11b6) (w 0x15744708539065e 0x29aa0c8c261047e 0x23840c883d3099e 0x14e411f855d065e))) (q (q (w 0x1ff20c8c10704c2 0x54c5ea41f19642 0x23840c88b170522 0x16042e88f0e847f) (w 0x239c31f84848523 0xfec01980371276 0x38cc09b814b0f96 0x237c1488dff1c26)) (q (w 0x7ac2ec801911d2 0x8fc5c0834707a2 0x3f455042ff8322 0x384c74087cb0f66) (w 0x162c14888a11bfe 0x2e0417f8c2107e2 0x7ac00c823f068e 0xc3402440fd8322)))) (q (q (q (w 0x7ae6c88acc8323 0xc7211fc10302c9 0xef41608f591dae 0x1af457d4291876e) (w 0xc366468aba85ff 0xcbe32d84d1139d 0x12207ec0fd04c1 0x1a745a44261979e)) (q (w 0x21345ba434b968e 0x1d2c0c1437b8fc2 0xe2402443e586f6 0x7fe0ff80488713) (w 0x1220f9c1f30091 0xcd402443318662 0x10ce4d68048866b 0x122242c9af0091))) (q (q (w 0xd7c02443338666 0xcde19b804886bf 0x12219cc3390091 0xc5c09944b393e6) (w 0x4ae09580488267 0x122092c1250091 0x4c402441298252 0xcb619680488263)) (q (w 0x1220fcc1f90091 0xc2c02443098612 0xe1e1c380488617 0x1220fdc1fb0091) (w 0x81402442018402 0xda618b8368840b 0x81a1b2c31706c9 0xc5c1c54207862e)))))) (q (q (q (q (q (w 0xcae19580488717 0x122268cbb10091 0x3bf402444dd97c2 0x14665df804889ef) (w 0x12228fcb6b0091 0x2764024452197a6 0x149e62580488a4b 0x122294cc430091)) (q (w 0x30cc0244533987e 0x153661a80488a77 0x1222a7cc7d0091 0x27e4024456b90d2) (w 0x161e4f280488afb 0x122235c46b0091 0x221c024458998ba 0x16e665880488b23))) (q (q (w 0x1222ddcaf50091 0x48402445db9b82 0x179618b8e368243 0x1222f4c8b10091) (w 0x2c1c02445f99c9e 0x183e73280488c0f 0x122318ce550091 0x3b040244637944a)) (q (w 0x194e76180488c77 0x12232bca770091 0x66c02446699a3a 0x19ae52580488337) (w 0x122342cf290091 0x403402446879a9e 0x1a666b480488d2b 0x3e1a327c3170c9d)))) (q (q (q (w 0x2d74024469b862e 0x1ad618b86e68d4b 0x122362d02d0091 0x293402440cd819a) (w 0x3e607c80488d9b 0x1221bcc31706f1 0x734024403f807e 0x1b9e6ce8048839b)) (q (w 0x142a376cc3d0091 0xc5c2f6450b862e 0x1bf67ea80488bdb 0x9f2385c8ab0091) (w 0xc5c164427d862e 0x1c4e80480488593 0x12231ac6350091 0x3e6402440eb81d6))) (q (q (w 0xfb61f680488e33 0x122104c3170411 0x8ec0244317896a 0x96612c80488477) (w 0x122189c3130091 0x644b140499936 0x3844d944b592d2 0x1fda070c6bb0dc2)) (q (w 0x2d12370c14f0292 0xc2c359471f80f6 0xe1c19b47258d92 0x1404248472f8616) (w 0x153430b44918ab2 0x1d6668089588e7f 0x6e612c81b90a31 0x270a12ccde51ead))))) (q (q (q (q (w 0x278a3afc5010ab6 0x26ac5f1476b8212 0x2de23b6c76b1286 0xb8439084931dd6) (w 0x1db47d387f318ea 0x195c477827f1682 0x1d2c39d87a51332 0x1ff44e686d9100e)) (q (w 0x1fec4e28541026e 0x39ac49083af0bbe 0x44c55146579b22 0x195e2ef87fd0cae) (w 0x27ec2a3884d0db1 0x140451647718d3a 0x163c6ea869a8ee7 0x25123bcc5010abe))) (q (q (w 0x2ba400b477b8dea 0x1dcc2af80f313ea 0x38942f4877a81e7 0x3ce07985c50ef2) (w 0x14c407984ed12e9 0x27d2079c5010abe 0x16642c980170296 0x3a2447b414b81e6)) (q (w 0x11ea296c52d08c2 0x1074280852d13ee 0x3cc2af8e2511a2 0x170437a84ed0296) (w 0x3ce07986f519ae 0xc40f68ae90019 0x32620a5c55f10a2 0xcfe53d833f0d42)))) (q (q (q (w 0x3f82296c2a11cf5 0x3a622c9ca61143e 0x1fcc43684ef1cb6 0x81c1908a610f3a) (w 0x18aa3b9c8e303b6 0xc84202824904a6 0x1a441de85471b6e 0x1b643ce8817109a)) (q (w 0x186c2f786591546 0xfbc00c89711582 0xe43b9424992ba 0x238c00c81070492) (w 0x25741f7843906ba 0x1c01886728ee7 0x643b982091652 0x25741f7843906ba))) (q (q (w 0x136c2108db68ee7 0x184c3fb84a10026 0x14dc3568503040a 0xfbc0668df31652) (w 0x128621c835d12ba 0x2a5a3bccc0512b9 0x245430d86592066 0x12843bc835f065a)) (q (w 0x21d2250c95d07de 0x2134471854718d2 0x186c32c86d90492 0x25741f7843906ba) (w 0x142c24b84828493 0x9bc339846908ca 0x120e3b986b70032 0x41c124895d07de))))))) (q (q (q (q (q (q (w 0x119424c86128ee7 0x40bc13786ad08d2 0x9243b9827d1ee2 0x25741f786b7020e) (w 0x2ca424185368493 0x12844ae83ef0492 0x212c511833c8493 0x1aec3cb8f670da6)) (q (w 0x25c400c897684fb 0x86c1cd8b98867b 0x126628285a28907 0xedc7ca8fa71f95) (w 0x1dce1fd86528943 0x16923bcc1910f0d 0x1a443094787892e 0xd5c10689208f23))) (q (q (w 0x76c13782650d6e 0x83603386911fce 0x926287824912ed 0x2614132c47f122d) (w 0x1554106824884df 0x4cc048869b01ee 0x140c2c08df3005e 0x125c27684ef0b4a)) (q (w 0x3de1f7846508be 0x37ca106c5eb0369 0xfbc046802f0592 0xbc01c8dd68593) (w 0x154201ccc2107de 0x140461080390d36 0x7b40ed88a48073 0x125c2e98080892f)))) (q (q (q (w 0x16042d281ed0a1e 0x1144103449781e6 0x7b437886b71c72 0x114424b889a88a3) (w 0x1e1c0f684690062 0x108c01c85810b4a 0xc607b83ef01e6 0xe62398e31086d)) (q (w 0x151c34b884d1e15 0x3a64103884304da 0x10dc22b82c9097a 0xc407b83ef0ce6) (w 0x373a136c1db1136 0x140c2c28df316be 0x9b420f8cd70b4a 0xe601880f70072))) (q (q (w 0xf2c34d80f50419 0xb2425f8bb91be6 0x19cc6c084370d5a 0x3ed401c8f551582) (w 0xe601880f707de 0x6421b86f51771 0xc607b80310072 0x21c62f883f0b49)) (q (w 0x142c6f982090d5a 0xfbc01880070bda 0x14147a881328063 0xc429785370d5a) (w 0x388c009403187de 0x17941e68c5f010e 0x2d6471386ad0a06 0xc41f78fb50a5e))))) (q (q (q (q (w 0xf3426d8fa48073 0x3ed4282826b0bca 0x136c45e40f787de 0x1e4422f42098026) (w 0x37cc09383cb079e 0x165c1048fb501ee 0xfbc01880390b3e 0x3dc164832481ef)) (q (w 0xfbc01880390b2e 0x824343847a8063 0x37cc0c686ad04d6 0x3347da812f154a) (w 0x169201cc3ef0062 0xf3422f852f09da 0x3347da83cb08ea 0xe601c83ef0062))) (q (q (w 0x3de10484e31f6d 0x82634386ad0af9 0x8241f780f70071 0x29ec31740398062) (w 0x260c155892081ef 0x186c1968a070492 0x37cc0838bd90d22 0x383c3578fb70992)) (q (w 0x3347da82090902 0xfbc018852f0b02 0x186a106c0390a06 0x92635b8691065a) (w 0x8242408fb7041a 0x140c6f980cd1f6a 0x8361f780310072 0x260c43c8be7144d)))) (q (q (q (w 0x92410684651ce2 0x140c6f9810717b2 0x12047db84ef0992 0x3347da82090072) (w 0x3edc3c883ef0062 0x33410480390902 0xc61f78fb50062 0xe6282850304d5)) (q (w 0x3c42104c2df0779 0x3032106c47b010e 0x1541ad42498d16 0xa62136c46300ae) (w 0x175426387010192 0x1847bb42ab8cfa 0x1994100861a80c3 0xc962ea81228593))) (q (q (w 0x167c2cb83071e79 0x48a20fc6a70336 0x9b2228cd810cfa 0x114421b426d80c2) (w 0x3ed41d2826c886f 0x2b0435783ef0592 0x34dc1d489a088a3 0x15944c18fb508af)) (q (w 0x25dc49083ef0592 0x117e018855b0ad2 0x1cfc0838b5b02bd 0x4a232c61b0cb2) (w 0x11941b3820d0492 0x50422f8d371342 0x3c00384511242 0x25dc2b289831f6a)))))) (q (q (q (q (q (w 0x7b4018855b0ad2 0x2b0435383ef0c36 0x9241558844841b 0x34dc22b89a1086e) (w 0x2512155c6a712ee 0x11462fc863b0252 0x3a347fe8f3b0241 0x117e4a280eb0252)) (q (w 0x32dc4d082490b49 0xe4c16f88790b5e 0xedc1de87f30bbe 0x213442587a51446) (w 0x117c00487190db2 0xaac490845111de 0xb242ad89771f6a 0x196435381ed1eaa))) (q (q (w 0x15a44c1820d0c36 0x1ab41f780310aca 0xfbc30d86911582 0x97c31082568013) (w 0x1d944f7887d05d2 0x16bc2f088070ff6 0x25dc07c899503b6 0x15944c184c90ab6)) (q (w 0x23bc277887900f2 0xc42b4800903f6 0x17343468b3a841b 0x3ed4353820d1342) (w 0x15a427183ef0592 0x19644e7420d8062 0x260c264820d0c26 0xfbc01885690aca)))) (q (q (q (w 0x9262c286c4841b 0x1ff44e68a890d89 0x66c7e6835a8557 0x26841d28f3b0e2e) (w 0x169415585df0b5e 0x15944c1851d0492 0xc242ad856912ee 0xcb414689448493)) (q (w 0xe9479d852704da 0x3ed42ef85af1342 0xfbc164855b12ee 0x15a44c18309040a) (w 0xaaa146c0310aca 0xe9413689450a0a 0x19641248309051a 0x8141068c5f0c26))) (q (q (w 0x3ed41f782c90012 0x1a5a124c0310ad2 0xa3662083531b7a 0x3ec44d80db0329) (w 0x163432b809101ba 0x10dc6de85a708c6 0x3ed437b86971676 0x25dc2b2898307de)) (q (w 0x15a44a286a70ab6 0x3ec76240918062 0x19fc52482410b1a 0xcac04886f70dd6) (w 0x9b44a28129051a 0xb2401885650ad2 0xc2407c820507de 0x834124860d0d4e))))) (q (q (q (q (w 0xe947da800903f6 0x2461f782c91f6a 0xb7426384210485 0x21146f480c90d26) (w 0x115c3098c5f0b9a 0x3ed40cd867f0e22 0xfbc164800903f6 0x2444908d371342)) (q (w 0x15944c1855b12ee 0x3a3206dc0310ad2 0x3ed409780db083e 0x34dc4d083ef0592) (w 0x156c4bb80911242 0xc42b485651306 0x201c6158a4681b7 0x1cec04f8399139a))) (q (q (w 0x3760b18bf10e66 0x3e0c31782550325 0x3740338463080a 0x48c4ca866d0436) (w 0x26644a185ef0be6 0x26840a08dc701da 0x1eb438240dd9a6e 0x3a9455c801f1e3e)) (q (w 0x21043d2873b138a 0x184c32c86d9109a 0x195c2d385ad01ba 0x34dc4d080db1136) (w 0x115c0a089991286 0x248400481fb11de 0x25dc1f782c90122 0x15a42b289830ab6)))) (q (q (q (w 0x2dba06dcfb50062 0x21e45c2873b100e 0x7ec47780db09de 0x24449081410012) (w 0x15a44c1855b12ee 0x36ea004c0310aca 0xedc2ef83930b4e 0x212c4d087a51446)) (q (w 0x196436c8781109a 0xfbc560861b0d4e 0x156c4bb85651306 0x21e2048c0310ad2) (w 0x24841918717196e 0x23b457f889b0502 0x297c42685471086 0xef42f182df0992))) (q (q (w 0x1e743fe85ad0b52 0x2440ed8f190e2a 0x260c4cc89430872 0x156c2b489770aca) (w 0xa8a004c0090062 0x3eb2018cbe30212 0x2322048c2a31daa 0x36e4f789c50b5e)) (q (w 0x3761c481ff066d 0x349a07dc201066d 0x225a0c9c631014a 0x1bd447741958b3e) (w 0x239407e88ee841b 0x4ac0cf40fd841a 0x31c032420d814a 0x146c2448ffe818f)))))))) (q (q (q (q (q (q (q (w 0x92625583f68487 0x1ec44138675082d 0x35606a83bc84ab 0xa0627a81150579) (w 0x3c02146c7210925 0x3c1a151c8450032 0x5044de42ab8972 0x3e8c3828f66857b)) (q (w 0x224041894485bb 0x4b406f43ef81fa 0x135c3d38c9681bf 0x8dc53343f78f92) (w 0xbc54c441782aa 0x114634280fc883f 0xd6a22bc63f1fc5 0x4f437c445f8292))) (q (q (w 0xfe46c244658272 0x1cc6d943f9801a 0x13fc16e4497822e 0x12e63d2873b0eca) (w 0x3f213dc27b01f9 0x366c0cd41fb83f6 0x2c0225ecb890c62 0xedc703879d0d3a)) (q (w 0x136e13b80fc897f 0xe12281c67b1c55 0x3cfc4b643858ba2 0x147637a88d08a17) (w 0x23cc34180ad1ed9 0x2f402683a51872 0x1a0a293c4f111a2 0x62c0608815015a)))) (q (q (q (w 0x5b409281988a5f 0x160605e81b28afb 0xf2446886f11131 0x147628e83c88b0b) (w 0x1fdc2c186ed01f9 0x1fd43ef877f0b5e 0x1fc428e882f0de2 0x1112200c9450802)) (q (w 0x1fd40158531020e 0x201457586f106c6 0x24fc2ae829518d2 0x1b4a015c3c90a02) (w 0x12ec58c880f1092 0x20bc1e8802b01fa 0x6441487cd0a3a 0x1004280893f0d72))) (q (q (w 0xae1e487f711a2 0x2c6481a84b91025 0x3624454871303ca 0x15a437888290fea) (w 0xefc3e388d10032 0x10043e683c907a2 0xa56015851d105e 0x26ec58c835f0511)) (q (w 0x2ef47c287bb1152 0xf241e880191052 0x251401584010f9a 0x2352144c2950fde) (w 0x20146c482958de2 0x33f4033827706c2 0xac28e882f03aa 0x64414828901fa))))) (q (q (q (q (w 0x234213bc3c911a2 0x20046ae4583852a 0x113417b87bf106a 0x1fbc1ff840b093a) (w 0xa2407e828f07a2 0xf2446880191052 0x20bc2d786db04ee 0x201213bc02b0a3a)) (q (w 0xa3e2b48c691b12 0xac28e882f04ee 0x20a4200828901fa 0xa541e488d10032) (w 0x3f213bc3c911a2 0x18fc32088b3051e 0x147441780191052 0x9dc2c1802b0f9a))) (q (q (w 0xae4a283c90802 0x9de35d839b19f5 0x22a41b0869304e5 0xd7c2c288048513) (w 0x2dcc083811b066a 0x1fc435d83c903ae 0x75e1e78cfd0056 0x185432c82770529)) (q (w 0xf3c67e802b0792 0x18541e481d50512 0x75667e83cf0056 0xefc3e3827d0529) (w 0x3ed43f7851d105e 0x75407e802b0792 0xac0eb82948057 0x20ba015c9450792)))) (q (q (q (w 0x5c13541d58976 0x9ae23583ec83af 0x1b8213bc5d11c21 0x17141c2428982a6) (w 0xa5600c8e32851f 0x12a1c2c1bf09c9 0x11cc702404b825a 0xfb6005845a8793)) (q (w 0xe821ffc6491041 0x88c60543a18ce2 0x116e3258ad28803 0x1c0a235c6491a5d) (w 0x16b442b44e58736 0x8ee00a823a8a3b 0x64a0dcc1bf0371 0xbc407e41938016))) (q (q (w 0xbce17980fc85e3 0x3f20fac1f501f9 0xd8407e41f383e6 0xbde17b80fc86c3) (w 0x3f2176c2ed01f9 0x22407e408f811e 0x20e04180fc8113 0x3f2043c08701f9)) (q (w 0xa1407e41f983f2 0x8ae11580fc850b 0x3f2116c22d01f9 0x8d407e422f845e) (w 0x8ce11980fc846b 0x3f20fbc1f701f9 0x23407e41fd83fa 0x98e13180fc811b)))))) (q (q (q (q (q (w 0x3f2118c23101f9 0x9cc07e436386c6 0x9c613880fc84e7 0x3f213cc27901f9) (w 0x91c11e40fd84ea 0x9061238240847b 0x81a105c2470415 0x91c04a4207848e)) (q (w 0x9d61238366812b 0xda2049c2470125 0x91c1b24367848e 0xd9608a88ce848f) (w 0x185a1b4c5d31861 0x158c772458383f6 0xe941b083548b0b 0x2bfc17d88050512))) (q (q (w 0x1b4442685470636 0x160c37887f50d76 0x184c15986590a72 0xf3c4a2861703b6) (w 0x89c40242fb8056 0x1b3c2d3884d1c16 0xf341e587c71cba 0xcb457542278d76)) (q (w 0x1fd411387f1068e 0x81c03f87990de2 0x16143f782fb0c86 0x3a7c32c82b303b6) (w 0xa8c37a86130c2e 0xf2c01583cf128a 0x89e23d848108ea 0x185a151c2d10479)))) (q (q (q (w 0xf2c66041d383a6 0x2af423f8a0d100a 0x14042ae86f10fea 0xace4a287df0fe2) (w 0x1fd217dccdf1e8d 0x1dec41786f10f02 0xace15987f70637 0xcb6267865f139d)) (q (w 0x11d638284711852 0x2f0a159c2b31289 0xbe46e685e30912 0x4643f087ed100e) (w 0x13d46048e95021a 0x2512240c1411b8e 0x3d4c1e5431b8636 0x177c2d381531c16))) (q (q (w 0x1fbc1ec8b210ffa 0xf3c2c187cd0ac6 0x2bac3f886b70056 0xacc37a882f06c6) (w 0xf2e18d87f7128a 0x54c1e58f530799 0x32242388e43100a 0x168459087330ffa)) (q (w 0x1fbc45783d90c7e 0x20bc3fa85630fe2 0x1bc435b8aeb0f9a 0xefc1b185830dea) (w 0xacc1e7802b0f8e 0xc6c3fb80191052 0x74c11343bf928a 0xc6c3fb83cf0056))))) (q (q (q (q (w 0xacc37a81d483a7 0x25140e983bf0636 0xbdc0e28c4c83a7 0x73c3a441c5814a) (w 0x7560a98e4b075e 0x1cd4113c23103a5 0xc6e1b08f3106b2 0x3721dfc6ff1135)) (q (w 0xdc206ec6ab0256 0x69c1d481ab0712 0x18b438241a78256 0x1a8c3a341aba04a) (w 0x84011801d0632 0x266400c89908043 0xbcc17682988047 0x56e66a815a8633))) (q (q (w 0x5c009800d03a5 0x198c1fa861a801b 0x5e28090288027 0x6f21b8c4770791) (w 0x3d42f382db05b2 0x4cc34d86970d12 0x21e405682f70de6 0xc843c287391e26)) (q (w 0x3a3408384e708e6 0x76c0fe81fb069e 0x139c0098663094a 0xdc44ca864301eb) (w 0xfd423b847312b2 0xb662b385650b32 0x60a16dc0bd0481 0xc860b287330e8a)))) (q (q (q (w 0xf2e03f834f820e 0x96c09b82111e81 0x1f0c39d876502c6 0x42438387af07ce) (w 0xf3402083210222 0xc241e585350a0a 0x17dc28781db040e 0x102c4a188d105b2)) (q (w 0x25647c2892100fe 0x5c4bb89950aca 0x81e2b3859907ea 0x81c30c834f1d19) (w 0x26405680af1136 0x16641fa80a9094a 0x159c2b2895900fe 0xa43d440a989d2))) (q (q (w 0x250459a825f043a 0x1fc2058add15de 0x2a2057cae1177a 0x1e7c3f940a98cc6) (w 0x21e4057c2e9015e 0xb642fb850f0152 0x5c4bb89951286 0x15944ac859907ea)) (q (w 0x11cc07a40178ace 0x25642cc83f508ee 0xdc400b85670aca 0x2a60178092802f) (w 0x3d60858301063d 0x229a103c71d1bc9 0x1d7c1038d1b0b2e 0x7562e981d484bf))))))) (q (q (q (q (q (q (w 0xb66311862515ed 0xc7e046808703a5 0x14da190c6f11305 0x1bba1a7c59f07ea) (w 0x326433686a119c6 0x86c4e48a7b1df2 0x109c11a863c86e3 0xf2e17b827a846b)) (q (w 0x304a1e6cd931b49 0x10d21e7c5f303fa 0xf9e2398e030bda 0x1ada04bc141012d) (w 0xfec54c43f586c6 0x281c6e181d2884f 0x4c4559851e88e7 0x12961b086b688ef))) (q (q (w 0x107a1e6c5010799 0xb44120441f8066 0xc440a68f9f06aa 0xe940d8804c85a3) (w 0xd5c2db82788363 0x8ac14c427986b2 0x2864188822689cf 0x34140e94227943a)) (q (w 0x6dc0dd816d02de 0x14d60fd860689d3 0x12be2a184af0a81 0x241a29bc5fd0db1) (w 0x15061728d391852 0x7cc79a83a50909 0x136a2c2c8bf03f2 0x21e118808704f2)))) (q (q (q (w 0x9e61a982cf04e5 0x318a1e5c0890795 0x20ea2c6c39d0ce2 0x1292001c0030216) (w 0x2fe44cd44a58ad2 0x74a2dbc13f082a 0x2f406185e5840e 0x19740f486048bcf)) (q (w 0x3f20f4c65d176a 0x19dc11a41f583ea 0xa640f9827a846b 0x33c2116c22d00ae) (w 0x100a2f5cf5b0b3e 0x7ec30d4403845e 0x8b611682728bdb 0x17be18881331fed))) (q (q (w 0x1c2a16dc0c105b5 0x17e6142823102aa 0x36ea302c0590751 0x17b416486a70752) (w 0x32303c5d30b06 0x440e9460d8186 0x3c52005c0150016 0x13b41c840118462)) (q (w 0xe461f98f16802b 0x9c2309c06704f5 0xcc21a8c351059e 0xbc407446198616) (w 0x3a1a178c1bf0156 0x3c0a311c4030d4e 0x18b618482850466 0xa1c1d682d51675))))) (q (q (q (q (w 0x18be060824085ab 0x14231dc2d30481 0x54c3558a190d62 0x1c9414c405182d2) (w 0x4ac62783368c93 0x3ee1c480fa8caf 0xe42338c30b1585 0x3a121c8c2050116)) (q (w 0x9423281590e9a 0x56631781b2804b 0x9020d9c05b0c75 0x3bcc590446580b6) (w 0x9c247462f939a 0x27343ec8b210db2 0xdbe265836e891f 0xa8e77b8ff50545))) (q (q (w 0x2434382902510fd 0x2140e9463b8676 0x1a162d68eca8ce7 0x279a344c1511c41) (w 0x5b4159468b80f6 0x2b40418089032e 0x65e17b8e2f0b3e 0x3f2159c3fb0c0d)) (q (w 0x17c02a80fd83f6 0x2cca02fc42b0aae 0x7f413d442b83fa 0x100c5a741fd811a) (w 0x2c33b8d090246 0xc5c11786488d37 0x1a8e0058ef70be6 0x90202cc0591c15)))) (q (q (q (w 0x1aac03182d500a2 0x54c70581691432 0x7343244051875e 0x3047ad800d0be6) (w 0x155c0dd81cf00ba 0x37a0b4c00b0a02 0x5a206fc1bf0326 0x385c0a885570c0a)) (q (w 0x18c40df80df03a6 0x2c388854f0a02 0x38bc30680e681bf 0x64e17b8169837e) (w 0x38bc0b484df0019 0x174475f41cd85ee 0x54c26f80c3009a 0x12820e7c00b037e))) (q (q (w 0x130a16ac5ab099e 0xc3c273460582de 0x139e1aa83590536 0x13a2306c36118d5) (w 0x2c05280ab0752 0x1e942a38f588c93 0x7360df81cc8d8b 0x3c4c0b2887900ce)) (q (w 0x216468b8bee8dc3 0x21e2375c807103e 0x64e6b08c770326 0x1e9439d85470fa5) (w 0x374459186e08ddb 0x7460e88e788ddf 0x97c12c8aa51089 0x14042ad860b1386)))))) (q (q (q (q (q (w 0x139c5a542598016 0xd52273c00b0726 0x2c1d28299061e 0x2c2e98050861f) (w 0xdac1e4884480a3 0x12e440f8cd48793 0x125c608810b028e 0xafe2f882bf1b66)) (q (w 0x2c1225cc5cb0019 0x1bd44be45d18ba2 0x1be637d87f28def 0x3ab418881b119cd) (w 0xe1449a824103a6 0x6fc00680ad049e 0x6c600584ef039e 0x6c2127c6f9144d))) (q (q (w 0x6c600c815316ce 0xb4600c800f05a1 0x141c2e580590dc5 0xeda02cc00b037e) (w 0x103c10143859256 0x2bb40b144098812 0x3df480345079c1a 0x1eca381c95910f2)) (q (w 0x1704248417382e6 0xf6c22544918b7a 0x16f611883568897 0x3238cca131ba1) (w 0x2fa22cbc59f0b2e 0x256443c8f7d09a6 0x7d604681f48e4b 0x1d7c12f859f0019)))) (q (q (q (w 0x966005855b04b2 0xfc423e841d1955 0x30a2103c207011a 0x1dc45cd83bd0542) (w 0x4f409c879d0e66 0xefc1a58aa30e32 0x226c08989431332 0xc040778a0884bf)) (q (w 0x1d44a18539028e 0x40c0af81650086 0x256444d825f0226 0x35ec511880a81df) (w 0xedc5a08aed0f46 0x1b8212fc39b1c0e 0xa8655187330e22 0x201c2ef82490bc5))) (q (q (w 0x1ce439d89cd0f46 0x192469342498e66 0x65c044800d1972 0xbdc38881bf02d2) (w 0x178c43c85a70992 0x2652044ce730bbe 0x1ae465e85d31a12 0x32d436983930732)) (q (w 0x1e4c4e68e6d076e 0x22440387fd0f4a 0xa8408381170216 0x250c4cc847f1342) (w 0x25a2150c2fd1306 0x256415083018fbe 0x132417886e28543 0x19c2ef85e30b4e))))) (q (q (q (q (w 0x1c9455181650ffa 0xd2e00589430492 0x1ff43d289cd0429 0x26844cc8089100e) (w 0x260c2bf834b020e 0xc04150892112b2 0x28544d0408981de 0x156c37f8445026e)) (q (w 0x90a077c1130a02 0x1e1439984ab14f2 0x37b42c985df0bc6 0x26640778969158e) (w 0x169c3bf40ef8226 0x173a10ac153198a 0x4dc0338cc5158a 0x2684081815f02ca))) (q (q (w 0x2484089855b042a 0x1b1441d40ef81de 0xb0402180210a8e 0xef44e981650fc2) (w 0x1ccc2558243076e 0x164c2ef85e30f3a 0x26640778969158e 0x5ca010c1131286)) (q (w 0x74c2a981270982 0x11fc490837317be 0x9642ad89a1040e 0x2c010889b0a02) (w 0x864c180890602 0x844ac807f047d 0x40b540438226 0x34e439187410926)))) (q (q (q (w 0x1b4c35e87f3077a 0x5fc0c18cb50db2 0x1e742a38a45109a 0x79455188430daa) (w 0x44c0218009131a 0x601089991136 0x1c5c1b98b970bc9 0x592021c55b0a02)) (q (w 0x256403f80898492 0x11fc49040ef9286 0x9644d08043024f 0x844c180ef02e7) (w 0x17ac00640ef8002 0x724693898d040f 0x192452d89211b5e 0x268438885d300a2))) (q (q (w 0x4dc43c81bf04fa 0x26641248c1104d2 0x2c4ac85011286 0x3bc083836702e6) (w 0x601089830002 0x73c010cb670019 0x6000830080a3 0x3be1ed83fd0895)) (q (w 0x382c35881b306b5 0x2ba4006417380ba 0xa620d9c55f13ea 0x2c5a741c98016) (w 0x9660058518842b 0x11ea134c00b074d 0x2c2c342998016 0xd2e00587b28543))))))))) (q (q (q (q (q (q (q (q (w 0x18da1d3c00b0c61 0x2c1d243bf8016 0x66e005819a874b 0x319a1fec00b1e65) (w 0x2c61c441d8016 0x11ee00584d88897 0xea223ec00b2005 0x2c16743a98016)) (q (w 0x124e0058c7a859f 0x36ba260c00b1c7d 0x2c08744d98016 0x76600581d8821f) (w 0x29420dcc00b0371 0x2c25e45198016 0x13a600584e8897b 0xd42239c00b08e5))) (q (q (w 0x2c18c43518016 0x8b6005822c8633 0x9e22a9c00b0c0d 0x2c0d342798016) (w 0x2e00582b2834f 0x1bcc4d08d2b024d 0x6ea000c3010002 0x1ab434442b382e6)) (q (w 0x247c5088a548b0f 0xace0a982b28bcb 0x11e216ac6fb05a9 0x33cc2ee84f9081e) (w 0x287c3df88070a2a 0xf4c39987370e76 0x3bc03f8bad02ca 0x1c2434f8c8081df)))) (q (q (q (w 0x132c50f8a7b0a2a 0x3bc21d87330e62 0x3be03f8bad02ca 0x384c217842708f9) (w 0x4dc10c85de8877 0x866551815f0ffa 0xf9a14cc2770531 0x25aa00dc01b0b3e)) (q (w 0x166400643e78fbe 0x37fa23cc5c10922 0x1274763447d8ba2 0x19940fb827b0c36) (w 0x9ea0fbc28705e6 0x257a162c273058a 0x246a248c97b14d2 0x86224ec99708fe))) (q (q (w 0x29d423e45158492 0x41c213834708fe 0x10ea23ec55d0a2a 0x2bec10c85a7020e) (w 0x11f449186bb0492 0x244221dc55d121a 0x9ba23ec95b08fe 0x1bd457583610876)) (q (w 0x97c03a8d6a8877 0x24344b2896b0736 0x29e41c645998676 0x164c3c287330ffa) (w 0xe3617e85991382 0x45c4b2825f12d5 0x243417e838d0236 0x1f7c4b1425f8676))))) (q (q (q (q (w 0x139a2c9c019071b 0x2bec0a984cf1ae2 0x244c35d836115fa 0x1f7c1f38abd1252) (w 0x10ec29c825f1196 0x167e3ef894a8b33 0x10ec0d1843b0b32 0x9f44cb443b8dea)) (q (w 0xb540b245999272 0xb56265807f0146 0xf1c57d86dd1471 0x1aec55e8a9b0786) (w 0x22721e1c64304fa 0x3044089813700a2 0x21ec12480130432 0x134c1e189470102))) (q (q (w 0x642cc86430702 0x232c2ae85010a1e 0x32028c5390676 0x37f42e8806106f2) (w 0x37fc6d283cd16ce 0x256c55e81530726 0x1574280801900a2 0x14621d8aeb048e)) (q (w 0x369414785d10035 0x91c02881531bfe 0x64280855d15d6 0xb545f4401b8876) (w 0x1fc49c89630236 0x232c1f380518786 0x10ec00c853904be 0x68c00d859f0036)))) (q (q (q (w 0x112a00dc6f50036 0x172c02c825f85ea 0x29ec2048a0080b3 0x8642d586dd0c7e) (w 0x232c48c8841099e 0x2bf455e824915f6 0x14e423f86bb1536 0xa3e00c849d121a)) (q (w 0x24ec09b8e1f10f5 0x1c20f871d079a 0x2e042d1889d006e 0x14540838113068e) (w 0x243423e828f0492 0x14042ae8aeb06c2 0x291a01bc5d90032 0xe5c1ce84cf0b56))) (q (q (w 0x179457e8afb03d2 0x17c431f86bb157a 0x164c3ef892912c2 0x167c1f3847f1196) (w 0xde00d8539006e 0x2bac37a836104dd 0xde01b81e9855e 0xa3c32783c30b31)) (q (w 0x1c12137c0010032 0x42c5a5875d09fe 0x2a5455e8f19022e 0x794320853d0d76) (w 0x24944aa895312a2 0xdc00d801904de 0x924608426f8002 0x11c6fe8137051f)))))) (q (q (q (q (q (w 0x152c7c48107113a 0x251c4ad898f00fe 0x6c280855d04de 0x142023c001006e) (w 0x14e42cf847f1196 0x11c00080370032 0x25ac534898e80a3 0x6c023805112b6)) (q (w 0x246a023c001006e 0x25ea028c97d1a56 0x37e410b426f9a56 0x78447680f514fa) (w 0x9bc0f285f10e1a 0x203402886431e0a 0x211c46587650a8e 0x1fc54d8175109a))) (q (q (w 0x316400080190a72 0x11c00080370036 0x1460238001149e 0x14462c86f50921) (w 0x401b801b008e 0x86200dc0010de2 0x74a01bcaa30e66 0xfc42cb85a5109e)) (q (w 0x41c1a38b811c06 0x158c5368b97006e 0x1f6a01bc5010bb2 0x183424d40478fbe) (w 0xde0f48037008e 0x1ba4557824106b5 0xbc09985ef0e6a 0x2d9c0068d1f158a)))) (q (q (q (w 0x54c5cb80431bfe 0xdcc00c80090b16 0x14042b18c05048e 0x1462ec80370087) (w 0x94412986a102b5 0x3acc54a831d107a 0xef443582e50362 0x1cec2a38a7b0fe6)) (q (w 0x2134420839d0f4a 0x24a454d86bb157a 0xdc2b187df12d6 0x14e44658019071a) (w 0x11e02880470936 0x11c15780f30085 0x6e000801b006e 0x6a01bc2f303e9))) (q (q (w 0x6ea000c0010de2 0x72200dc34d05b6 0x1a0c25b404382de 0x5e00b8c16808f) (w 0x8fa028c10302bd 0x3ae42388e0d1f5a 0x3d62058acf0b5a 0x10a099c1ef1e31)) (q (w 0x3cec4a284c3017e 0x137c061804d19b2 0x2f8c14681828087 0x1ce452280791cc6) (w 0x1e146d98497101e 0x374c08988430f06 0x11b422d40bf83ca 0x1cc46c189ef01b6))))) (q (q (q (q (w 0x56e4058eb881b7 0x5943fe8e0d0885 0x404c09d81031546 0x25dc4cc89430226) (w 0x11d20bac00112b2 0x45c0858fad1056 0x1bbc0a090231292 0x1e044d0871105fa)) (q (w 0x25dc4ac840b159e 0x25a44a189990002 0x26540ba889b0fbe 0xac79d80108363) (w 0x19f45ff84fb07f6 0xebc388834f108a 0x7347be40118e2e 0x169c008402b80ce))) (q (q (w 0x15dc4df8107131a 0x25dc205894300a2 0x2684388802b12b2 0x42b887df12d2) (w 0x7a64c181751136 0x211457e867d0c01 0x169c07a8487099e 0x25644bb89991286)) (q (w 0x1f7c4b487110002 0x1b820f7c1751136 0x5d444d89590206 0xd3c2e680108207) (w 0x7d61f781cc8023 0x444c6863f0e06 0x4ec0f78103020e 0x248438b81e9027e)))) (q (q (q (w 0x1e044d087110362 0x5d444d87df12d2 0x265420589830ae2 0x464ac800112ee) (w 0x1bb42d4884d14bd 0x8cc2ef85230bc6 0x2a8c490879d0ffa 0x25644a18113008a)) (q (w 0x25da022c00112ee 0x58a081c0010f02 0x250c49081410492 0x18e20bac00112ee) (w 0x5d411983af0246 0x365a0d8c6770b4e 0x44bb89210282 0x184353831483d3))) (q (q (w 0xebc68a863913ba 0xac0d881e90466 0x40c4d086770e22 0x226c00087df12d2) (w 0x464c18011008a 0xa3c09f813b03dd 0x9f44d08f851242 0x44bb89831332)) (q (w 0x1164a189590022 0x2b9c2678203047d 0x2b3c28e80451ec2 0x250c4ca840b0c86) (w 0x1fc00089771332 0x1164c189590022 0x304a044c1130111 0x1c5c0e489451d32))))))) (q (q (q (q (q (q (w 0x1c041558175118a 0x268433b8ff51cb2 0x1142f985a70b5e 0x1f7c4b4819d131a) (w 0x22444d89771332 0x260c4ac801100fe 0x13ea0d8c9430002 0xc5409681ef87f6)) (q (w 0x3ba47fa83af128a 0x7a438b81031342 0x25a40ce898d0362 0x25dc2b889990fbe) (w 0x1fc044889b008a 0x44c189590022 0x27f429f40119286 0x1ccc3988a61138a))) (q (q (w 0x25dc44d811302ca 0x116462340458002 0x29140c141038022 0x3a404c812d8daa) (w 0x19c0e184f105ee 0x40c38f816510f2 0x226c089801112b2 0x50421e8c468207)) (q (w 0x4400089771242 0x1b2c15a838a833b 0x6c628889f10692 0x2d8a0f4c3ab1bd5) (w 0x21140f483fd0536 0x1c1423884870362 0x4dc09f8a3b12d2 0x2aa4083811b0216)))) (q (q (q (w 0x26644a1816502c6 0x169c0ce80110382 0x44bb85b50b66 0x3cec1fe420388b2) (w 0x71427882f11712 0x268410180671efa 0x7042d3819d0de6 0x7d2081c0110206)) (q (w 0x46c4b487170362 0x11640b2419d820e 0x40c03f889b0226 0x256403f820312b2) (w 0x40e0088c470206 0x10744d0829b165d 0x11411986f3080e 0x27ec4d1869d132a))) (q (q (w 0x29844e289ef13fa 0x248409b87330e62 0x44c7b98f7502ca 0x44ac89771136) (w 0x2ea022c1030022 0x21f406b80d9095a 0x1e6c3d089ef0e52 0xe743b782fb05ce)) (q (w 0x2ee35d8cc7072e 0x21e40ce81970d05 0xa6c35a80990176 0x1c14393859b0ede) (w 0x45c0858d3312d2 0xe5c11f81070236 0x250c7b08cc7073a 0x1140e089591332))))) (q (q (q (q (w 0x194449086bb0022 0x11600089770206 0x52479d83ef0389 0x440228c468133) (w 0x1e740ee8f18808b 0x42c3828f671696 0x3d84663823f022e 0x26644a180bb8d76)) (q (w 0x40c000895912ee 0x1160088c47008a 0x21f432c866d0d2d 0x1b1442688590da2) (w 0x1dac66387051696 0x26644a1889b0226 0x13c403a806d0206 0x1fc7be82f70022))) (q (q (w 0x44bb8959008a 0x16fc225406d8d76 0x734178809901af 0x25dc328892100da) (w 0x1fc03381030002 0x1147be84f112b2 0x460088c470022 0x28ec238809d0259)) (q (w 0x5942da85b300e2 0x335a022c11308b2 0x70c02380b90186 0x2b141f8804510f2) (w 0x57c4b48565183a 0x59403384ed023e 0x442d7898308b2 0x226c08989431332)))) (q (q (q (w 0x1072022c00112ee 0x12343e7406d8466 0x1e740c185e301aa 0x1b545518a451446) (w 0x44c2d485ad0112 0x226c02289a1014e 0x44bb89991286 0xc02022c0110872)) (q (w 0x260c27681c11506 0x1142d389770b5e 0xc8a044c0010022 0x1c45bb8eb9020a) (w 0x32dc52d84d88133 0x4ec04c8879037e 0x5940af8137027e 0x3dcc49087170492))) (q (q (w 0x35842d389991286 0x26843ef89690e22 0x44bb80450112 0xcbc23840998022) (w 0x9240b18a3b013b 0x16a44cc89430326 0x2244d087110b5a 0x25a4004898d12ee)) (q (w 0x4400080450fbe 0x2ffa05cc099022e 0x121c35588450cfa 0x24409b8471143a) (w 0xd9c0ba824902c6 0x169c4cc89430172 0x268438885ad0b52 0x1f7c4b489770112)))))) (q (q (q (q (q (w 0x27205cc001008a 0x13aa034c0691f5a 0x64c0b481e505be 0x2e4033806910f2) (w 0x1c444c68d610132 0x16b43ef89690012 0x25dc4cc89430b52 0x26840008011008a)) (q (w 0x22462340458112 0x5dc022c0451306 0x26644d81130113 0xef4368866d1559) (w 0x27bc3ce884d10fa 0x3b843be8a610a8e 0x47c4b48009131a 0x268435d8bed073a))) (q (q (w 0x260c27689991286 0x3dd409f80110132 0x25dc44d80450226 0x2644c186f30002) (w 0x13bc17b8cb68133 0x103453082a4813b 0x2de417d82e70f3a 0x1c60388b770e0a)) (q (w 0x13b40c982f101ad 0xa6c41b40b990f2 0x149c5bb824116f2 0x2e41b3807306b2) (w 0x19c03888791712 0x278c09b813f047e 0x13b44cc89431eea 0x70400089770022)))) (q (q (q (w 0x248404489830132 0xe5c1ce8393088a 0x1c64d0804517da 0x1c60388089014d) (w 0xbea039c421018d 0x3c9437287050f36 0x250c4ca80db0466 0x22669b89211332)) (q (w 0x34d43c484cd00d1 0x250c0448bc300d3 0xbfc08581171332 0x25dc4d086bb13aa) (w 0x244c680450002 0x44038811b12d2 0x11c444182fa8113 0x22409f8a3b0e0a))) (q (q (w 0x26644a1809d10f2 0x275417f810b022e 0x244c680450d76 0x248404c87170022) (w 0x44bb89a11a6e 0x226038811b12d2 0x291c3828d831da9 0xe5c04484251696)) (q (w 0x125417f89d5073a 0x1144cc89430d76 0x244c6810b022e 0x44038811b12d2) (w 0x22600089771342 0x22b40e086831505 0x44044898309da 0x46c4b481070132))))) (q (q (q (q (w 0x1146cb408980e2 0x251205cc00112ee 0x8d40368233006e 0x2ffc35c89d4806f) (w 0x2114253867d08e2 0x1b64cc89430b9a 0x2de452185ff11d9 0xedc1de8cdf0582)) (q (w 0x1e942a389cd044a 0x178440387fd0ff6 0x121c2388bc3099a 0x1d5401b899500da) (w 0x24846998b770e2e 0x4dc0a0813f1476 0x26644a181930172 0x11417f810b022e))) (q (q (w 0x244c6800112ee 0x46c4b487110022 0xde044809900e2 0x263401b81e50e29) (w 0x1c408d89690012 0x1a2008c0450022 0x44053403785fe 0x2b7c36f40118112)) (q (w 0x1a65028180808b 0x2d1a036c68d181d 0x1da45238c290d7e 0x2263cb87f280e3) (w 0x74a04cc1e3092d 0x1c6c0b140b9829e 0x1e247d68faa818f 0x50415e89491056)))) (q (q (q (w 0xcb45bc40d585fa 0x45c0858b7701ea 0x3dcc4a482c301da 0x31a06bc2fd0282) (w 0x10545e1832f0492 0x3dc3be40c79b8e 0x209c79682230cea 0x3ae43b38a4716ee)) (q (w 0x50a06cc5f105fa 0x1b64796884d0f26 0x3de17e865b0652 0x265a081c4cf15c9) (w 0x5240e941138552 0x46e113814f044e 0xa4208fce090899 0x1e742d584cf0a8e))) (q (q (w 0x2a8c57d8afd109a 0x4b635d85e51536 0x1da47068b6909cd 0x9242d584cf0f92) (w 0x42c55e8afb15fa 0x25c44a685e5025a 0x24541b086bb0032 0x4496897308fe)) (q (w 0x11fc48a84a50022 0x584000895d0022 0x454880010022 0x244a6412d8022) (w 0x25cc496896f04fa 0x50e000812d12ba 0x24b44a6807f057d 0x19040f28ab512e6)))))))) (q (q (q (q (q (q (w 0x32a433980e682d3 0xb7c27785e7037e 0x1e743f983bd10da 0x1c5c0b485691806) (w 0x50c0f288a5111e 0x644b88ab5122a 0x4008812d12ba 0x58400080111522)) (q (w 0xe0a073c0010022 0x39e073850f0002 0x102c06b8dc701a9 0x24344cb899d130a) (w 0x41440540d58282 0x14409d813f01ea 0x288c0e8815a81af 0xedc3cf87a308aa))) (q (q (w 0xedc613815e820b 0x35fa096c79d0e66 0x4407386f507c6 0x1e2401b84d48287) (w 0x3dc3b380d90fa2 0x263c00680c7094e 0x241cc8aa5031a 0x41c08b810b0ad2)) (q (w 0x256c0768e07113a 0x35437f80511b8e 0x265c4ce82fd0282 0x50c4b58923130a) (w 0x1bc400c890d0fbe 0xde07380110dea 0x14600c878112f9 0x732063c78101cd)))) (q (q (q (w 0x21bc03381bf0362 0x169c22c8e1f02c6 0x145c08390131122 0x3cd4215897a81ab) (w 0x139c4e6886f19ee 0x1f94033807b16f2 0xe741cb8b770e0a 0xc347b08545137e)) (q (w 0x145c08b810b01aa 0x102c35d90131122 0x2af206ac97f1262 0x1d406cc70509ce) (w 0x36203ac45902ca 0x4ec09f8075022e 0x24c44bf80d5026e 0x39c37a8051018e))) (q (q (w 0x3d3c008803706c2 0xd8437a80010872 0x68a000c011006e 0x4063894f094a) (w 0x601b80110dea 0xf2c43d82491c3d 0xd54355831b00a3 0x4141c9808106c2)) (q (w 0x1f7c4b584a512b6 0x1bd44c2899d006e 0x443788001128e 0x204028407581ce) (w 0x1d2028c9470fbe 0x12944ad80511e72 0x44c287df12d6 0x1bc437a803706c2))))) (q (q (q (q (w 0x256c2058acb0022 0xdc3ef896b094a 0x44cb86f5130a 0x39c00886f10032) (w 0x196c32f813280a3 0x1c144e787fd0ea2 0x3d408b84cf1016 0x4ec09f81eb01ae)) (q (w 0x12944ad840b00a2 0x265c4ce87df12d6 0xdc0008947130a 0x4400c86f10dea) (w 0x6474d400181ce 0x1460a18011006f 0x440288f8516a9 0x1d600080e70286))) (q (q (w 0x3564ad8009131d 0x25c5aa40d78de2 0x1d40a180e701ae 0x14602880010022) (w 0x440a186f107cd 0x1664000405180a2 0x4400c89910db6 0x1d600880190dee)) (q (w 0x7944be85af0e29 0x254c00489870dea 0x44000801900ea 0x271c5de407581ce) (w 0x33a204bc3c11ec6 0x366325864d1716 0x2ef47b384890ed1 0x1cdc39c87bf0f46)))) (q (q (q (w 0x190c03f8a6302c6 0x3d62da85b30816 0x4ec09f879705b9 0x1fc05d80f508b2) (w 0x2ee073800100ea 0x2ea07acddf0021 0x443c080f50762 0x21cc0e940bb81ce)) (q (w 0xa07ac4ef1ca6 0x3e541de82dd05ca 0x2a6c42687a50a8e 0xe04c84591daa) (w 0x25ea07bc00918b1 0x39a082c0f70dea 0x377c66580010006 0x2ec06381050c82))) (q (q (w 0xe008800100ea 0x31c001900b0021 0x19bc20880448007 0x1f7c00140458b6a) (w 0x4400c8e9b0007 0x28ec081847080eb 0x14745678099051e 0x190c03f8003133a)) (q (w 0x39c03a840b0002 0x26437880108133 0x4dc2d382d88133 0x30447ae86270c56) (w 0x1ee439d89c514f6 0x251c5de83af0f86 0x102c04c83c1078e 0x407380750c86)))))) (q (q (q (q (w 0x358a03ac00300a2 0x4403a80998006 0x280420280f480eb 0x21ec41686750e2e) (w 0x1cb43f9809117de 0x1e7439987fd102e 0x17c405f8c03113a 0x256c06a85690c82)) (q (w 0xdc000894712d6 0x44028800300ea 0x16a417f400181ce 0x4437880008007) (w 0x404c80108003 0x12640e940018fbe 0x16a42d682c68023 0x1461158352806f))) (q (q (w 0x84443d82f704e5 0x2462e282b280eb 0xc9204cc37f03a5 0x339a05dcde90d02) (w 0x1c4400640bf874a 0x13840d940c78176 0x5340e940d582a6 0x3d6188845e81cf)) (q (w 0x75a082c6251db5 0x18140e4410b8852 0x30c26f804d074a 0xd240ca800c822f) (w 0xe942c081d28267 0x5c44f880ab014a 0x3a3415c40ab8e2e 0x165c2eb8f5b0896)))) (q (q (q (w 0x433840ab8156 0x100c2c18f5b0392 0x42f9831706d6 0x73c02c82068287) (w 0x166000815301f2 0xf3c35185050079 0x56e0008ff51dd2 0xb3439580e3038d)) (q (w 0x74c04982410a9e 0xacc0b98061199e 0x14041fd85d11c16 0xc2405f83a502a6) (w 0x174470740bf8002 0x4c40e985010a56 0xfd2071c0010252 0x5ce2ae81698002))) (q (q (w 0x12820bac131084d 0x201c3758c891016 0x190c39c873b0f46 0x2d2c3618cc682ef) (w 0x3e9c7ca8b9b16f2 0x177c40387a50e76 0x16bc7b0876d0ed6 0xb220c0c9431332)) (q (w 0x64e18781838a56 0x65609b852909ee 0x65e00083631809 0x254c4a78d891221) (w 0x68e39781c8833b 0x2c9a0d8c0010ef1 0x272419f41b38322 0x71610d83b70f36))))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,53),(1,6510305367),(2,207993875794555024665588318212),(4,15369674953),(5,77077470577609395661078568),(6,14631420108),(8,68916741670850387210453124),(9,125908377247908),(10,1013430876867469472),(11,1031448024021835924),(12,2040039),(13,4665503911648129457602633107906601),(15,18790662149),(16,972895730838110358),(17,876646),(18,49183545462248624233640705936926629909),(21,9150566955240403566601),(22,515044718533180521813973803150),(24,123627313031446087346757661),(27,59485508650031222471748629415198269506),(28,117112150016204),(30,571996005891846866384056254519),(31,59243416400315122732539956),(33,41210895595382668150459099492113334417),(34,4686022490507453284431),(35,74961702841850857367634065),(36,8117540287063797243956),(37,8043753310768690602117),(38,7674624745370176069774),(39,12101532540045925842961),(40,7010591510958326538280),(41,114860940812422876234367042),(44,567041525614722248163533684881),(46,126457260597391),(47,4645221509601186605065140856848424),(48,896320791733747847),(52,194065748672524),(54,140202431094974),(55,99135754523020228232028167),(56,262470492037476332792990515244),(57,7637857361310388387975),(58,76773578686007688514822160),(64,139649050722388),(65,79723788034088),(67,7416419880578057297960),(68,8523161617),(70,110510113595432),(71,110510650499112),(72,569520428081629025431142531113),(73,900795251014271017),(74,109960827576361),(75,38387195238940657974796329),(76,8523413693779380682884),(78,9150490370406500933672),(79,2301997),(81,436900845800726548),(83,17114792032),(84,900801848285380649),(85,2832506376084213563665117738055215559895842961),(87,2109625644654222114604203486027793),(90,8117504253867792375965),(91,9371851293243634425982),(92,100615448576132),(93,1148544912465666238),(95,38219950105277692800379990016473268265),(99,77077544355573548006752413),(101,2751643665),(102,972894630654926900),(106,557140121031371559899413872797),(107,1121513413660147784),(108,38387342844427242545274953),(109,5699671566227285349614145916911638),(110,1130498624762978356),(111,5172581492572484710212749510189108),(112,7748194937404992988558750296588350),(113,1031442526463631509),(114,7674638256168252833927),(115,968374535333134468),(117,959370085729984564),(118,3959873558),(119,21103644626026188149678245775436750868),(120,1932099221427920925),(121,123709488275657),(122,104465886920851),(123,1121522215591608392),(124,127008962437172),(125,8449410521610939695156),(126,8449401510561984184360),(127,311992928758686608703602655273),(128,1143993478645358614),(129,3837359658831538864136),(130,115457101795687592563761191),(133,8523377664984241242311),(135,1148544913069760644),(137,76775275948592059533156393),(139,62568663457102344116945041),(141,1148519072331235368),(143,562200970610843167242043062822396444033078),(144,959351393092788276),(145,1148548762098712766),(146,86321663205428),(147,16644489343),(148,117107988783156),(149,86321663090740),(150,1873598612338262036),(151,117108525670452),(152,117107988668468),(153,64382900799802073301549201),(161,1040457422434115624),(163,25994340335139282386731012),(165,69219305176157872622583941),(172,4665424676533369262663500282511401),(173,631419243951244394770937077800),(174,382851049779789832),(176,136903559741526),(180,16711876648),(185,136903627808808),(186,8449581681490281930804),(187,695760689384330146688862273577),(192,74958086725998728567922717),(193,8449586183987713450036),(194,8191210138977971642510),(196,1117016417478754461),(197,67103057689934427164221585),(198,986407079945412756),(200,12013690932),(201,4645209129595371502675754820476980),(202,69219010019233398178349079),(203,136903493492776),(205,1148513574035103796),(206,69521499670006188980494408),(208,1148544912465666193),(209,6420241646957322469428),(210,156141053255692),(211,9408699751442496397364),(212,1002837821979234539651082035266),(213,14943393970311716192260),(215,186922681647133),(216,959353042360238227),(217,986406525827440692),(220,77077212061951150754242612),(226,3837386676580274069545),(228,12483674284),(229,34087612088337),(230,981871040161447976),(233,9798992004),(234,9408807852129016610960),(236,571993588077150698958384193668),(239,468399103009685509),(240,10920940921525658525704),(244,8301967178909223223446),(245,53332622893126),(246,125907840344228),(247,9261296968078413955205),(248,23690125380),(249,95118829191208),(251,628943061641164679669790122024),(252,90718635196456),(253,125905154768936),(254,8449514110450958114856),(255,95118829854772),(256,125905692565556),(258,125905155432500),(260,2621617),(261,1026915284114505769),(262,66497856775238581174181940),(263,10920936402533539455012),(266,140204578291884),(271,16644030560),(276,6004321182859828938078344638955526),(277,100617059360808),(278,56221839806623085169639464),(279,127005338427432),(280,100616522227752),(282,1148544912062472232),(285,77077212075463598836686900),(286,819750800901324841),(288,1035923583015108649),(289,102769025321353052380839956),(290,1035927981531652230),(293,3800484190580992712745),(294,38387232159432809294143496),(295,2751627281),(298,65139433208091310841994807934703960110),(300,103915527053364),(303,8191178624776166097041),(304,1121499673590276148),(305,101716034101288),(306,123157517164640),(307,15237474523479968129046),(308,140200551833772),(309,671110017394835484),(310,62871559093888341176107143),(312,6789194543930004275240),(313,828759099600830504),(314,136351858475049),(315,118761685901447),(316,57128534202866953104949288),(317,828759099466383400),(319,6510329904),(320,47834460512285),(321,3837138962656239206408),(322,101717106917416),(324,100615448461398),(325,1121500773102043188),(329,1751958533391704108),(330,9187478466036428816584),(331,38387453524891685003911241),(332,972895730904744068),(336,7859141735599918260276),(337,9408879935012694573097),(341,127008761323727),(342,1121515618521759816),(345,569519521387264314459261501481),(347,1040401338749870088),(354,69520023849412203543560232),(355,59485508650031222213458178638443257922),(356,125907236134964),(357,963870384339034166),(359,12819341489),(360,9187446923794593243177),(363,34087612104721),(374,11879702568),(377,11879686184),(379,11879456808),(380,186922815889476),(381,1819630179841818641),(386,549494685581328457),(387,140204511453359),(388,12282388532),(389,12550823988),(391,828762948428464278),(393,8117540287062052216884),(394,77078245336349749439611014),(395,127008962355252),(396,12483698728),(399,110510717607976),(400,17114595424),(401,193520556679185),(403,450406695202791453),(405,103916265316404),(407,55531847393297),(408,846777896962129972),(409,846777896961998900),(410,828760198978109492),(411,846774597487591476),(412,846777896022474804),(414,14362132566),(416,175925551816721),(417,122113314174698170788184105),(421,981902929958609095),(423,8449581680390233628820),(424,472950223541218124266982146088),(430,1121515609998917704),(431,136901614297140),(433,136901613223976),(434,871612556682229075378531115037),(436,1148536116775272598),(438,1396146124343336982),(439,1032474032877278137742098857990),(440,8377266591294229977744454587965481),(443,103915392827547),(445,28991725588),(446,28723593324),(450,9194422292),(451,103916399468596),(452,103915459944500),(455,1148536114761842854),(456,69218419471201666581176372),(463,4685968444562810036279),(464,38387896246749454301323311),(465,38085074311363111413989420),(466,12819292332),(467,1148515222295814196),(468,17114325164),(473,14056905430107952029764),(479,959376132037197876),(484,9150625517982573060309),(485,828752501121523752),(498,46731190501388),(502,7674683292164526555269),(503,1116972981668618280),(507,29961965646353113882593929260879361990813391798288),(508,1031444175261040773),(510,67102135280663800793243798),(511,4021840609816753848364),(512,31435871780660140451487751),(521,108202698242201285713911815),(523,968374537145409671),(524,807160482324201356930176049158),(525,1013428127953821748),(530,67076987658281),(535,122060287959187),(536,1035945575865450695),(537,828757449729155124),(538,1035941177416278150),(539,77077507525141292794757254),(543,31435797944143150066507784),(548,1010273923920893840564498743340),(549,8191178622027387027601),(551,446468079780808867878660240621650149703686),(552,1031427681042202664),(553,7969930299075065339973),(554,3449113),(555,13134568225872584286281),(556,2302079),(558,3837283095438648573960),(562,1035923583015182377),(565,32946918338680239438708780),(567,136904499511396),(568,15053020595190753755202),(569,534855084593230303423527796868),(571,9187446939737511731252),(572,8449622218285310992597),(573,1013428127551529143),(575,1040439),(576,262474421747415905180771082281),(577,38387896273771601955577897),(578,855785096552300596),(583,1878056025899728940),(585,1121518367771648213),(586,8523595838),(591,116561655931021),(594,1121513418693992488),(596,108211478896886720404004943),(599,1540278906820091926),(600,14094852773211485651023),(601,6936696433976699617332),(602,14227914836),(604,122609976590540),(605,1026874047126208553),(606,77076695566629534834950196),(607,59377789100054),(608,9408970011955728621740),(610,108202919607636518232317959),(616,846777897297674292),(619,262472305868950137102397882384),(620,12483698833),(621,828753601908244520),(622,1121499673590530100),(624,68010268680581851062206621),(626,572010484828921878),(627,1000311169082473475808432742440),(628,67102393526067036201074820),(635,828762946817654836),(641,1040449724912885926),(643,119996218102232283311390724),(644,11437445230550092996630),(645,8265105185167567921172),(646,2150190459327278751542655389589525),(652,968384434159108228),(654,3837359664329499680776),(655,1121496923536261172),(656,828760199582089268),(658,7047484996355489955892),(660,828762948495392820),(662,13134550210374361554989),(663,5030594717594445920247897218326673),(665,8449437545956878884916),(666,8449437548705657290792),(667,208914256535621),(669,1022420481855488052),(670,6778363945),(672,122112945239815046927032358),(676,77078245444445487419154622),(678,1022418281489924148),(679,118208037281844),(681,9408870920117192917032),(693,8412688192242478899252),(699,311992023466405062169342427144),(702,8117414157133615882292),(703,16644833407),(706,67706635124487806859509800),(707,1022439175633887367),(708,1121500773101920308),(709,15436906723),(710,210015244574767),(711,1013431976379195542),(712,1148536114828992564),(715,121510330744989),(720,3837386691424822042692),(721,68916741670855888258367620),(731,3800421137434477232135),(732,8117535783463565893684),(733,8449437548707335872564),(734,6789226075723526103080),(737,1148541614467752086),(739,1013423728363749521),(740,1148538315999994006),(742,140204377366732),(743,1148554259388358860),(749,8449437545957482864692),(754,4686022490508124348489),(756,968391031362986036),(758,1062975419294580776),(762,972891882211819653),(764,968374534258720808),(765,3837251564192466804774),(769,7221260807318735326679160785797124),(773,9408956488511255027847),(775,9187437916044307701812),(776,8781681617762845589669),(777,828759099465596937),(780,846779546632224820),(785,1148544913472086056),(790,1148544910853832744),(791,1878201162441334828),(793,311992929939422362203222278210),(794,69219010019235597269631028),(797,14943123754333335764996),(803,572010484828979255),(804,77077212075463599038013581),(808,69825297309751),(809,8117526774614707970100),(810,4501460464282242752585),(811,66497856856305024539598900),(816,1639370194458083372),(820,9408839381174766108724),(821,846777895552704564),(826,1648386740299874350),(833,136354543165644),(834,1585320400987480081),(835,1031448572971753524),(837,180759194819677270514990202889),(842,1261109063014842376),(844,1031441425005322292),(845,9408879931164336685096),(850,990910679572701236),(864,12685009052),(870,959370087072161844),(875,22885122156),(883,125909249400884),(891,136904633532512),(892,18857926673),(893,2629913),(894,8449568153646620778548),(896,140203706269883),(897,74960780162312020108755014),(898,1823994134176776196),(899,1842008532686258180),(901,828762947891413044),(903,1769972931565568044),(904,140202431127709),(905,136903694671924),(907,117110270566547),(918,13209309965838315200559),(919,842263300809064500),(922,1126024165952250003),(924,3514649),(925,3547417),(926,3579060206902842671112),(927,8449491592452016078900),(929,3350811),(933,3547421),(935,3252517),(937,3350821),(939,3252519),(940,1261144248527691796),(943,1148536116775346377),(944,3481897),(948,14942340130748496445506),(949,51682885214227),(951,1819512527466643500),(953,8449599694789078458420),(954,53174799168555242284179674804726677508),(960,8523620439),(966,3137847),(967,31133049971391631775309844),(969,3547447),(970,3416191),(972,468399103009914888),(978,3547457),(981,3252551),(982,188022327394323),(986,6510215216),(991,3481929),(994,81922139791442),(996,14610298737421724516418),(999,262470492148165809933201719312),(1004,27985092628),(1009,3837386685926659776550),(1012,15302664292),(1017,21475172369),(1025,3210116313280856645670),(1029,193520556679241),(1030,3449189),(1032,2924897),(1036,9408969982263881269300),(1045,436896997912944662),(1058,136354073264332),(1072,46732666912788),(1083,31133418946813199999688726),(1092,572010484829167636),(1110,1013427027905683604),(1111,454916894383251529),(1116,828762948495523990),(1121,3800484190580992712726),(1125,7181353014),(1134,237501021790281),(1145,855785096552194183),(1158,1491011),(1159,9371972920119111884869),(1167,14093884496543895789647),(1171,1148544913942175945),(1175,3726625153939578953733),(1178,936844940499099788),(1184,1540287703248609299),(1186,136349240836228),(1195,12101960385859286540329),(1216,1121496369283653686),(1221,1531279404750774345),(1225,12618144960200965808201),(1235,257520847315925582022751428616),(1241,210015244501054),(1242,1540282755446382614),(1243,229254953082957),(1245,3416421),(1247,423386198426435592),(1250,3383639),(1252,3383607),(1253,4161200150),(1254,3416445),(1255,7248552016),(1256,23690428524),(1264,1265563178176782358),(1270,186922815889428),(1271,3383679),(1285,3121200),(1287,886396504000112941366606348311),(1294,1148519072331612310),(1295,3416405),(1296,13134550210374361784393),(1297,3514721),(1299,153934379515921),(1300,3449173),(1304,999917878962102407),(1307,21475876919),(1309,1842020080779714564),(1310,136354541854775),(1312,1860020734655873062),(1315,262470492037476332793191841836),(1319,139654687866976),(1329,3837283095438648590344),(1334,972895731106521223),(1337,1071971074282225837),(1338,1144032512986611838),(1340,3514709),(1341,3383655),(1342,13134536697924534214661),(1343,186922681532445),(1344,12988021090697735634960),(1350,1265541735216627734),(1352,136903559987286),(1353,3121509),(1357,3113087),(1358,47834460299286),(1360,1017935026518900883),(1371,136903425769556),(1372,153935319212039),(1373,3375166),(1374,1040446),(1375,2629929),(1380,25502253147),(1383,53332421566534),(1384,139651399090231),(1386,3375231),(1392,3449161),(1394,3837359660480806305800),(1396,1013430327178879126),(1397,136903627808952),(1398,1787965339640979460),(1399,3449129),(1405,8188076126),(1406,8188076112),(1409,262473514794756239832910438404),(1424,27985092676),(1432,3121495),(1438,1878060425221546052),(1443,999486),(1445,1819524075560099884),(1448,21542944876),(1450,136901412503606),(1456,819740899793092629),(1459,120411020517526),(1464,1715926989070213149),(1467,1787965337157812228),(1468,1783483730447679532),(1469,186922815889437),(1471,1878068120661958733),(1473,119687567288488912432414768),(1474,153934379532305),(1475,3837359660480806289416),(1476,936844940499099784),(1478,2629754),(1483,972895731106570441),(1485,122414069741461539915972614),(1486,5704671252),(1488,136902620020791),(1490,8412616117598292582454),(1494,46733807747080),(1500,123160135065756),(1502,12101528030948740333609),(1504,25502031949),(1507,9371594577066536345673),(1509,900805693085909013),(1510,10957834409676634619940),(1515,972895730301067411),(1517,1860056471401062438),(1521,119996218165282677155143698),(1524,53331682820104),(1527,108211847831768195333365839),(1528,279253416017051656),(1529,2793753),(1530,1265558230038773780),(1533,2810153),(1534,3579091732649990234134),(1535,1148555359906676919),(1536,423386199433068564),(1538,136903493492920),(1539,69824693288980),(1540,46734747287572),(1543,140203706245310),(1544,153936527171606),(1545,1031448573777313925),(1549,1035941177416278183),(1556,1819512527802261548),(1558,2150175607069896720337864199553028),(1571,16644841598),(1576,1711543788449021997),(1581,116558702747783),(1583,125909249663177),(1584,884784),(1585,210015244632126),(1589,136903627710648),(1590,40135395975188),(1592,8449626689444714070101),(1594,153934379589637),(1595,1117003217700716560),(1596,130870057179807956064346120),(1599,176477455179783),(1603,153937332281349),(1604,193522570109019),(1605,170428463505427),(1608,15237402456538739040278),(1615,1823994134915096582),(1617,999917878962176023),(1623,3113067),(1625,940872514931344502617597902914),(1626,3113019),(1627,74961075566961964667256977),(1628,136353871487108),(1629,1720444884831576111),(1630,421967749342159459622661963987299036446724),(1635,69827176415294),(1638,53331213058065),(1640,25502195757),(1641,1765480330611507246),(1643,1117016417478811854),(1644,7674638256168252850309),(1645,153937332477957),(1647,21475205137),(1651,968378385771675814),(1654,1148544913740849353),(1655,8191210155471317213326),(1656,990910129817288852),(1658,1116978478018371666),(1659,208915397386285),(1660,21475876923),(1663,1010197459362780702218998349890),(1667,25501769773),(1668,1148555359436914878),(1669,10920940921525859852293),(1671,188567720722440),(1672,10367538570177045381128),(1676,24483625863555102978187268),(1677,1148538315999994054),(1679,67707889651730002742575252),(1681,37887298265750795507885342006801834129),(1685,123709488275639),(1686,1711554781082427469),(1688,186923755413509),(1691,69825498636343),(1692,1819512527466668073),(1693,127008761110703),(1696,186923084324932),(1697,2302014),(1702,1747456585514975276),(1708,3837138962656239206417),(1712,136354073288905),(1714,208915397386317),(1715,69825498693694),(1717,4160913416),(1720,122408425186410819356295234),(1725,119688342092277903713206338),(1734,436900846740586518),(1736,6510329939),(1739,53332622893078),(1740,115154243070420634778779670),(1744,129757876101284),(1750,1531279404348022813),(1763,53332421566486),(1764,25503989805),(1765,1531276106215890964),(1766,1540278906820018231),(1781,8301967182757513920662),(1784,8449599694789078581381),(1786,8523409190731657060485),(1790,972895731106570390),(1792,1400686560898859058),(1797,999917328870719671),(1798,1787969188669833225),(1803,1040453574143393927),(1804,217728806289454),(1807,153936527015953),(1810,123709488177287),(1813,1071983719337238694),(1814,1396185707164614678),(1815,7563957791726800871560),(1824,3113051),(1825,15090697706924220629047),(1829,1148518522240155798),(1843,32040113279987428408877073),(1844,127001042673703),(1845,436900846740586551),(1849,193520556646417),(1854,18858287124),(1857,1396163716931960851),(1858,6004316231099598000573751083728900),(1861,2576128491667288936085707345477676),(1866,130870131074887135841935401),(1870,436899197473169428),(1873,262470492037476332790507159556),(1874,1819630178432114729),(1875,99135754568063921825587268),(1876,1022632168259496368033604354070),(1878,999917878961954963),(1879,7416370328338242347144),(1884,119687567288493311217205314),(1885,262473514794769751731304177668),(1892,130857387704455),(1895,1012738319093439253098075930628),(1896,1531279404348096589),(1897,4665484110048257434146167671890056),(1898,153937466695687),(1901,1720444884832075831),(1903,1040432131183337622),(1908,140203236565190),(1917,855785096552431751),(1922,136901412257846),(1934,436900846740611092),(1936,13134550211474074664996),(1938,153933104422919),(1941,1724912745834659862),(1944,1022421581367271574),(1946,1008906931979452512),(1947,1842018981268070406),(1948,1144014920800567422),(1949,136351724003460),(1951,69824827531284),(1953,136349911523349),(1956,1144000075715485717),(1968,51682885574663),(1980,1261055728110870545),(1982,136352864796681),(1985,3837386685926659776553),(1986,463918595274367017),(1989,8486511133005321936967),(1993,7674764365205163180177),(1994,175930383654953),(1995,175925551816745),(2003,21475205161),(2009,17614360242809067532587891706348871684),(2012,855784546461073543),(2014,8781690634858846077128),(2015,1040435979809603719),(2018,32038674262801896899411984),(2028,23690125317),(2030,968378385838825650),(2031,968375087236792383),(2036,1148544913740849359),(2042,140203236565127),(2045,851274898043265171),(2064,139654822748346),(2066,1824004582758588422),(2073,2629740)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2752651 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x73e00082051825 0x7460c881290669 0xeda0bac00102e9 0x17c42241d78f46) (w 0x153c0058711128a 0x226c097872f0632 0x7ec00985cf0a02 0xa7c0d2405f8002)) (q (w 0xef41c98c29037a 0x6963d2874b076e 0xea419b83770379 0x198430a829b0d5e) (w 0x213440586d90cb2 0x208c07181a5100e 0x155c5cd805d0aa6 0x17dc09b8139027a))) (q (q (w 0x25644cc833b121a 0x173c0a180090a02 0x17c0be81fb0026 0x1b0407540e38002) (w 0x155c0318945048a 0x140419d800b1972 0x7ec00985cf0286 0x3f2005c00102fa)) (q (w 0x40338f7d05ee 0x18c071816280c7 0x2e004805f0016 0x202c1ca839907fd) (w 0x1e8c40386d9076e 0x1ce439d809f139a 0x25642fb800b0e66 0x260c2bf89a10012)))) (q (q (q (w 0x17e23f8c468017 0x291a005c9770016 0xe6440580e3813e 0x1cc439d8c91100e) (w 0x4bc0c6802b02c6 0x266419d890d1136 0x371c07685390ae2 0x260c4ac81411056)) (q (w 0x40c071402b8002 0x844110806302c6 0x266419d890d0fc6 0x5044158dc701da) (w 0x1dd2031c9590816 0x1ff43d289cd1a0e 0x4242f187b5100e 0x58c00f815f088e))) (q (q (w 0x504076833b121a 0x1b64405846a81c7 0x1cec04f89cd100e 0xac03180e30e66) (w 0x17dc0ad89950816 0x14e44cc833b121a 0x20ac6e38d371342 0x244ac800b0282)) (q (w 0x40e8402b9306 0x38e6488aba80c7 0x21043798a9b1341 0x5044ac840b1922) (w 0xac51e80090016 0x19640a084be81d7 0x28f407589951b42 0x4015800b03f6))))) (q (q (q (q (w 0x1eb425784188017 0x1eac5bb84fd1d06 0xae0a0833b121a 0x15642c78ae908f1) (w 0x288c0d4854081d7 0x1d6c3b189c917b6 0x350c5f88165004a 0x243410d8643049a)) (q (w 0x41cd807f0676 0x420d857e804b 0x1f0c4ab855681fb 0xa0c2fd8c79026e) (w 0x37c43c84d305d2 0x1fc10d86430ba6 0x24280800b12b2 0x3f44d0841b1306))) (q (q (w 0x15240c640df8002 0x3ba433b82a30d8e 0x268406f89950792 0x4bc005833b01fa) (w 0x3a9206fc89b0002 0x24343cd87311736 0x3f609e81390676 0x1b1c40c812902f5)) (q (w 0x6f407e83710d92 0x101402e81c50726 0x18740be813706d2 0x17600085d30c86) (w 0xa4c36c880b1a99 0x1cec04f89cd100e 0x1740b18bf10e66 0xcec23f82751342)))) (q (q (q (w 0x86c4ac807f1332 0x2c00480df0bee 0xefc0d981d280bb 0x172c65c8e170aae) (w 0x17cc28083c9039e 0x25dc02e89950002 0x268465c85c280bb 0x260c2ac817508fe)) (q (w 0x18f202ec97700ba 0x15e0498057085a 0x18c06684c10c21 0x9d4155803d062a) (w 0x26847fa8ee90546 0xc5c33c81cf1a6e 0x3e144ca85f30676 0x63400689590016))) (q (q (w 0x14e42ec8571069e 0x4097800900ba 0x18e45c4823c807b 0x15e7de8ec900ae) (w 0x19ec33c82590265 0x70443c84f100ae 0x50419d839b05ae 0x26842f981cf025e)) (q (w 0xf44c185390de6 0x2c02e8f85132a 0xf6000800912b2 0x1747c282b71329) (w 0x2c004895900fe 0xefc40c831480af 0x3fd477482a304ea 0x14e419d80571342)))))) (q (q (q (q (q (w 0x2c02e8f85132a 0x401e800912b2 0x136c16788f28017 0x4118828504e6) (w 0x5340aa81d2807b 0x15e2ac80eb02ea 0x418482371f71 0x4cc04a806480bb)) (q (w 0x7a411b80c50862 0x4bc0cc816f0392 0x40a781c10b36 0x1bf401e894480cb) (w 0x7ec142845100c6 0x400589210612 0x25dc02b857e812b 0x2b92062c00b1242))) (q (q (w 0xda443c840509a6 0x1fc097815300b2 0x26544ac80950c86 0x15c4c1800901f2) (w 0x166000800b1242 0x2ee414380bf19e1 0x18421a83bf0482 0x54c1d7838f06d2)) (q (w 0x15c18480f90012 0x164000800b1242 0x25dc04a80c51342 0x45c177804280af) (w 0x3ec0d880ab074a 0x226c09b81bf025e 0x6044df87030cda 0xc2436d85af052e)))) (q (q (q (w 0x102c2ec85390c86 0x2c49080f9132a 0x256404a807f00ae 0x2512021c0010012) (w 0x211402e830703de 0xd3c0c687170336 0xebc184812f01f6 0x166000800b1242)) (q (w 0x27c4e6846b0db1 0x16444d80310e66 0x15c42fb80431342 0x11c43e485390bb2) (w 0x250c2058103159e 0x2654321851d1332 0x15c04a807f01f2 0x2c490800912b2))) (q (q (w 0x195c4a240318002 0x1c5c2cd830900ca 0x1dca021c0010382 0x166c6f584e90072) (w 0x409780170382 0x1cc4279826680b3 0x3cec0b183fb0ca6 0x10c12c8059026e)) (q (w 0x166c00b83a50d06 0x2654184812f01f6 0x256404a807f01f2 0x248400480570a72) (w 0x401889830016 0x1660bc88448087 0x162032c643015d 0x1a0c0e181b70b8e))))) (q (q (q (q (w 0x135c4e68bc080b3 0x298c39985b50b66 0x722055c163137e 0x24a02cc3a500b2) (w 0x3a466b80391be2 0xb415a80bd0186 0x16410082f5066e 0xc2400480171f26)) (q (w 0x70c278800b1242 0xf5c5de40178002 0x1c144c984a907ee 0x34e44e28a7b0f7e) (w 0x11743988737072e 0x41c0b28d6b18da 0x4dc09d813f002e 0x10c03288790156))) (q (q (w 0x250c4cc850f0bee 0x102c04a864300fe 0x2654004895900ae 0x260c005892101f2) (w 0x260c62380010062 0xa642cb400b8062 0x428080490a9e 0x943258482802f)) (q (w 0x347a012c6bb0c86 0x59409b810716ce 0x1fc00b81771822 0x247448d8911122e) (w 0x1404486801908fe 0x15740ba81730012 0x5e00586f50016 0x4c53a8dfd0041)))) (q (q (q (w 0x140428786f10102 0x5c005855d02ea 0x5e0b4800a8027 0x25344bc802502c1) (w 0x25c42fb80090de2 0x245400b800b0032 0x1a4c11640218026 0x153419a86150616)) (q (w 0x35ec7068d6b020e 0x27245118c8b1016 0x331c1db879b0f46 0x1bc44bc86bb0736) (w 0x18c34c81d312e6 0x40fd800b06c6 0x25b41568915121a 0x4c00580210ace))) (q (q (w 0x25e4378800a805b 0x159c4b6802d004a 0x24544b88021055a 0x2c00c85f70026) (w 0x6747c580e28027 0x860a0839b09ca 0x9641c382ed0459 0x2f1c3da40258002)) (q (w 0x1b0416282df05ee 0x1bc406b8985004a 0x159c31a80190bee 0x7ec03181d3002e) (w 0x400583630d32 0x4c00c8021004b 0x2c00b8567032e 0x102c2d781ea8043))))))) (q (q (q (q (q (q (w 0x246c4888917004a 0x65c00b85670042 0x5e00580190026 0x1bda010c0f70015) (w 0x191c00c80211f0a 0xe6c009800b002e 0x2437881128043 0x6400980170042)) (q (w 0x272475440218016 0x331c0ef8b4a804b 0x26fc3b484711476 0x16bc2f28acf0206) (w 0x1aec321840b00fe 0x24744868f05005b 0x24445aa80191236 0x8400b80130012))) (q (q (w 0xa422640138016 0x1ee43ad807704b6 0x18c01e81d2802f 0xc2437e81fb08a2) (w 0x86000800b06be 0x25c403f81770d29 0x24b4465894d12f2 0xa2a014c0010676)) (q (w 0x36441c98d8d026e 0x35c35d85af198e 0x2bac01080290bee 0x4c1af80090de2) (w 0xc6000800b0032 0x16bc04b80d90059 0x1b040c9402d8c86 0x137428f860f1e72)))) (q (q (q (w 0x143c018802d0102 0x2bac38980210052 0xc2437e80090de2 0x2c00c801306be) (w 0x133c06d40318002 0x16bc6e38c1117fa 0x24e44a98997032a 0x2400c80290062)) (q (w 0x1c4c1af8aeb0de2 0x4009800b0042 0x13dc0c183a48013 0x1bd43898f350516) (w 0x2c1af83090dfa 0x2600080090026 0x2e03e82e9134d 0xedc3cd869d1481))) (q (q (w 0x1abc07d4013968e 0x123a010c0010dce 0x177c13f87fd05ca 0x144c08e8eba8053) (w 0x14a018c4f513da 0x1f8453c87a51096 0xc600185e30062 0x1ff43d28fa7091d)) (q (w 0xa42d68031100e 0xce429d8c708053 0x16c33e84c68063 0x74c28c800d00e6) (w 0xfcc18f85751972 0x14e42a9854f0c66 0x7b42d389a11332 0x337a01cc00103f6))))) (q (q (q (q (w 0x11c479b8c2918fe 0x16a47338c090ed2 0xe44bb814109ea 0x12ac26489990646) (w 0x242ef89690bc6 0x12f201cc47f12b2 0x31dc021c001037e 0x26844ac803910f2)) (q (w 0xe62f184c908fe 0x10c0df823b07dd 0x169c01c8e7310f2 0x26842f185df0992) (w 0x123a01cc00108fe 0x12600489690bee 0x12472188250c5d 0x1e9439d89cd1b92))) (q (q (w 0x17dc01c88070ffa 0xc201cc00912d2 0x3b452340318002 0x16a4733809f0732) (w 0x24344bb81411ef2 0x1fca024c9211332 0x14e43198579171a 0x266448683230092)) (q (w 0x1262f185df0956 0xe9c0df823b196d 0x13242d3804910f2 0x11fc4d085e30bbe) (w 0x4490890d0072 0x32d46e483428093 0x1cec4e68ab90c76 0x201c3fe8fd90f4a)))) (q (q (q (w 0x15432480e480af 0x6b43344059837e 0x6e466c85db0866 0x8ec02c80a903a6) (w 0x21e41d38043037e 0x13242d389591ce6 0x15c2f185df0092 0x244b4847f1342)) (q (w 0x243401c82751332 0x32f201cc0011242 0xe5414f8139003a 0x57c0b289950732) (w 0x1ccc49383b7077a 0x2e744bb879d0f16 0x25a414087d907ca 0x1a2a024c9990012))) (q (q (w 0xe6414f81390eb2 0xedc1de815f02ca 0x1f641f2879d0e66 0x11fc4d0804912b2) (w 0xdf2024c00912d2 0x90c3e78a790916 0x3d0c0244059944e 0xe444d800912d2)) (q (w 0x2a3201cc90d1242 0x9ea024c15f10c2 0x9dc25c40658d26 0x317c34381d31462) (w 0xe1c30c40738002 0xcc39f40778002 0x8b413d81d30256 0x7ec2a780770632)))))) (q (q (q (q (q (w 0x11fc55b40338002 0x6440e9407d8012 0xc6419a81fd045a 0x22746048077020e) (w 0x25e40a0828109ea 0xd8c3788c6b08fe 0x1de000807d03f6 0x11a409b808b0201)) (q (w 0x74c35683f30aa2 0x4518854f00e6 0x1243568ca2812b 0x2542178f4900e6) (w 0x25e426485a70ac6 0x120410d85e30bbe 0x644ce899700ae 0x1bc403e807708fe))) (q (q (w 0x31ac16589228093 0x401c83630de2 0x11a4045886280ef 0x2d9c34881370196) (w 0x8141f983f90c36 0x1ab45368b9703a6 0xe42b1854f00e6 0x16ac02c40738002)) (q (w 0x2bec73e8afd0b62 0x248c35d807316c2 0x244c03b891d0de2 0x10e448680490012) (w 0x260448a40738072 0xe4486804900e6 0xbdc30981648093 0x33341bd887b0e76)))) (q (q (q (w 0x2b4423f80331e92 0xd8c37881690ada 0x1f400485d903f6 0x2fcc6e540738002) (w 0x161c006407782ca 0x127c05680930c2e 0x30449a8b8919b2 0x2439781c909b2)) (q (w 0x24e0008021037e 0x1044e68f370891 0x83c3cc81d30eba 0x153c04981db040a) (w 0x202c321807f0bee 0x169c2f184cb0992 0x408380570bbe 0x18cc2ba80771e92))) (q (q (w 0x39cc40584cb10f6 0x25e402b85e30bbe 0x11fc089899d132e 0x1cc5d086f100fe) (w 0x124486801900fa 0xbdc43140738072 0x2bf436084d3058a 0x15b435d80310066)) (q (w 0xd8c37886b71246 0x244c488801903f6 0x400485d90072 0x27c5a58d428063) (w 0xb40a390251822 0x190c077810d0232 0x24d410281a28067 0x132443181bf014a))))) (q (q (q (q (w 0x8740e98ae50016 0x840198041081e 0x24540838b610a9e 0x190c03f802d01de) (w 0x244c01c80191236 0x4486891d0012 0x1cc488803116aa 0x1cca005c0390092)) (q (w 0x860b28be906de 0x74a016c0010721 0x32ba018c0850116 0x504240864b1b32) (w 0x41c440338436 0x10600081fe8073 0xcd2024c0010661 0x421940738002))) (q (q (w 0x1f6000848480ef 0xcda042c0010665 0x419c408b8002 0x25600084b28127) (w 0x4a204bc001025d 0x4098409f8002 0x2a60008190814b 0x802055c0010611)) (q (w 0x410240af8002 0x306000832a817f 0x1372062c00109a1 0x414540cd8002) (w 0x36600084f681af 0x147a06dc00104b1 0x413040df8002 0x396000852081c7)))) (q (q (q (w 0x14a2074c0010a49 0x429940eb8002 0x3de000854e81df 0x15aa07ec0011031) (w 0x400241018002 0x45e00084ba800b 0x162208ec0010541 0x42c841298002)) (q (w 0x4c600085b8825f 0x176a099c0010b75 0x409041398002 0x4f600085e88243) (w 0x19a20a1c0011d09 0x40cd41478002 0x56e000866a82ab 0x1a520b0c0010d0d))) (q (q (w 0x4352416f8002 0x5d600086cc82e7 0x180a01fc001007d 0x407c41778002) (w 0x5e6000870a81f3 0x4920bdc00104d5 0x41af41258002 0x60e00081b88303)) (q (w 0x4aa0c8c0010625 0x4106412b8002 0x65600082c88327 0x7ea0cbc00106c5) (w 0x40fc41998002 0x676000857c8337 0x7ca0d1c0010509 0x422841a58002)))))))) (q (q (q (q (q (q (q (w 0x6b600085348353 0x17b20d8c0010b09 0x42fc41b38002 0x6e60008476836f) (w 0x3720d3c001034d 0x407d40dd8002 0x716000865681f7 0x311a000c0010c59)) (q (w 0x11fc4c241cf9e7e 0x2c4c1800b0de2 0x74437a805e83a3 0x74609581d280bf) (w 0x74c2ca834b0be9 0x157c712801509c2 0x70407b85c509da 0x76e2b08168802b))) (q (q (w 0x1d4c383821d0285 0x24820a1c119021a 0x2c02f89170dea 0x28ec68789408017) (w 0x2cc44c9405f8e0e 0xf4c02f84710da6 0x1142db878f07b6 0x17e03f84f50d76)) (q (w 0x13d40a18bfb1d9d 0x5a20a1c10d0232 0x74a0eec0090ada 0x54c18741df833a) (w 0x25a463586f103ee 0x5f436080f90012 0x6b40cc803d02f6 0xf600581a90346)))) (q (q (q (w 0xe4c6c6813701ad 0x25ac2d78d671b22 0x25a437a86f112be 0x2c004803d12ba) (w 0x15ec2bf8632807b 0x177c0bf84ab091a 0xdec3fe874b0bc6 0x260c44d87d907ca)) (q (w 0xf40d681071286 0x36c19d85391196 0x68c0cc82790456 0x5ee00581a90156) (w 0xec01780650365 0xdd406b814d026a 0x31ac37881f70392 0x9e411580db02f6))) (q (q (w 0x66407c80ab0012 0x2c0d181ad0352 0x7241ba8fdc805f 0x28a428d83d1032a) (w 0x6b40838a9b108e 0x68c0cc82790456 0x311c00581a90156 0xbe01e802f03b6)) (q (w 0x1b6401d86590365 0x268453c884b0236 0x25dc4c1888913da 0x2c0d181ad020e) (w 0x29fc04d8b028077 0x211c2468a290f9e 0x2a6c25585ab07ca 0x2bec465892d111e))))) (q (q (q (q (w 0xcec2fb888915fa 0x2c0d181ad020e 0x142c35d802f007a 0x77421c81ad020e) (w 0xec13c822b01b6 0x68c0cc803d005e 0x19600581a90156 0x123436c82a708d5)) (q (w 0x29e42d685e31096 0xc78e83e50ffa 0x25e444e87d913da 0x36c0328947130a) (w 0xec37882790456 0x6a40cc80ab0bee 0x2c0d181ad020e 0x25da01dc03d005e))) (q (q (w 0x68c0d68107039e 0xf4017803b0016 0x6a017c03b0dea 0x244b4403b8386) (w 0x35c1c98d42807b 0x252c03f815302de 0xf4017818118d6 0x289a032c00b0012)) (q (w 0x1d6204dc0791a22 0x3ab40e941359e6e 0x54c2e28e250296 0x704048414b88f6) (w 0x6fc7a14015802a 0x16ac26780590036 0x35c42d385b108b2 0x34e443c8afb15fa)))) (q (q (q (w 0xcec29c88cb05d2 0xe5c01786bb1286 0x2af41c9835519ce 0x3e403281530156) (w 0x1b4a02cc00b1306 0x16635d80591416 0xbc00580f90075 0x26c00a8f428123)) (q (w 0x844048887905d2 0x54c2e28ce706aa 0x2ac02c8abd0726 0xbc032800b01f2) (w 0x1642af814a802b 0xbc00a864312b2 0x5600580f9132a 0xbc2fb80f103ad))) (q (q (w 0xe3c2e9801a80b3 0x21e40df812f075e 0xbc07c80ab05d2 0x24600a89a10016) (w 0x177c2558d2d1965 0x287c4e68a230bc6 0x2441dd879d0f46 0x14e446580591136)) (q (w 0x544a1800b0676 0x212a02cc0651306 0xe8c44d8cb501e2 0x17dc17082e50122) (w 0x5419d85391196 0x1940058059005e 0x16c0c280fa8123 0x3e4055824102aa)))))) (q (q (q (q (q (w 0x22a02dc02f0016 0x6140de80bf030e 0x16c20b82d303a6 0x54c0ea81c701ee) (w 0x174c00580ab071e 0x6fc193889a81e3 0xe3c2e980f10036 0x1641c98091025e)) (q (w 0xbc07c80ab0bee 0x544d080650016 0x41c07d8f4280b3 0x162032c00b0156) (w 0x5600a89a10de6 0x16605f812b0115 0x2462d81330749 0x5e407582410016))) (q (q (w 0x54c048c0d701b2 0x540c0802f01f2 0xe4c09440158016 0x3c60048ab681d7) (w 0x2420a5c01512ed 0x2c0c0802f01f2 0x1e54083812c8123 0x2a44048828901de)) (q (w 0x2c055814b0302 0x1e044c140ef802a 0x704274414b81de 0x32dc0c4819c829b) (w 0xb7c17488790b8e 0x9b40ef417b8382 0x2c05583eb0b3a 0x19404d41858382)))) (q (q (q (w 0x1a0c00d814d10f2 0x8440e080f9030a 0x5ec00580ab06b6 0x2ac02c401b805e) (w 0xbd465b40598016 0x3ec0e5812510f2 0x2ac1c983a500ca 0x6a032c02f0016)) (q (w 0x1a0c0dd401b80b2 0x30406d81ed05a6 0x2ac1ad801b0137 0x6e27681c10016) (w 0x21e432c8b510fe5 0xfcc095802d0c36 0x6c79d802d817e 0xbc00584ed00ca))) (q (q (w 0x3b544c9844e8037 0x211c39d89c515c2 0x434369884d1082 0xbc03f840b00be) (w 0x11635d84f5008a 0x5347988c5f0d05 0x4e40998f3b00bf 0x2564276801b00ca)) (q (w 0x250c35d80ab008a 0x266400580f9132a 0x3bc27a814b19ea 0xa1c232401b807a) (w 0x614341814d0376 0x70401780f900b2 0x26c00580ab06b6 0x70400580ab06b6))))) (q (q (q (q (w 0xb4017404589da 0x114099805e805b 0x13b4032802d1e76 0x33d400d864312b2) (w 0x3e435d814b132a 0xf427a802f0016 0x1b46b0401b81de 0x17340de402d875e)) (q (w 0x74c34b816d0cc6 0x19fc02e82cd05a6 0x2c1d780ab06b6 0x2bc0f685cc808b) (w 0x2ac1ad815500b6 0x17d202cc00b075e 0x11402dc161086e 0xebc07c805900ba))) (q (q (w 0x3cea022c00b005a 0xb4022814f00b6 0x17dc21c80291136 0x26644a1802f01f2) (w 0x542b7800b075e 0x2400d89a11306 0x8200ac0ef007a 0x40c23881430b6e)) (q (w 0x102c321851d159e 0x260c00a895900fe 0xf427a802f0bee 0x2c07c89951286) (w 0x268437980ef1332 0x16bc6cb40158036 0x24437a813712be 0x54077800901e2)))) (q (q (q (w 0x2a7409c88908013 0x1e0404881371e6a 0x540c080ab0dea 0x6e07780090016) (w 0x3ce454e81391139 0x2ac3788091026e 0x2c00a818101de 0x732004c01b0012)) (q (w 0x2f404181b502e2 0x74a005c1bf02a2 0x1ca00ac09f014a 0xa6052801b8336) (w 0x287c4c589b701c1 0x11545118364805f 0x1e743cf87a3143e 0x74c03b83a4807b))) (q (q (w 0x2ac0a980f706aa 0x3f7a022c1b70346 0x66c04940598156 0x16e0ba81d3014a) (w 0x74202ec22f0a05 0x2044405405f824a 0x274440540659442 0x1b5c53f406d8cb6)) (q (w 0xf2a041c3df0cb6 0x2e00581d30336 0x177a048c39b1acd 0x11448c409b83e2) (w 0x66c073409f8012 0x6dc02f80df01b2 0x2e9404d40a5832e 0x158c57580911226))))))) (q (q (q (q (q (q (w 0x15fc05281970d6e 0x2c43140918012 0x3dc59087bb009e 0x246c4888ba50c7e) (w 0x169c23f809f1226 0x1adc2b180a50122 0x15fc0cb801915d6 0x38bc691400b8012)) (q (w 0x6fc17b84ef1da6 0xa241d280d6809f 0x24606680e3034a 0x36c11583ab06a5) (w 0x11fc48a80ab0122 0x2e2bf81970016 0x5e41ba90211835 0x24470586b301ae))) (q (q (w 0x301c2d384f302a6 0x224c08a80ab15f6 0x162c36d89611232 0x2435d81970032) (w 0x163414d82ea8123 0x1e944f783a50772 0x210406b84e70eee 0x54c6b884d3109a)) (q (w 0xd740368afd1536 0x232c25a89131252 0x26e0cb86bb15f6 0x1e941c980d30771) (w 0xdec04180d70f9e 0x222c0a98afd07ca 0x27e49289111796 0x28a44068d3102ed)))) (q (q (q (w 0x35ec3a78a9b108e 0x2f61e28304815f 0xf642f8863f015d 0x2fe5b88a9a815f) (w 0x22bc05e80af112a 0x16ac2d8809b013e 0x158c00c809115f6 0x1adc23f86bb1196)) (q (w 0x2c2bf819715d6 0xd5c11880148123 0xa4144809b81b2 0xe5c1dc409f8156) (w 0x13e43a1816b01a6 0x11c41f2817f0f9e 0x20c08a8dad035e 0x2bf4644809f12ba))) (q (q (w 0x288c48f8a37122a 0x1e943a589ef1452 0x213442088471096 0x25cc44786bb1536) (w 0x244496833d12de 0x242bf81970016 0xbe4f7802e8017 0x15fc4b680a504c9)) (q (w 0x20c05f88908107 0x1adc4af8563129e 0x25b44bd819715d6 0x2e00580090afe) (w 0xa52041c56302d1 0x2a048c4931772 0x2be004809f822e 0x11ca05ec009022d))))) (q (q (q (q (w 0x2fe2ae80ab0372 0x1ccc3988393005d 0x24c40a9816f01ae 0x2c03f857f12fe) (w 0x257c4a7800912f6 0x60416880bf18d6 0x2bc005847f122e 0x27c4b6400b8afe)) (q (w 0x2632005c0090016 0x8ac45c402f8012 0x8c477d409f8346 0x39410540af8346) (w 0x3063c0800a817f 0x36c10580351269 0x2ac06f808501ca 0x168a01ac0090302))) (q (q (w 0x4a400a40d38d62 0x3244082834481c3 0x2c0a089c913de 0x25f456a80e78736) (w 0x3be35d80c10032 0x3cd404dc0ab0135 0x60405580c10052 0x84450789b281e3)) (q (w 0x4dc06b83570726 0x27bc53d81810156 0x35c22c816281af 0x25f4005897b0be2) (w 0x3e600480c10032 0x1fc07c873102dd 0x3c43208c05129e 0x25f407789170302)))) (q (q (q (w 0x3044bd89830032 0x7c01540ef8012 0x3a2a00fc1411572 0x13d44bf89311da2) (w 0x25ec077895f0016 0x38b2015c0090182 0x257c35d84f51c02 0x2c060814101de)) (q (w 0x16341108f2a81e3 0x314407883030056 0xe6c3cd88410fae 0x25f42f880e70ca2) (w 0x25ec0a089830032 0x2400580c10d76 0x6c43e280de8057 0xac48b89830302))) (q (q (w 0x2c077895f09ea 0x62c06d40e78182 0x39404284ef074a 0x57c03c810710de) (w 0x22442d3845902c6 0x230c54e89b5129e 0x60405589c501ae 0x257c01589170be2)) (q (w 0x39c320800b01de 0x25ec4c1801912fa 0x1dba015c0090182 0x3e5466d8ed50356) (w 0x1e6c39887d719f2 0x24c407384250056 0x257c35d897b12fe 0x24060800b01de)))))) (q (q (q (q (q (w 0xae00487e90017 0x47438b80b9013d 0x2a05cc0ab0052 0x2a4c22b40c18dea) (w 0x1ab404c40d78d9e 0x37d421181d917ae 0x35204cc4ed0abe 0x3560e085c50abe)) (q (w 0x36c1fe80410115 0xacc7df823903a6 0x41c55e839319ce 0x256403f83d9175a) (w 0x3dc0e0804501aa 0x25a40a980ab0b8a 0x106490800b1a56 0x1d6443c80990075))) (q (q (w 0x68c3d2873b0fe6 0xe4c02c884d19ce 0x1047a18abd1536 0x24840558d2b12d2) (w 0x11fc37a800b0b8a 0x25da01dc02b0016 0x318a01dc03b0182 0x27bc64883451cd2)) (q (w 0x68c09340419392 0xd143128c62808b 0x1664e489ef1922 0xed43bb82fb05d5) (w 0x1f5c67b8ed10ed2 0xe8402c879b1082 0x1aec1cd81410056 0x19442d985b509ea)))) (q (q (q (w 0x187c40140998076 0x1e4c28440c18c42 0x3b6c1cf88591d16 0x210467b8d650182) (w 0xe6c0a085f100b2 0x194427a802b0d76 0x3fec09040598076 0x16c00a81d301ca)) (q (w 0xe14138405b8052 0x3a40d282f3020e 0x8c40578393074a 0xa405c8f3b00b6) (w 0x11423f89210156 0x16602c809880b7 0xbac65d878d06d9 0x50435d83b505f6))) (q (q (w 0x1da43bb839b0076 0x1e6c4208d6519ee 0x16cc02c89950082 0x5041cd86510b6a) (w 0x1aec4a189990056 0x10601d805b12d2 0x24c03e819b1e75 0x3cea02cc0af00be)) (q (w 0x17c06d809f0036 0x6e05580af00b2 0x24c79d85bd00bd 0xe940d2803900ee) (w 0x10449080ab0036 0x16c4b484f519ea 0x82a00dc03b008a 0x67c0e2808b0562))))) (q (q (q (q (w 0x1ca01cc009012e 0x52020c009017e 0x22b41f4846100c2 0x2ac0b980470062) (w 0x1e941048cd8808b 0x30c2e3884d1e76 0x70c0228cd71536 0x2af41c9808910f2)) (q (w 0x2c00d84ed0aca 0x2afc7d34045824e 0x3b54002404783c2 0x2bbc22a8d0b1c3e) (w 0xba43f9824f0f3e 0x13c429740598c8a 0x36c1d5805910f2 0x226c0e0859b0072))) (q (q (w 0xe628780ab1286 0x26ec3b08f210451 0x1ccc39b81e707ba 0x1dac7b08be316ee) (w 0x1663ab807f0c8a 0x1ccc0b1813b17c5 0x3a2c32d83d5167a 0xe741cb8b7900b2)) (q (w 0x1aec2128039157a 0x1144ac864500fe 0x266400d803b0056 0x49c005833b1286) (w 0x26cc2588cfe8073 0x1c1c4e289ef16fe 0x43409f879b0f3a 0x72c16b83bb0232)))) (q (q (q (w 0x11635d84f505d2 0x67479d825f196d 0xeac0c540598326 0xfb479d405b81b6) (w 0x1341d2844b19de 0x16c02c81890186 0x11443c84950b4e 0x33d40e089431332)) (q (w 0x13600584ed09ea 0x336a02cc9e102c5 0x409438283e117ea 0x18627a813f0276) (w 0x164600806b2049 0x1ccc76a902480b3 0x1647458b7f1812 0xe741cb8b4b00c2))) (q (q (w 0xec35d842509ea 0x135c21f40598056 0x2564322807f0caa 0x125402685b50b66) (w 0x13d435d8059008a 0x250c093803912d2 0x2c2ec801b1332 0x2c37a803b0056)) (q (w 0x4c200dc2550017 0x2a4550402b8b2e 0x540e985311a3e 0x14043af802b0c16) (w 0x25dc079855b027a 0x6a015c00b1342 0x1dbc38781ab0826 0x34c450f89cd196a))))))))) (q (q (q (q (q (q (q (w 0xeda01cc5f1143e 0x2fbc00d403b872a 0x1cb401c870f0ffa 0xfa00dc03b0be2) (w 0x14641a5819b0166 0x15d46a083d108c6 0x178c26484cd0c66 0x287c4db8a230bbe)) (q (w 0x2c18f8817103a 0x6e66f801a8073 0x288c2ef8bef1965 0x1e8c4e689b7007f) (w 0x10e42f8801b0f3a 0x17f4564401b8016 0x273450f86331a82 0x178c266800b136e))) (q (q (w 0x1cec40380458bbe 0x34c40d58aed1e4a 0xd045bc876f143e 0x3c92026ccdf0076) (w 0x1ccc643863b15da 0xd043b78b79009a 0x112026ccdf0076 0x1343ce87a31446)) (q (w 0x27443c80390036 0x25dc4cc890d01ee 0xbc490802b12d2 0x29c004861d0b16) (w 0x346200dc00b1342 0xa7c067801d0956 0xef40b285e30bbe 0xf9401e87330ffa)))) (q (q (q (w 0x226c7a189990fb2 0x6c053801d92d2 0x18742c584390056 0x2400589a1005e) (w 0x1cec5768e1e8037 0x33345c38807004e 0x337c1a08b791ce6 0xec4ac899909a6)) (q (w 0x3342015c95900f6 0xe647e2852d1526 0xedc1de803b0056 0x24844cc85f1121a) (w 0xbc00d89590c7e 0x29ec4e6803e8057 0x2c3cd879d0f46 0x17c448680650056))) (q (q (w 0x6c4ac863f1332 0x2c4d080a7005e 0x16b420881ea8037 0x273451180528057) (w 0x207c40b881d0f4a 0xac2d48065058e 0x102c31f85f103d6 0x14dc59040398016)) (q (w 0x10042a187e5139a 0x13d42f88145082a 0x16b42668876807f 0x19748198cde808b) (w 0xe64022832f148e 0xeca022c1411cce 0x196c4e786d90912 0x1f3c32e89ce809b))))) (q (q (q (q (w 0xa747e2405380e2 0x1e9440683bd0c12 0x1b64244884d108e 0xe64029865b139e) (w 0x371c07680451396 0x1160a085f10056 0x2664017890d014e 0x10e400d89211342)) (q (w 0xcbc75140598016 0x43408c8dc7007e 0x39ac2d681411812 0x2c623403f89ea) (w 0x1ec2bb40619306 0xe4030406b8016 0xbc00d805912b2 0x3f439a401b921a))) (q (q (w 0xeb4028402f83a6 0xba028c1a30156 0xd44062402f802a 0xd4c02a8269034a) (w 0x474017823106ae 0x1440d180ab0052 0x17c06d8092805f 0x68c097897680b3)) (q (w 0x186005801b1342 0x6c4d081a30235 0x1a3c13d40738016 0x68c36986b917fe) (w 0x30042d3800b1342 0x2ac0468a1d026e 0x2dec53c884b1e86 0x1c0cd80591136)))) (q (q (q (w 0x25a40d1805100e6 0x162c00d89a1005e 0x2400580610c3a 0x102c1ec811e80f7) (w 0x1efc03d89590c7e 0x226c5bd87d70fba 0x1cc003819b00b2 0x144017896900c2)) (q (w 0x250c4c689a10be2 0x162c00d833b0346 0x6e004800b0c3a 0x1abc3338fe90019) (w 0x66c058808b0576 0x74c0aa80db0632 0x3dc70b86230e02 0x19dc04b85d30e22))) (q (q (w 0x14044d0801b132a 0x347a017c00b12ee 0x108c3058d1b002a 0x2c28089a10ab6) (w 0x27342838e1880a3 0x1ff417187a50e76 0x1ed40888109100e 0x1662698ccd1ce6)) (q (w 0xec1de83991f89 0x132c3194061876e 0x39042ef880b0bc6 0x1e743d189cd1446) (w 0x72414d805900c2 0x25642e986230e02 0x2434017889b00a2 0x260c33b89211332)))))) (q (q (q (q (q (w 0x26544d089770de6 0x22a017c00b0036 0x36c02f808504c6 0x17411a8e2b0d5e) (w 0x42a028c67719da 0x199c2aa85510b92 0x2c468482bb034e 0x36c0aa831901ba)) (q (w 0x43c31187010336 0xbc02885730ba6 0x6c4ca86770de6 0x14600589a112ee) (w 0xf941de829f00c1 0x747a1803d00b2 0xbc25a80511136 0x266448686f31306))) (q (q (w 0x268400d8921131a 0x29ca017c0090016 0x1a6c6b0800d0632 0x169c60780bb0e02) (w 0x5044e58d970726 0x6c4ca802f0cee 0xf600589a11242 0x1ae414d806d148d)) (q (w 0xe642d38d090d36 0x20ac4e58d970726 0x3b46e3803d12b2 0x26544c68999121a) (w 0x24840a089a10036 0x87c004800b005e 0x1541a8402f8016 0x2ac031804903a6)))) (q (q (q (w 0x44ca403d8346 0x2c00d802f1342 0x1bd402289848003 0x644cb899d121a) (w 0x2bac4bc898f1246 0x2c000819712d6 0x1ac03a401b8012 0x6c31f840b0fc6)) (q (w 0x65c57589790282 0x400c8997121a 0x25ac0408923131e 0x437880090016) (w 0x21ec047804e8037 0x25e4140803f113a 0x6c287890d0106 0x644cb898f133a))) (q (q (w 0x2c00489230002 0x19742868020805f 0x189c31480d70882 0x11c433a86bd098a) (w 0x390c2f1872d105a 0x1ccc3fe88170076 0x16844578b210f3a 0xbc487895b0c7e)) (q (w 0x26744cb898f0be2 0x243400080191246 0x1bc4004800b0036 0x24237401b8002) (w 0x2c52740218016 0x400d86f1005f 0x25ac252895a8037 0x1bc4005801b0002))))) (q (q (q (q (w 0x21c02f403b8002 0x400d819701b2 0x17c0cd80de807f 0x401f814f1e72) (w 0x57201fc00b0036 0x11c449780d11476 0x1ff42f1848d0f9e 0xac74e8a1f07ca)) (q (w 0xfc44e8f4916f6 0x256c041897909ea 0x644ce8997128e 0x2c00080210076) (w 0x382010c0010de2 0x26c01480df007a 0x2ac0cb896b0102 0x1bc400580010036))) (q (q (w 0x212c65940298002 0x29444e8dad14f2 0x205c2ef803712f2 0x22bc59085a10ffa) (w 0x243c4a3899d0036 0x265c31f80290872 0x844c780010032 0x437880090016)) (q (w 0x261437a80008037 0x4378800b0036 0x6e00589a08003 0x4a010c6f112d1) (w 0x4e00083990426 0x1af4014c685148d 0x288c32d8cb50da6 0x1e743d18c61139a)))) (q (q (q (w 0x429e87f305d2 0x13bc0188042806f 0x86010896a8077 0xf600082e91ab1) (w 0xe543878cd30049 0x2fc402387310732 0x13bc233806702c6 0x1014208803d10f6)) (q (w 0x265c320821b1f06 0x5044d080190ad2 0x256c4c7899d022e 0x9600480010016) (w 0x248c4d081811809 0x96005895b004a 0x2c012802f1341 0xbe05e8000804b))) (q (q (w 0xc8c1a08cdf0051 0x1e8c0a08dc701da 0xa639d88070e72 0x1e4c39d89c5003d) (w 0x196c36c884d1082 0xdc5bc85ad00a6 0x371c009853d1b2e 0x26344cc890d01da)) (q (w 0x9401781410de2 0x1bc449080090002 0x7e0128321004a 0x165c1f484e30169) (w 0x3b7c05d80c702aa 0x2f32017c3af0156 0x265412b85f10c82 0xbc0f380270422))))))) (q (q (q (q (q (q (w 0x289c09b80051c96 0x26340558ed5170a 0x21e403c817d1286 0x437887170076) (w 0x21e417486f90012 0x1bc408b87170076 0x160048001004a 0x4174832f1705)) (q (w 0xac02687c8804f 0x10140f540038006 0x121c1f48eb908c6 0x19dc0d08c0f001a) (w 0x432080028057 0x2840b380688007 0xc424381211502 0x6840158c0f001a))) (q (q (w 0x21e400189950cee 0x2f8c3ea8721004e 0x266409b813b1476 0x45c4c6853d1286) (w 0x240008c750de2 0xac0018994804f 0x21e4084806717c6 0x9c065815f02c6)) (q (w 0x45c4c689431332 0xe00480010de2 0x32d41de80ff076d 0x1ccc39c89cd0f46) (w 0x14f41d7802d0006 0x26644c680051136 0x4012833b0de2 0xc8400f80090016)))) (q (q (q (w 0x1bc44ac4003804a 0x92001c0250006 0x2c01080030de6 0x167cb80008007) (w 0x45c08980191341 0x2c49189850872 0x35aa00fc0090002 0x37c083801501d6)) (q (w 0x4005807f1342 0x2c0018081003e 0x962e98090803f 0x400480d30081) (w 0x3240c781bc804f 0xea40a38155010a 0x12c03b81570baa 0x63401380070322))) (q (q (w 0x9d40048101012e 0x291a003c0010ae2 0x201c0f0880b000a 0x1cec32287610f46) (w 0x8c4c387370e72 0x304439e80ed1b8e 0x45c03f81411f0a 0x29f2002c0090002)) (q (w 0xb1c5bb88171376 0x2b3c09d813f0f92 0x102c2bb851d00ca 0x246448d86450be2) (w 0x1c00c8005123a 0x1fc21c81170a72 0x240058001121a 0x1e001801f0642))))) (q (q (q (q (w 0x3044038873b11b9 0x11c0098dc70a3a 0x263449086450282 0x45c486807f1332) (w 0x246a009c0090002 0x6400289190072 0x2448681170026 0x3e144b640058002)) (q (w 0x260c00c802512fa 0x10e40038005122e 0x16000801f0006 0x29ec5bb8211002d) (w 0x4fc16387c91c96 0x19456781370276 0x26542f8840b0aee 0x14744a189990156))) (q (q (w 0x403f898d0c8a 0x852003c0090016 0x2ffc09180dd1a76 0x1c44008804b0baa) (w 0x2ac7df8677012e 0x34e2008c009075e 0x28c13f8c9f0d7e 0x34242d38f6115f6)) (q (w 0x5444d8d1f0d52 0x19dc7df8011181e 0x26642b88943000e 0x14e41d780ab0872) (w 0x1bc40048001022e 0x7c00180050642 0xc00580208007 0xc37a89a08007)))) (q (q (q (w 0xe00186f30016 0x408b80291ef1 0x45c4c140058012 0xa003c0010012) (w 0x1fcc00040118a1e 0x254251819c8027 0x5e3f98878802b 0xbe46e6803108a5)) (q (w 0x13243f087ed02da 0x21e42f18e950306 0x15c2b785a7020e 0x747358c09000a) (w 0x1c29c84f50282 0x26344a1899912b2 0xc00d89211306 0x1600480110002))) (q (q (w 0x2b400a893501b5 0xbe474a87e0802b 0x248400283d9000e 0x44c689431332) (w 0x562002c0090006 0x3c07a816d0292 0x41d7803b037e 0x32d47d9825c801f)) (q (w 0x273457789ed1a62 0x4c3ce879f143e 0x3c43c807905d2 0x14f44a18999132a) (w 0x240018001131a 0xec0df8014801f 0x177c0868c2c802b 0x288c4f68d311daa)))))) (q (q (q (q (w 0x1e7c3d18a1f08aa 0x21e4009801f8f3a 0x2ec0068487002a 0x26640078677181e) (w 0xebc016898d1286 0x3e00480010006 0x2ec0068015002d 0x19044ca8677181e)) (q (w 0x7401683af001e 0x1c4c68983000a 0x44000801b12b2 0x34243801f0012) (w 0x265433b80bb181e 0x741d7800f0c82 0x144a1898d1332 0x6c4c1800712b2))) (q (q (w 0x2400880010006 0x16a409a8470800b 0x1ff4753806f0bbe 0x1f7450f873b0f7e) (w 0x1c17c88af0fc2 0xf6421c89431332 0x260c002898d0c8a 0x1bcc00480010006)) (q (w 0x14e408b40058036 0x2c52780090002 0x1bc40024007800a 0x251c0194007800e) (w 0x644cb898f0c82 0x2c0038979000a 0x3600480030002 0x1e400986fb02dd)))) (q (q (w 0x3e00080050302 0x56c10580b71d5d 0x6fc02d80cd01c6 0x400584ef0302) (w 0x287c09640118012 0x2ac44e8f4916f6 0x3c72009c00b0006 0xd400881070b4e)) (q (w 0x21ec2778013037e 0x344918181001e 0x25e44c2824b12b6 0x1c00c898f132e) (w 0x2c0008003000a 0x600286f10012 0x86f50009 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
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
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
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
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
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
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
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
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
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
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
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
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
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
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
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
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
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
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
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
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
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
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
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
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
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
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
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
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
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
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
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
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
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
  intro h12 h15 h16 h28 h30 h32 h44 h46 h58 h59 h62 h64 h79 h116 h120 h122 h123 h128 h188
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64) u188 188)
  have u126 := (R u62 Z3158 62)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2752651 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3761,(R u1 Z5 1),(R u1 Z5 1)⟩,Z927,Z1762,Z2560⟩,⟨⟨Z164,Z3943,Z164,Z164⟩,(R u21 Z1052 21),(R u101 Z1898 101),Z2849⟩,⟨⟨(R u65 Z449 65),Z4042,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u57 Z1245 57),(R u121 Z2093 121),Z3322⟩,⟨⟨(R (R (R Z695 u16 16) u30 30) u46 46),Z4136,(R (R (R Z695 u16 16) u30 30) u46 46),(R (R (R Z695 u16 16) u30 30) u46 46)⟩,(R u85 Z1490 85),(R u101 Z2304 101),Z3566⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3810,(R u1 Z38 1),(R u1 Z38 1)⟩,Z954,Z1798,Z2601⟩,⟨⟨(R Z270 u5 5),Z3982,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u21 Z1080 21),(R u101 Z1939 101),(R u57 Z2927 57)⟩,⟨⟨Z479,(R Z4062 u60 60),Z479,Z479⟩,(R (R (R Z1314 u28 28) u30 30) u58 58),Z2147,Z3375⟩,⟨⟨(R u79 Z751 79),(R Z4166 u60 60),(R u79 Z751 79),(R u79 Z751 79)⟩,Z1571,(R Z2376 u126 126),Z3617⟩⟩,⟨⟨⟨Z88,Z3873,Z88,Z88⟩,Z985,Z1825,Z2651⟩,⟨⟨(R u79 Z334 79),Z4001,(R u79 Z334 79),(R u79 Z334 79)⟩,(R u21 Z1131 21),(R u101 Z1998 101),(R u57 Z3117 57)⟩,⟨⟨(R u12 Z522 12),Z4094,(R u12 Z522 12),(R u12 Z522 12)⟩,(R (R Z1364 u28 28) u59 59),(R (R Z2193 u44 44) u59 59),Z3447⟩,⟨(R u79 Z807 79),(R u37 (R u1 Z1666 1) 37),Z2413,Z3658⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3901,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1016,Z1866,(R Z2776 u56 56)⟩,⟨⟨Z401,Z4023,Z401,Z401⟩,(R u32 Z1187 32),Z2048,(R (R Z3233 u59 59) u64 64)⟩,⟨⟨(R (R (R u12 Z589 12) u28 28) u44 44),Z4116,(R (R (R u12 Z589 12) u28 28) u44 44),(R (R (R u12 Z589 12) u28 28) u44 44)⟩,Z1429,Z2255,Z3512⟩,⟨Z896,Z1732,(R (R (R Z2460 u16 16) u44 44) u64 64),Z3715⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3775,(R u65 Z21 65),(R u65 Z21 65)⟩,Z931,Z1771,(R Z2566 u58 58)⟩,⟨⟨Z179,Z3948,Z179,Z179⟩,(R u85 Z1061 85),(R u37 Z1906 37),Z2858⟩,⟨⟨(R u12 Z460 12),(R Z4047 u60 60),(R u12 Z460 12),(R u12 Z460 12)⟩,(R u121 Z1265 121),(R u121 Z2106 121),Z3328⟩,⟨⟨Z703,Z4142,Z703,Z703⟩,Z1543,(R u101 Z2316 101),Z3572⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3823,(R u1 Z45 1),(R u1 Z45 1)⟩,Z962,Z1808,(R Z2616 u59 59)⟩,⟨⟨Z286,Z3986,Z286,Z286⟩,(R u85 Z1103 85),(R u37 Z1959 37),(R u121 Z2940 121)⟩,⟨⟨Z495,Z4081,Z495,Z495⟩,Z1322,Z2156,Z3395⟩,⟨(R u79 Z759 79),(R u79 Z1595 79),Z2383,Z3632⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3877,(R u1 Z99 1),(R u1 Z99 1)⟩,Z990,(R Z1839 u44 44),(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨(R u79 Z346 79),Z4006,(R u79 Z346 79),(R u79 Z346 79)⟩,(R u21 Z1143 21),Z2011,(R u121 Z3144 121)⟩,⟨⟨(R u79 Z550 79),Z4102,(R u79 Z550 79),(R u79 Z550 79)⟩,Z1369,Z2201,Z3456⟩,⟨Z830,(R u101 (R u65 Z1692 65) 101),Z2420,Z3665⟩⟩,⟨⟨⟨(R u12 Z146 12),Z3906,(R u12 Z146 12),(R u12 Z146 12)⟩,Z1021,(R Z1870 u116 116),Z2798⟩,⟨⟨Z405,Z4027,Z405,Z405⟩,(R u32 Z1199 32),Z2052,(R u128 Z3241 128)⟩,⟨⟨(R (R Z639 u5 5) u15 15),(R Z4121 u60 60),(R (R Z639 u5 5) u15 15),(R (R Z639 u5 5) u15 15)⟩,(R (R Z1446 u76 76) u96 96),Z2263,Z3519⟩,⟨Z901,Z1749,(R u128 Z2475 128),Z3721⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3782,(R u65 Z26 65),(R u65 Z26 65)⟩,Z936,Z1782,Z2586⟩,⟨⟨(R Z188 u76 76),Z3952,(R Z188 u76 76),(R Z188 u76 76)⟩,(R u85 Z1066 85),(R u37 Z1912 37),(R u128 (R u120 Z2899 120) 128)⟩,⟨⟨(R u12 Z470 12),Z4053,(R u12 Z470 12),(R u12 Z470 12)⟩,(R u121 Z1277 121),Z2126,Z3335⟩,⟨⟨Z708,Z4148,Z708,Z708⟩,(R (R Z1552 u96 96) u126 126),Z2325,Z3578⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3833,(R u65 Z64 65),(R u65 Z64 65)⟩,Z970,Z1812,Z2632⟩,⟨⟨Z290,Z3993,Z290,Z290⟩,(R u85 Z1108 85),(R u37 Z1970 37),(R u121 Z2944 121)⟩,⟨⟨Z505,Z4085,Z505,Z505⟩,(R Z1336 u122 122),(R Z2166 u122 122),Z3432⟩,⟨(R u79 Z770 79),(R u79 Z1599 79),Z2390,Z3644⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3881,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1001,(R Z1844 u44 44),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z366,(R Z4012 u60 60),Z366,Z366⟩,(R u85 Z1166 85),Z2026,(R (R u62 (R (R Z3180 u30 30) u58 58) 62) u64 64)⟩,⟨⟨(R u79 Z556 79),Z4106,(R u79 Z556 79),(R u79 Z556 79)⟩,Z1384,(R Z2219 u123 123),Z3495⟩,⟨(R u21 (R u1 Z849 1) 21),Z1712,(R u79 Z2426 79),Z3690⟩⟩,⟨⟨⟨(R u12 Z152 12),Z3910,(R u12 Z152 12),(R u12 Z152 12)⟩,Z1036,(R u37 (R Z1888 u5 5) 37),Z2824⟩,⟨⟨(R u1 Z421 1),Z4033,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1220,(R u120 Z2057 120),(R u128 (R u120 Z3295 120) 128)⟩,⟨⟨(R u79 Z648 79),Z4126,(R u79 Z648 79),(R u79 Z648 79)⟩,(R u21 Z1467 21),(R Z2274 u76 76),Z3525⟩,⟨Z908,Z1753,(R u57 Z2490 57),Z3735⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3787,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z944,Z1788,(R Z2592 u122 122)⟩,⟨⟨Z247,Z3956,Z247,Z247⟩,(R u85 (R Z1075 u69 69) 85),(R u101 Z1934 101),(R u57 Z2923 57)⟩,⟨⟨(R u12 Z474 12),Z4057,(R u12 Z474 12),(R u12 Z474 12)⟩,(R (R Z1309 u28 28) u30 30),(R (R Z2142 u46 46) u58 58),Z3341⟩,⟨⟨Z720,(R Z4156 u60 60),Z720,Z720⟩,(R u32 Z1558 32),Z2366,Z3613⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3854,(R u65 Z69 65),(R u65 Z69 65)⟩,Z980,Z1818,(R (R Z2642 u116 116) u123 123)⟩,⟨⟨(R Z298 u69 69),Z3997,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u85 Z1112 85),(R u101 Z1987 101),Z3105⟩,⟨⟨(R u12 Z515 12),Z4089,(R u12 Z515 12),(R u12 Z515 12)⟩,(R Z1340 u122 122),Z2170,Z3437⟩,⟨(R u79 Z774 79),(R (R u32 (R (R Z1630 u16 16) u30 30) 32) u64 64),(R Z2406 u15 15),Z3652⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3886,(R u65 Z118 65),(R u65 Z118 65)⟩,(R Z1011 u28 28),Z1853,Z2753⟩,⟨⟨(R Z379 u16 16),Z4018,(R Z379 u16 16),(R Z379 u16 16)⟩,(R u85 Z1170 85),Z2042,(R (R u62 (R (R (R Z3184 u30 30) u46 46) u58 58) 62) u64 64)⟩,⟨⟨(R u12 Z567 12),(R Z4111 u60 60),(R u12 Z567 12),(R u12 Z567 12)⟩,(R Z1392 u123 123),Z2250,Z3505⟩,⟨(R u85 (R u65 Z875 65) 85),Z1726,Z2435,Z3708⟩⟩,⟨⟨⟨(R u12 Z158 12),(R Z3915 u60 60),(R u12 Z158 12),(R u12 Z158 12)⟩,(R Z1040 u116 116),(R u101 Z1892 101),(R u120 Z2838 120)⟩,⟨⟨(R u65 Z441 65),Z4038,(R u65 Z441 65),(R u65 Z441 65)⟩,(R Z1229 u96 96),(R u57 Z2074 57),Z3317⟩,⟨⟨(R u79 Z660 79),Z4132,(R u79 Z660 79),(R u79 Z660 79)⟩,(R u85 Z1482 85),(R u37 Z2290 37),Z3551⟩,⟨Z923,Z1757,Z2547,Z3757⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3762,(R u1 Z9 1),(R u1 Z9 1)⟩,Z928,Z1763,(R Z2562 u58 58)⟩,⟨⟨Z173,Z3944,Z173,Z173⟩,(R u21 Z1057 21),(R u101 Z1901 101),Z2850⟩,⟨⟨(R u65 Z450 65),Z4043,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u57 Z1248 57),(R u121 Z2096 121),Z3323⟩,⟨⟨(R (R (R Z697 u16 16) u30 30) u46 46),(R Z4138 u60 60),(R (R (R Z697 u16 16) u30 30) u46 46),(R (R (R Z697 u16 16) u30 30) u46 46)⟩,(R u85 Z1493 85),(R u101 Z2307 101),Z3568⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3816,(R u1 Z39 1),(R u1 Z39 1)⟩,Z956,Z1799,Z2607⟩,⟨⟨(R Z272 u5 5),Z3983,(R Z272 u5 5),(R Z272 u5 5)⟩,(R u21 Z1082 21),(R u101 Z1940 101),(R u57 Z2928 57)⟩,⟨⟨Z484,Z4064,Z484,Z484⟩,Z1315,Z2148,Z3378⟩,⟨(R u79 Z753 79),(R Z1579 u15 15),(R Z2378 u126 126),Z3618⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3874,(R u1 Z90 1),(R u1 Z90 1)⟩,Z986,Z1830,Z2657⟩,⟨⟨(R u79 Z335 79),Z4002,(R u79 Z335 79),(R u79 Z335 79)⟩,(R u21 Z1133 21),(R u101 Z1999 101),(R u57 Z3118 57)⟩,⟨⟨Z528,(R Z4097 u60 60),Z528,Z528⟩,(R (R Z1365 u28 28) u59 59),(R (R Z2194 u44 44) u59 59),Z3449⟩,⟨(R u79 Z812 79),(R u37 (R u1 Z1672 1) 37),Z2414,Z3660⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3902,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1017,(R Z1867 u116 116),(R u120 Z2791 120)⟩,⟨⟨Z402,Z4024,Z402,Z402⟩,(R u32 Z1190 32),(R u120 Z2049 120),(R (R Z3234 u59 59) u64 64)⟩,⟨⟨(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44),Z4117,(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44),(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44)⟩,Z1435,Z2257,Z3514⟩,⟨Z897,Z1734,(R (R (R (R Z2461 u16 16) u44 44) u46 46) u64 64),Z3716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3776,(R u65 Z22 65),(R u65 Z22 65)⟩,Z932,Z1773,(R Z2567 u58 58)⟩,⟨⟨Z180,Z3949,Z180,Z180⟩,(R u85 Z1062 85),(R u37 Z1908 37),(R u128 (R u120 Z2887 120) 128)⟩,⟨⟨(R u12 Z462 12),Z4049,(R u12 Z462 12),(R u12 Z462 12)⟩,(R u121 Z1268 121),(R u121 Z2109 121),Z3331⟩,⟨⟨Z705,Z4143,Z705,Z705⟩,(R (R Z1548 u96 96) u126 126),(R u101 Z2317 101),Z3574⟩⟩,⟨⟨⟨Z61,Z3824,Z61,Z61⟩,Z967,Z1809,(R Z2618 u59 59)⟩,⟨⟨Z287,Z3990,Z287,Z287⟩,(R u85 Z1104 85),(R u37 Z1960 37),(R u121 Z2941 121)⟩,⟨⟨Z502,Z4082,Z502,Z502⟩,Z1325,Z2158,Z3417⟩,⟨(R u79 Z762 79),(R u79 Z1596 79),Z2385,Z3635⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3878,(R u1 Z100 1),(R u1 Z100 1)⟩,Z992,(R Z1840 u44 44),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨(R Z349 u69 69),Z4007,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u21 Z1144 21),Z2016,(R u121 Z3150 121)⟩,⟨⟨(R u79 Z551 79),Z4103,(R u79 Z551 79),(R u79 Z551 79)⟩,Z1372,Z2205,Z3458⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 (R u65 Z1698 65) 101),(R u79 Z2421 79),Z3668⟩⟩,⟨⟨⟨(R u12 Z149 12),Z3907,(R u12 Z149 12),(R u12 Z149 12)⟩,Z1023,(R u37 Z1875 37),(R Z2804 u126 126)⟩,⟨⟨Z406,Z4028,Z406,Z406⟩,(R Z1205 u56 56),(R u120 Z2053 120),(R u128 Z3245 128)⟩,⟨⟨(R (R Z644 u5 5) u15 15),Z4123,(R (R Z644 u5 5) u15 15),(R (R Z644 u5 5) u15 15)⟩,Z1447,Z2266,Z3521⟩,⟨Z903,Z1750,(R u128 Z2477 128),Z3722⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3783,(R u65 Z27 65),(R u65 Z27 65)⟩,Z941,Z1784,(R (R Z2588 u116 116) u122 122)⟩,⟨⟨(R Z191 u76 76),Z3953,(R Z191 u76 76),(R Z191 u76 76)⟩,(R u85 Z1068 85),(R u37 Z1915 37),(R u128 (R u120 Z2900 120) 128)⟩,⟨⟨(R u12 Z471 12),Z4054,(R u12 Z471 12),(R u12 Z471 12)⟩,(R u121 Z1280 121),(R (R (R Z2138 u44 44) u46 46) u58 58),Z3337⟩,⟨⟨Z709,Z4149,Z709,Z709⟩,Z1553,Z2356,Z3579⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3835,(R u65 Z65 65),(R u65 Z65 65)⟩,Z971,Z1813,Z2636⟩,⟨⟨Z291,Z3994,Z291,Z291⟩,(R u85 Z1109 85),(R u37 Z1972 37),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨(R Z506 u76 76),Z4086,(R Z506 u76 76),(R Z506 u76 76)⟩,(R Z1337 u122 122),(R Z2167 u122 122),Z3433⟩,⟨(R u79 Z771 79),(R Z1601 u96 96),Z2394,Z3645⟩⟩,⟨⟨⟨Z113,Z3882,Z113,Z113⟩,Z1002,Z1848,(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z369,Z4015,Z369,Z369⟩,(R u85 Z1167 85),Z2029,(R (R u62 (R (R (R Z3181 u30 30) u46 46) u58 58) 62) u64 64)⟩,⟨⟨(R u79 Z557 79),Z4107,(R u79 Z557 79),(R u79 Z557 79)⟩,(R Z1389 u123 123),(R Z2220 u123 123),Z3496⟩,⟨(R u85 (R u65 Z862 65) 85),Z1723,(R u79 Z2427 79),Z3691⟩⟩,⟨⟨⟨(R u12 Z155 12),Z3911,(R u12 Z155 12),(R u12 Z155 12)⟩,(R Z1037 u116 116),(R u101 Z1889 101),(R Z2829 u56 56)⟩,⟨⟨(R u65 Z434 65),Z4034,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u120 Z1221 120),Z2064,(R u128 (R u120 Z3298 120) 128)⟩,⟨⟨Z651,Z4127,Z651,Z651⟩,(R Z1470 u30 30),(R Z2275 u76 76),Z3545⟩,⟨Z920,Z1754,(R u121 Z2516 121),Z3752⟩⟩⟩,⟨⟨⟨⟨Z35,Z3789,Z35,Z35⟩,Z945,Z1791,(R (R Z2593 u116 116) u122 122)⟩,⟨⟨Z258,(R Z3958 u60 60),Z258,Z258⟩,Z1076,(R u101 Z1936 101),(R u57 Z2924 57)⟩,⟨⟨(R u12 Z475 12),Z4058,(R u12 Z475 12),(R u12 Z475 12)⟩,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z2143 u44 44) u46 46) u58 58),Z3351⟩,⟨⟨Z721,(R Z4157 u60 60),Z721,Z721⟩,(R u32 Z1560 32),Z2368,Z3614⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3861,(R u65 Z70 65),(R u65 Z70 65)⟩,Z982,Z1819,(R (R Z2644 u116 116) u123 123)⟩,⟨⟨(R (R Z326 u5 5) u15 15),Z3998,(R (R Z326 u5 5) u15 15),(R (R Z326 u5 5) u15 15)⟩,Z1128,(R u101 Z1995 101),(R u62 (R u57 Z3106 57) 62)⟩,⟨⟨(R u12 Z516 12),Z4090,(R u12 Z516 12),(R u12 Z516 12)⟩,Z1341,Z2183,Z3439⟩,⟨(R u79 Z775 79),(R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64),(R Z2408 u15 15),Z3653⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3898,(R u65 Z126 65),(R u65 Z126 65)⟩,(R Z1013 u28 28),Z1857,(R u62 Z2770 62)⟩,⟨⟨Z391,Z4020,Z391,Z391⟩,(R u85 Z1171 85),(R u120 Z2043 120),Z3211⟩,⟨⟨(R (R (R u12 Z586 12) u16 16) u28 28),Z4113,(R (R (R u12 Z586 12) u16 16) u28 28),(R (R (R u12 Z586 12) u16 16) u28 28)⟩,(R Z1393 u123 123),Z2251,Z3508⟩,⟨Z883,Z1727,(R (R (R Z2456 u44 44) u46 46) u64 64),Z3710⟩⟩,⟨⟨⟨(R u12 Z159 12),Z3917,(R u12 Z159 12),(R u12 Z159 12)⟩,(R Z1041 u116 116),(R u101 Z1894 101),(R u120 Z2839 120)⟩,⟨⟨(R u65 Z443 65),Z4039,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1235,(R u57 Z2076 57),Z3318⟩,⟨⟨(R Z669 u69 69),Z4133,(R Z669 u69 69),(R Z669 u69 69)⟩,(R u85 Z1484 85),(R u37 Z2291 37),Z3557⟩,⟨Z924,Z1758,Z2551,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3763,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z929,Z1765,(R Z2563 u58 58)⟩,⟨⟨Z174,Z3945,Z174,Z174⟩,(R u21 (R Z1059 u5 5) 21),(R u101 (R Z1904 u69 69) 101),Z2851⟩,⟨⟨Z455,Z4044,Z455,Z455⟩,(R u57 Z1251 57),(R u121 Z2100 121),Z3325⟩,⟨⟨Z698,Z4140,Z698,Z698⟩,Z1496,(R u101 Z2310 101),Z3569⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3817,(R u1 Z43 1),(R u1 Z43 1)⟩,Z957,Z1800,Z2613⟩,⟨⟨Z284,Z3984,Z284,Z284⟩,(R u21 Z1083 21),Z1957,(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z491,Z4079,Z491,Z491⟩,Z1316,Z2152,Z3380⟩,⟨(R u79 Z754 79),(R u79 Z1591 79),(R Z2379 u126 126),Z3619⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3875,(R u1 Z91 1),(R u1 Z91 1)⟩,Z988,Z1831,Z2663⟩,⟨⟨(R u79 Z343 79),Z4003,(R u79 Z343 79),(R u79 Z343 79)⟩,(R u21 Z1140 21),(R u101 Z2000 101),(R u57 Z3124 57)⟩,⟨⟨Z532,(R Z4098 u60 60),Z532,Z532⟩,(R (R Z1366 u28 28) u59 59),(R (R Z2195 u44 44) u59 59),Z3452⟩,⟨Z818,(R u37 (R u1 Z1677 1) 37),(R u79 Z2415 79),Z3661⟩⟩,⟨⟨⟨Z139,Z3904,Z139,Z139⟩,Z1018,(R Z1868 u116 116),(R u120 Z2792 120)⟩,⟨⟨Z403,Z4025,Z403,Z403⟩,(R u32 Z1193 32),Z2050,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44),Z4118,(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44),(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44)⟩,(R (R Z1441 u76 76) u96 96),Z2260,Z3515⟩,⟨Z898,Z1735,(R u128 Z2464 128),Z3718⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3778,(R u65 Z23 65),(R u65 Z23 65)⟩,Z933,Z1774,Z2574⟩,⟨⟨Z183,Z3950,Z183,Z183⟩,(R u85 Z1064 85),(R u37 Z1909 37),(R u128 (R u120 Z2893 120) 128)⟩,⟨⟨(R u12 Z463 12),Z4051,(R u12 Z463 12),(R u12 Z463 12)⟩,(R u121 Z1271 121),Z2112,Z3333⟩,⟨⟨Z706,(R Z4145 u60 60),Z706,Z706⟩,(R (R Z1549 u96 96) u126 126),(R u101 Z2320 101),Z3575⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3825,(R u65 Z62 65),(R u65 Z62 65)⟩,Z968,Z1810,(R Z2619 u59 59)⟩,⟨⟨Z288,Z3991,Z288,Z288⟩,(R u85 Z1105 85),(R u37 Z1961 37),(R u121 Z2942 121)⟩,⟨⟨Z503,Z4083,Z503,Z503⟩,Z1328,Z2161,Z3418⟩,⟨(R u79 Z764 79),Z1597,Z2387,Z3639⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3879,(R u1 Z102 1),(R u1 Z102 1)⟩,Z996,(R Z1842 u44 44),(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨Z353,Z4008,Z353,Z353⟩,(R u85 Z1156 85),Z2020,(R Z3155 u126 126)⟩,⟨⟨Z554,Z4104,Z554,Z554⟩,Z1375,Z2214,Z3488⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 (R u65 Z1703 65) 101),(R u79 Z2424 79),Z3670⟩⟩,⟨⟨⟨(R u12 Z150 12),Z3908,(R u12 Z150 12),(R u12 Z150 12)⟩,Z1027,(R u37 Z1879 37),Z2806⟩,⟨⟨(R u1 Z408 1),Z4029,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u120 Z1215 120),(R u120 Z2054 120),(R u128 Z3246 128)⟩,⟨⟨(R u79 Z645 79),Z4124,(R u79 Z645 79),(R u79 Z645 79)⟩,(R u21 Z1458 21),(R Z2271 u76 76),Z3522⟩,⟨Z904,Z1751,Z2483,Z3724⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3784,(R u65 Z31 65),(R u65 Z31 65)⟩,Z942,Z1785,(R (R Z2589 u116 116) u122 122)⟩,⟨⟨(R Z192 u76 76),Z3954,(R Z192 u76 76),(R Z192 u76 76)⟩,(R u85 Z1069 85),(R u101 Z1932 101),(R u128 (R u120 Z2905 120) 128)⟩,⟨⟨(R u12 Z472 12),Z4055,(R u12 Z472 12),(R u12 Z472 12)⟩,Z1282,(R (R (R Z2140 u44 44) u46 46) u58 58),Z3339⟩,⟨⟨Z718,(R Z4151 u60 60),Z718,Z718⟩,(R u32 Z1554 32),Z2359,Z3596⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3837,(R u65 Z67 65),(R u65 Z67 65)⟩,Z972,Z1814,Z2639⟩,⟨⟨Z293,Z3995,Z293,Z293⟩,(R u85 Z1110 85),(R u101 Z1985 101),(R u128 Z3097 128)⟩,⟨⟨(R Z507 u76 76),Z4087,(R Z507 u76 76),(R Z507 u76 76)⟩,(R Z1338 u122 122),(R Z2168 u122 122),Z3434⟩,⟨(R u79 Z772 79),(R (R u32 (R (R Z1628 u28 28) u30 30) 32) u64 64),Z2399,Z3649⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3883,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1008,Z1849,(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z372,Z4016,Z372,Z372⟩,(R u85 Z1168 85),(R Z2034 u56 56),(R (R u62 (R (R Z3182 u30 30) u46 46) 62) u64 64)⟩,⟨⟨Z558,Z4108,Z558,Z558⟩,(R Z1390 u123 123),(R Z2221 u123 123),Z3500⟩,⟨(R u85 (R u65 Z868 65) 85),Z1724,(R u79 Z2428 79),Z3696⟩⟩,⟨⟨⟨(R u12 Z156 12),Z3912,(R u12 Z156 12),(R u12 Z156 12)⟩,(R Z1038 u116 116),(R u101 Z1890 101),(R Z2830 u56 56)⟩,⟨⟨(R u65 Z437 65),Z4036,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u120 Z1224 120),(R u57 Z2067 57),(R u128 (R u120 Z3307 120) 128)⟩,⟨⟨(R u79 Z656 79),Z4128,(R u79 Z656 79),(R u79 Z656 79)⟩,(R u85 Z1475 85),Z2276,Z3546⟩,⟨Z921,Z1755,Z2537,Z3755⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3791,(R u1 Z36 1),(R u1 Z36 1)⟩,Z946,Z1796,Z2594⟩,⟨⟨Z262,Z3960,Z262,Z262⟩,(R u21 Z1077 21),(R u101 Z1937 101),(R u57 Z2925 57)⟩,⟨⟨Z477,Z4059,Z477,Z477⟩,(R (R (R Z1311 u28 28) u30 30) u58 58),Z2144,Z3352⟩,⟨⟨Z722,Z4160,Z722,Z722⟩,(R u32 Z1562 32),Z2370,Z3615⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3866,(R u65 Z71 65),(R u65 Z71 65)⟩,Z983,Z1821,(R (R Z2645 u116 116) u123 123)⟩,⟨⟨(R u79 Z331 79),Z3999,(R u79 Z331 79),(R u79 Z331 79)⟩,Z1129,(R u101 Z1996 101),(R u62 (R u57 Z3111 57) 62)⟩,⟨⟨(R u12 Z520 12),Z4092,(R u12 Z520 12),(R u12 Z520 12)⟩,Z1358,Z2188,Z3445⟩,⟨(R u79 Z776 79),(R (R u32 (R (R (R Z1632 u16 16) u28 28) u30 30) 32) u64 64),Z2409,Z3654⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3899,(R u65 Z127 65),(R u65 Z127 65)⟩,(R Z1014 u28 28),Z1859,(R u62 Z2771 62)⟩,⟨⟨Z396,Z4021,Z396,Z396⟩,Z1180,Z2044,Z3231⟩,⟨⟨(R (R (R u12 Z587 12) u16 16) u44 44),Z4114,(R (R (R u12 Z587 12) u16 16) u44 44),(R (R (R u12 Z587 12) u16 16) u44 44)⟩,Z1422,Z2252,Z3509⟩,⟨Z894,Z1728,(R (R (R Z2457 u16 16) u44 44) u46 46),Z3712⟩⟩,⟨⟨⟨Z160,Z3941,Z160,Z160⟩,(R u21 Z1044 21),(R u101 Z1895 101),(R u120 Z2840 120)⟩,⟨⟨(R u65 Z446 65),Z4040,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u57 Z1239 57),(R u57 Z2080 57),Z3319⟩,⟨⟨Z671,Z4134,Z671,Z671⟩,(R u85 Z1487 85),(R u37 Z2296 37),Z3563⟩,⟨Z925,Z1760,Z2553,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3764,(R u65 Z19 65),(R u65 Z19 65)⟩,Z930,Z1770,(R Z2565 u58 58)⟩,⟨⟨Z177,Z3947,Z177,Z177⟩,(R u85 Z1060 85),Z1905,Z2852⟩,⟨⟨Z459,Z4045,Z459,Z459⟩,Z1256,(R u121 Z2102 121),Z3327⟩,⟨⟨Z700,Z4141,Z700,Z700⟩,Z1532,(R u101 Z2313 101),Z3570⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3820,(R u1 Z44 1),(R u1 Z44 1)⟩,Z959,Z1801,(R Z2615 u59 59)⟩,⟨⟨Z285,Z3985,Z285,Z285⟩,(R u21 Z1086 21),Z1958,(R u121 Z2939 121)⟩,⟨⟨Z492,Z4080,Z492,Z492⟩,Z1319,Z2154,Z3384⟩,⟨(R u79 Z756 79),Z1592,Z2382,Z3620⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3876,(R u1 Z92 1),(R u1 Z92 1)⟩,Z989,Z1837,Z2700⟩,⟨⟨(R u79 Z344 79),Z4004,(R u79 Z344 79),(R u79 Z344 79)⟩,(R u21 Z1142 21),Z2009,(R u121 Z3143 121)⟩,⟨⟨(R Z538 u15 15),Z4101,(R Z538 u15 15),(R Z538 u15 15)⟩,(R Z1367 u59 59),Z2198,Z3454⟩,⟨(R (R Z829 u76 76) u96 96),(R u37 (R u1 Z1678 1) 37),(R u79 Z2417 79),Z3663⟩⟩,⟨⟨⟨Z141,Z3905,Z141,Z141⟩,Z1020,(R Z1869 u116 116),(R u120 Z2795 120)⟩,⟨⟨Z404,Z4026,Z404,Z404⟩,(R u32 Z1196 32),(R u120 Z2051 120),(R u128 Z3240 128)⟩,⟨⟨Z618,Z4119,Z618,Z618⟩,(R (R Z1445 u76 76) u96 96),Z2261,Z3517⟩,⟨Z899,Z1737,(R u128 Z2467 128),Z3719⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3780,(R u65 Z25 65),(R u65 Z25 65)⟩,Z934,Z1775,Z2577⟩,⟨⟨Z186,Z3951,Z186,Z186⟩,(R u85 Z1065 85),(R u37 Z1911 37),(R u128 (R u120 Z2894 120) 128)⟩,⟨⟨Z469,Z4052,Z469,Z469⟩,(R u121 Z1274 121),Z2117,Z3334⟩,⟨⟨Z707,Z4147,Z707,Z707⟩,(R (R Z1550 u96 96) u126 126),(R u101 Z2322 101),Z3577⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3830,(R u65 Z63 65),(R u65 Z63 65)⟩,Z969,Z1811,(R Z2620 u59 59)⟩,⟨⟨Z289,Z3992,Z289,Z289⟩,(R u85 Z1107 85),(R u37 Z1969 37),(R u121 Z2943 121)⟩,⟨⟨Z504,Z4084,Z504,Z504⟩,Z1331,(R Z2164 u122 122),Z3427⟩,⟨(R u79 Z767 79),(R u79 Z1598 79),Z2388,Z3641⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3880,(R u1 Z103 1),(R u1 Z103 1)⟩,Z999,(R Z1843 u44 44),(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨Z365,(R Z4011 u60 60),Z365,Z365⟩,(R u85 Z1157 85),Z2022,(R (R u62 (R (R Z3179 u46 46) u58 58) 62) u64 64)⟩,⟨⟨(R u79 Z555 79),Z4105,(R u79 Z555 79),(R u79 Z555 79)⟩,Z1378,(R Z2217 u123 123),Z3491⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 (R u65 Z1704 65) 101),Z2425,Z3689⟩⟩,⟨⟨⟨Z151,Z3909,Z151,Z151⟩,Z1029,(R u37 Z1880 37),Z2823⟩,⟨⟨(R u1 Z417 1),(R Z4031 u60 60),(R u1 Z417 1),(R u1 Z417 1)⟩,(R u120 Z1218 120),(R u120 Z2056 120),(R Z3263 u123 123)⟩,⟨⟨(R u79 Z647 79),Z4125,(R u79 Z647 79),(R u79 Z647 79)⟩,(R u21 Z1461 21),(R Z2272 u76 76),Z3524⟩,⟨Z906,Z1752,Z2488,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3786,(R u65 Z32 65),(R u65 Z32 65)⟩,Z943,Z1787,(R (R Z2591 u116 116) u122 122)⟩,⟨⟨(R Z193 u76 76),Z3955,(R Z193 u76 76),(R Z193 u76 76)⟩,(R u85 Z1073 85),(R u101 Z1933 101),(R u120 (R Z2908 u116 116) 120)⟩,⟨⟨(R u12 Z473 12),Z4056,(R u12 Z473 12),(R u12 Z473 12)⟩,Z1288,(R (R Z2141 u44 44) u58 58),Z3340⟩,⟨⟨Z719,Z4153,Z719,Z719⟩,(R u32 Z1557 32),Z2362,Z3610⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3841,(R u65 Z68 65),(R u65 Z68 65)⟩,Z979,Z1817,(R (R Z2641 u116 116) u123 123)⟩,⟨⟨(R Z296 u69 69),Z3996,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u85 Z1111 85),(R u101 Z1986 101),(R (R (R Z3102 u116 116) u122 122) u123 123)⟩,⟨⟨Z512,Z4088,Z512,Z512⟩,(R Z1339 u122 122),(R Z2169 u122 122),Z3436⟩,⟨(R u79 Z773 79),(R (R u32 (R (R (R Z1629 u16 16) u28 28) u30 30) 32) u64 64),(R Z2404 u15 15),Z3651⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3885,(R u65 Z117 65),(R u65 Z117 65)⟩,(R Z1010 u28 28),Z1851,(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨(R Z374 u16 16),Z4017,(R Z374 u16 16),(R Z374 u16 16)⟩,(R u85 Z1169 85),(R Z2035 u56 56),(R u62 (R (R (R Z3183 u30 30) u46 46) u58 58) 62)⟩,⟨⟨(R Z562 u76 76),Z4109,(R Z562 u76 76),(R Z562 u76 76)⟩,(R Z1391 u123 123),(R Z2222 u123 123),Z3501⟩,⟨(R u85 (R u65 Z873 65) 85),Z1725,Z2429,Z3707⟩⟩,⟨⟨⟨Z157,Z3913,Z157,Z157⟩,(R Z1039 u116 116),(R u101 Z1891 101),(R u120 Z2837 120)⟩,⟨⟨(R u65 Z440 65),Z4037,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u120 Z1227 120),(R u57 Z2070 57),(R u128 (R (R Z3313 u96 96) u126 126) 128)⟩,⟨⟨(R u79 Z657 79),(R Z4130 u60 60),(R u79 Z657 79),(R u79 Z657 79)⟩,(R u85 Z1481 85),(R u37 Z2287 37),Z3550⟩,⟨Z922,Z1756,Z2541,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3792,(R u1 Z37 1),(R u1 Z37 1)⟩,Z953,Z1797,Z2600⟩,⟨⟨Z267,Z3981,Z267,Z267⟩,(R u21 Z1079 21),(R u101 Z1938 101),(R u57 Z2926 57)⟩,⟨⟨Z478,Z4060,Z478,Z478⟩,(R (R Z1312 u28 28) u58 58),Z2145,Z3372⟩,⟨⟨Z723,Z4161,Z723,Z723⟩,Z1566,Z2373,Z3616⟩⟩,⟨⟨⟨Z87,Z3868,Z87,Z87⟩,Z984,Z1822,Z2650⟩,⟨⟨Z332,Z4000,Z332,Z332⟩,(R u21 Z1130 21),(R u101 Z1997 101),(R u62 (R u57 Z3112 57) 62)⟩,⟨⟨(R u12 Z521 12),Z4093,(R u12 Z521 12),(R u12 Z521 12)⟩,(R (R Z1363 u28 28) u59 59),(R (R Z2191 u44 44) u59 59),Z3446⟩,⟨(R u79 Z805 79),Z1659,(R u79 Z2412 79),Z3656⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3900,(R u65 Z128 65),(R u65 Z128 65)⟩,(R Z1015 u28 28),(R Z1865 u116 116),(R u62 Z2773 62)⟩,⟨⟨Z400,Z4022,Z400,Z400⟩,Z1182,(R u120 Z2047 120),(R (R Z3232 u59 59) u64 64)⟩,⟨⟨(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44),Z4115,(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44),(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44)⟩,Z1424,Z2254,Z3510⟩,⟨Z895,Z1729,(R (R (R (R Z2458 u16 16) u44 44) u46 46) u64 64),Z3713⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3942,(R u12 Z161 12),(R u12 Z161 12)⟩,(R u21 Z1046 21),(R u101 Z1896 101),(R u120 Z2841 120)⟩,⟨⟨(R u65 Z447 65),Z4041,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u57 Z1242 57),(R u57 Z2083 57),Z3321⟩,⟨⟨(R (R (R Z694 u16 16) u30 30) u46 46),Z4135,(R (R (R Z694 u16 16) u30 30) u46 46),(R (R (R Z694 u16 16) u30 30) u46 46)⟩,(R u85 Z1488 85),(R Z2299 u46 46),Z3564⟩,⟨Z926,Z1761,Z2554,Z3760⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
