import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s2753348 : Store4 := (node (node (node (node (node (lf 57349) (lf 11879686313) (lf 6241869907) (lf 3211583)) (node (lf 44533509398537) (lf 1432213954964701230) (lf 1013431976714764448) (lf 125355600674856)) (node (lf 53330676293649) (lf 6912794631) (lf 1941739) (lf 136354475212896)) (node (lf 128104447385737) (lf 5436465169) (lf 2039929) (lf 128104447385737))) (node (node (lf 2483200005) (lf 1532083) (lf 123709890978005) (lf 3162467)) (node (lf 1220629) (lf 17114325167) (lf 128108474179749) (lf 136351522422836)) (node (lf 29139809902597) (lf 57179973910536) (lf 69826438291503) (lf 29139809902597)) (node (lf 128655344124076) (lf 5704933395) (lf 16846135485) (lf 128655344124076))) (node (node (lf 4764803079) (lf 846776247694688404) (lf 12913288357932669026382) (lf 92368640737296)) (node (lf 152833659912198) (lf 106115624206496) (lf 9076870068535266394278) (lf 14362894422)) (node (lf 125905692565637) (lf 7315529805) (lf 1071986469257216176) (lf 125905692565637)) (node (lf 11611185293) (lf 121510599237829) (lf 1148555359906676926) (lf 11611185293))) (node (node (lf 9731907719) (lf 4362575931) (lf 17114587343) (lf 1597475)) (node (lf 4093911061) (lf 6778560517) (lf 15638257893) (lf 126458065109076)) (node (lf 127004935774343) (lf 7449747535) (lf 2056403) (lf 127004935774343)) (node (lf 16040452263) (lf 1108007568621101266) (lf 3277079) (lf 16040452263)))) (node (node (node (lf 548883) (lf 106114751733905) (lf 14832853147) (lf 3211591)) (node (lf 7674638247921714299016) (lf 12953575599) (lf 1859683) (lf 136350717116456)) (node (lf 12953329809) (lf 127008023109831) (lf 1941613) (lf 15772450916)) (node (lf 1044931881915957384) (lf 12396644407632502292496) (lf 136905708339416) (lf 1044931881915957384))) (node (node (lf 10000343173) (lf 33538661720085) (lf 15101305045) (lf 3342701)) (node (lf 3556941829) (lf 292768064666468384) (lf 1044961022799544484) (lf 116561118134336)) (node (lf 55528894341157) (lf 1679555) (lf 16040911055) (lf 55528894341157)) (node (lf 3288702989) (lf 14698586323) (lf 16779018428) (lf 3288702989))) (node (node (lf 11208302727) (lf 16510337202) (lf 123710025162959) (lf 13087408144)) (node (lf 118757994430600) (lf 581699) (lf 9076870067985174806694) (lf 15302418532)) (node (lf 1026919682362613892) (lf 14027432133) (lf 1007715) (lf 1026919682362613892)) (node (lf 15906218125) (lf 990910679573217476) (lf 3187075) (lf 15906218125))) (node (node (lf 11342585993) (lf 4362575917) (lf 53332690051105) (lf 15301640227)) (node (lf 414364153214615572) (lf 125908377247941) (lf 15638257833) (lf 139652204838996)) (node (lf 1035923583082487942) (lf 14027448519) (lf 1728691) (lf 1035923583082487942)) (node (lf 1450033) (lf 123709622509781) (lf 3227941) (lf 1450033)))) (node (node (node (lf 1597573) (lf 7084346957107568115856) (lf 1810525) (lf 3260747)) (node (lf 1204243) (lf 140200686117039) (lf 1053968771944571074) (lf 13087703092)) (node (lf 15101075617) (lf 963883583311200390) (lf 15906676909) (lf 15772467302)) (node (lf 876603) (lf 15101206733) (lf 8523833403) (lf 876603))) (node (node (lf 11074117765) (lf 270245118056103956) (lf 1826911) (lf 3285391)) (node (lf 12147925139) (lf 35738289045536) (lf 61029808136231) (lf 126456722931776)) (node (lf 88255274414894044026257412) (lf 1794255) (lf 16040714415) (lf 88255274414894044026257412)) (node (lf 7315234853) (lf 8043744303020015894674) (lf 69826438225983) (lf 7315234853))) (node (node (lf 13356032135) (lf 4228358203) (lf 15101321423) (lf 125353990062096)) (node (lf 118757994430600) (lf 1630403) (lf 57731273498665) (lf 1925315)) (node (lf 56627600613383) (lf 15906480325) (lf 811059) (lf 56627600613383)) (node (lf 7449485359) (lf 990910679573102740) (lf 3252619) (lf 7449485359))) (node (node (lf 9731956871) (lf 12953559221) (lf 53332622835744) (lf 17046683683)) (node (lf 104464343318670) (lf 1026932878448541828) (lf 136904835899561) (lf 14362173526)) (node (lf 26940786663433) (lf 14966972615) (lf 16712130775) (lf 26940786663433)) (node (lf 35737416572945) (lf 15101272279) (lf 3227943) (lf 35737416572945)))) (node (node (node (lf 106662426886276) (lf 11289668610479358230546) (lf 53332555767885) (lf 3211601)) (node (lf 10403094675) (lf 17114325179) (lf 468429893160960036) (lf 125356405981236)) (node (lf 811043) (lf 5436399625) (lf 15906676941) (lf 16644923512)) (node (lf 1925293) (lf 1008921229322190992) (lf 2056379) (lf 1925293))) (node (node (lf 13221798021) (lf 103915996881045) (lf 69825498701911) (lf 3187075)) (node (lf 14295408773) (lf 869299194305052832) (lf 495453140528185382) (lf 139650862661696)) (node (lf 99517145063557) (lf 1053962173398220994) (lf 16040960233) (lf 99517145063557)) (node (lf 12685025453) (lf 50583239802948) (lf 69826371108926) (lf 12685025453))) (node (node (lf 2751537159) (lf 12819325083) (lf 17114587355) (lf 139647641436176)) (node (lf 14698111123) (lf 5704884293) (lf 8121032805) (lf 17047249022)) (node (lf 96218610196615) (lf 15906480269) (lf 2023651) (lf 96218610196615)) (node (lf 11879702695) (lf 47834259308566) (lf 3350935) (lf 11879702695))) (node (node (lf 11745222791) (lf 1564735) (lf 123709890961617) (lf 13087604776)) (node (lf 1318945) (lf 6912860231) (lf 893035) (lf 125359358771296)) (node (lf 468400752277356552) (lf 14966972559) (lf 2089207) (lf 468400752277356552)) (node (lf 106114751783057) (lf 16711885013) (lf 3244331) (lf 106114751783057))))) (node (node (node (node (lf 155653) (lf 106114751766673) (lf 8255152219) (lf 3277119)) (node (lf 114910844559503) (lf 12953575611) (lf 1013431976714698912) (lf 126455112319016)) (node (lf 1319057) (lf 56630687948871) (lf 1958123) (lf 139653010145376)) (node (lf 792726454291169416) (lf 6510223437) (lf 136905708339416) (lf 792726454291169416))) (node (node (lf 4630683653) (lf 1466515) (lf 15101305051) (lf 3309923)) (node (lf 3556941843) (lf 1581121) (lf 130307497435301) (lf 139650057355316)) (node (lf 55528894308389) (lf 647235) (lf 13503516619794991923246) (lf 55528894308389)) (node (lf 1417261) (lf 6107619411) (lf 15906611389) (lf 1417261))) (node (node (lf 2617434119) (lf 103366241058964) (lf 12913288357382577635406) (lf 98965710602256)) (node (lf 14563942549) (lf 106115489988768) (lf 8781695141208057757862) (lf 15033172035)) (node (lf 125906229436549) (lf 6241755205) (lf 130857723101360) (lf 125906229436549)) (node (lf 15906218149) (lf 121510599237781) (lf 1148553160883421374) (lf 15906218149))) (node (node (lf 11342520455) (lf 4094124085) (lf 9371954918371161194702) (lf 14227767331)) (node (lf 6241624085) (lf 55531042086981) (lf 136904835916005) (lf 14227955796)) (node (lf 11745419399) (lf 6375989319) (lf 2056371) (lf 11745419399)) (node (lf 12819226767) (lf 1108004270019068102) (lf 3293463) (lf 12819226767)))) (node (node (node (lf 9518817198302440767492) (lf 12953460905) (lf 16846151899) (lf 3162443)) (node (lf 7674638256168252850316) (lf 1581247) (lf 6913040483) (lf 139649252048936)) (node (lf 15100813457) (lf 118211393151111) (lf 1639370194860736556) (lf 136354743648356)) (node (lf 1044931881915941000) (lf 15101206735) (lf 16712007896) (lf 1044931881915941000))) (node (node (lf 11074084997) (lf 32988906012708) (lf 15101305037) (lf 3211631)) (node (lf 5704425477) (lf 35738289143856) (lf 1062975421309026468) (lf 117660629778496)) (node (lf 55528894275589) (lf 1794253) (lf 16040911023) (lf 55528894275589)) (node (lf 7315267629) (lf 14295916691) (lf 137454792966332) (lf 7315267629))) (node (node (lf 13355786375) (lf 16510238886) (lf 140202833862871) (lf 116557896908816)) (node (lf 14496825492) (lf 680003) (lf 1908841) (lf 15435874371)) (node (lf 1368103) (lf 14832771277) (lf 1007699) (lf 1368103)) (node (lf 1433647) (lf 990910679573217428) (lf 3195139) (lf 1433647))) (node (node (lf 756683911430455428) (lf 4094074925) (lf 53332689952801) (lf 15435874339)) (node (lf 414364153214615564) (lf 125907840311429) (lf 136904835915945) (lf 123159664394326)) (node (lf 1384489) (lf 14966989007) (lf 1126035161941164210) (lf 1384489)) (node (lf 35737416622121) (lf 136903762043093) (lf 3309861) (lf 35737416622121)))) (node (node (node (lf 1204359) (lf 1466419) (lf 53332555817045) (lf 3293515)) (node (lf 1543675923) (lf 17114341567) (lf 1876069) (lf 116560312827956)) (node (lf 303139) (lf 1035941177349128326) (lf 1941709) (lf 136354877866086)) (node (lf 10994736881380318609442) (lf 123709085556881) (lf 13946306040904549089338) (lf 10994736881380318609442))) (node (node (lf 13221601413) (lf 32988905898004) (lf 53332690034775) (lf 3309935)) (node (lf 14295408787) (lf 35738154827808) (lf 495453140528414790) (lf 12885778496)) (node (lf 99517413531813) (lf 1925327) (lf 140203773452495) (lf 99517413531813)) (node (lf 4094009357) (lf 1744981) (lf 69827176546398) (lf 4094009357))) (node (node (lf 891803995215036551) (lf 4228341811) (lf 17114603743) (lf 126453501706256)) (node (lf 1269787) (lf 1728707) (lf 8121032807) (lf 16643981379)) (node (lf 10846892702916925472774) (lf 13758931085) (lf 679987) (lf 10846892702916925472774)) (node (lf 4228243495) (lf 1761367) (lf 3293443) (lf 4228243495))) (node (node (lf 11745239183) (lf 12953559213) (lf 53332488618016) (lf 98967321215016)) (node (lf 122056529363086) (lf 1026937276495052932) (lf 16712016041) (lf 15772336214)) (node (lf 468400752277372964) (lf 16040714439) (lf 2040055) (lf 468400752277372964)) (node (lf 106114751783081) (lf 16711885015) (lf 3309863) (lf 106114751783081)))) (node (node (node (lf 1409359877) (lf 1482931) (lf 6510321749) (lf 3211615)) (node (lf 12013707411) (lf 1564847) (lf 486445941139210276) (lf 126455917625396)) (node (lf 1351717) (lf 57179973926980) (lf 15906676909) (lf 17046683755)) (node (lf 1532079) (lf 1728595) (lf 17114816731) (lf 1532079))) (node (node (lf 1105927) (lf 103366241173668) (lf 69825498701903) (lf 3219847)) (node (lf 14295670933) (lf 106115624304816) (lf 128108608413863) (lf 14227767363)) (node (lf 125906229469349) (lf 1679437) (lf 16040960177) (lf 125906229469349)) (node (lf 11879686285) (lf 50583239802900) (lf 1148555360443678942) (lf 11879686285))) (node (node (lf 2751537157) (lf 16845889723) (lf 140202699579599) (lf 11274616867)) (node (lf 14698373275) (lf 6778626117) (lf 66527500738601) (lf 117661971955796)) (node (lf 127005338443943) (lf 1695823) (lf 2023635) (lf 127005338443943)) (node (lf 12819243183) (lf 51682885550102) (lf 3211529) (lf 12819243183))) (node (node (lf 13892706439) (lf 69823350956091) (lf 123709890896033) (lf 116559507521576)) (node (lf 4362346513) (lf 5302181895) (lf 909419) (lf 126458870415456)) (node (lf 97318121824421) (lf 16040714383) (lf 16577781975) (lf 97318121824421)) (node (lf 12953460911) (lf 16711950553) (lf 3309867) (lf 12953460911))))) (node (node (node (node (lf 548869) (lf 12953460909) (lf 4501428942933745877018) (lf 3350935)) (node (lf 6493974569610265067656) (lf 12953575611) (lf 1013431976446263456) (lf 11275165736)) (node (lf 1581217) (lf 56630687883271) (lf 1925347) (lf 126459138850916)) (node (lf 1044931881915957412) (lf 5436448785) (lf 16712122600) (lf 1044931881915957412))) (node (node (lf 4630814725) (lf 1482805) (lf 14832853205) (lf 3342691)) (node (lf 5704425491) (lf 35738356260913) (lf 1062977070778040516) (lf 12885450816)) (node (lf 55528088969221) (lf 12175328519692063703106) (lf 13503584176538449985582) (lf 55528088969221)) (node (lf 3288703013) (lf 5839151123) (lf 16779149532) (lf 3288703013))) (node (node (lf 4764917767) (lf 12752142502) (lf 123710025195735) (lf 105562780467216)) (node (lf 14563844233) (lf 1597507) (lf 9076843046387410583718) (lf 15033983072)) (node (lf 810742502202318980) (lf 7315497029) (lf 130857454665904) (lf 810742502202318980)) (node (lf 12684992653) (lf 119311307415701) (lf 9408965512754617893054) (lf 12684992653))) (node (node (lf 9731907717) (lf 35738221977645) (lf 1843297) (lf 14362001443)) (node (lf 270233571573268492) (lf 55531042021381) (lf 128108608659625) (lf 15772319828)) (node (lf 15503581351) (lf 7449731143) (lf 1859795) (lf 15503581351)) (node (lf 16040583343) (lf 1108007568621101254) (lf 3277083) (lf 16040583343)))) (node (node (node (lf 1106053) (lf 11879653521) (lf 14967070875) (lf 3195211)) (node (lf 7674638256168252850312) (lf 17114341567) (lf 106993846205060452603936802) (lf 105565196386356)) (node (lf 12953329809) (lf 127008023044231) (lf 1941733) (lf 139653278580836)) (node (lf 385069) (lf 123709085573265) (lf 2056315) (lf 385069))) (node (node (lf 13221568645) (lf 32988906012692) (lf 14832804045) (lf 3244399)) (node (lf 5704687637) (lf 35738289143840) (lf 1062977070777794724) (lf 123158187999296)) (node (lf 88253503491431971867082756) (lf 1925325) (lf 17114718415) (lf 88253503491431971867082756)) (node (lf 4094009381) (lf 14698602707) (lf 15839494332) (lf 4094009381))) (node (node (lf 11208351879) (lf 16510337190) (lf 15101321431) (lf 117657408552976)) (node (lf 14496727176) (lf 811075) (lf 66527500755045) (lf 15436636262)) (node (lf 25841275035655) (lf 14027432077) (lf 1007667) (lf 25841275035655)) (node (lf 3288719399) (lf 972894631594852500) (lf 3219847) (lf 3288719399))) (node (node (lf 1155085) (lf 12953559227) (lf 53332622934096) (lf 1925155)) (node (lf 414364153214566412) (lf 125908377182341) (lf 16712016101) (lf 125358687682646)) (node (lf 26940786663461) (lf 16040730831) (lf 17114800375) (lf 26940786663461)) (node (lf 35737416605737) (lf 14564384981) (lf 3326245) (lf 35737416605737)))) (node (node (node (lf 1597575) (lf 3959857203) (lf 6510321755) (lf 3342667)) (node (lf 3422724115) (lf 1564859) (lf 486445941139456068) (lf 117659824472116)) (node (lf 319523) (lf 5436399685) (lf 1941677) (lf 139653412798566)) (node (lf 1433773) (lf 14027432081) (lf 2089211) (lf 1433773))) (node (node (lf 11074183301) (lf 103915996995749) (lf 69825498701915) (lf 3342703)) (node (lf 117110136283283) (lf 106115691421873) (lf 495453140528414758) (lf 15772155968)) (node (lf 95119098552453) (lf 1794243) (lf 140203773452463) (lf 95119098552453)) (node (lf 7315365933) (lf 51132995624981) (lf 69827176546366) (lf 7315365933))) (node (node (lf 1122313) (lf 12819341499) (lf 140202699612375) (lf 15771762704)) (node (lf 1270064576834265106) (lf 1859779) (lf 66527500754985) (lf 16644595832)) (node (lf 10847144907794593103878) (lf 15906611405) (lf 67076786634802) (lf 10847144907794593103878)) (node (lf 7449468967) (lf 51682885648454) (lf 3318163) (lf 7449468967))) (node (node (lf 13892722831) (lf 12685058221) (lf 123710025212121) (lf 105564391079976)) (node (lf 122058542678170) (lf 1630279) (lf 1117020816129425576) (lf 136353804124246)) (node (lf 468396903785332744) (lf 13893165199) (lf 17114783975) (lf 468396903785332744)) (node (lf 97318524493969) (lf 136904298930389) (lf 3326247) (lf 97318524493969)))) (node (node (node (lf 2483101701) (lf 12550840499) (lf 6510321741) (lf 3318163)) (node (lf 14161191059) (lf 17114325167) (lf 130307766132933) (lf 12080472116)) (node (lf 29140078370853) (lf 57179302821896) (lf 1957999) (lf 17047576702)) (node (lf 1925295) (lf 5839167571) (lf 17114816699) (lf 1925295))) (node (node (lf 1543577607) (lf 103366241173652) (lf 69825364451415) (lf 3309947)) (node (lf 117110136283269) (lf 106115624304800) (lf 131407143297191) (lf 14228676692)) (node (lf 125905424130181) (lf 5436448837) (lf 130857723298000) (lf 125905424130181)) (node (lf 15906250925) (lf 46734747664404) (lf 1148555360443678910) (lf 15906250925))) (node (node (lf 2751602697) (lf 1548349) (lf 14967038159) (lf 12080021539)) (node (lf 119859250946194) (lf 6778691653) (lf 7047258153) (lf 123159530176596)) (node (lf 11342766215) (lf 5436465223) (lf 2023603) (lf 11342766215)) (node (lf 12819226791) (lf 9076798002144061571270) (lf 3293449) (lf 12819226791))) (node (node (lf 13892968591) (lf 69823350956079) (lf 1013431976714764496) (lf 117659019165736)) (node (lf 6509830161) (lf 6912925767) (lf 876643) (lf 15033262176)) (node (lf 97318121824393) (lf 1712209) (lf 2023655) (lf 97318121824393)) (node (lf 11879702673) (lf 1117015867454570708) (lf 3326251) (lf 11879702673))))) (node (node (node (node (lf 548871) (lf 11879686289) (lf 14967087323) (lf 3227973)) (node (lf 7674566190327676371080) (lf 140200686117051) (lf 1013430876934635680) (lf 15771959336)) (node (lf 1843361) (lf 98531217821735768159698950) (lf 2056427) (lf 15301697636)) (node (lf 1044928033423917192) (lf 6510223377) (lf 16712122584) (lf 1044928033423917192))) (node (node (lf 9463472261) (lf 29140480991253) (lf 123709890928845) (lf 3178861)) (node (lf 46732801122323) (lf 35738356162593) (lf 1062977070778040484) (lf 13087801408)) (node (lf 29140078338053) (lf 1695949) (lf 17114718439) (lf 29140078338053)) (node (lf 4094042157) (lf 14430150867) (lf 16779149500) (lf 4094042157))) (node (node (lf 4765048839) (lf 135252682358950) (lf 15101321435) (lf 9664225296)) (node (lf 10738630792) (lf 565315) (lf 9076870068535266164902) (lf 15301640259)) (node (lf 1026915284316102788) (lf 7315628109) (lf 129757943038128) (lf 1026915284316102788)) (node (lf 15906349229) (lf 121510330671253) (lf 3162371) (lf 15906349229))) (node (node (lf 11342520453) (lf 4362575925) (lf 53332690051153) (lf 15033172003)) (node (lf 414348759649124364) (lf 97926681115943859833552900) (lf 16712016103) (lf 136353669906516)) (node (lf 15503515783) (lf 7449862223) (lf 1859763) (lf 15503515783)) (node (lf 8781505959783715618958) (lf 1108007568553951430) (lf 3178789) (lf 8781505959783715618958)))) (node (node (node (lf 1204357) (lf 12953460881) (lf 9224371956933029675162) (lf 3244363)) (node (lf 7674638256168252833928) (lf 12953575599) (lf 15504023779) (lf 12080144436)) (node (lf 15100813457) (lf 1035945575865442498) (lf 15906676941) (lf 15435915366)) (node (lf 483373) (lf 14027448465) (lf 8523833435) (lf 483373))) (node (node (lf 10000375941) (lf 29140413874196) (lf 1008927827197329612) (lf 3260783)) (node (lf 46732801122309) (lf 292768064666468384) (lf 1892455) (lf 125357211287616)) (node (lf 88255274378863047984037892) (lf 1695939) (lf 17114718383) (lf 88255274378863047984037892)) (node (lf 3020201997) (lf 14430134419) (lf 2089087) (lf 3020201997))) (node (node (lf 13355835527) (lf 135252682358950) (lf 140202833862863) (lf 123154966773776)) (node (lf 14496825480) (lf 1614019) (lf 7047274597) (lf 1925187)) (node (lf 56628003282983) (lf 14832738501) (lf 811091) (lf 56628003282983)) (node (lf 4228259887) (lf 990909030104334484) (lf 3227907) (lf 4228259887))) (node (node (lf 112161729912964) (lf 12685107381) (lf 53332622934048) (lf 16643981347)) (node (lf 14966841505) (lf 954875284410613892) (lf 15638241449) (lf 126458199326806)) (node (lf 22542605918217) (lf 14027448463) (lf 16712130791) (lf 22542605918217)) (node (lf 35737416605713) (lf 136904298930391) (lf 3211559) (lf 35737416605713)))) (node (node (node (lf 1597587) (lf 3557187603) (lf 6241869909) (lf 3178833)) (node (lf 3422740499) (lf 17114325179) (lf 486445941139456036) (lf 123157382692916)) (node (lf 417827) (lf 4765294601) (lf 15906480301) (lf 16643981419)) (node (lf 1532077) (lf 15101206673) (lf 2056411) (lf 1532077))) (node (node (lf 13221666949) (lf 99517816152213) (lf 53332690001999) (lf 3252619)) (node (lf 12147925125) (lf 106115691421857) (lf 468430992672604198) (lf 136352327729216)) (node (lf 125905692598437) (lf 1925339) (lf 9372022478413690945710) (lf 125905692598437)) (node (lf 11879686309) (lf 51132995510293) (lf 69827176415294) (lf 11879686309))) (node (node (lf 1140924423) (lf 12685107355) (lf 14967070935) (lf 136349106503696)) (node (lf 12550627475) (lf 1613893) (lf 7047274537) (lf 17046683715)) (node (lf 11745435815) (lf 14832738445) (lf 2056439) (lf 11745435815)) (node (lf 7449600047) (lf 51682885648406) (lf 3326211) (lf 7449600047))) (node (node (lf 113811198713999) (lf 864795044787683500) (lf 123710025212113) (lf 11274838056)) (node (lf 122058542678158) (lf 5839118407) (lf 1925227) (lf 139652339056726)) (node (lf 468400752277372936) (lf 16040845519) (lf 17114783959) (lf 468400752277372936)) (node (lf 11879702697) (lf 15101272277) (lf 3195179) (lf 11879702697)))) (node (node (node (lf 4630585349) (lf 12148170899) (lf 6241820749) (lf 3342687)) (node (lf 945853788618653843) (lf 2089151) (lf 130307766132901) (lf 15772057652)) (node (lf 55528357437477) (lf 57179973926920) (lf 69826438291535) (lf 139654620758136)) (node (lf 1925307) (lf 6107603027) (lf 16846119099) (lf 1925307))) (node (node (lf 2617319431) (lf 99517749035156) (lf 69825364418639) (lf 9663963152)) (node (lf 954862087049461892) (lf 869299194305052832) (lf 9076870068535266394310) (lf 14362001475)) (node (lf 125906229502117) (lf 6241787981) (lf 130857723297968) (lf 125906229502117)) (node (lf 12684992677) (lf 50583239688212) (lf 1148555360443547838) (lf 12684992677))) (node (node (lf 9740061023700435124228) (lf 35738222026805) (lf 17114587351) (lf 12885426211)) (node (lf 4093911067) (lf 5704818693) (lf 8121032745) (lf 125358553464916)) (node (lf 15503532199) (lf 6376005711) (lf 2056419) (lf 15503532199)) (node (lf 11745419407) (lf 999917878962176198) (lf 3211543) (lf 11745419407))) (node (node (lf 927837190414786694) (lf 1432179870104240174) (lf 8302034753247350751392) (lf 123156577386536)) (node (lf 6510092321) (lf 5839052807) (lf 1007723) (lf 15772418144)) (node (lf 128104984289447) (lf 6510223439) (lf 2023639) (lf 128104984289447)) (node (lf 106114751766697) (lf 6376104027) (lf 3309875) (lf 106114751766697))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf522c9c4ff0b25 0x1574126472185fa 0x86c1244245848a 0x1c8e1ce83d6849b) (w 0xa1e14382910341 0xf72148c54b0b6d 0xf6a392c57708b6 0x159c260472785fa)) (q (w 0xdc17847298aba 0x16941e483cb0a1a 0xf2a395c3a90b2e 0x1692396c5a50ac2) (w 0xe741dd472f8b2a 0x1cce2bb83e08e63 0xf7e1ef855b07c9 0xf96111822101b9))) (q (q (w 0x1b7a39ac50d0d31 0x155c2d247378a1a 0x1cee08380ce8e73 0xa16142828f0341) (w 0x12ca147c105019d 0x16542d4473d8916 0x1d0605d83ca8e7f 0x1abc3a1c50d0e5d)) (q (w 0x1d0c34047458d72 0x18ec30647478d16 0x1d2e138873e8e93 0x33c083828f0d59) (w 0x1d3e14f82448e9b 0x9223a8c54f0931 0x12923a9c579053e 0x15fc12447558a1a)))) (q (q (q (w 0x1d6622683e08eaf 0x169a3adc54b0b65 0x1c240d0475d8b2a 0x1be23afc1330276) (w 0x177c0604761899a 0x1d8e0ff81a08bbf 0xa023b2c20b0585 0xa062a682150b66)) (q (w 0x1b9a3b3c5730b11 0x16b23b4c6a10176 0x17542f1476b8a1a 0x178e2b185a68bab) (w 0x1db635180bb0dd1 0xc942fd861d0c25 0x14bc0d0476f8326 0x1dc613682730a06))) (q (q (w 0x8f23b9c5730b0d 0x9223bac0b5043e 0x9c42d4477784f2 0x41414982c08ef3) (w 0x64c2ec85fc8ef7 0x1df61d383ca8bfb 0x9123bfc5790491 0x1e0e145878182ba)) (q (w 0x14a3c2c2230491 0x154424c478782ba 0x1cce22f87328f13 0x6823c5c21b0479) (w 0x1b5400c478d836e 0x1e3e28985ac8dab 0x9123c8c43908e1 0xa5c0d0479382ae))))) (q (q (q (q (w 0x1e5628485ac852f 0xf7a3cbc39d0779 0x163c2db4799889a 0x156c2b4824a8f37) (w 0x1e7e2cb840e8f3b 0xef23d0c42b08f9 0x17ec0c947a38aa6 0x1e962b685868bf7)) (q (w 0x151a3d3c3730a6d 0x92a3d4c5150402 0x99c11647ab8afe 0x1ebe07c82b28f5b) (w 0x15aa3d8c0a10199 0x154c116459f8b3e 0x1ed621c83d48f67 0x16ea3dbc2670565))) (q (q (w 0x18dc2e747b98b2a 0x1ef600585f90f77 0x1efe13782750341 0xc9400587bb0c1d) (w 0x172c2e685de8f77 0x86c11f45cd8016 0x1f0e16e83b88f83 0x129a3e2c39d0f69)) (q (w 0x48c24c45198a32 0x175e2ec85d68f8f 0x12522ecc21f013d 0x6823e4c3b90a9e) (w 0x8f414a87cb837e 0x1f3610d824d047e 0x1f3e1dc82d70949 0x6823e8c12302e5)))) (q (q (q (w 0x2b41dd47d38442 0x14f23ebc41b0fab 0x46c11747d98a12 0x48c26e84988fb7) (w 0x1f7e16e86ae8fbb 0xce23f0c50f0949 0x151429f83690a2e 0xa7c2de47e385a2)) (q (w 0x1f9e1f585828fcb 0xf822cec59d0341 0xdf423947e988ae 0x17442e7800a8fd7) (w 0x17462a983ba8b9f 0x14f23f6c2dd077d 0x174411743998732 0x1fbe14582488ba3))) (q (q (w 0x167a3f8c2dd0639 0xb7434c459f875a 0x1fd62fe86348fe7 0x1fde2da81d10561) (w 0x1fe60b287d30491 0x8ea3fdc03905e5 0x56c0d047fd8436 0x1ffe13c85b482b7)) (q (w 0x11ca3dec7bd0325 0x17e40c94801870e 0x183e30783248bf3 0x8f2401c50d094d) (w 0x6fc11e4805806a 0x202628d84a6900f 0x2a405c54d0b6d 0xeea2e3c5c90b8e)))))) (q (q (q (q (q (w 0x106c39845c98836 0x203e20d846e901b 0x10c4408c29f0b89 0x1676283859c9027) (w 0x1fd240ac5950b79 0x16dc0eb852304f6 0xbb425447f58b66 0x20661098248902f)) (q (w 0x191440dc38708e1 0x207e17683d0903b 0x208633e84390d15 0x1622411c15f0ce9) (w 0x2b4406482587f2 0x20a616e831a904f 0x1612415c3f30b11 0x20be25d882d8ade))) (q (q (w 0x3da418c0690119 0x40c067483386e2 0x20de056822c906b 0xf8241cc0a10775) (w 0x7c4159483b874e 0xc943a4861a907b 0x77c03f44438886 0x20fe07f846e8e93)) (q (w 0x20c2420c1030119 0x40c32c4831841a 0x21161fd858a9087 0xf42423c11b0465) (w 0xe9c1e6484985ae 0x21362a884969097 0x13b42c2484f845e 0x158c0db823a90a3)))) (q (q (q (w 0xb020dec1bd0b4e 0x1cc046485383f6 0x215e1fa858690ab 0x86c402c8050ff9) (w 0x216e17483c890b3 0xef242ec2d70955 0x51c11d485f8fbe 0x92a430c197043a)) (q (w 0x153c25b486380a2 0x219e01c814690cb 0x5a2434c4e70b15 0x15a43ce824903ba) (w 0x21b628485a690d7 0xaf416182050509 0xe743f983bc90df 0x21ce1c5848490e3))) (q (q (w 0x21d61c584490909 0x32a43bc14b0495 0xf2a43cc0cf0052 0x138c2c4487b8172) (w 0x1cc0f344e38ade 0x16a42b1823c90fb 0xee41de84110142 0x158c436849a90ff)) (q (w 0x21b6121823d0236 0x1aa440c165048d 0x169a441c06f0116 0xbf41ec48858a1a) (w 0x1e360ed878c910f 0xb0c11e8243043a 0x222e05d83cc9113 0x16ea446c5670475))))) (q (q (q (q (w 0x159c11f488f8a4e 0x224e1d3888a9123 0x2a1acc35900dd 0x7942a145d78bae) (w 0xc8244ac1fb0582 0x59c125489780ba 0xa5e14e82969133 0x91a44dc143047d)) (q (w 0x165414e85bd03c2 0x774125429d8af2 0x68444ec21b049a 0x12d244fc5570b32) (w 0x15f444048a18916 0x22962be824c9147 0x912403c807047d 0x77c07b48a784f2))) (q (q (w 0x912454c29b048a 0xa5c12648ab83b2 0x22be24584b6915b 0x22743e648b185fa) (w 0x22b62bc88ac8f9b 0x22ce10d829d0f7d 0x22d6024804d0109 0xf2a45bc09d0ad5)) (q (w 0x9b40d048b98852 0x123c25f48bb84e6 0x22fe1448852917b 0x8fa460c28b0489) (w 0x15a428a850d10ce 0x10a43a083d10e5a 0x1d4a396c0bb07ee 0x157c25548678436)))) (q (q (q (w 0x16fa462c5a51187 0x16762ce81a10532 0x22242b185010b4d 0x222613882bd047a) (w 0x17062e085570b85 0x14da2e1c04d0e91 0xb4418745378a06 0xc4e1688312861f)) (q (w 0xc42248c2d50921 0xb4c1d8431185a2 0xbbe16782ee8763 0xbca178c2cf05e1) (w 0x140c3d342f3859e 0x1e9e2b9824c8e93 0x1f9a3fdc2cf0ff5 0x15cc2c247e78ae2))) (q (q (w 0x224e1f68892918f 0x8f2285c4f90a15 0x4540a948c98aba 0x55608a815482a7) (w 0xb9a10cc1170431 0xb2418342e7858e 0x4b6089812c860f 0x148a292c4fb0a49)) (q (w 0x13f4246452389f6 0x4be089812e891b 0x22c2098c1130261 0x9d40de48b1899e) (w 0x1fe62be87f8837b 0x21aa3f1c1990fc5 0xcd4395486b8ab6 0x174e2e9800a8e57))))))) (q (q (q (q (q (q (w 0x64a005c5cb0015 0x17fc10c41938bee 0x172e30583248433 0xc922fbc60d0649) (w 0x184c19245ff8c22 0xc9630a83248c17 0x1232306c6250919 0x188424646118c46)) (q (w 0x164e31e8592891b 0x12322e5c6390b95 0x18ec005448d8c72 0x64e31d81928017) (w 0x17a22fbc63b0bed 0x18dc2f845e98c6e 0x181e31b86068be3 0x17fa309c6310c5d))) (q (q (w 0x18742ee45ff8c62 0x174e30e85d28bbb 0x17b2305c61d0c15 0x18142fa45ed8c0a) (w 0x181636880188beb 0x62197c32f0031 0xb3c00c42d385a6 0x18563308018859f)) (q (w 0x62162c2c50031 0xb5400c42d185a2 0xca6194801885ab 0x6219ac3350031) (w 0x1b2400c461d8cf2 0x188e35e80188c43 0x62312c6a70031 0x1b0400c462f8db2)))) (q (q (q (w 0x18de36680188c63 0x6231cc6c50031 0x192400c463b8d22 0x5e00b83388033) (w 0xce2008c0110671 0x4643064015802a 0x183608c86108673 0x912246c1190919)) (q (w 0xcac39546118ff2 0x18f6091884e8657 0x8aa324c1230935 0x1ef2330c1230f12) (w 0x8b40908217042a 0xac0a346798466 0x1b52348c23f100e 0x1c640088015002e))) (q (q (w 0x1af62be84c48d4f 0x80413b46c182be 0x16b42d285470b32 0x14f2362c4ef0a1a) (w 0x8fa364c50f0722 0x1dfa366c13b043e 0x2b41de46d1852e 0x2cc05c861c8db3)) (q (w 0x1e2617e869a8e57 0x1fe627485270a7d 0xf6c1d282ff0b9d 0xb74386484f87ae) (w 0x233609c823e9197 0x1b7a467c4d90e19 0xe2c23e48d189b2 0x1d041d582ce91a7))))) (q (q (q (q (w 0x57c260474187a2 0x235e14482c091ab 0x92a46cc2d7079d 0x16d245ac57f116a) (w 0xd411d48db8a3a 0x684430c861043a 0xb0c15e81bd03b6 0xe7c3dd48899112)) (q (w 0x46c24c47bb8742 0xee4050854f0486 0x1e8c11648dd877e 0x53c0a887bc91bf) (w 0x23862ca85be8f7b 0x51a444c2711111 0x8ec11e80350386 0x16b42d4856311c7))) (q (q (w 0x874430823c91cb 0x80c0fc81a090c3 0x80e21a879a83f3 0x1e6e08a811302e5) (w 0x1fbe2bf821b0fdd 0xee2473c0a10779 0x10d423748e98826 0x2382476c41311d7)) (q (w 0x10443ca48ef8aee 0x23ce208846e91e3 0x23ba47ac5990b51 0x23aa47bc45f0526) (w 0xd4c03748eb882a 0x5400b862491f3 0x5431748fb8022 0x19a247ec71d0022)))) (q (q (q (w 0x23fe0898119092e 0xf7a480c0a10795 0x7442da490388ba 0xb1c1dc4905839e) (w 0x7442dc49078596 0x163446d4909839e 0x242e2bf83e291b7 0x189e2e586270a15)) (q (w 0x243627c81ab0682 0x150a313c4f90c4d 0x185a46dc5a711b6 0x6ac28546178b96) (w 0x59414d887c8a17 0xa7c470487d8a56 0x244627e8496921f 0x244e08a811302e9))) (q (q (w 0x228248ac045096d 0x125a0e8c1d1039a 0x9c43c549178916 0x245602189149233) (w 0xa7c2bb845f0b7d 0x122c24a491b8b2a 0x247e1bf860e923b 0x126a490c2710ff9)) (q (w 0x93a491c343068e 0x158c2d449258afe 0x17f431449278482 0x16ca285c4f90a16) (w 0x16da314c4ff09f6 0x1252494c27b0b22 0x149c2e0492b868e 0x24be2458914925b)))))) (q (q (q (q (q (w 0x16ca498c5090b49 0x24ce21d847106c2 0xb3a488c4f91221 0xe1c19049358072) (w 0x24e60108174926f 0x4400b80150c41 0x24f62bf824c9277 0x23ea49fc2790b6d)) (q (w 0x46c24d48fb8d6a 0xcf41a087c89283 0x18b631685229287 0x1a924a2c2070a85) (w 0x13f424a49478562 0x16442da494989f2 0x252e06a80ea8b23 0x1d724a6c52d0f71))) (q (q (w 0x254613a894f8a2a 0x6824a2c51d1289 0x14743ff495390c2 0x255e0a5824e92ab) (w 0x25660f581ed0bf5 0x13024adc27d0561 0x18c24aec52b02ca 0x1bcc00b8011002a)) (q (w 0x258614582ba92bf 0xf824b1c38308e5 0xa5c2df49658afe 0xab24b3c59512a2) (w 0x24a43b7496984c2 0x254e3df895292d7 0xf7a4b6c48b0931 0xd3c178496f85ea)))) (q (q (q (w 0x169a4b8c3cb079a 0x7942ce49738b32 0x25d64a888ef0f72 0x25de3fe8859028d) (w 0x6843df85150b4d 0x25ee00a893492f3 0xf341a7801105e1 0x10d4305497d8796)) (q (w 0x10d4307497f8876 0xdfc23849818876 0xe1c20884729307 0x23a61cf88e8930b) (w 0x23f24b1c41912c5 0x1ba247ec71d002e 0x117447d498788be 0x7ec0d0498988ae))) (q (q (w 0x14142484205840a 0x262e1d782d28923 0x2636289842d0e5d 0x263e0fe80730115) (w 0x264629782a10b79 0x22024bbc8b312ed 0x70c3fe48818536 0x165445989770b4e)) (q (w 0xf1e1e3824092ef 0x155c2ae88e30b4d 0x241e48386ba91c7 0xbc24c9c45f0b89) (w 0xbe418d499586a2 0xd841ae84b2932f 0x266e31585249333 0xc6a4cec11b047d))))) (q (q (q (q (w 0x12d24cfc2c9058e 0x20bc26049a18a3a 0xfcc2c3482f897e 0x9c03749a38ae2) (w 0x203a013c08b011a 0x78c03f49a581fe 0x111c4d3c0f501e6 0xd5c03749a98662)) (q (w 0x21c04681bb005e 0x26ae2bc881486af 0xf424d6c3fb0ee5 0x14342d243d18852) (w 0x22fc45d82bc935f 0xbf434148bf8516 0x22662be88989363 0xc4a4d9c3fb0b0d))) (q (q (w 0xf8c22489b58096 0xfc43ac49b787c2 0x1e961fd87a48eb3 0x26e612580490199) (w 0x22ec15d853b0eb9 0x16b229dc8150a5e 0x19406849bb8a2a 0x26f6276858881a3)) (q (w 0xc4a3cec79d07c5 0xebc1f183e106e2 0x27060308834937f 0x51a4e1c4d30d05) (w 0x12a24e2c0390942 0x201c0a349c79122 0x272e28d85aa9393 0x3da4e6c3a9079d)))) (q (q (q (w 0x219439049cf80fe 0x9e4122814b10cb 0x144409f84a693a3 0x2756273858493a7) (w 0x14e42dd49d78ade 0x276624784a68a73 0x1c824edc2fd0f89 0xe9c1f149dd873a)) (q (w 0x27860a588b093bf 0x14244f1c37d0a85 0x279e0a5824493cb 0x189a4f4c56d10a1) (w 0x1ce442849eb8362 0x17a430749ed8a1a 0x27be40389c48bd3 0xae24f8c2dd0931))) (q (q (w 0x1e32084c10903f2 0x16b20fcc7fd0506 0x10cc23749f38852 0x27de1de86ba93eb) (w 0x26924fcc1070901 0x14bc2e049fb8872 0x27fe1cb848293fb 0x241a500c07d01ed)) (q (w 0x280e35d89078836 0x90a502c4db0931 0x15d44474a078276 0xb2c16487b4911f) (w 0xe9c1f687329413 0x267c1be847e8e67 0x5c00882c49417 0x283e05687ac941b)))))))) (q (q (q (q (q (q (q (w 0xb1c16484df0639 0x284e2bd83e29423 0xb3416381231409 0x28560e18144940b) (w 0x1b0a50bc4b30d95 0xdf42414a198836 0x1dee105877a9437 0x1b0a50ec1050195)) (q (w 0x241e35d8111120e 0x1702500c4511401 0x11842e04a1f88a6 0x9cc2d34a218a5a) (w 0x289602a831c9447 0xf8a513c5951321 0x32a514c3e106e2 0x28b61fd8a2b8222))) (q (q (w 0x31a517c3eb07c1 0x28ce0818a3180d2 0xf3251ac56f0b05 0xac251bc3cb069e) (w 0xf5435f4a3983e2 0xb24218844d1477 0xc2c1ef4a3d8596 0x20ae2b8882a947f)) (q (w 0x28be2b883a7145d 0x12a22c1c5710b05 0x121a28cc51905de 0x1c44204a418722) (w 0xdf41c38647041a 0x132c2c2484180c6 0x291603181889487 0xb1c16588e70191)))) (q (q (q (w 0x292614282b8948f 0x292e20880f908dd 0xf82526c5610b51 0x1202527c5570ac2) (w 0x284433b4a518222 0x294e10585469423 0x27a52ac2710ec9 0x295e058821f075e)) (q (w 0xaca506c0151419 0x14344b94a5981f6 0x28363678a0c92e7 0x12a252dc1db0a85) (w 0xb2418e4a5d891e 0xb2c4734a5f858e 0x2832530c6bb058e 0x1702531c4450892))) (q (q (w 0x162a532c36b06da 0xeb41f04a6789e6 0x2e405982c494d3 0x29b6298853e94d7) (w 0x13d2537c0ff0f6d 0x3fc1564a7182d6 0x18c03382c494e7 0x2996532854294eb)) (q (w 0x1df605d83ed0ef9 0x93a3f4c3ad0fd1 0x2ec4fb4a7784f2 0x29e636c868e93ef) (w 0x12a435d82c50286 0x15941d383af0616 0xb1c16583e107be 0x15943aa4a7b8afe))))) (q (q (q (q (w 0x15fc53d837107c6 0x29f607c880e94f7 0x92c12282210f19 0x19dc0af81870312) (w 0x1b3c26984df0d96 0x291e53e8a4694ff 0x1b0c52383c90d75 0xf842188a63080e)) (q (w 0x15fc53d8a0d075a 0xe9c21683c8948f 0xb2c3d883bc94c7 0x291c53186bb058e) (w 0x12a401582c4948f 0x9142b382230092 0x88c12542c58492 0x19dc0af8a7514c7))) (q (q (w 0x29ee26984df0d96 0x1b4c523805514be 0x1292523c57f0b12 0x28562b284a9142a) (w 0x10a40b68a6f0d85 0x123c36584d5096e 0xb24119811b0952 0x1f6a537c267059a)) (q (w 0x159c06684a90142 0xa7c3a982c50426 0xb243da86d70af2 0xb1652386bf0596) (w 0xf5421c88670dad 0xb2c16482c50d1e 0xb163618a470d7e 0xb123edca751421)))) (q (q (q (w 0x29bc1e44a118e76 0x2cc53a8677142a 0x21e405083bd0d76 0xb1c11281070196) (w 0x285650882cb058a 0xb1c16580a113ed 0x19dc0f8864693ef 0x4ec07c810f0566)) (q (w 0x8f411f80cb04ba 0x2854347821b13ee 0x2cc3ed4a15858a 0x32c05083bd0d76) (w 0xb2c50a86a50222 0x284402a82c5058e 0x1f6e2be86ca858b 0xb1616287670da5))) (q (q (w 0x17406781030c8d 0x13bc33b8a5f00aa 0x1b2a162c2c50996 0x404159476789c2) (w 0x285628884ac9423 0x291e270848f0ea9 0x29fa537c0a1018d 0x43c5374a7b94f6)) (q (w 0x251a53fc647077a 0x91407c890704f2 0x17ca4a3c3b3018e 0x2040a9805f0bba) (w 0x251c003800502e2 0x267c050814b03aa 0x1541de84b70966 0xb1c16582c914be)))))) (q (q (q (q (q (w 0x1492002c4d3059a 0x184c25b84b303aa 0xb241ec80c10bc2 0x2400382cb0646) (w 0x1afc3da84d3059a 0x1aec1fb83ed0d86 0x1616582c9000a 0x243a003c5791021)) (q (w 0x5c621880098af2 0xb243da83d50dae 0x1416243238596 0x1afa2eeca470d96) (w 0xfcc191c6c30646 0xb142ee86d307f6 0x1b5c29387b8858b 0xf542be84310872))) (q (q (w 0x177616582c90d96 0x178636b814b0e9d 0xb2c16487b5115e 0x161a2eec5dd099a) (w 0x1044498461387f2 0x89c2aa4811892a 0x1ed42f084b6921f 0x133c16682cb0592)) (q (w 0x17844ea86ca8bc3 0x1b1c2ee86d30ae6 0xfb442545dd858a 0xf22498c5dd0d7e) (w 0x29ac02580cf1496 0xf841f184311262 0x1afc2bf83ed074e 0x1b0a2eeca030bba)))) (q (q (q (w 0x1b1a498c5dd135a 0x24c436982c509b2 0x297c040899e928f 0x43c35286470f6e) (w 0x177436180f90222 0x297c02a80ce8103 0x31a4eac9470102 0x297c040805511ce)) (q (w 0xb2c1fb86bb09b2 0x1b4c2ee86c3058e 0x275416286c71262 0x177621483c88103) (w 0x8fa473c15f0495 0x267424c49318176 0x1b1c16682c713ee 0x204347821b058a))) (q (q (w 0x41c0654081928e 0xb401b80cc858b 0x124025879c928f 0x15cc412479d8afe) (w 0x20ee2bf883a933b 0x32c3ce810d00d5 0x267a035c947019a 0x4343618647070e)) (q (w 0x134c3ed8a7a93ab 0xfb419147db8996 0x41c505432387ee 0x27de51e84290646) (w 0xd4450684551475 0x16f42d2843106ee 0x20416582c911c2 0x280e14f85950af2))))) (q (q (q (q (w 0x171428e8533142d 0x11bc156843104f2 0x109450680ff04ce 0x16545018411085a) (w 0x1b0c16682c90af2 0x210433b453393ee 0x11c43638a6b140a 0x283407f82e9146e)) (q (w 0xf8422b843108ba 0x1ed435f857f074e 0xb2c16485330dae 0xc8c4fb86c30102) (w 0x1ed42bf86be8647 0x201c45686d70f9a 0xc8c347821b0176 0x1b3c16489f70d86))) (q (q (w 0x2ec48c43238596 0xdc42128a0c8a67 0xf841f183cb146e 0x21062bf83ed074e) (w 0x1b0c456c111117d 0xb2c36782c90f6a 0x33c39d89d49233 0xfb44208a6b0f3a)) (q (w 0xc8c35289190d7e 0x15e4146853a9083 0xc8c35288410dae 0x15cc30943238d9e) (w 0xc8e19186d31083 0x209448cc7db0da5 0x24624eac3230996 0xc8e19189d50ae6)))) (q (q (q (w 0x24664a389bd05e5 0x251e2b983230102 0x1b1c27385e10d95 0xfec36188510b0a) (w 0x24622f0c573128e 0x2042f086bf07e6 0x6822f0c5730646 0x92c122822103ca)) (q (w 0x2466367815f026e 0x2842338a7d018d 0x1541de83b9133e 0x1aec16382cb14be) (w 0x178436987db0646 0x267e20885aa928f 0x297c02a805d14fd 0x1b4c16382cb0fb6))) (q (q (w 0x1b0c19186bb0bc2 0x29d40c347db928e 0x130412589190446 0x15f43ed867702be) (w 0x1406547db891e 0xaa2002c5e10da6 0x43c32380e303e2 0x9e43528a1901f2)) (q (w 0x52c0028245120e 0xef41dc84b70142 0xb1c16582c909aa 0x1b4c19186bb059a) (w 0x2c411f42a98bc2 0xc8c53045e18276 0x191c08380048c8f 0x251c36187db0d96))))))) (q (q (q (q (q (q (w 0x1d9a323c4ef000b 0x1432386770552 0xdc3fd87c0800b 0x204191800505e6) (w 0x1aec16382cb14f2 0x147440a40058646 0x113c4a640818af2 0xbce09d87c08553)) (q (w 0x5400880170c45 0x2dc31143238dca 0xc344c546478162 0x1b2e2bd83df07c2) (w 0x1d9e09d821d0475 0x91a0f9c1f30ec5 0x15d425f47638afa 0x1fee01c81448fb7))) (q (q (w 0x241e0c581d9030d 0x12cc25b81d502a5 0x251e24786c09233 0x253605380af0bad) (w 0xa543df89cb0341 0x96406e498b8536 0x26ae14b89aa9397 0x16940e382550341)) (q (w 0x272c07949d58b52 0xc241bc83e693ef 0x2dc403407f80fe 0x280e1fe80ca86f3) (w 0x282e1ea831508d9 0x8cc10b80250b99 0xf7a2e6c3b7045a 0x13944a34a0d87e2)))) (q (q (q (w 0x285e08180c6928f 0x133432d82f30cd1 0x2dc44d4a1989aa 0xa5c09989769137) (w 0x19b414d87bf0476 0x96c45b49778436 0x57c0d086150922 0x86c336813302ba)) (q (w 0xa2c32f48b78ae6 0x161c06182c29477 0x28f610d823d0ae6 0xfcc23784390cc9) (w 0x198c07f841b0b0e 0x197c4d680bb0cce 0x22dc4a981b7147a 0x8ec2b986710496))) (q (q (w 0xa6c3df823d10b2 0x21444bb821b0cda 0x12da3d3c7a70ae6 0x9e4156485985fa) (w 0x46408a8858916f 0x25de1fc888a90b3 0x233251ec57f13bd 0x44c4f848cd817a)) (q (w 0x224c3324a5f8232 0x126442c866305ae 0x13a4334866b14be 0x132c08c811309de) (w 0x28420d83be94c3 0xc5c332857f0f9a 0x138433584b710b2 0x4540ba81190cda))))) (q (q (q (q (w 0x298432d84cb0226 0x29d652f866894d7 0x1f32535c4cb14d6 0x11bc20883cf0ab6) (w 0x271444986650872 0x24c432f880701fe 0x29ac33185330176 0x29ae530821b0cda)) (q (w 0xa744a8888512a5 0x165410d866d1166 0x254e5308a6b0ce2 0x254c333866d1159) (w 0x19ac4d08542915b 0x198c53a850d09c2 0x7c431f83970e5a 0x46408a879b03d2))) (q (q (w 0x197c4a986670996 0x196a396c16b115a 0x23fa396c72d14c2 0xa543c648ad8a12) (w 0x18c1228189030e 0x2c405b861502ba 0x1992396c72d0cda 0x19ac50c857f10b2)) (q (w 0x1e9c337872d0afa 0x1cb433687cc8e5b 0x2c405b861491ff 0x92c0ae88ff12a7) (w 0x912396c21b0e5a 0x26860ab88ff8536 0x196a440c57d1101 0x1e9c337872d09be)))) (q (q (q (w 0xe5c087808c8f4f 0x106c18b83be9433 0x7c431f8a190cce 0x19ac25b828b0cbe) (w 0x2ec0b3804d0cc6 0x7a408c80a112a6 0x4540ba80550f36 0x1cb432d87a70226)) (q (w 0x254e126821b0496 0x197c156825d0479 0x28ea530c0f9021a 0x31c530863f03e2) (w 0x86c126827912a6 0x4540ba80550f36 0x1cb432d87a70226 0x1cb642c866a8c7f))) (q (q (w 0x18fc2bf857d0cca 0x1d6c1eb463f8f4e 0x1e6e289875c8eb7 0x20523d3c569047d) (w 0x170242cc5270aea 0x13cc2c249538862 0x29861a882ee9477 0x17162e2856107cd)) (q (w 0x1cb2535c56d0b09 0x24c2396c4cb09ce 0x1b2a53ac8250aba 0x292253cc10710f2) (w 0x18c0634a49820a 0x19c09a818a94f7 0x55c0f986150342 0x914111822102ba)))))) (q (q (q (q (q (w 0x4d6146866d0efe 0x20962b784e71049 0x26bc33484d914bd 0x297e20887d48cd3) (w 0x1e5253fc63f0cba 0x29fc3344a8184ba 0x46408b85550b1a 0x45c1174669873a)) (q (w 0x29fe31f865d0226 0x1cb4334c6690cdd 0xfec41386668e5b 0x18fc32e872d0b16) (w 0x15841e746698cd2 0x212605088488e5b 0x1972541c2670cbd 0x22ea542c63f04ce))) (q (q (w 0x35c04f4a878a5e 0x2152545c3ab1513 0x293445c41f583ea 0x14ea526c3f70852) (w 0x2a1428a865f050e 0x97433685790eba 0x3e4071846e950b 0x2a0c12e866d10de)) (q (w 0x197454286710872 0x45c115822f0c7e 0x19c631f865d0226 0x2944541c36b090d) (w 0xd4432f80150222 0x165c30a85dd04ce 0x16a405c80b30ac2 0x19b412e8a4d13e6)))) (q (q (q (w 0x10a41fb863f0cba 0x45c33886670456 0x197433486630226 0x152c3da46698c7e) (w 0x18521aec93306ba 0x624522806714c6 0x82c274857d02be 0x19c60af83128c2b)) (q (w 0x291633489a30cc9 0x14da478c25d11e1 0x145429f854706da 0x19b414482830342) (w 0x9140ab88ba8507 0x82c09a82830576 0x1543d841358cda 0x196c26a8913045e))) (q (q (w 0x44c08b866b026a 0x2914337863f0cba 0xe9c03583cc826b 0x197405080ad0cc6) (w 0x8bc33486650c7e 0x44c08b81350c2a 0x8aa035c63f0cba 0x1974089811704ce)) (q (w 0x1ae035865f0c7e 0xbba09ac1b90421 0x2b453f42838072 0x1ac1f686630513) (w 0x18fc32e86690cca 0x145429389aa80d7 0x144c1c885468577 0x221445685a68c2b))))) (q (q (q (q (w 0x8ac1f0825d0ac2 0x19a43328113022e 0x1ac265863f0cba 0x19ac4b784b68cb7) (w 0x46408a865b0af6 0x1ac26586690cca 0x18fc144865c80d7 0x199403583ed0cc6)) (q (w 0xe5c242406b8cd2 0xfa445c4115821e 0x3842374119874e 0x8bc035843101c6) (w 0x18fc32e81130456 0x113433340e3822e 0x19a4332806b01c6 0x38e0f4853e80d7))) (q (q (w 0x1832089c51d0fb1 0xb3419c4117859a 0xb36166848c8513 0x22ba19cc0bb0c8d) (w 0x1334450448d899a 0x18fe2b7882e8c1b 0x245a195c4250655 0x2ec3a04647899a)) (q (w 0x19762bc89668cb7 0xf9a03fc57b00fd 0x1564263465f8afe 0x87c2f044c38986) (w 0x178619f8942898f 0x194a331c57712e9 0xc92332c651099a 0x1f1a333c4130832)))) (q (q (q (w 0x5c4bd46698916 0x19b626f89c28cd7 0xef2337c4cd0cd1 0x189c3dd858f121e) (w 0xd040d8801d007e 0x1264246831b063a 0x1ac266848b092a 0x1f0c4788648803b)) (q (w 0x1d0626c83418cc2 0x151a3d8c39d0f85 0x15aa3e3c515040e 0x268c35547d98922) (w 0x1aa4208882f8f62 0x12ca456c4ed0d5e 0xbe42ca86b90a3e 0x47c28486270b4a))) (q (q (w 0x122c3528499092a 0x22b44178417083e 0x19d426586a90fbe 0x1abc27386b109e6) (w 0xd442d6482f89da 0x222c4f78930915b 0x2ec2c3855b0aba 0x13cc417888b87f2)) (q (w 0x129c1a78282905f 0x22be28689ed094a 0x1ae435689db0d51 0x15b41fd83f90d62) (w 0x16142c586ab0ade 0x199a417c82f1346 0x1ac3e183bd129a 0x243e27988c691e3))))))))) (q (q (q (q (q (q (q (q (w 0x128601c84a105e1 0x122c489c2fd0965 0x24ee384893a9287 0x259e2ca85790ad5) (w 0x25be28a82750b59 0x2fa4bac54f0775 0x11024bdc013001a 0xf9a30dc5f70c36)) (q (w 0x4c24e1c577075a 0x2dc06849ef834a 0x2ec4e48930948b 0x29360ac81829393) (w 0x5400880170031 0x2a0c24040198caa 0x29fe02883de94a3 0x16ca541c04b07bd))) (q (q (w 0x42542c58f087a 0x11ba546c393071a 0x1fd2547c471067e 0x1ac33c47f580d6) (w 0x1ef603587bc8cf3 0x2a2e3c06b0b8d 0x1ac3dd400b80d6 0x175e03585d68f77)) (q (w 0x174a2e7c06b0b9d 0x1ac2fd45d380d6 0x17f603585fc8bf7 0x64a2fcc06b0bf1) (w 0x1ac427419380d6 0x25ae035896a909f 0x25623b7c06b0edd 0x1ac285495980d6)))) (q (q (q (w 0x173603585cc8a17 0x1bd2035c06b1299 0x6224a6c3f907da 0x1b6a548c06302ba) (w 0xc0425b4a9387e6 0x16044a68a92952b 0x2a5e394824a9527 0x68254cc5370a81)) (q (w 0x158c2cc824b02ae 0x17c40a94a9b8aae 0x15b43dc41538bf2 0x2a7e24589f0953b) (w 0x2a862b6856f0e29 0x5c00880150c71 0x175c1924aa38dfe 0x2a9e1d78964954b))) (q (q (w 0x10ba456c34f1159 0x2aa62d385ad0b2e 0x612543ca871029 0x1692555c1890056) (w 0x2a0c0644aad8ac6 0x15a42ad8248955f 0x1b2c18983de9563 0x10fc17b83d49567)) (q (w 0x177e00585de956b 0x2ade0ca819b04ed 0x1eea55cc1290455 0xb7c23983bb06fe) (w 0x10cc3074abb85b2 0x55c3e94abd886e 0x2a923e9c2450da2 0x15f44734abf85b2))))) (q (q (q (q (w 0x2b0605e83ce91cf 0x1f7611785510fb9 0x169a561c20b0d0d 0x129a562c5010a0e) (w 0x140419684a50506 0xa3438e4ac78a0a 0x2b2e26f8ac29593 0x2b3628084110b59)) (q (w 0x2b12567c04b0621 0x12b438442b5856a 0x23562be88d495a3 0x12fa569c12302f1) (w 0x141428184c100a2 0x2b5e16e83bc95ab 0x201256cc09d0c09 0x83c1cc4adb8aba))) (q (q (w 0x1404199832d0a06 0x2b0e26a8ac295bb 0x162c56e83f5158d 0x46c42e4add89da) (w 0x141428081790642 0x1744f3817690bb 0x6434382b503d2 0xcb419b8333041e)) (q (w 0x1c2456e87191586 0x51c1388ada9587 0x66410d82491242 0x24865618493056a) (w 0xad40f489e702e5 0x1a1c561812309a2 0x2b1215ac9210d3e 0xbf418d492184e2)))) (q (q (q (w 0xe9c2bf856a9587 0xad256dc5050a0e 0x48c34f42b58416 0x140428385a495bb) (w 0x24ec02e8ad295bf 0xccc19684cb09c2 0x129c3844ad3866e 0x1740bc811b0246)) (q (w 0x6428081e91596 0x1c641058687041e 0x141415a87110c7e 0x140c1968333066e) (w 0x129c3fd84a49597 0x1414280819915c3 0x2b9605386e495c7 0x7a41078ad30031))) (q (q (w 0x1c4419b8333065a 0x1e143024019856a 0x2b2c00c8686841f 0x2dc30240198416) (w 0xb74384420b8162 0x64490869e856b 0x1e161cb853c8033 0x18fe28285030c7d)) (q (w 0x1414283839b0ad5 0x140c28087849597 0x6740cc80190422 0xb5c16e8ad08f0b) (w 0x1f0434f4ad18a02 0x175c1de80a70142 0x23a41bf83250f76 0x1b94568831b0706)))))) (q (q (q (q (q (w 0x16402d811b07da 0x13dc26f817702e6 0xc42573c2f50d9e 0x1a1c0f48ae70666) (w 0x18fc38c87850dfe 0x14142608ad50296 0x141c40947858a06 0x15f43c248138a06)) (q (w 0x140c2be84be8f0b 0x15441a4ad58a0a 0x1a1c0f484df02ee 0x664108863f0e32) (w 0x2b543c28019033a 0x14142be84c10296 0x974562463f8a06 0x1ad40f482b30f0b))) (q (q (w 0x113408a48358032 0x84441a80ff0dfe 0x6435a819d0332 0x175c05283bc822b) (w 0xe0c1bf83250f76 0xc6c474805900b6 0xfb437282dd063a 0xbd408a83f10dfe)) (q (w 0x132c34386cf09ee 0x45631f84e10e12 0xb7412e8acd11b9 0x24c413c86e50556) (w 0x48c34f821b0492 0x1ad40f481730236 0x13240a587090032 0x15f42828503022a)))) (q (q (q (w 0x1a1c31f84cb09c2 0x20d610d89c8822b 0x48c16e869f0dca 0x1c243438179063a) (w 0x85c2ef83d89393 0x1a7c3c2822b0aa6 0x2a92566c6cf106a 0x24c19f83ff06be)) (q (w 0xee41ea83d90636 0x13dc1ce82dd077a 0x2b74566433f8d9e 0x16c19f86e5106a) (w 0xc44006803b1392 0x1a1c0f4833305ea 0x8fa02dc6f30e12 0x1b9416e83bd0142))) (q (q (w 0x1a7c10d8acb1262 0x52c0b9811b0246 0x15f408a805b0992 0x1a1c0f485050a06) (w 0x18fc27087090996 0x141428188d480b7 0x1ad202dc05b09d2 0xaca08ac01904ce)) (q (w 0x86c125433f81fe 0x6b40da84968993 0x235614887208c7f 0x272610a82170f79) (w 0x2b2e1d3857f0eb1 0xa42566c2dd0cd1 0xbf44324ad5914e 0x2b762088ade90cb))))) (q (q (q (q (w 0x140c28385790b79 0x1e141554ae7853e 0x2ba600c86b503d2 0x287e2818279143d) (w 0x169a575c55d0475 0x26d40644aed84ba 0x29c2ef49b587c6 0x7a445382aa95df)) (q (w 0x141c57680190d6a 0x5f40b448a78a02 0x14451e417d8092 0x1441f14af182d2) (w 0xc4c22f865e95e7 0x16c453833315e6 0x2bce1f683a70aee 0x2bd60bf817b094d))) (q (q (w 0x52c43285791025 0x16c38884d3114e 0x14142808af49027 0x204c3794af5914e) (w 0x1ff434f481395e6 0x5cc12e82670236 0x2bd42d886870556 0x12e4384854f07aa)) (q (w 0x7a417e88b1096e 0x204c38e88a70296 0x1c4426980190d6a 0x11341ee481380b6) (w 0xccc2bf815d0626 0x229c1f48af1074e 0x204c379819d00b6 0x5fc106839887bb)))) (q (q (q (w 0x1404199832d0a06 0x2bc21ccc3dd114e 0x204c379839907da 0xe66453805b033a) (w 0x1cea1eec0510625 0x67402d88a702fa 0x16c269871082fb 0xfc417e86f29027)) (q (w 0xf542d88ae895e7 0x2bcc37984b9073a 0x52c0be881307e2 0x1b9402d8711114e) (w 0x287c574417d8732 0x5f637f817d0e3a 0x3408d82ef0955 0x5fc343816902e6))) (q (q (w 0x1414280832d033a 0x134c453814b03d2 0x2b1c1cc805b0e22 0x40402f48138732) (w 0x2c15983210bb6 0x1eec1d081150706 0xc0424c88f10256 0x1b3c27b816b05ba)) (q (w 0x122c1cc86e503d2 0x133424688a106ca 0x1c2400c86b502fa 0x52c02d87111026) (w 0x7a43e88687114e 0x1c2426688a70296 0x17e02d87111026 0x90c050899f0fd9))))))) (q (q (q (q (q (q (w 0xe6437285010a0e 0x17c34f88130e12 0xcfa02fc8a702f6 0x5f40f4805f04ba) (w 0x1ad202fc0190d6a 0x11ba08ac01901fe 0x18d433385250b62 0xac40eb82510bfa)) (q (w 0x5cc08f81150566 0x1b3c27b805f0d0e 0xd941cc86e503d2 0x5f4266848d1142) (w 0x204c38480190d6a 0x229c0a5805b0e22 0xe7456883b88033 0xfcc37286f315ba))) (q (q (w 0x6438c858b07f2 0x17e453817b02fe 0x132c2768acd0e11 0x6438c805b0e22) (w 0x15cc2c2805f0d0e 0xec208ac0190e32 0x141c10d856b1346 0x45434f85730a0a)) (q (w 0x5a400980190e32 0x16c453819d00be 0x1c6208ac3b3066e 0x2bc208fc019118e) (w 0x22c4379412b87d6 0x47c27687090256 0x52c38881150dca 0x16c453819d00be)))) (q (q (q (w 0x14fa00cc0190e32 0x16e00c85010a06 0x244a02fc1230455 0x1f9208ac7210a9e) (w 0x47e28185070ada 0x10e4095cadd08d9 0x150c1be811f0e3a 0x1bcc00c85010a06)) (q (w 0x215c41486e4823f 0xbf408f86ff0ae6 0x139c38884cb0de6 0xdf402d84ed0e12) (w 0x6428085030a86 0xb8424c411f9346 0x9741554125824a 0xc06027831282fb))) (q (q (w 0x5121ccc28b0581 0x147c2d943b1806a 0x10f41ea45db8876 0xe2231ac2fd0746) (w 0xd7c2d946178c2e 0xc14246436186c2 0x24ac239430582a2 0x1bca3e8c38305b6)) (q (w 0x1b94390821315b6 0x100c47684010aaa 0x9ec2c8440188de 0x204e2148ade8fcb) (w 0x12aa450c33d0edd 0x17ea453c5050a02 0x3da478c27d04f6 0x150c1cb84770b86))))) (q (q (q (q (w 0x9e408382450b4a 0x140419985030a0e 0x3ec15644778032 0x2b141cb825d0caa) (w 0x6428085030a86 0x11de49086b508ee 0x2b4c18f82fd0e21 0xe5c32a81f100ba)) (q (w 0x140c29f854306fa 0x724cfc0190a02 0xb7448988b10962 0xe74388848b156a) (w 0x13bc37284e90e12 0x267c29f88130d0e 0x1b3c28084f70a06 0x1c6423b869f0032))) (q (q (w 0x7637f86b5023e 0x2b4c02e885d09e9 0x47e08f868703e2 0x32c3ce8ad9136d) (w 0x15fc1f880cf10f2 0x11ec13b85ac8963 0x195408f84e90962 0x14fc2a1837d072e)) (q (w 0x14040cf85030332 0x11dc34f86b50032 0x7637f801d0de6 0xe6208fc3650649) (w 0x1bfc00e81110032 0x33c031820a803b 0x2b9c38e43998196 0x132c02d401d803a)))) (q (q (q (w 0x31a00ec01d00b7 0xe1c32a44778d22 0x4aa37fc4710963 0x1404281854306fa) (w 0x7438e84390032 0x1c660f887b68257 0x204e07c81030caa 0x92242ec5490969)) (q (w 0x1340b4857d07ca 0xa2c07b80f5048a 0xf960828337033a 0x254a095cae70255) (w 0x75c25a495384f2 0x3fc00e41d383a6 0x9e450fc2ad133f 0x4ac379857f049a))) (q (q (w 0x5cc1098956958f 0xfb44da4ad18456 0x249405385690dca 0x13dc199814b0f7a) (w 0x284388857f0d9e 0x173c1f68ae48f7b 0x1b3c02a80590192 0x10541924ad38142)) (q (w 0x11bc2388a8f06fe 0x1ef45698177054e 0x9e409586f30d9e 0x24a42fc85fd1026) (w 0x9f4563869f003a 0x54454a47bd89ee 0x1ef411686790aa2 0x1c2457184e10e22)))))) (q (q (q (q (q (w 0x13dc0908123023a 0x1a1c563869f0d9e 0x54635a871d04fa 0x17f43fa84010649) (w 0xa9c0f68933151e 0x8ac568854d0aa2 0x1c74494827d02a2 0x1bcc2bf86cf09ee)) (q (w 0x1a7c00e82790256 0x264c34386b5158e 0x1bcc2bf85030a0e 0x12520a8c2790256) (w 0xb74209848b121a 0x11c4372870906fe 0xfb427782b308de 0x31c066818b01f2))) (q (q (w 0x1c44050811b00ce 0x57c116822b0c0a 0x914109822302ba 0x6436781510492) (w 0x4ac379857f003a 0x1ad413c8ac70d3e 0x8aa0a8c6b5143e 0xb4177416d82da)) (q (w 0xcb406580c707da 0x3e408686fe805b 0x48c38484ab005a 0x8b411580a10236) (w 0x1bcc00e85050a02 0x1a7c10981510256 0x1bcc2bf893d0492 0x72200c6870256)))) (q (q (q (w 0x278c238450781fa 0x6428085030a0e 0x9c415c4503803a 0x642818655021a) (w 0x141e13c84008a07 0x140e0a882790a05 0xfb4237841b0dc9 0x28406380cd01f2)) (q (w 0x84c1078067045a 0x15fc122824902ba 0x4ac3798279003a 0x140e281869f0a0e) (w 0x32c1f680ad0dc9 0x28c2283c0a101f2 0x11c41c38655021a 0x141e050801d0a0e))) (q (q (w 0x1d7a2fec92102a1 0x3140c1841b0fda 0x640cf819d0142 0x29f400e419d803a) (w 0x131c15a83208dff 0x18c32a8605070e 0x7402a806700d2 0xb415b8ac4856b)) (q (w 0x46c0918709114e 0x202c116822b0142 0x1bcc200828d0e3a 0x1a1c28181510256) (w 0x922016c5fd0d3e 0xade109880b1592 0x1b94384841b0fd9 0x83c01b80b90956))))) (q (q (q (q (w 0x1414280824502ba 0x1b92200c57f003a 0xa2c20045018dfe 0x31c1f685008803) (w 0x83c1ee806707c6 0x914558815d02be 0x1004145857f0666 0xadc28382310236)) (q (w 0x140c09586f30afe 0x54401685fd0d3e 0x48c16e87dc805b 0xb63c2802c82a3) (w 0x1bc53f80c31169 0xcb40cc80b70416 0x10c409586f30032 0x195411e821b005a))) (q (q (w 0xab4158825d03e2 0x9341258279133e 0x4ac379857f0436 0xb743a840198d0e) (w 0x29ca107c7c30333 0x6434f423184ba 0x40451c40198d6a 0x283c2a987d6856f)) (q (w 0x7435a8019065b 0x43425884728033 0xf92200c01d01f2 0x6601680190862) (w 0x1bcc1f684311075 0x64372802d0256 0xf9608089848033 0x1fb42a782290931)))) (q (q (q (w 0xec55d42298f86 0x13dc050820b077e 0x1952258c01d0d9e 0x11cc25883871466) (w 0x106c35a80ff0032 0xcb434f44b1803a 0x12c600e86b50962 0xe640ce804d01e5)) (q (w 0x82c00c802d0862 0xcdc0cf80b101ba 0x31a0cec4b1020a 0x12c40ce8401056a) (w 0x67600e841b0032 0xa2c122867107cd 0xccc2bf87d70736 0xb4218812b0de6))) (q (q (w 0x1a7c00c84b1003a 0x642588783033a 0x761f6883a8033 0x4ac37980190dca) (w 0x173a00cc02d0862 0x16c00c402d815e 0xacc13488f08033 0x4ae229800880b7)) (q (w 0x676171892b0771 0x11ca0cfc29f10b1 0xb8c1dc420b8bc2 0x5e40e68154856b) (w 0x11c0ba42e382ea 0xcde13888e48667 0x4c40bb818d02a9 0x1552098c2e313de)))))))) (q (q (q (q (q (q (q (w 0x17ac09841558b26 0x63600585d30bde 0x19721ccc2d90649 0x27bc0bb44018032) (w 0x15e438a44b182ea 0x231227bc24b0afa 0x16c15845018a1a 0x1a8a281c95900b7)) (q (w 0x8ca282c6970256 0x164e091850784ce 0x8622e7c0170c75 0x27fc32142198ba6) (w 0x4400a85ce8bfb 0x16e4201811e8b9f 0x47e2e988f10b6e 0x15d429a82a11029))) (q (q (w 0x19561ce8ad68c0b 0x183c2f385f10261 0x17d409845cb8b96 0xa2616682890bce) (w 0xa242aa84030b95 0xc5c17e818d012e 0xd0c002839d05ee 0x1d0c34c4097808a)) (q (w 0x175406042898d46 0x25a166c5f30183 0xe741ea872305be 0xb7c17b8aa4812f) (w 0xeec04b83bc8807 0x1c6a04bc655073a 0xeec20886290e86 0x195404b8707073a)))) (q (q (q (w 0x47e2eb811e812f 0xc0e181814f0edd 0x13122e5c019113d 0x24fc12445d582ce) (w 0x25022fac5570b1a 0x19762d689270a12 0x2ac20b841f1549 0x14343c2f70ce3)) (q (w 0xf5402280970126 0x1a7e3148723073a 0x177a35ac01b1271 0x840bc46cf8156) (w 0x3044ac46e58036 0x177c02280930dca 0x24c00286ce8183 0x1c8c1ce83d5008a))) (q (q (w 0x13fc27e85548d9f 0x1a1e38d86868dcb 0xbdc33889490e0d 0x24c1db84110e86) (w 0x1140498687008a 0x14391839d07aa 0x1a1e11280970d3e 0x1a7e1ea80450bbd)) (q (w 0x8c379c093000a 0x1c8c1ce86870772 0x1a7a343c225012e 0x1a7e0028723073a) (w 0x1bfe08e82650465 0x8cc0bc82a51015 0xa9600f8025045e 0x1c2600280af15dd))))) (q (q (q (q (w 0x1bfc1a182a5023d 0x14060411f877a 0x1a344948093008a 0xf5434380970d3a) (w 0x8ca060c723073a 0x177a152c11d034e 0x1dac3574687800a 0x8b4091825d141e)) (q (w 0x104434f8217045e 0x1daa34fc39d0776 0x47c11986af04ba 0x1a7c001812105ca) (w 0x141dd83bd0822 0x1c8c1ce83d5008a 0x2b406040038c52 0x632001c0c10006))) (q (q (w 0x21ba060c02305ba 0x6445f411f8032 0xc5c17e82e28243 0x1d02005c00b0bde) (w 0x41445f418d85ba 0xe00182e58032 0x17c417184170605 0xa960e682a50bf2)) (q (w 0x1cba181c07100a5 0x6438687050576 0x1c3215dc2d70a02 0xaea280c6f90256) (w 0x104408d812305fa 0x11400583bc8577 0x2e391839d07aa 0x7c0ba82a502f1)))) (q (q (q (w 0xaec11782150016 0xeec1de8343000a 0x1c8c1ce83d5008a 0xbf430581168017) (w 0x182c0aa411785ee 0x105c13182f7022e 0x85c117822d0246 0xef41a180050016)) (q (w 0x2e1ce83d50776 0x1c6c31e87430e0d 0xeec208800b09f2 0xe001839d012e) (w 0x302005c0191355 0xa04bc2fd062e 0xe641dc40038d9e 0x45e09086ae8183))) (q (q (w 0x5561ce8a0b0771 0x2562152c29310b1 0x211c46242bb842a 0xe66286876b04ba) (w 0x1c3227cc03d063d 0x104416b81710732 0x17be1ce83bb077a 0x100e16c82ff0805)) (q (w 0xc2f7c0ad0bdd 0xcce02083328bf3 0xd061ce82dd0681 0xf64021803d02e9) (w 0xd042fc43338666 0x283c15d82aa8bf3 0xaee30588f104ce 0xd0c15d83990e0d)))))) (q (q (q (q (q (w 0xef437f841105ae 0x10f421f80ad0776 0xe7400285f90006 0xc9449182b48577) (w 0xccc05780a70bae 0xaec09185931222 0xe742fc843d087e 0x1aba15ac003000a)) (q (w 0xe6408b86f90222 0xeec1de841105ae 0xe742f78439015a 0xad600182b50682) (w 0x238215dc0090e05 0x1abc1a0c579051a 0x47413582328bdf 0x17e610b85d6823b))) (q (q (w 0xd8c1af84f907b1 0xbfc02c831c89f3 0xd8c1af831a8d3f 0x221c18b81308e23) (w 0x172c2d2413187b2 0xc5e3b5850d04ea 0x140620885050a02 0x231455b85990f95)) (q (w 0x1a6439a85ad0b4a 0x7c452c471d8032 0x27fc12e86510e83 0xc5c37c810711ca) (w 0xa8c16b84110e3a 0x7c407d805a8ca3 0xad4218865080b7 0xe741dd83bd0006)))) (q (q (q (w 0x12c402183d88ca3 0x182c2f582ff00b2 0x922258c00109f2 0x16941458aad0aae) (w 0x1aba27cc7350d1a 0x7e4161471d862e 0x1c741388105057a 0xeec20884f90032)) (q (w 0x203415a8651073a 0x10ac15485ce83f3 0x1a5c35182890846 0x17cc09844f98032) (w 0xf62098c0930bd6 0x141ce85df012e 0x46c19980978046 0x294050839d0f82))) (q (q (w 0xe7428083b90a0a 0x1a8c1a0868c8a03 0x182c09880968683 0xe7401182d90962) (w 0x225c3214097800a 0x104424189ff06fa 0x10c41ce80970772 0x10f434b81070d3a)) (q (w 0xcca098c501087e 0x25410c87c10236 0x28400281910dca 0x6462af84a4812b) (w 0x2561ce8095012d 0x25e011843f087a 0xccc10cc0a50ce1 0x2841ce823f0236))))) (q (q (q (q (w 0xee4002821b0963 0xc5c3834505873a 0xe741dc84110a0a 0x4c4280843f012e) (w 0x25e0fc82b50006 0x10e421880090d45 0x10cc21b80948263 0x106c1dc40958046)) (q (w 0x25c098839d012a 0x25615a800303f2 0x16e305805b0bf9 0x25e24784e10949) (w 0x682098c019050d 0x6414241a18032 0xa1600c861083f3 0x1e32143c0190f99))) (q (q (w 0x6414b43178032 0x140600c88ba852f 0x1672282c0190f7d 0x64459459d8032) (w 0x17ce00c86d08b9f 0x2222008c0190021 0x6400a45fd8032 0x5e00c8016802b)) (q (w 0x25e2308c0190cc5 0x644be46518032 0x14ee00c853a8cc7 0x422102c0190409) (w 0x644c541098032 0x1b4600c89d48ce3 0x2a320f9c01903e5 0x6452446e58032)))) (q (q (q (w 0x19ae00c866a8e3b 0x2a1a0adc01902b5 0x643e947518032 0x6600c8a9a8ebf) (w 0x5d204ac16b0129 0x4431d478393ce 0xe743e180948f0b 0x1ef616e89488f1b)) (q (w 0x124c3ef83370fe5 0x1efe28082bc866f 0x41c1de80a108ed 0xb9434686ad0436) (w 0xad41ce841b066e 0x104404a849302d6 0x106c3c643378f1a 0x1f3610c83bc8f97))) (q (q (w 0x186c1b1835f1051 0x1f4e1ff841f000a 0x252258c0050961 0xc3e5878d0fa6) (w 0x42e08589fe8fa7 0x2b5a23bc21b08ed 0x2541ce821b0962 0x1f4c001843f0f1a)) (q (w 0x41c20f805a8963 0x1f4c21f84b10d2e 0xad43c6841107fe 0xcdc0018431000a) (w 0x5431b40038f96 0xa02dc011002e 0x271a001c0950f7a 0x1e1204ac13b09de))))))) (q (q (q (q (q (q (w 0x202215ac017002a 0x12c62778337826e 0x1e1627781371429 0x62a3afc29f0ebd) (w 0x18723c6c2ef00ce 0x1a8a3dec011002e 0x7cc46b47cb815a 0x7ce3b2826d0a02)) (q (w 0x27f23e9c9910b39 0x1f7628282a18542 0x25443e9855d047a 0x289c2ce47d38b2a) (w 0x90c2ae81330b3b 0x27dc07b47f5847a 0x245448c407b80f6 0x204e2728a5c901b))) (q (q (w 0x1412414c8670d15 0x1434256483b8a5e 0x2843e9484789de 0x22263ee888490df) (w 0x8f428289a11051 0x86c00187310142 0x227e27784a49053 0x20a40b887d50d45)) (q (w 0x1f7439f4829873a 0x204e09d88128fbb 0x186a453c41b1051 0x251c3c448b387fe) (w 0x8040d048bb85ea 0x10c415d48bf83ee 0x1ac1de42bb914e 0x186c22083430c3e)))) (q (q (q (w 0x251c358406b87fe 0xc6c020806a8883 0xaea035c7110642 0x4ec3fe42bb8256) (w 0xa6c14a81a08c37 0x235e4a387148c3f 0x22ca486c11103e5 0x20a420f88a70dae)) (q (w 0xa6c282441f8576 0x1c340a5861b048a 0xd8c1b3873d0972 0x1a2c10d88e70e2a) (w 0xd8e15d841f0006 0x232c16b83b70731 0x229c36b841100d6 0xd8c351841f06be))) (q (q (w 0x1ae1ce88290576 0x280a15dc13b108d 0x1454397436381f2 0x116423088fa86cf) (w 0x22fc2978542883f 0x169c1a5826f0a0a 0x1cbe2ca85130b4a 0x1cf60ac807900a5)) (q (w 0x556035841b02a9 0x20a61ea80450e11 0x229e34b82f30df1 0x1f4a0e8c1d1055d) (w 0x21bc1dd42af88a6 0x11642308aa290df 0x1cbe3e9872f1167 0xe7433f83bb0142))))) (q (q (q (q (w 0x28415747d38006 0x5541ce87d30776 0xe743e184f8855f 0xabc1ea87890aea) (w 0xabe0358155073a 0x13e6001872f0cfd 0x18c39e85050e7d 0x13e405880b70c72)) (q (w 0xe7433f83d505ea 0x1f7227cc4110006 0x55427c841108a6 0x1f320aac2af00d6) (w 0x105c1ce82f70806 0x52c458869a85ef 0xa2455687f90496 0x15e43af85150402))) (q (q (w 0x10440aa80030ce6 0x99455c4155855e 0x149c100853e8513 0x2b40aa42af89d2) (w 0x13e613385cc88a7 0x1cfa397c0150f79 0x104400285cd04ba 0xe741de83bb008a)) (q (w 0x114c035872307aa 0x12a20aac155073a 0x1b020bdc17f02f6 0x5fe473856709d2) (w 0xbd417e88d71195 0x173610d88e688a7 0xee416b88131195 0xc34582fd0e2a)))) (q (q (q (w 0x554035839d07aa 0x1ef41db84988f7b 0x46c2e687150916 0x86c179823f0e1a) (w 0xc0aa868b0142 0x232c40987148b9b 0xef41ea82d705fa 0x554345806b073a)) (q (w 0x5543e585cd0006 0x173422983bc8b9b 0x1ac0aa868b07aa 0x1d8a035c003073a) (w 0x26407a415582be 0x8642eb80c08133 0x9c4082811e8183 0x2ac05280c088a7))) (q (q (w 0x5640318182814b 0x3060828a548157 0x17363c588a90a09 0x10e433f81070862) (w 0x1a023b1c00300d6 0x22a428282dd0ed6 0xef420881070862 0xe743b180a10e62)) (q (w 0xc03584390cfe 0x1e2e16f8abe8ec7 0x1ef6143857d1361 0x1a0c34086711149) (w 0xef420882fd05ba 0x86c05085f50e62 0xe743b183d50f7a 0xaca2fac06b0006)))))) (q (q (q (q (q (w 0xf418e4671834a 0x8643b1c2ff07b2 0x1ac21f839d076e 0x41c2e64219800a) (w 0x10c42e6c2dd114e 0x8641dc85f50872 0x91210cc39d00d6 0x17341de47bd8c3e)) (q (w 0x10e4218839d0432 0x187a10cc5f500d6 0x1e042e6c7fd0266 0x2dc05886210a0a) (w 0x60a15dc9a10576 0x61a0c1c50503b6 0xaea0b0c16109ca 0x2841de82d705ba))) (q (q (w 0x14142e642bb873a 0x17d415d82188b9b 0x1f2e0eb85228433 0x1882367c2190d9d) (w 0x31c53d806705e6 0x229c2ef8091020e 0x11c2164c0450592 0xc54164846506c6)) (q (w 0x1b3c1de82df05ba 0xf542c083d30766 0x17d410c8723073a 0x67210cc5f50576) (w 0x1d8c05242bb8916 0x86421f843d0d1e 0x2961ce806b077a 0x245439a8489113d)))) (q (q (q (w 0x100c47383d90d36 0x18ec04882230f16 0x2840638a7b00ce 0x10fc21e868f073a) (w 0x41c16e87f305ae 0x19cc03584390d2e 0xb2605282190006 0x100c1b1ca1b063d)) (q (w 0x154033863b0122 0x41c34780c714f6 0xf41b145f58d2e 0x86434b868f0f16) (w 0x211a1b1c39d07b2 0xd8c048863b006a 0x10442fa897b1176 0x41c3f982c90e62))) (q (q (w 0x10c400186730766 0x10e434b843f087a 0x29416b821900d6 0x86434782f6814b) (w 0x24c1dc83d5008a 0x294391839d077a 0xf5445d87f28127 0x24c0018673073a)) (q (w 0x1b62049c219014a 0x1ac2052c093073a 0xbf40bf8219921a 0xe2c24142c985ea) (w 0x3ec1c4831e85ef 0x6bc1ec80e5007a 0x4bc3c5840301aa 0x283c1198217042a))))) (q (q (q (q (w 0x24c001839d04ce 0x17dc30c83b70872 0xc942f685ff0bca 0x1ac21f843d0686) (w 0xf616e82df058e 0x31c4bd861f139d 0xe2c1cb831f00aa 0x22a43c2848306fa)) (q (w 0x41c1648117020e 0xbf44a3821881cb 0x10c4072411785ea 0x8941d982dd007a) (w 0x29420882d70126 0x6be056873081cb 0x2fa072c0e50126 0x41414580670132))) (q (q (w 0xff4356874d143a 0x16041e983b3007a 0x10e42188093044a 0x24c07281af00d6) (w 0xa2c3df4099814a 0x39608386751152 0x19fc072803d0fa9 0x10c421c80a50132)) (q (w 0x24c0358003073a 0x11416384f8807b 0x217a04cc39d07aa 0xedc486839d022e) (w 0xe7439183d50132 0x396052803d0126 0x26bc277850d0321 0xf404c8722822f)))) (q (q (q (w 0x110442f40998126 0x18844a38636835f 0x24443c80cf00c6 0x2640d785df020a) (w 0xb7c16e82fd07fa 0xb1c2c083d30766 0xbd407280a5076e 0x1c8c1ce83d5008a)) (q (w 0x70c0d04091807a 0xf4414872281cb 0x24c048839d0776 0x26438483bc8123) (w 0xe741ea80450126 0x48204cc03d0e46 0x26433a81af8222 0xeea04cc0030122))) (q (q (w 0x24c04c82198e12 0x1c8c1ce83d5008a 0x6b40974099807a 0x85c2f6822f045a) (w 0xb7c16e84030cce 0xedc209839d156a 0xf5433b806b014a 0xe7404c867f007a)) (w 0x86400180910126 0xe741ea80450126 0x1ec03d0e46 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,57180443811881),(2,67),(3,140204511707358),(4,2089182),(5,17114710188),(8,119860593524869),(10,119860593524871),(11,119860593524883),(12,16845734057),(14,14899929301),(19,62871669684270893737582734),(22,119989023840511190087385094),(30,544993836008136789),(45,1035947774888738918),(47,454896551270432809),(61,8191336267255999774855),(63,69823399128548118870745222),(64,17114316911),(74,1031432078955454612),(75,129757876101316),(85,792729753027379335),(96,12953493673),(104,972865490375549061),(113,130857723297841),(114,130304611565733),(132,869299194305134737),(133,123709958094993),(137,127557308375149),(138,495453140528382039),(139,125908846936233),(140,123709488275604),(142,29140078370836),(143,12953551008),(144,1581216),(146,468429893160738821),(149,2089185),(150,10773132750418941878276),(151,10773348923201055662084),(152,140200686117036),(154,7084401001952498221200),(168,454910295165706260),(169,32038674249289998237229062),(170,127006345150633),(173,1040433780048076967),(176,8523427179288220205191),(182,2213848007116476194855),(184,2089055),(189,8449626707038779547815),(190,103908211408944),(191,15503769769),(193,57733181571102857730752648),(198,4464566976134823452713),(200,1130533264413204676),(201,1769972931565568044),(204,468429892288667684),(206,3837377684775725842509),(207,2089191),(208,12483674284),(215,1843393),(222,12148154541),(232,257522661737749244834262409248),(233,468430992672546863),(249,12953395360),(250,7674633757517434462344),(252,12953575596),(257,69825498669118),(258,12953534641),(261,31435797989182994966487072),(263,468429892758446116),(276,31435797966661147397955637),(280,103910358917182),(290,1556646),(294,16510337205),(320,96113661366432238636785710),(321,116561924366501),(322,15503704236),(323,16510263444),(324,454899300049502253),(327,14497095816),(328,69825297276990),(331,17114325164),(334,17114218671),(336,17114579119),(338,17114652865),(340,140204243165391),(343,1148547662855119017),(346,981897982156111924),(347,436884902143926289),(349,3837386693624248025165),(354,15101264020),(358,162179508748294),(359,108311694327940),(360,109411205955716),(361,116008275722372),(362,124804368744580),(369,88859885123832280323784710),(370,193),(371,11953940565911115702276),(375,116561924366468),(376,125358017388676),(377,125906229469332),(379,1013431976714690720),(384,126457663250575),(385,891803995416363143),(386,4464575992130506661895),(387,12027736550504854511622),(391,126458200178887),(392,117661570228358),(393,126457663250566),(395,105015844151461),(401,981901280825409620),(402,15053020595190753755202),(404,112709740839044),(405,14698610901),(406,53332018733109),(407,113809252466820),(409,3837314625581896466439),(410,120406322233476),(411,1044961022799356073),(412,99515802632276),(415,53330676514864),(416,999898081778991156),(427,66800826099900788803485832),(428,130303671771268),(430,4685909891720273322016),(432,69827176308815),(435,17114562733),(444,99517749108869),(460,1031445274100670484),(472,810742502202318997),(483,66801010733996155004666020),(488,1013428677709955220),(494,126457663250599),(495,122060287959238),(498,121502544961553),(512,17114579125),(527,1148540514217754688),(545,311992929939422362203222278210),(553,1581237),(571,1026920232118386836),(582,544992186539229222),(584,15436906723),(592,128106796458149),(600,125909249401001),(609,1071984270166769830),(611,125906229469331),(612,16510263462),(625,136904701681880),(635,97867675975782),(640,12953559214),(641,122106193731489567393259552),(642,12685058222),(643,35737684967444),(645,4021732513529488326700),(652,8560320698774942154884),(657,1648378493358686254),(658,1648386740299874350),(665,14295769269),(667,1144045712428351662),(668,9408965512754550874334),(669,140204242903230),(705,136904768684247),(712,69826370846779),(713,454899300049428500),(718,140204243140780),(719,9076816018191838306482),(736,140203706269886),(737,113260906021007),(738,77078097870495646521802942),(739,1751936540138848260),(740,53332018872340),(741,16845807788),(742,105015508582569),(743,17114308789),(744,414377898519330836),(745,1823994134176776196),(746,9076843046387410583687),(747,1842008532686258180),(748,945855437886095507),(749,572024229798355023),(750,1013428677710069956),(752,468429892288651341),(753,15839232179),(756,10810269458237556883522),(759,1148543264204030016),(760,3252519),(761,17114218668),(763,14499618272979467206722),(764,15089733919010300411908),(765,1819512527466643500),(766,1026926830060634272),(767,14794766178158820032578),(770,17114652847),(771,3252549),(773,14942340130748496445506),(774,544996034964398118),(775,14610298737421724516418),(776,140202632470709),(777,16712122581),(778,127558449995952),(779,262472305868950137102397882384),(781,125906699329705),(782,756685010740740136),(783,1564844),(784,1026900988382969956),(785,954843394345042004),(786,864771401797632064),(787,4021795574921199894572),(788,8523702366),(790,1783486482179801134),(791,1143994578694602878),(792,963850593599782998),(794,69825901322327),(796,1008886589873487968),(797,810728206269186100),(798,3984965149811403989012),(799,468429893160902701),(803,544994935452770340),(804,3984965149812410720297),(808,137451437203630),(810,55531176370196),(813,8117540287061850898564),(814,66497856869809222794911812),(815,122060220809414),(816,3837377668281373466665),(817,68916815471344631917691028),(818,8486529173794392449040),(820,3837386693623106936873),(821,981897982156251301),(822,126455112474729),(823,4464575992129231691817),(824,292766964148117536),(828,2150098844208105591415721020260358),(835,12645591728132),(840,8412530547011919970441),(847,468422194566078471),(851,1117012568181407864),(858,468396903785209861),(862,1044962122311188646),(864,1044962122311188649),(866,8449599692039091814569),(868,1071984270032773325),(869,1040453574210543748),(870,1031423831812767891),(872,137453718986926),(874,1116972980930379896),(882,1013429776952729733),(889,3468379744106497351684),(895,292763115857453076),(904,57180980633668),(908,292763115588943889),(910,106115489988780),(912,56631157776466),(914,9408812373322977894598),(915,56631157776406),(916,1071984270166614182),(917,959359089606967336),(918,1130524467044843668),(919,981897982156013608),(920,50583374045204),(921,17114521813),(922,130304208306228),(923,130306355789908),(924,16577822940),(925,15101264008),(926,891808944829300871),(927,17114562748),(928,35738154770449),(929,17114636508),(930,990897479594311744),(931,990884285454778408),(932,1144045712428294318),(933,140202498072757),(934,118756383391808),(935,2089126),(936,1148553157863260349),(937,2089138),(938,127558718603460),(939,14429962418),(940,135255031472338),(941,572017632124526614),(942,17114693820),(943,17114169513),(944,8412724170455587283040),(946,106115489931424),(947,1031427681311695017),(948,1116974629257904180),(949,15369732284),(950,1143996227424780340),(951,262470492037476332793191841836),(952,140203773141181),(953,2040024),(954,117110606307475),(955,16510238783),(956,137453719003317),(957,17114341545),(958,120960709206197),(959,17114316978),(960,12752068743),(961,855741106556796936),(962,125907236135081),(963,891805644482478215),(964,1035926876180766772),(965,262470492295739758674184388614),(966,70125519875978382674305188),(967,14765629628),(968,572010484829126688),(969,12752117929),(970,14765490285),(971,47834460618772),(972,123709555400902),(973,17114439868),(974,118761685328007),(975,999920078253867162),(976,1013431976446263501),(977,46733808001044),(978,17114800353),(979,116010624778388),(980,127557308883113),(981,14429864102),(982,35737685082132),(983,88515048603696),(984,55531511930965),(985,45633759518740),(986,572010484829143110),(987,35737685065760),(988,140204243271902),(989,262468981064678267941168398340),(990,1409190),(992,12148048020),(993,55531511914578),(994,572010484829167686),(995,127557308883089),(996,3984965149814021595204),(997,1648378493358686271),(999,71335183677961888196108370),(1000,3837377684776531107872),(1003,53332018872373),(1004,9224480048822248685746),(1005,9408911461862038323398),(1006,140202632511669),(1007,1026926273861558336),(1008,1044961022799618244),(1009,8781695134059420057773),(1010,69826370871355),(1011,136904768676053),(1012,135254628827351),(1013,114905475416096),(1014,55531511914516),(1015,14429986997),(1016,468429892288561160),(1017,1026919676791791668),(1018,9408839380075388674196),(1019,4686022469615054348320),(1020,1148547662855143593),(1021,887308094182588581),(1022,12617949348),(1023,105011884277870),(1024,53332488224785),(1025,127558718603428),(1026,103366241173637),(1027,99517749108884),(1028,1044961022799356068),(1029,69825297104947),(1030,88859885128367218314510359),(1031,53332622876704),(1032,9223840466747936972868),(1034,140204243271870),(1035,8560320698775009263749),(1036,16510337075),(1037,53332622442513),(1038,7084198295983431876640),(1039,8449599696438547349637),(1040,9371909852130196578344),(1041,1040437078246555688),(1042,16711999701),(1043,53332153114677),(1045,16712007895),(1046,16712007911),(1047,136902084042816),(1048,936841641964216462),(1049,932354537024651406),(1050,1026937825176912004),(1051,46733271146546),(1052,81919790981202),(1053,140203773108405),(1054,292766963879641105),(1055,53332622934081),(1056,2040021),(1057,139648782286864),(1058,16712007905),(1059,125907236102308),(1060,990910679572062229),(1061,972895731307806868),(1062,486445941139071012),(1063,14647138180723541983236),(1064,16712122597),(1065,106115624198304),(1066,7674638264415596716168),(1067,136905708282069),(1068,17114652862),(1069,8449599696438547857613),(1070,554003234286264358),(1071,8412580035474758303764),(1072,1026924081684324520),(1073,135253286338695),(1074,468430992404308006),(1075,2089141),(1076,16711999704),(1077,126457998540934),(1078,6936791004618186072132),(1079,9408839376221124599890),(1080,8412525993378942713876),(1081,1013431976446255264),(1082,1013428677844263072),(1083,16510238759),(1084,14496825477),(1085,990910679573217413),(1086,127005405601937),(1087,846776241452892228),(1088,15503605935),(1089,34564065937773841473789417406864605316),(1090,16779092156),(1091,56630687973398),(1092,1148555359302697141),(1093,1121524414615560360),(1094,124807187701924),(1095,140204511650014),(1096,124806717800596),(1097,118211795779765),(1098,1062963874222170272),(1099,468418346275381265),(1100,15503605895),(1101,125906229543045),(1102,16510263471),(1104,2150158271677774283444292021501996),(1105,127006345150639),(1106,15503704245),(1108,14899601568),(1109,12752134319),(1110,13758931132),(1111,1121523865933856980),(1112,56631627538470),(1113,1148541065248735328),(1114,64986330637898063820193927),(1115,105007723020320),(1116,1013428677710069908),(1118,9076870068535266418886),(1119,12483698857),(1120,1581222),(1121,1130533264211607716),(1122,1062975420906373284),(1123,2040040),(1124,135802303979668),(1125,1144039658134085701),(1126,959366238378991749),(1127,1144039658134380649),(1128,1026937271394050132),(1129,1013431976714764495),(1130,572013783833829438),(1131,9371977422622113644646),(1132,990909030103941189),(1133,8707800054879306637374),(1134,56826191711672146827321412),(1135,382843355748802580),(1136,140204243140798),(1137,1112514464904028328),(1138,1026941673937477800),(1139,15503605929),(1140,53332421550148),(1141,69825498669088),(1142,572010485097603104),(1143,140202632470718),(1144,14905541226988472623148),(1145,121502545199136),(1146,14765490363),(1147,17114521793),(1148,108313439215748),(1149,981897982156210240),(1150,1144034165945630846),(1151,1433766),(1152,990910679573217301),(1153,118761685901510),(1154,69827176046639),(1155,1044931332160127112),(1156,69825296998447),(1157,118761685926086),(1159,2039977),(1160,58830852235300),(1161,495453140528414807),(1162,468430992672219143),(1163,486445941273698340),(1165,2089175),(1166,486445941273698372),(1167,119687567288490562035482690),(1170,118210252128422),(1172,69825297129531),(1174,140203236507838),(1175,468430992873545735),(1176,117110136520868),(1177,572024229395554336),(1178,108312969494662),(1179,468427692124020744),(1181,1026940575633997924),(1183,105011884277854),(1185,495453140528439383),(1186,1062963872879747183),(1189,698225990771489792647470661644),(1190,119311306784854),(1191,17114300589),(1192,17114243245),(1193,140203705229375),(1194,131404458352762),(1195,135252682358823),(1196,14905446628855839596585),(1197,571992890025566240),(1198,1108013067185963183),(1199,981902380337037398),(1200,12953551024),(1201,53332018831392),(1202,122060287959250),(1203,140202900865202),(1204,35738289135648),(1205,21103644601263457654040081686669410348),(1206,468430992873914404),(1207,14765433005),(1208,8412688192243149996164),(1209,15369470139),(1210,54432000286740),(1211,1121513419298078901),(1213,116560313360519),(1215,122408425186410819356295234),(1216,119688342092277903713206338),(1217,53332622827552),(1219,1004420928631717972),(1220,1004420928095387712),(1222,17114505421),(1223,936844940499099788),(1224,140204511772847),(1226,130307430326404),(1227,468430991464718404),(1228,468430992672694351),(1229,1765480330611507246),(1230,16712007893),(1232,1433769),(1233,2040023),(1234,53332622876737),(1235,8191282198221545406598),(1236,8302021209458958532742),(1238,2040033),(1239,16779092188),(1241,16712122593),(1242,609136020532996765652872331412),(1243,74357424422002278482460809),(1244,1108004267535532167),(1245,14765490349),(1246,136905708314840),(1247,9076834030941080019078),(1248,14496702599),(1249,1148539965468762310),(1250,1049447026616762533),(1252,2150190453584401461496005454520324),(1253,119859586490514),(1254,990912328840544404),(1255,67102983902949884982067334),(1256,3837386689776091447359),(1257,1044961022799421613),(1259,2040039),(1260,1062977070912282788),(1261,572013784035156053),(1262,56631157776469),(1263,1108004270019092678),(1264,91816133959767),(1266,130853695758417),(1267,1556519),(1268,17114800357),(1269,4021795574921199894565),(1270,16711983324),(1272,468429893161099300),(1273,129757473317052),(1274,436899747497435168),(1275,8191336258459906752654),(1276,123709958095064),(1277,572010484829167681),(1279,1013431976714305681),(1280,1013423728363954336),(1281,9150593984538441154708),(1282,544991084745760809),(1283,1031427680908943508),(1284,69825498636355),(1286,123709958054086),(1287,46733606690866),(1288,436884902009765905),(1289,1040450275608510662),(1291,9933299848),(1292,1013406682913554568),(1296,17114456254),(1297,137454792745133),(1298,75323526398020),(1299,17114775727),(1300,1108004270019068111),(1301,123709555220628),(1302,136904298733716),(1303,136904097587413),(1305,11342610577),(1306,136904768807128),(1307,972894631594926228),(1308,292768063391268881),(1309,16712122537),(1310,118761685950662),(1311,999917878962151559),(1312,1013430876934611104),(1313,16712122473),(1314,972877036052947077),(1315,15504023748),(1317,121506840191070),(1318,6494042136800291520647),(1319,138003609223383),(1320,1013430876934627488),(1321,1062977069368484009),(1323,118209647952019),(1325,1071986467646464175),(1327,121501739794485),(1328,130306356584580),(1329,16510140563),(1330,9408911464059450671280),(1331,16711876777),(1332,1108007568822436055),(1333,17114800360),(1334,1062977069301235887),(1335,10738532373),(1336,1117020816129425449),(1337,53330676531260),(1338,1121523864859746468),(1339,135251876954175),(1340,1040455223880646871),(1341,92919471177863),(1344,14764843069),(1345,999917878961578119),(1346,69826371084375),(1348,945858738031591571),(1349,959369536913703059),(1351,53332622811168),(1352,127555161366663),(1353,136903760986196),(1355,1108016365787996326),(1356,628944875140655635248625090734),(1358,140204444598494),(1359,468430992874053668),(1360,136905774579814),(1361,1008926177124515936),(1362,262470492037476332790507159556),(1363,122060287959187),(1364,1062972671590498492),(1365,1044931881915957381),(1366,15839494323),(1367,8191327264454791561351),(1368,1728702),(1369,8191327264457878454404),(1370,69824827506767),(1371,105565801316527),(1374,119687567288493311217205314),(1376,8117526774614708363397),(1377,468430991934488644),(1381,15101255893),(1382,3837386693624247787561),(1383,117661570228361),(1386,91267988701267),(1387,55531042127892),(1392,71335183677961894102401192),(1397,135802303979684),(1398,16779149373)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2753348,get4 s2753348 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2753348 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x552022c205057d 0x244c2da870f04f2 0x1ae27e84fb09fe 0x52c0af84b50e1d) (w 0x13da048c4fd09f6 0x84c27d806b1226 0xe7427f85550122 0xf4001868509fa)) (q (w 0xf639087128007 0x1a84035c3fb14cd 0x24e11c81828123 0x1cc204cc5050479) (w 0x2b3c0c440a58822 0x60e3e2869682ab 0x1ec210cc4eb1059 0x14ac260422f8822))) (q (q (w 0xb260808800857f 0x1cc35385050f1d 0xe5c4188451088e 0x114435342df93fe) (w 0xbde22882f686c7 0x1b5216fc10705bd 0x2c405b8239149a 0x3644d44389818e)) (q (w 0x1a9c0c08614876f 0x87c05883b7047e 0xe2403380630daa 0x606083850503ee) (w 0x16b42cb85130d4d 0x41c17b81810b52 0x1c04208818185be 0x14c42a142df8006)))) (q (q (q (w 0x14142d181f70713 0x2dc03d86d4876f 0xb7c3d843d98162 0x1c7c218886e85bf) (w 0x106c1ce846f0872 0x1a9a201c00301fe 0x100c16f441388b2 0xb7c06086b685bf)) (q (w 0x19c36a40c18006 0x62a16fca7b018e 0x13bc253440389de 0x20cc18744418a1a) (w 0x56403c873d0126 0xf6435340798a0a 0x16a4211842b08ea 0x1cec03c823b0ac6))) (q (q (w 0x2dc36a806302c2 0x4ec263810705be 0x24e40481a080f3 0x106c1ce883905e5) (w 0xc1e980790e02 0x1e600180c10e16 0x14143b3888d0125 0x24e0c3818b03b2)) (q (w 0x28ea060c4f3120d 0x157451d41618ada 0x30428242df847e 0x2bac279858b018a) (w 0x1e2060c2df1476 0x27ec37d42df9476 0x2a84358806b05e7 0x1e42b7811b153e))))) (q (q (q (q (w 0x30416f88c904e2 0x28432a40c180f2 0x1ed437c40c18182 0x12d61ce806b05bf) (w 0x1c1417e856d0e1a 0x1e40608a3b0ade 0x24e09d80928183 0x19c03182d50a31)) (q (w 0x13c409d84c70126 0x1e41d980c109d7 0x129c01b8a6080f3 0x4cc0d040c18952) (w 0x13de11e8243043a 0x24600180790121 0x10e44ee82190d35 0x24434b80030d42))) (q (q (w 0x584351409180f2 0x1e400186a10122 0x24640883b880f3 0xb520b0c38b076d) (w 0x24c220806700c6 0x24e09d84c709de 0x15121dbc4610825 0x7742e0441383ee)) (q (w 0x141445f852f0312 0x23220eec7f504de 0x20bc13887650186 0xad227cca671476) (w 0x126227ec4230856 0x89e2aa83bd044e 0x88c5488aab0da9 0x57c3de88e70402)))) (q (q (q (w 0xdcc45f81548a33 0x239c0bf82210e52 0x218c168415582be 0x111c1c886a682ff) (w 0x14ae243848114a2 0x1be2278c4f10b09 0x14643894555908a 0x195405680788a33)) (q (w 0x108c21586a68bbf 0x17d61be831a8bdb 0x68230ac0ad15ad 0x4140f946198a2a) (w 0x187c1bd80f683e7 0x14341c587a90a7a 0x110231bc6a709de 0x62333c9af0abe))) (q (q (w 0x14342d28667026e 0x1c2c03c839d14be 0x11022efc0030bbe 0x1d7c3a981370ace) (w 0x88415f81a08d9f 0x15f430f824f0ace 0x10e4004871e8db3 0xfec37d47098862)) (q (w 0x1bea391c2190b16 0x243c2ef4731935a 0x89c2c680908e7b 0xe74048c2dd0916) (w 0x1d8e5508a3a844f 0x13c42b681f30d71 0x89c0f986ae89e3 0x13c603c89db09e2)))))) (q (q (q (q (q (w 0x13c43b2c1f30d61 0x1ac35644f18432 0x225a278c4f103e6 0x13b43824767870e) (w 0x231c32a87a989ce 0x1f164ed87bf815a 0x161456684ed0df1 0x1f144d685730cfe)) (q (w 0x1c323dfc4f10f7e 0x101c29c47c590a2 0x1d743cd873f085e 0x4c429d45398b2a) (w 0x1c5456687c48263 0x1f162c2868b09ce 0x14e64d985390b09 0x14e4098c2730261))) (q (q (w 0x13c43e285398766 0x23823e2c7bf0ae6 0x1f362ca85bd06ee 0x15b4056885110bd) (w 0xe743df87c50d72 0x1f1616e886c8f7f 0x1ea627387a90d36 0x17f20c1c2fd0305)) (q (w 0x1ea40c187d3820a 0x178a3d4c9b30b0a 0x127e121823d093e 0x1c322f1c8510f51) (w 0x178c35187c5093e 0x139c34d449f8b0a 0x9c42f1c6a30306 0x127e2c289b3093e)))) (q (q (q (w 0x1cd23d4c7b10d31 0x16a420887a90926 0x127c2ab88c90b4e 0x60e51681828b4f) (w 0x13b4249873515c1 0x1a8c0c1869a8e6b 0x127c2b785a704e2 0x21442fe85e28307)) (q (w 0x161c4d980c30b0a 0x221447187a8893f 0x127c2ab85a90822 0x9c439a88708b0b) (w 0x127c2ac858504e6 0x1efc27881830142 0x60c2b685388307 0x127e417868c8307))) (q (q (w 0x1e2a0c1c7bf0306 0x47433c42c7858e 0x14e6146853a89e3 0x14ee1198a810c79) (w 0x22a2c2ca430305 0x7cc34145a78382 0x60c267856f09ba 0x22bc38245e38b0a)) (q (w 0x15bc2ac84cb0766 0x132c45786808cf3 0x13e441386988e6b 0x19e426b8735115e) (w 0x15640c184cb0766 0x155227cc5e30b0a 0xecc2f184f9115e 0x16142ac81830996))))) (q (q (q (q (w 0x15560df814489f3 0x133c35784cb115d 0x1ac42ac81830766 0x60e2c284f90ade) (w 0x22b227cc4070d4d 0xe43fd82ef04e6 0x143427084a5094e 0x1f4c350456f891e)) (q (w 0x60c00185df104e 0x185435045858926 0x161438081110bfa 0xc2ef839d0926) (w 0x25cc0d045858306 0xaf416181db037a 0x8942b741bd84e2 0x4140de42bd8766))) (q (q (w 0x177c15e86a1037b 0xc38985850e16 0x15bc38542bd8306 0x8940f9868909ba) (w 0x1c4c15e81830766 0x114c35045858306 0xbba2c2c1830b0a 0x1be22f1c143115a)) (q (w 0x130233cc67f09b6 0x9c42f145358a6a 0x14342b784a7094a 0x132c3368681091e) (w 0xecc26f84d903e6 0x1f3a15ec585057a 0x1dac44284110abe 0x1f5c380456f8a1a)))) (q (q (q (w 0x44608f839d0222 0x44208fc4d71599 0x8bc47241118306 0x1c2a117c16b0926) (w 0x1c2a117c22f037a 0x1e426785858126 0x444350822f0d12 0x214a088c183057a)) (q (w 0x9cc280810503f2 0xa088c111045f 0x44615e811109a6 0xa362bc828d0499) (w 0x81215ec4110731 0x14a447d45e392e6 0x22b4442853f0b2e 0x2b8425281bf036e))) (q (q (w 0x1ac4286848f094e 0x5ac26d84d50d5e 0xd3c36247358996 0x129409e82ef0692) (w 0x1ac4286848f0882 0x132c26c84d30d5e 0x1adc00187350cea 0x4f608883b30306)) (q (w 0x14d2157c515055d 0x56e2ba81a102b6 0xa29ac41f111d 0x44435b873589b2) (w 0x134c358478b8306 0x4ec253848f0f7f 0x1abc28684df0cea 0x1adc00184cb0f16))))))) (q (q (q (q (q (q (w 0x44609e81830222 0x6209ec4df0005 0x23f200cc55f066e 0x14fa0c1c5270a52) (w 0x21523c5c5150372 0x15f454b47c583fa 0x1f560ec853e8f9f 0x14f23fac4d1122d)) (q (w 0x7843ea47fb8a62 0x14b427c85be83c3 0x1454289800b052e 0x15e42ca875d0b52) (w 0x1f5630f89e689f3 0x221457081bf094d 0x13b428685570ab2 0x6dc253480990a2))) (q (q (w 0x106c3d4481195c2 0x24439847a9904e 0xe7426e88c709ce 0x204e4ae81a08e63) (w 0x1cc639889ad0df1 0x1cc230ac39d0c29 0x1e5424a47318f52 0x26b434b47958822)) (q (w 0x139c1fd8a349053 0x1ea4398882889cf 0x133c11347319012 0x1a0c2678090844f) (w 0xe74413867f09ce 0x202434040918ce6 0x1a82048c7310122 0x1daa398c701104e)))) (q (q (q (w 0x1854385839d14be 0x202627089d88f53 0x6fc46282d711bd 0x2944d7859904ee) (w 0x1c2c28681110546 0x2b43d4825d0c2a 0x24604880a58d42 0x2b8230ac8b30011)) (q (w 0x24ca3d4c5a50abe 0x116402d48278a9a 0x20b610a876e9053 0x23e2417c25504ed) (w 0x11544e148338066 0x214e10d88cc9073 0x19a242ac21b1135 0x15f44ae466989a2))) (q (q (w 0xb2e16587ba90bf 0x142a308c45f0c21 0x4ac30a450b8356 0x1eee2268a788c2b) (w 0x22ba009c01300f5 0x13a40aa407b89da 0xf6619883d882ab 0x162c24e887b05e1)) (q (w 0xfd42ad83c906a2 0x215c2ab84290b4a 0x215e2678942893b 0x4a3ddc3f10f75) (w 0x232c1de40138662 0x156403d486d873a 0xecc436807b90a2 0x21be14c865090db))))) (q (q (q (q (w 0x264428288610ca1 0x21c62b689e90b2a 0x2192436c09110da 0xda425f48978296) (w 0x2b5c1ce82de9137 0x4441ce82f305fa 0x26b44eb83b300f6 0x166430c42f390da)) (q (w 0x1c3230cc5a90b5a 0x19541d98a6b00f6 0x227e265873c90db 0x1a6a436c2f310da) (w 0x1ec38248a793ae 0x12d2457c3b313ae 0x22bc17e83b300f6 0xbce179886d0caa))) (q (q (w 0x1c3439e84cf0ec5 0x155c2b1824e896b 0xd8e22383628e7b 0x1462398c2f30e61) (w 0x18da28cc4cb099e 0x26bc211842b06c6 0x41c28c870b0032 0x2442ef84cb0e62)) (q (w 0x6442d5401985e6 0x1c7a0c8c41105ae 0x1c0408882f313f6 0x4fc2e5451985e6) (w 0x18de10d88850476 0x14c42a183171155 0xbbc35384ab0716 0x15644d7842b0846)))) (q (q (q (w 0x9bc13a889d0b96 0x143442a86370a0a 0x641d986550e16 0x1c0228cc51905e6) (w 0x18de088871f13f6 0x14a41ec841309ed 0xd8c353838b02c2 0x41c0c0842b0846)) (q (w 0x24c38584cf0e26 0x2a0c0c5df0996 0xf664a884f91076 0x1654302886f10b1) (w 0x14641ce803d0827 0x1c2a01ec2f30032 0xf421886551112 0xbcc00c85190b2a))) (q (q (w 0x1d7443080e48033 0x86c14e85cf0476 0x2841438090807b 0x442072c5730032) (w 0x39431b42f393f6 0x1466137886089f3 0xf6427c88710121 0x1a6a1ecc4f90122)) (q (w 0x41c23b44f9815a 0x641ec80910142 0x17b41b188728bbf 0xd8e083852b0856) (w 0x14144d784751151 0x86c403823d0b96 0x2840488363020e 0x3941ec85df0032)))))) (q (q (q (q (q (w 0xecc03d84b48123 0x39444f8a6a81cb 0x1ec16f40e58122 0xe741d982fd044e) (w 0x24400c821909f2 0x133c34c40e581ca 0x39403c807b114e 0x24403580910766)) (q (w 0x1be4267807881cb 0x13ac11289fb0e46 0x29ac27584b50766 0x44404880e50766) (w 0x227c422809109e6 0x141427b40798122 0x66056801881cb 0x1a8420d87b10b09))) (q (q (w 0x1e438080910032 0x29603c80a48033 0x29404881810031 0x6441dd401980f2) (w 0xc265839d0f2e 0x135437d40798032 0x136434040918cfe 0x6400180a589be)) (q (w 0x26bc2ab82be8303 0xee4282841103c2 0x123c25282d70ade 0x137c33f41918a1a) (w 0x15642b3824883c3 0x20240df8ae08433 0x132c3368227891e 0x64433642bf8a1a)))) (q (q (q (w 0xe740c0856f057e 0x60600c80030996 0x64642c82af052d 0x56a157c8cf0005) (w 0x1f6c22c88bf0fc6 0x2164293888f0532 0xc26582af0b2a 0x1fe20adc1810032)) (q (w 0xa6445f81a10a2a 0x641578859144e 0x56e0ad85590302 0xabe38684cd0e29) (w 0x1c1215fc7350031 0xafe15f82df89a6 0xf6600c800302b6 0x16e223ac7610df5))) (q (q (w 0x159c28e824f04f2 0x1ed417a84c50986 0x1be425ac4390afa 0x132c1ce815f0e6a) (w 0x641ec81810006 0x6041e9815487b3 0x6400182bf0987 0x7a43f58546857f)) (q (w 0x46c42344eb8566 0xef412e82d70466 0x14340c0839d00f2 0x13de269869a80f3) (w 0xc03c84d309f1 0x13dc26182bf0032 0x1e600c80030986 0x10c4332806903b9))))) (q (q (q (q (w 0xdf4239846d0202 0x3940fb852f0a8a 0x11d420d83bb0142 0x132c1ce815b055e) (w 0x60400c81110006 0xbcc23a411180f2 0xf6408880190006 0x6603c81810126)) (q (w 0x44628288f50341 0xb520adc4d905bd 0x58400a80170022 0x108c215855f110a) (w 0xafc09d86670882 0x660c080790032 0x1daa03cc1230a75 0x586270850d044e))) (q (q (w 0x606212842d0e5d 0xab411682791031 0x10c4479836683bb 0x165442c888f052e) (w 0xafe0f5895a855f 0x3da16fc4db0c79 0xe7622882f380ea 0xf66211842b0645)) (q (w 0x11d6212842d0d4d 0x13020edc1db0341 0x157c2c6873d12aa 0x15f436c85150b56) (w 0x1474394824e8987 0x152c14885b304f2 0x12d62be8439096a 0x13e616a82d10d81)))) (q (q (q (w 0x14ae13082690bf5 0x10f41d1858f0809 0x57c27484b4880b 0x14ee10a822c896b) (w 0x99613286710465 0xb3a2a2c1f102f1 0xbb41748015002e 0x213c1b2862c85d3)) (q (w 0xc722acc3db0eb6 0x75c148433d867a 0xf5e2ac875b07ae 0xba22acc3f510d1) (w 0x10b415a456f8752 0x1b4422c84610b0b 0x165442c888f1322 0x10942c245758aea))) (q (q (w 0xe8c37983d68b0b 0x247a1ebc005087a 0x16e6547847111d6 0x1dba2efc5530455) (w 0x28c2e945ed883a 0x2cc05c86388bf7 0x18b603880868c0b 0x5c16982cf0bb9)) (q (w 0xcac1c880150022 0xfdc214848714a2 0x6822eec107090f 0x158c2cc85151102) (w 0x17a31bc5a90b5a 0x1be42848123109a 0x236231ec9af0b4a 0x195603c86610142)))))))) (q (q (q (q (q (q (q (w 0xf5c55a83331549 0x154c10b802305b6 0x48c02f86610466 0x25621ebc4df000a) (w 0x52c0b986b50bf6 0x85411386fd0986 0xb5c119822b0d3e 0x202427084a50236)) (q (w 0xf5c37c848f0a1a 0x1bf400284af04ce 0xf4c0aa867f09be 0xf5c52386f88987) (w 0x12bc26183c104ce 0xf4c0aa867f0dfa 0x198442482328783 0x19fc37c86790246))) (q (q (w 0x8cc2b089008987 0x2024113811b0b56 0x99c261850d09c2 0x1bf41eb86f88987) (w 0x226c2a045fb8cfe 0x123c28684e11022 0x2a8c13385290bf6 0xf042618425085a)) (q (w 0x15f425783d302aa 0x130e0fc82848783 0xf061e082e50d59 0x1c022fdc50d1011) (w 0xf062ee87030782 0x20941e085dd0d2d 0x129421582828783 0x123c27081611012)))) (q (q (q (w 0x99c1eb87370dbe 0x12bc1e981550cf6 0x1b9c34986dd0dc6 0xa0e00c83c10dd2) (w 0xf0414181210d51 0xf0436e81070032 0xf0436e84e70032 0x15e429c42838032)) (q (w 0x139e133805e8783 0x223a29cc88b0b15 0x19964c68595076e 0x116439f87710b81) (w 0x28844c6872f0302 0x109449d46678526 0x26342ca873f110a 0x16a406d82768ce3))) (q (q (w 0x156c212840f06ce 0x107c51085bf11f6 0x2b0a06dc595131a 0x48c323440f86fa) (w 0xa4c2bc87508d3f 0xf0414f80da8d6b 0x138411340db844a 0xe3c2a142278a1a)) (q (w 0xe1c32946c18cb2 0x48c3fa805a8db3 0x1d7433884250a12 0x28844c686b50e7e) (w 0xa82338c6670526 0x9b415a81a108b2 0xa4c510827104e6 0x109414682b48d6b))))) (q (q (q (q (w 0x263451086b50e7e 0xf1c255428d8526 0x28821e3c13f0527 0x194447d82998532) (w 0x1bce11089668d6b 0x1c8e28a81b90a85 0x2784123472986d6 0x1cc61fc8a66848f)) (q (w 0x26bc08b859705d1 0x14e61fc8538822f 0x19fc37c869f0df5 0x18f234fc6970e02) (w 0x192231ec6550ac2 0x158428483cf05ae 0x18f412e85a90b5a 0x25822d6c0790142))) (q (q (w 0xe62117c22f0bc6 0xf3a1ccc3cf0142 0xe221d8c4ab0762 0x9b61368501040a) (w 0x1ee21c4c98d0c29 0x14b42bc800b0e52 0x18f6296800a8c2b 0x193a324c4610541)) (q (w 0x7c42a18655871e 0x236432e472983d2 0x19763bc856104e2 0x4921b1c3f706c5) (w 0x140430c412589ba 0x1cd643b88b08c33 0x2a8a1c4c3890e05 0x68239bc425085a)))) (q (q (q (w 0x166419b88bf14da 0x1d46277850d0abe 0x45a3adc8570d61 0x18fc31341178ea2) (w 0x19a402f864705b6 0x18fe24584d90246 0x19c23a8c96f0221 0x2a152c28d054a)) (q (w 0x142428e875d0f16 0x12bc323885709ea 0x19d435781230b02 0x2c29a86b08017) (w 0x2e152898d0b2a 0x20614f808110ad 0x2423084591275 0x1a0a152c98d0102))) (q (q (w 0x18543ae44e789ce 0x125c1d4850900b6 0x48c109855112ce 0x1244336868309ce) (w 0xccc2e944e7931a 0x85410b802312b2 0x17c33082330aa6 0xcce26d81231222)) (q (w 0x2c152819f09cd 0x1c1407f82ae89cf 0x2c15284e70df2 0xa9623088288017) (w 0x1094328829900b5 0x1a6c15287dd0542 0x15d202dc98d0b2a 0x2c040805b0826)))))) (q (q (q (q (q (w 0x16c01e869880b7 0x434090400b8016 0xe8c28f863e807b 0x16e39088570aa6) (w 0x1ae2040c2e50ce9 0x10e402d429985ca 0xa960408a050532 0x9ac16f84050c4d)) (q (w 0xe0c1bf80e101be 0x18dc208846d08de 0xb9435883d704ba 0x136c0918911140a) (w 0xa9414c84390102 0xc942fc863e81bf 0x16c1a282e1087a 0x1bec34f866f060a))) (q (q (w 0x1cdc381828306b6 0x1bf433f86790b5a 0x2c2c080df0d86 0xb9435740df844a) (w 0x103407b40df81be 0xe5447e861f01e2 0x40c1c782070106 0x7a40bc805d0cb2)) (q (w 0x1474284853f0a7a 0x1a2c09188570c8e 0xa240a94083899a 0x1c84290892f0aa6) (w 0x133445888570e4e 0x1eda070c9290c52 0xa9607f82670666 0x10e4504805b01c1)))) (q (q (q (w 0x160425784f50106 0x1a2c36b82a48107 0xa24291828081c3 0x17dc3b786030c56) (w 0xab4484837f0bfe 0x1edc2388a8f11d6 0x24a431480ff04ce 0x2562140ca090872)) (q (w 0x382152c37f0c16 0x37c00580830502 0x16c419982aa8107 0x1bec02d885704ce) (w 0x1b0c33f87030506 0x37c112800b0106 0x2a3c47582a480b7 0x24a407f87b708e2))) (q (q (w 0x1a0438680838872 0x16c37c87070d8e 0x1a8a02dc00b01be 0x17f206fc6b908a6) (w 0x38605d865d1496 0x654140c1fd004d 0x19cc2298674854b 0xb7e172868c855f)) (q (w 0x2072170c3870c89 0x38423b80f90206 0xabc26d82df0176 0x2c02d80df0872) (w 0x1a5c3e986ac81c3 0x11ca070c0e100b6 0x140a157c383083a 0x2a3c1bf88eb0c16))))) (q (q (q (q (w 0x24a434e82df88e2 0x1a8c07f868f0872 0x153c3da43058ce6 0x69424d8497062a) (w 0x1dbc29582b30a16 0x182c4b781110396 0x11c4237837f0822 0x24a407f88eb055e)) (q (w 0x19dc342868b1042 0x1c5218ac4d907a6 0x7f4292885710fa 0x25bc31581110396) (w 0x104420a85f70cb2 0x11c4237837f070e 0x3fc157871b000a 0x1c5443e86588223))) (q (q (w 0xacc42b81e903e2 0x1c6c0e5852b0a4a 0x2ec08184768667 0x11cc1c3865907af) (w 0x18ac19987510822 0x10dc21985f70c16 0x1c6c07f82af0222 0xb7a088c315000a)) (q (w 0x24a407f8439000a 0xc5408884390c52 0x2c02d80e1060a 0xb7e02e85448223) (w 0xf5c498864f0236 0xc1633c821b0cfe 0x1a5a18ac27b12d1 0x16c0708111060a)))) (q (q (q (w 0x4463e9869881c3 0x25640e5852b0565 0xdfc208860b0ea2 0x2a3c238846f11d6) (w 0x44435780ff1252 0x1a0434c870d0872 0x38437c87070d8e 0x1a2a005c00b00b6)) (q (w 0x1a3202dc6750cce 0x1f7206fc0df051a 0x3864c6874b083e 0x109420f82a10d69) (w 0xa344c6859501c2 0x28439640e1844a 0x9b203cc0790b4a 0xb5c17484cb081e))) (q (q (w 0x89c1d887a90d06 0x15842cb827304e2 0x14344d7876b0abe 0xa3607c81208223) (w 0x10e4088841108de 0x16e005867500b6 0x36e06f80db0531 0x36c07081bd0d71)) (q (w 0x11c407c80f681b7 0x9b41be836f06d6 0x1ac44ab886481bf 0xe6411382e901be) (w 0x155c2868aad044a 0x9e43b585970ac2 0x10e44d7858d0b6e 0x1e242fa40df81b6))))))) (q (q (q (q (q (q (w 0xec410282d70a86 0x14341388273044e 0x16642b0855f0ed6 0xe3c17440e1935e) (w 0x2ec0fe83cf0a86 0xb82088c0fd0c8a 0x11c41be854303fa 0x38434687510222)) (q (w 0x165c2d9851d01be 0x14344d785610b1a 0x140206fc0db0872 0x150a070c0f9112a) (w 0x16342d9851d0bc6 0x14340708111910a 0x71401340e18872 0x95c078408b8116))) (q (q (w 0x22c1038277105e 0x16ca0e2c225037b 0x25cc2c681a1128a 0x1d415281c5110a) (w 0x38447d80fd0c8a 0x10b421284390a1a 0x9b415a40e181f2 0x1094286811104e2)) (q (w 0xf1c0d04111885a 0x22144b9855f0ac6 0x191403a82a50a0a 0x44434688fb01fa) (w 0x11b407c837d01c2 0x1044212842d08de 0x36c21c850d01be 0x16e005805b09be)))) (q (q (q (w 0x219413c814b0e79 0x1d1c41086830b6e 0x36e336858d07a6 0x2194390816f0bbd) (w 0x1d40f4808c81bf 0x37c23582b30206 0xc7432c837d00aa 0x1c5417e87670636)) (q (w 0xdf40f4854281bf 0x3da070c4710566 0x9da088c36f06d6 0x38407c81110e46) (w 0x16dc2d982790a3a 0x19b406d80df0872 0x89c1cc82d705d2 0x1d0c1518493044a))) (q (q (w 0x16642c685610a1a 0x1dac12e89af0b2e 0x231411c83ce81b7 0x7a40f886c082df) (w 0x5bc17485310566 0x1d1c351875101fe 0x15843a1850d0926 0x1dac12e89af0b2e)) (q (w 0x147407f80e0838b 0x26bc2c6850d0b66 0x71421c876b04ba 0x22dc51040db81b6) (w 0x716345818101fe 0x81647e85790b7d 0x196411cc1030115 0x150c102852d06f6))))) (q (q (q (q (w 0x7c413c843106fa 0xab4237847303d2 0x71407f825d0566 0x1094286825d0b42) (w 0x71606d8411085a 0xb5c08185a70955 0x14c426581a101be 0x150c2a380750a52)) (q (w 0x7a40f8837d0cb2 0x3fc13382b308e6 0x1d742af868b11fa 0x14340e2888512e6) (w 0x36c208842d084a 0x71621c883e81bf 0x37e06d841101be 0xab40f4827914c9))) (q (q (w 0x1a8c15a852d0566 0x382102c25d0a1a 0x141429782ad12a6 0x38612e850d11fa) (w 0x150a136c5310a09 0xb8615981e90fd6 0x143410280e104da 0x97421684250822)) (q (w 0x1dba070c0db01be 0x11bc23984330706 0x1c6c170826904c2 0x6840e585310dae) (w 0x1a8c149835b027e 0x1d742af856311fa 0x3fc070888512e6 0x10b421284110a1a)))) (q (q (q (w 0x10440e280df01b6 0x16e005805b01b6 0x1cda06dc22f0015 0x14343a1875d0c2a) (w 0x68206fc05b0016 0x2340dc80e183fa 0x17432780750206 0xc6c18e837d00aa)) (q (w 0xe6416b82e905fa 0x89411386fb0122 0x16642b0805b0cfe 0x24600589af0b2e) (w 0x9e4088898f0c9d 0xacc15580f901f6 0x20cc17485310e52 0x1a5c4b7850502de))) (q (q (w 0x26bc2b085970122 0x1ab433f800b0a1a 0x24612e805b01b6 0x193c1b6837b0471) (w 0x1edc0f481f10e52 0xe3c03a81bc8223 0x44407c80fb0c9e 0x1ab433f850d0d2e)) (q (w 0x193c1c782a48223 0x1f415980f901f6 0x44428285310e52 0x974048842d0e6e) (w 0x1ab433f800b0a1a 0x5b2048c05b01b6 0xbf448984b90aa2 0x1ca428e85290df6)))))) (q (q (q (q (q (w 0x9f445041118566 0x2a1418f831d04f6 0x147402a82fd0b6a 0x13842a1808d0df6) (w 0x6840d187c7040e 0x193c1c78075054a 0x99c08880f901f6 0xd6c37e86c30a1a)) (q (w 0x193c1c782808223 0x29dc15880f901f6 0x1ca40b9814b00fa 0x46c09f81a10a62) (w 0x78408886970526 0x158c2c6842d0e6e 0x25cc3b585570abe 0x37c3818091110a))) (q (q (w 0x16c33f80db0d5a 0xf3a005c00b0a1a 0x2ec143405b8176 0x4a4426828880fb) (w 0xab40e7850b11e2 0x422048c2670f6e 0x18406340db832e 0x4261ae847081bf)) (q (w 0xa92088c6290e35 0x10e4084412980e6 0x9a40f682b282db 0x6f63e585b282df) (w 0x36e14580db0509 0xbf42a7880d07b5 0x105423741c58e42 0x119400541e18866)))) (q (q (q (w 0x1c12102c1f303db 0x78c2804227896a 0x8be04682c30582 0xb3211cc0bb1465) (w 0x7143938043074a 0x64435888650e42 0x8140f6816b0d72 0x9861b3875e8323)) (q (w 0x17c40aa81c50e29 0x78413081110c1e 0x140f6816b07a6 0x1044238837f151e) (w 0x6460c880ff08de 0x2194390814b15a9 0x89a130c4b50d62 0x182c2f88091038a))) (q (q (w 0x18a40b588eb0b72 0x24654781091252 0xe8c2f885db0c1d 0x18a439081c50a96) (w 0x1407f80908213 0x8e4329409184c2 0xe1c08484b50d36 0x5ac0028471151e)) (q (w 0x644048826101fe 0x14da048c20503da 0x1a441881f500ea 0x1b12084c5410206) (w 0x11bc1be841114a6 0x24c28684ef08e2 0x33c1e187448127 0x191403482611466))))) (q (q (q (q (w 0x3e407f80fd03e6 0x24424981ed0126 0x24e0aa87148123 0x1c3a0c8c20d0211) (w 0x266a0e2c4fb10ae 0x215c45885f703aa 0x97427541c5838a 0x16543a188850822)) (q (w 0x7c17341d58a1a 0x1d6a00fc31f0636 0x1c122851d1046 0x16542f781f3053e) (w 0x22c438a400782d6 0xa2c122814b02be 0x7b400386b90e1a 0x1e04884390862))) (q (q (w 0x1f420b8c1710121 0x55404981c50916 0x5c4386800507a6 0x10cc21b843903da) (w 0x181c55e41f58122 0x11cc18d8343003e 0xe1c0c88658840b 0x24c17e820506fa)) (q (w 0x64277850d02aa 0x10e438d8493000a 0xbf446b409387a6 0x5c4049419185ea) (w 0x24e04881ed03ea 0x86415c82d702f5 0xa2c46085010636 0x11ac00386b90322)))) (q (q (q (w 0x10e40b884311152 0x24c07c81ed0122 0x772003c09301fe 0xbd425c40918142) (w 0x5c626980068127 0x1a0bdc4d90d5d 0x1d940f6419182b6 0x7b41e9815502e2)) (q (w 0x776269871482e3 0x11c41be81090db1 0x1a6c13382b303d2 0x132c26980ff0872) (w 0x644367850d03ba 0x42600381ed02e2 0x141445f81570309 0x42409d861b04de))) (q (q (w 0x1c26581ed0322 0x1e0f683d302aa 0x187a084c5dd0015 0x1ab20b8c0f7040e) (w 0x1774084800703e6 0x2ab42ab824a8323 0x1ef414d85150da2 0x7b6458814b048a)) (q (w 0xab42a180fb0ca9 0x1ef413c85150402 0x22c428e814b048a 0x7b439b826710ae) (w 0x1f5445841ed800e 0x1a5c05d80e5032a 0x1c37c800703da 0x6462ee81910212))))))))) (q (q (q (q (q (q (q (q (w 0x18e43c980b501c9 0x1732072c8530f02 0x26ba072c0e50536 0x2a2a08bc429022e) (w 0x12940d089350442 0x1e4c3028441066e 0x143427787810432 0xb5c512818a83db)) (q (w 0x187c45f8785026e 0xbf427781ed052a 0x45c0c88109000e 0x42626981910212) (w 0x42400385dd0df5 0x45e2d782828213 0x42408b80070711 0x3940054109800e))) (q (q (w 0x1e2ee8109000e 0x12aa005c27d0555 0x1ada072c14305da 0x1c4ce810985ca) (w 0x1e62688078822f 0x142403c8411107d 0x1c2424c87f505ae 0x1c4c26881230916)) (q (w 0x1c2c35080070d12 0x45c4ce80070e02 0x1e442084f480f3 0x14c407140798bba) (w 0x2b0423a85a30566 0x1c07f87350ab6 0x68410d880504ba 0xde428c8931126a)))) (q (q (q (w 0x20d410d800f001a 0x1c2c27a85330d6e 0x14e400380790e02 0x14e438940e380f2) (w 0x1e60718079000e 0x1e424e800706c6 0x38e003866480f3 0x48c26e82ff05c5)) (q (w 0x17c42ef87b50632 0x10e409184710b72 0x1c38b86d304ce 0x1c38586a1095e) (w 0x1adc071871f01fe 0x1c344807905ca 0x38c2be807c81c7 0x1f6003870100f2))) (q (q (w 0x23c415f852b0559 0xdfc1c188eb0c16 0x3fc0b780ff0f22 0x1e4412807c81c7) (w 0x1f42ac807880fb 0x1f4003836280f3 0xf74122407d80f2 0x64626a84b2822f)) (q (w 0x7b6378891b0e35 0x1a74172832d0d65 0xfc437e857f049a 0x10c400e83e10dc6) (w 0x4442bf82490ad2 0x13ec27f87ff0b5e 0x406080883c8223 0x22f20fac3af136d))))) (q (q (q (q (w 0x1ecc1dd42058a52 0x1bc408881ec844f 0x96410381a08223 0xe7403a80f31432) (w 0x43e087838b0f8a 0x7b61f1845d0625 0x8e616e84cf1239 0x2652130c42313f1)) (q (w 0x3ec38c426d935e 0x146028824e8503 0x1a52139c2731375 0x188a144c6930032) (w 0x2472149c0070032 0x24140bb42a585ba 0x9ac097414d829a 0x257c00c832282ef))) (q (q (w 0xb062bb87b884d7 0xb0e1b480150625 0x982166c3910569 0xa2c3ab42e1888a) (w 0xbfe21383c885c7 0x1aaa182c569146d 0x278412243198006 0x2352199c2790647)) (q (w 0xa7c37483378872 0xc8e36f83330646 0x59414281e50f9d 0x21441914285832a) (w 0x15cc54989d70dc2 0xc8e4d686dd0ee6 0xcce19383491531 0xd0e00c80070db9)))) (q (q (q (w 0xd7634a80070511 0xd8e1d183ff07a9 0x15fc0f6c1ed0039 0x265a1b7c3ed074e) (w 0x28dc17843799332 0x8e01189c88713 0x17121ccc5951109 0x3dc2bb837506f6)) (q (w 0xb6053802c86f7 0xf7c4d3837501e5 0xe7606e80f2814f 0xbbc1a98349011d) (w 0xec621084808747 0x1e621e1c54f0f29 0xb441f343c787e2 0x41c00943cf85a6))) (q (q (w 0x2bc097401388a2 0x97c10a822b045a 0x2c405b8630815f 0xf5605d823c8457) (w 0xf5e1fb82dd0db5 0xf6e03280610c61 0xffe03180670c61 0x101650780ad0f45)) (q (w 0x74624581d303a1 0x74e51b84a10799 0x6641dc440d8486 0x15a420685888333) (w 0x10361fc83d51192 0x8d41fc86910199 0x156c4de4235881a 0x27144ce440f87f2)))))) (q (q (q (q (q (w 0x6fc11a840f12ee 0xe244bb4235881a 0x13cc1fc85890ab6 0x1db411a813b0272) (w 0x81211ac6a30dd2 0x8d438f42058612 0xe262b98850846b 0x5140db81bf12c1)) (q (w 0x26742ad81d30172 0x6de1fc82250c26 0xe41e6855b0c25 0x21aa206c3f90172) (w 0x26740e985691372 0x10340a484e30ae6 0x141a1fcc3f9044a 0xfe435c840d8142))) (q (q (w 0x6de38f81b70236 0xfe614785070d71 0x8d40db87310e3d 0x103445c41b78dd2) (w 0xbfc47e423587ee 0xe9c224844505d2 0xa3e14786b885ff 0xfb451e804b07f1)) (q (w 0xd4059876d0c5e 0x46c1fcc6e90142 0x32418b8882881f 0x3dc06b813b027e) (w 0x46c11a86a3020e 0xdd43658a370586 0xba4185862f013e 0x15741ef83cb0842)))) (q (q (q (w 0xf3401c82ff07c2 0x1ba41d3840f07da 0x27c51586b8813f 0x27e374840f07da) (w 0x3e423983871085 0xfb41e584110192 0x1c0c374840f074e 0x101c33540d7813e)) (q (w 0xbd42a083df06ee 0xc8418e81e906fa 0xf2c08d868b02f2 0x128c16b81d3146e) (w 0x103c1d383ed079a 0x74e06b80550dd2 0x74c03489370cb1 0xe9c1f683cd05ae))) (q (q (w 0x27c38186e9081e 0xba204fc0d700aa 0x1b2c1f1840706e2 0x27c0ee857b01af) (w 0xfb41e683cb0072 0x103c37483a7036e 0x15ec1d380d6813f 0x1db41f6897081af)) (q (w 0x27c1d38149044a 0xfb406641498dd2 0x1ba40a480350056 0xe41d38970806b) (w 0x1034147414987da 0x1db4059862f00c6 0x27c0a483c50236 0xd601a80390dd2))))) (q (q (q (q (w 0xf3204fc4271481 0xd41d3811b07f2 0xd637483ed0dd2 0x5260da81ab0565) (w 0xd40d5c0070ded 0xaf201ac6e9036e 0x6d61de83bb05ae 0xba20dbc44514d1)) (q (w 0x113455941d388ae 0xdac1a582b4846b 0x243c03c428f880e 0xf4c144857310a2) (w 0x1e41f9869480f3 0x1e434a85710b0e 0x13f452082b480f3 0xb32144c2e110ea))) (q (q (w 0xc3451e42bd8716 0xb3603c86a08587 0xbfe0fd85010bc5 0x26c1f0840b0ad5) (w 0xf2c06b83cc8137 0x123c2bd83a70136 0x35e2bd82048137 0x25e174850f012d)) (q (w 0xf8a007c00f0135 0x26e2bd863b061a 0x1a4a102c2310b55 0xfc41fb86950006) (w 0x11e423d82888463 0xa3c1b483de8617 0xfb4217431d86ba 0x1194198834b063a)))) (q (q (q (w 0xc2c34b431d86ba 0x2aa2185c35d063a 0x1cc0fc85010a2a 0x190c34680f301ea) (w 0x11cc07c80fd01fe 0x1024147841106fa 0x1a5c2c2834b056a 0x3ce166830b09fa)) (q (w 0xd7411881070511 0xad2144c0790d42 0xb02147c45708ba 0x27aa15ac52d08b6) (w 0xaee4f882a50576 0x11b206bc4e101ad 0x10ec1bf830b8836 0x197a18ec68f0c4e))) (q (q (w 0x11b418d843105ea 0x67420c85e10736 0x27c424a81b1063a 0x1a8426c88e906ba) (w 0x6f42db419d80f2 0x16cc1b2831a837b 0x1f0a18ec43b06fe 0x1fcc0ce854f0836)) (q (w 0x184316419d8d32 0x23ac07c80fd0c86 0xde424c81b10c4e 0xd4c34d848b123a) (w 0x26c31d833b0692 0x21ec05982d705e2 0xfb42c283cb0792 0x1a3c0ce8693074e))))))) (q (q (q (q (q (q (w 0x1a841ae869909b2 0xa2434b409b80f2 0x1a8434c84d90136 0xaf423e409b80f2) (w 0x8c427e844b04c2 0x8c603c86a106ba 0xb0429786d111dd 0x1e4350859506ba)) (q (w 0x1a8c1ae845f04c3 0xa2603c86a10136 0x1a84351845f06b9 0x23a44f542bd80f2) (w 0xd7c1c187c90332 0x3fc0ccc46f08e6 0x1a4c3f982bd0682 0x1a5c14484110b0a))) (q (q (w 0x1a3c04d86a30462 0x1e4350869909b2 0xc8402083068137 0xdfc23642318636) (w 0xd7416642898876 0x12140798480857b 0xb061868a1281e7 0x26a166c57f14c5)) (q (w 0x190a178c42d10b6 0xbc414743079002 0x15fc51483ed074e 0xa3e00e83ed074e) (w 0xac2079c10701e5 0xac2178c8f11212 0x7943dc41a7834e 0x7962ca85bf0da2)))) (q (q (q (w 0xbba198c94d0795 0x76a019c03306a6 0x7120dcc2550372 0x95411e41c5895e) (w 0x27604e88a50436 0x2742b5825b1149 0x27610d848f0afa 0x123c0b289d30341)) (q (w 0x2762be84c9013a 0x4fc25381c70481 0x86c247813f0182 0x59c43186bc83b7) (w 0x90610d848f0afa 0x1874463813d0da9 0x90427c86230c62 0x5209ec855013a))) (q (q (w 0x15ac1d482e90fc2 0x12f4188824f04b6 0x217c4e981a10436 0x14a42be813d091e) (w 0x12a440b82ce8483 0x95449a875484ab 0x123c12084c502ce 0x9062be813d013a)) (q (w 0x59c168814304a9 0x27424784c1097e 0x4f6120857d027a 0x27412a89351125) (w 0x1752120c48f027a 0x4212ac57d061a 0x96e16782eb0a52 0x16cc174c431079d))))) (q (q (q (q (w 0xb4c2b581830b1a 0x96c25481430652 0x14740ed81a10b3e 0x15f426284bf02ca) (w 0x954120809d0436 0x204a0b2c48f027a 0x12a417580110b3e 0x15f40ed82d10286)) (q (w 0x954120809d0436 0x4f40b28309091e 0x6433e409d89c2 0x1a520b2c67b027b) (w 0x60e34986a10006 0x76e37380190de9 0xcba120c2dd0f91 0xc5a12dc0b30172))) (q (q (w 0xabc3b742eb8442 0x6dc372430d862a 0x41c1fd80ce8623 0xc5e21483d8862b) (w 0xf5a1a0c4290e6d 0x13643f8434987e2 0xd7e230837a86a7 0x43a199c3510665)) (q (w 0x28a44da410f88a2 0x4dc3c6878486cb 0xdee2bc859c86d3 0xef626f809d0ce5) (w 0xf1637084d50cf5 0xf3616882d31215 0xf3e37c86690df5 0x1bb41ebc0190dbd)))) (q (q (q (w 0x1aa400c86aa87b3 0x1434461888487f3 0x102607d8a3887f7 0x21e4067804b0469) (w 0x12e1e383f1020e 0x8d600c80070dc1 0x682205c44911a5 0x10362b382210962)) (q (w 0xec2207c0070cf5 0x274446a43b1888e 0x5fa209c2fd0872 0x5fe10d80b70162) (w 0x37a201c1e90805 0xe84163441d8206 0xb1e1df83bb073e 0xc3220fc21b0f55))) (q (q (w 0x3fc21d82bf02de 0x133448e430d934a 0x2b5c1a382ca8843 0x1a62165c2dd077e) (w 0xcf418f4347891a 0x38610380e0867b 0x260a213c44d08f9 0x18cc0de442f886e)) (q (w 0x112450641bd8c16 0x26a184c3090867 0xd7418484fd02c2 0x1a5c0b580790d42) (w 0xc3407f88ea8137 0x1a4c347869d061b 0x1a4a21bc09b0d46 0x10f6351809b033a)))))) (q (q (q (q (q (w 0x36c0a081c7094d 0x59c03f82e90976 0x91407b82230cbe 0x41414582e31562) (w 0x654247857d0862 0xf4321407f8986 0x60c03f830b070e 0x10dc346843d077a)) (q (w 0x1a8404d816b0d26 0xa3c1ae403d80f2 0x1e4350803d00ff 0x674142840c807b) (w 0xa3c34986a309d2 0x1e4350835d11ce 0x1a5a04dc03d0ce6 0x19ca04dc09b0f76))) (q (q (w 0xf604d803d02aa 0xaf401e845f125a 0x98201ec03d053e 0xc1a04dc6a30822) (w 0x1d4a06dc0f90206 0x14b4189865f0ad2 0xc4c2e2414188be 0x190c038814106be)) (q (w 0x26c06d80f70592 0x1a8c22f829f0afe 0xfc4079409b807a 0x1a5a079c45f01b7) (w 0x26e35180f30136 0x1fcc15289e50635 0xccc1b440f38d32 0x22fc07984ef0f0a)))) (q (q (q (w 0xecc34d82950c3e 0x26842d7874905ea 0x10341a340f3807a 0x3cc12482450296) (w 0xf434d86a105ea 0x1e41d981830afe 0x1fcc1dc40f39342 0x92430f84b10836)) (q (w 0x197c2b4839b0aca 0xecc0c1857f01e6 0x19ca079c0790d2e 0x1a7434b80f3061a) (w 0xecc0c1809b0d1e 0xecc0c180db00f2 0x269434b409b80f2 0x60c04d8431089a))) (q (q (w 0x1a8427b80790766 0x1a4a01ec03d00f2 0xf403c86a100fe 0xf4082868c807b) (w 0xf4090868c80f3 0x7241ac403d80f2 0x1fe1ba830080f3 0x270450180b10c61)) (q (w 0x3f432683fd148a 0xecc2c0846f01f2 0x21ca04dc6eb0836 0x6e42a140db889e) (w 0x113c296838b0b82 0x2214211842b12be 0x3ce2ca89af0a1a 0x506211842b12bd))))) (q (q (q (q (w 0xf5a0aac2710079 0x86c4984167800e 0x1bdc00c86e88307 0x6760248244832b) (w 0x6e637780190dc1 0xf20e3c7ef0079 0x180413f41c98ca2 0x8d611a86ee84c3)) (q (w 0x1bb2138c3430dd5 0x64c130427f82ce 0x9861f782e08327 0x11fa142c0190dd5) (w 0xf22147c44d0622 0x1b7214ac3a707d6 0x237401e4285850a 0xc0616e867a857b))) (q (q (w 0xb4a101c2030edd 0x6ec03743078022 0xc1a0ddc08d010e 0x115c5514307802a) (w 0xc360c085a88617 0x1cba188c6110079 0x268c33e434788aa 0x5921acc49300fa)) (q (w 0x1ea0b2c3591346 0x151c29f836d0302 0x13b44f6850d05fe 0xf20b2c1650d02) (w 0xdcc3dc42ff8a72 0xd662bb845b0e4a 0xe9c1ac81310619 0x1654003867d0aee)))) (q (q (q (w 0xc3634581650d12 0xd6600c88f70cf9 0xc36345830d0cf6 0xd640b2840f0d11) (w 0xd6433d83ed0cfa 0xf2186c68b061a 0x35c0524359900a 0x119c0de435d8cda)) (q (w 0x26341a341bd86fe 0xd1e2bb82b503ca 0xd7e34189d70d11 0x290208cc72b0231) (w 0xda643a872f0856 0x16f21b6c3910f41 0x3421b9c52f14b6 0x117439740d18206))) (q (q (w 0x87e10f803c8773 0x73c132882d0459 0x1b8a1dec2ad0566 0x4cc01e43d7800e) (w 0x8ee11d803c8267 0xf211fc23f0079 0x8f401e424d849a 0x2ee05d803c847b)) (q (w 0x2fa121c2430079 0x2c401e40bf844a 0x2d605a803c8163 0xf205bc0b70079) (w 0x4e401e40bd817a 0x86e10d803c8273 0xf213bc22504ed 0x87401e4237846e)))))))) (q (q (q (q (q (q (q (w 0x9be137803c843b 0xf209dc13b0079 0x50c01e413f827e 0x51611281448287) (w 0xf213ac2750079 0xa1c01e440d8ffa 0x10de433803c850f 0xf221ec8930079)) (q (w 0x201c01e444190fe 0x111e282803c888b 0xf2224c5cf0079 0x223401e444b913a) (w 0x1146448803c889f 0xf222dc65b0079 0x1a4401e44618d9a 0x1006200803c88ef))) (q (q (w 0xf223cc9510079 0x295c01e447b940e 0xce619c803c88fb 0xf223fc5d90079) (w 0x1df401e44818f82 0x1266263803c890b 0x25ea24dca750079 0x2b0401e44a1844a)) (q (w 0x12a642a803c8947 0xf2258c225156d 0x1f7401e44b38b96 0x25604a803c896b) (w 0xf204cc0990079 0x89414143d587aa 0x396072803c8507 0xf225cc7510079)))) (q (q (q (w 0x16c01e44bb914a 0x12f6112855480b7 0xf225fc7750079 0x8940b0409d813a) (w 0x89620f803c82c3 0xf220fc7a70079 0x60c01e417f82fe 0x26e04d803c8307)) (q (w 0xf2229c4530079 0x6bc375403d8456 0x130605c881e8457 0x182c539816f11e1) (w 0x2a3c4b544c381fe 0x131e4b686de898b 0x15dc2cd84550b75 0x1346050823e8993))) (q (q (w 0x68435581fb0e39 0x90c11e813f043a 0x7ee35581550176 0x1aaa10ec9ad0de9) (w 0x243c37a422b8456 0x1ec4a6858a89bb 0x7c43d7407b89da 0x2a4a270c1030c9a)) (q (w 0x21442c386ed023e 0x1bbc2b984dd0cfa 0x134208fc6f513ae 0x86c10787ed0236) (w 0x135c17f86db0836 0x1bb44eb86ef0cfa 0x1ec10e86eb09ba 0xf6a03dc6f5023e))))) (q (q (q (q (w 0x8fa08fc477043e 0x214326421d8236 0x111a17fc1e903e2 0x10b44af83990c92) (w 0x11de36d8743084a 0x107432684df05bd 0x12fc08d81430c62 0x1ec0fd80bb0486)) (q (w 0x2ec27080ca89a3 0x1376268825d03f6 0x3dc23b853108c5 0x9e40d0807303ce) (w 0x95c06c81e90296 0x11fc0bc817514e6 0x31c31880550756 0x404326810301be))) (q (q (w 0x13741fb86eb09be 0xecc08d81bf0286 0x97403d81fb0176 0x2844375407389a2) (w 0x200437540d987ee 0xf2c07c81070822 0x19340f880d90196 0x128a06fc631083a)) (q (w 0x37c17680e50b46 0x114420f823f043e 0x2ec268825d00e6 0xbb404a407383f6) (w 0x7a40558446812b 0x28cc066864d01b2 0x9741ff80950c62 0x19f409d847b0932)))) (q (q (q (w 0x1ce0fd80bb00e6 0x18c420e82df0c99 0x8f408d8143043e 0x1ec26f825d0486) (w 0x4c44c830e812b 0x193418189c107fa 0x5cc02a805d0296 0x160408d823702f2)) (q (w 0x103401e807b09be 0x17604a807304ba 0x1c44e08a1907f9 0x7a40f8864d07b6) (w 0x25401e80b100ba 0x176039807b0b02 0x11ec22784ef0181 0x97402e867d0276))) (q (q (w 0x9e43c0405d80e6 0x17401e84030556 0x25624c83ff0276 0x4ec24c83ff0805) (w 0x2ac3d780c68157 0x12641ff805d012a 0x5d410f821c812b 0x2ae063805507b6)) (q (w 0x1e4037813f0955 0x21404683a3069a 0x11143ea80aa80df 0x193410d8061007a) (w 0x27437784d50e82 0x1ec02e80950cfa 0xc9c1c681ba810b 0x46c10c84aa8157)))))) (q (q (q (q (q (w 0x1e4155817304f2 0x23404381e90066 0xc3c029814b072e 0x1ec37784d50156) (w 0x3b403682fe8067 0x1bac07f841b0566 0x28401e80710066 0x1b6c2548085018e)) (q (w 0x19f404e87410c9a 0x40c039805d012a 0x25433e87410c9a 0x114c355403380ba) (w 0xf0435540338066 0x17620a85ec80a7 0x1b61d583a9060d 0x103a039c7fb088d))) (q (q (w 0x25c39740798032 0x21633680a506ba 0x113408c8a830e75 0x1e433e408787d2) (w 0x1042eb4087810e 0x25622b83b8811b 0x21603c80850cf9 0x1a2c1a382b50301)) (q (w 0xd3c04a801c8157 0x1e433e843d090a 0x1eb441383bc8183 0x36613380ff11d6) (w 0x25940508a370129 0x19dc34280c101b2 0x1e433e83ed074e 0x21c33f80ff055e)))) (q (q (q (w 0x21e03c867d0156 0x19f41f6832b0109 0x7e4078408580f2 0x13e1f1804f020a) (w 0x13c2ab826d0e71 0x66c39580b301ba 0x18641e583c910f6 0xfb419583a704e6)) (q (w 0x1e433e80870cea 0x32417a8a24809f 0x212c16b81051206 0x60422e8a3f04b6) (w 0x2140438675009e 0x13e03c867d07da 0x1a242b883eb13bd 0x9e40284079809e))) (q (q (w 0x2ab42d2858d0b6e 0x60418983c906a2 0x117c22e80950d16 0x15c41f583a70862) (w 0x13c34489d700f2 0x15c41f583a707c2 0x27e203cc04f0d12 0x10a4027868907ea)) (q (w 0x7942968180810b 0x13c344856d153a 0x1f447989ec810f 0x59433a80ff0cfa) (w 0x21c410804f0d12 0x216042867f00f2 0x14f2043c56d03c9 0x27b40c0836b06ee))))) (q (q (q (q (w 0x1a2404284ed0a1a 0x1e433e807d009e 0x1e612f853a809f 0x1f602789a50cf5) (w 0x169439c85610eb1 0x19f4286807d0cfe 0x204027867b0032 0x2063a1868a80fb)) (q (w 0x272042c3f112c9 0x1824118409582c2 0x94c41b81c68157 0x1f942c8867504a2) (w 0x1862060c04f0cf6 0x7340be40d98396 0x163442e850d0b56 0x36433a827d0b6a))) (q (q (w 0x36604a86830a42 0x3762da858d0409 0x3d4069841b01d5 0x6a40f786410206) (w 0x1a1415389630ede 0x9e4027867b0cee 0x24a069c25d067e 0x158439e865f0296)) (q (w 0x37413c80d30b56 0x1a0c34484d30182 0xb641c1831a8127 0x3fc0d382ac8183) (w 0xf9c17a80c10ede 0x134c21886770d0a 0x10d4027867b0d06 0x15842ab85b10876)))) (q (q (q (w 0x5fc14340d38d12 0x17ac069818f015e 0xf9c17a80c112fe 0x19dc34285570ac2) (w 0x1a0c34484d30862 0x16c4102804f0cf6 0x10ec21a84310126 0x2be05682268127)) (q (w 0x1dac20d825d02aa 0x1f424980930cea 0x134c06c804f0cf6 0x25434189ed0d12) (w 0x154c0da40938a1a 0x293a04ac0ad141e 0x24c33f89af07e2 0x4f4040807d0862))) (q (q (w 0xda203ec04f0cf6 0xfc403e8423020e 0x13c33d80190cfa 0x15fc1d783e68103) (w 0xe7c16c85e88127 0x111a012c025025e 0xdf4442850d06e6 0x1f420880ff08e6)) (q (w 0x15dc2ca80810cfe 0x13c33d80190cfa 0x34e2d7830d0cea 0x3660568267044d) (w 0xc3433a804f0cf6 0x1f420880d30b5e 0xb601682c681a7 0x1f5c1df82890049))))))) (q (q (q (w 0x2b42e88227035a 0x104424986770d0a 0x19ec040867f00fa 0x96069868b009e) (w 0x19ec00c81c70cf9 0x1fdc29540dd809e 0x37433a80ff11e2 0xa3407340dd8d0a)) (q (w 0x6cc13480d50cea 0x152c01280dd031e 0x17fc2f2860b0742 0x17241cf83bf05b2) (w 0x1f420882890d0a 0x13c33d80810cfe 0x37633b80d30d16 0x3e407f81210ce9))) (q (q (w 0x3560c780d501d2 0x19d406fc8f114e5 0x179406e80d5038e 0xe7c16c85ff0c16) (w 0x1a142e483bf0742 0x9400c867d0cee 0x19fc03e84110512 0x19ec069868b0102)) (q (w 0x15fc143407d809e 0x19f403e80a10103 0x13c33d80250032 0x1f62fb80aa804b) (w 0x179c19080410b8d 0x189c09685e10182 0xefc3e180210742 0x8647487c90512)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,66527433515093),(2,67),(3,14295179351),(4,2089182),(5,571992890830880815),(7,69823915677937673894011027),(8,119860593524869),(9,15101190279),(10,119860593524871),(11,119860593524883),(12,712789),(14,14899929301),(15,97926828761958442332684358),(16,1416238894354804748211095392822791232182091813),(17,17614360203194986091019809019274780693),(18,15369306152),(19,62871669684270893737582734),(22,982956431121395484359301439494),(25,125908443381812),(26,139649050722388),(30,963852242866847796),(34,869299194305134752),(37,15101255886),(39,14295564328),(40,1107994922492248199),(41,140202094542912),(45,990909030104334388),(46,262472608211071987804788867116),(47,454896551270432809),(53,16711950505),(54,117112150016204),(55,38053735728853417436062773027709943860),(57,8707908152267560689716),(60,35738087759892),(61,14362280022),(62,17614380567315887108058750832987373634),(63,15436669071),(64,14429618228),(65,314468810091766577252987740201),(66,123709958054098),(67,140204444467420),(69,62871669742819887916654734),(70,15089756444153048276996),(72,9076469156347732467744),(73,122060220711059),(74,125899786166325),(75,8523427206229543993549),(76,97868213026868),(77,67707741649870019202031668),(78,15504023604),(79,1013428677710028960),(82,125355600846953),(83,67103352950413652873314438),(87,50583239622709),(88,10000425012),(90,117107988783156),(91,10000310324),(93,14295408692),(94,117107988668468),(95,954845044417790005),(96,468427693265363014),(104,118757189099653),(107,127008962699471),(108,50583239663669),(109,1148541614534811808),(111,122106193731507160049221676),(112,12483698833),(113,38387305919405099762327593),(121,1148543814162104406),(132,16643981376),(133,123709958094993),(135,123708950847624),(136,876630),(137,127557308375149),(138,495453140528382039),(139,126457663250622),(142,29140078370836),(143,564565341644255409249895235636),(146,55531914207237),(148,936860884424458385),(149,2089185),(152,140204242903229),(153,95119098552372),(154,7084401001952498221200),(156,92919806599220),(157,125905424130100),(159,125905692565556),(160,1013431426556215382),(162,774711505958502453),(164,59927746158624),(166,38387896246718663948828679),(168,454910295165706260),(169,32038674249289998237229062),(173,126459139006569),(179,125352446558295),(182,572010484829118496),(183,35737148137504),(184,999896434793914510),(187,88255274455431388676268036),(189,1026926276277772352),(191,135253286101044),(193,14295531572),(198,4464566976134823452713),(200,4464607518428148318249),(201,3910998008641085620268),(202,139652339761278),(204,257522057127387094764858392608),(206,12751806599),(207,2089191),(208,12483674284),(213,1144031967391498361),(215,1843393),(219,1108009218089877719),(220,126458200227942),(222,21103969149531304502127684517634867266),(226,311992023466418580665611681858),(228,137451437146164),(232,31435871794158843229233184),(233,8449613206687674122437),(234,9408884438606012751904),(237,136353804877944),(238,1144040757646008425),(240,53332421566496),(242,140204243140828),(246,74357424381469331946094726),(249,1581225),(250,74357424422002278481944713),(257,21103644608687471038461504957935108140),(261,31435797989182994966487072),(263,468429892758446116),(268,1859774),(269,1466420),(274,14429765684),(275,414377898989232148),(276,31435797966661147397955637),(277,117654187327552),(279,7674714826159017828488),(282,126458199482470),(284,59380540940373),(285,103366039732276),(286,103366039601204),(287,97867541938228),(288,486445941139406933),(289,103365100077108),(290,1556646),(291,9076653866057747701847),(294,16510337076),(298,1044962122311327879),(304,136904298946775),(306,292763115857379348),(309,981902380739707084),(311,12685107252),(312,123159664599136),(314,12684992564),(315,864795044787617845),(319,125358687854692),(320,35737685008401),(321,1144041305388277813),(322,123159665344608),(323,16509993012),(324,69825498677327),(327,609134509523300706301399670917),(328,69825297276990),(329,657599221734514775),(330,1121517267924459716),(331,17114325164),(332,17046683712),(334,17114218671),(336,17114579119),(338,486445941273698389),(340,140204243165391),(343,6510190624),(346,17114521807),(347,436884902143926289),(349,2109625644956859424905678297874498),(350,56823350899569048402034740),(351,571992889958408224),(352,1040450275608510599),(353,1040450275608535175),(354,15101264020),(355,3911124121526621863942),(356,53332488495121),(357,269902968825057839341090422788),(358,14429765779),(359,108311694327940),(360,109411205955716),(361,116008275722372),(362,124804368744580),(367,468410098126192657),(368,123709756735703),(369,14429986994),(370,193),(371,11953940565911115702276),(372,9076766438458326548575),(373,105015374389413),(375,116561924366468),(376,1000293939048493144323469443104),(377,999912929481719953),(379,123709823770784),(384,954855486757838888),(385,891803995416363143),(386,972894631259168916),(388,127008694264015),(389,8265145765950108827744),(390,106114147401768),(391,126458200178887),(392,17114521652),(393,126457663250566),(394,16711950472),(395,123709890871380),(396,7896071221203576725568),(398,4686022491057880162372),(401,16711843924),(402,15053020595190753755202),(404,112709740839044),(406,53332018733109),(407,113809252466820),(408,8117526774611486638166),(409,76775349870719781284741294),(410,120406322233476),(411,572013784035156030),(412,81922609545268),(414,57179772600328),(416,121510330744928),(417,123153423269975),(420,1013429219948675141),(425,544991085953859592),(427,66800826099900788803485832),(428,103366039478324),(431,92367030632488),(432,69827176308815),(433,51133398310982),(434,74357424381469331744358548),(435,17114562733),(436,68010121106634756729339944),(438,123709958062285),(439,126458267345030),(441,9408965512754483560623),(444,468430992672677956),(445,17114579116),(452,2040037),(460,17114636476),(462,8191336255711127683214),(472,1013430327178862752),(475,1148554259388268664),(478,17614096554156082120668584334258864148),(480,2089153),(481,6936444201607616946244),(482,8486457129394494054484),(483,15101255878),(486,972895726811005060),(487,69521647351997886754103337),(488,1013428677709955220),(490,117110606282804),(491,66527634841684),(492,125358688600164),(494,126457663250599),(495,122060287959238),(498,121502544961553),(508,117661972824128),(509,125907236257956),(512,17114578996),(514,46733808115765),(516,35738288988177),(517,1013430876934693071),(518,12617809972),(521,572014334193705047),(528,544994935452770372),(531,1013430876934693072),(535,53332153065504),(537,123709488226502),(539,2089012),(544,846723464693317684),(545,311992929939422362203222278210),(546,97868145918004),(547,12685000756),(548,17114308660),(549,16510214196),(551,124807187562548),(552,124805576818740),(553,1581108),(557,8117540287058696765492),(560,1031417233333706804),(570,1117014217918627960),(572,17114177588),(574,118207835955252),(576,11007066164),(578,120960709206068),(579,15101239456),(582,544992186539229222),(584,15436906723),(589,1121523864859607092),(590,16711950549),(591,136902083084340),(592,116558232870965),(600,105565801275445),(601,16845733940),(602,140202632511540),(604,14765375540),(605,15503704116),(606,851272699623800885),(607,117110606028852),(608,1031445275444158597),(609,21103644608691097889752363336064270377),(610,172881056634407381060016889311419118747680),(611,68916593605952107541200932),(612,140203706245335),(632,262463237818372264576912883718),(640,12953559214),(643,35737684967444),(645,490934144717955118),(661,1819512527936528430),(667,1144045712428351662),(695,1031441426817859781),(705,136904768684247),(713,454899300049428500),(737,113260906021007),(744,414377898519330836),(749,572024229798355023),(750,1843413),(761,17114218668),(765,15504023716),(767,14794766178158820032578),(770,1008923424519667808),(771,3252549),(773,14942340130748496445506),(774,544996034964398118),(775,14610298737421724516418),(779,262472305868950137102397882384),(783,1564844),(784,1026900988382969956),(785,954843394345042004),(786,864771401797632064),(787,4021795574921199894572),(791,1143994578694602878),(792,963850593599782998),(794,69825901322327),(796,1008886589873487968),(798,17114456236),(803,544994935452770340),(804,17114456239),(815,122060220809414),(816,3837377668281373466665),(817,68916815471344631917691028),(820,463926291520200745),(822,126455112474729),(835,12645591728132),(851,1117012568181407864),(868,1071984270032773325),(872,137453718986926),(874,1116972980930379896),(889,140202900865211),(895,292763115857453076),(904,57180980633668),(912,56631157776466),(913,130855843897517),(915,56631157776406),(921,17114521813),(924,16577822940),(927,17114562748),(929,17114636508),(934,118756383391808),(935,2089126),(938,127558718603460),(942,17114693820),(948,1116974629257904180),(950,1143996227424780340),(951,262470492037476332793191841836),(955,16510238783),(957,17114341545),(959,17114316978),(961,855741106556796936),(963,891805644482478215),(967,14765629628),(973,17114439868),(974,118761685328007),(975,999920078253867162),(978,17114800353),(981,14429864102),(982,35737685082132),(987,35737685065760),(991,1035933475532513344),(993,55531511914578),(998,140204243017918),(999,130857454854310),(1000,3837377684776531107872),(1003,53332018872373),(1004,9224480048822248685746),(1007,1026926273861558336),(1010,69826370871355),(1011,136904768676053),(1012,135254628827351),(1014,55531511914516),(1018,486445391383175204),(1025,127558718603428),(1029,69825297104947),(1031,53332622876704),(1034,140204243271870),(1037,53332622442513),(1045,16712007895),(1052,140202431144134),(1056,2040021),(1061,972895731307806868),(1067,60480052568151),(1068,17114652862),(1070,554003234286264358),(1074,468430992404308006),(1082,1013428677844263072),(1085,990910679573217413),(1088,15503605935),(1091,56630687973398),(1095,140204511650014),(1099,752158319288500311),(1100,15503605895),(1105,127006345150639),(1110,13758931132),(1112,56631627538470),(1114,64986330637898063820193927),(1116,1013428677710069908),(1120,1581222),(1125,1144039658134085701),(1128,1026937271394050132),(1133,8707800054879306637374),(1135,382843355748802580),(1136,140204243140798),(1140,53332421550148),(1141,69825498669088),(1142,572010485097603104),(1143,140202632470718),(1144,14905541226988472623148),(1145,121502545199136),(1149,981897982156210240),(1151,1433766),(1161,495453140528414807),(1162,468430992672219143),(1165,2089175),(1170,118210252128422),(1172,69825297129531),(1178,108312969494662),(1183,105011884277854),(1189,698225990771489792647470661644),(1190,119311306784854),(1191,17114300589),(1199,981902380337037398),(1201,53332018831392),(1202,122060287959250),(1205,21103644601263457654040081686669410348),(1206,468430992873914404),(1208,8412688192243149996164),(1209,15369470139),(1210,54432000286740),(1215,122408425186410819356295234),(1216,119688342092277903713206338),(1217,53332622827552),(1219,1004420928631717972),(1220,1004420928095387712),(1222,17114505421),(1228,468430992672694351),(1230,16712007893),(1233,2040023),(1234,53332622876737),(1238,2040033),(1239,16779092188),(1247,9076834030941080019078),(1253,119859586490514),(1254,990912328840544404),(1255,67102983902949884982067334),(1259,2040039),(1263,1108004270019092678),(1269,4021795574921199894565),(1272,468429893161099300),(1273,129757473317052),(1274,436899747497435168),(1275,8191336258459906752654),(1280,1013423728363954336),(1286,123709958054086),(1287,46733606690866),(1291,9933299848),(1296,17114456254),(1297,137454792745133),(1300,1108004270019068111),(1303,136904097587413),(1305,11342610577),(1307,972894631594926228),(1333,17114800360),(1335,10738532373),(1336,1117020816129425449),(1337,53330676531260),(1339,135251876954175),(1348,945858738031591571),(1361,1008926177124515936),(1363,122060287959187),(1364,1062972671590498492),(1366,15839494323),(1367,8191327264454791561351),(1381,15101255893),(1387,55531042127892),(1398,16779149373)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2753348 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x106418e81bd00f9 0xa9424a82410a92 0xb841b4404191d2 0x294267835e80fb) (w 0x19ea052c0250d02 0x1f2055c04f0032 0x2ac33e83f1020e 0xc04052819880fb)) (q (w 0x106c01286810cee 0x19fc07f804f0cf6 0x2b401040d380fa 0x10410787ed0362) (w 0x19d41868301014a 0x1f433f841b01a6 0x13c33d86770d0a 0x8605580250d02))) (q (q (w 0x682012c42b0f1d 0x9e193802700ee 0xb7415e83c30881 0x13e05087ac8083) (w 0x11e01f804706a5 0x183c30b8607003d 0x58c14d8924803f 0xc6c00d808c80ef)) (q (w 0x64326401b8642 0x160403d407d8c96 0x4d40ec824e811b 0x1b242a184ef01c2) (w 0x147417b895f0722 0x16642db85b304f2 0x1ce4556858d0b2e 0x3cc37b850d135e)))) (q (q (q (w 0x14c422340a5835e 0xacc0f48543012a 0x6bc35581410716 0x292055c25d0a1a) (w 0x257c1c884830862 0x2964d7859705ee 0x2ae24386db0156 0x193409480af088d)) (q (w 0x10ac0a0838b01f6 0x121c36d80a50822 0x9740d786ab0156 0x25401940a5820e) (w 0x27cc36d81af0d56 0xaea052c50d014a 0x152c2c7848b0d7e 0x11c0a9827d0b6a))) (q (q (w 0x14740b587e50c1a 0x6c42a3854309ea 0x1bc411c89f10a12 0x1334245838b06b6) (w 0x1aac05286ed046a 0x11e04686f5035e 0x1bb4507855315ad 0x29424386db015a)) (q (w 0x50428487388157 0x8d4023844b0842 0xab40f482791146 0x86c37b82dd0566) (w 0x1364020844704ba 0x29437685dd0db6 0x144c39c404780f6 0x9c094844b0282))))) (q (q (q (q (w 0x3ec326839701c2 0x9bc2238275008e 0x1ec08384d90082 0x29437685dd0db6) (w 0x1012013c1070156 0x177436d804185ba 0x12e2023c0a50dda 0x504023821b053a)) (q (w 0x9e01385790552 0x1bda023c10305e5 0x62c01040a580a6 0x8423086f88157) (w 0x82069c4df09b2 0xc8c37340d58276 0x1c7c0ee800281bb 0x18e031802081cb))) (q (q (w 0x82073c77b0041 0x1ac01040e989e6 0x644d1807a80d7 0x210419140eb8b02) (w 0x61c01040eb81d6 0x10b4212801481db 0xed4114866081e3 0x136c0c682dd02a2)) (q (w 0x117418540f38042 0x40628a8a2281eb 0x466203835512bd 0x486203842d12bd) (w 0x1f2094c0ff0c71 0xa6c04c80bb01f6 0x12c10d8061033a 0xde416540998026)))) (q (q (q (w 0x122c1a48495024a 0x19b408880330dda 0x76c01080190372 0x1bc2188170824b) (w 0x1b7c2a784890e42 0xf1417e848d096e 0x49436d87690dc2 0x1c418187870296)) (q (w 0x28405d80fb00fa 0x26406380cf062a 0x4c44c804b061e 0x3e410d800d0076) (w 0x12e00c803c801b 0x31c067833907e2 0xce41e6804a80df 0x12e05b80b1018a))) (q (q (w 0xfc400c8033023d 0x187c3c140719466 0x86c24084450236 0x1c406e84df0133) (w 0x3ec03e8a330042 0x12c16283f707e2 0x3e4006806f00aa 0x674222861e801b)) (q (w 0x3ec327404b8436 0x2dc063806501fe 0x262037c00d01f2 0x12c31c805501a6) (w 0x15cc143404b8042 0x31c519804b0e02 0x3e403780fb0c9e 0x70445a404b801a)))))) (q (q (q (q (q (w 0x111c206820700e3 0x15fc03b824d0c3e 0x2ec0588129050a 0x86c07d864f0096) (w 0x3fc037800d01f2 0x1d743e68118801b 0x15e414b873f0802 0x1be27787548097)) (q (w 0xf3203bc0f30c41 0x1dc311809987da 0xf1a03bc2930c62 0x15fc53b40c585a2) (w 0x1c04c863081a7 0x24fa04cc0eb0daa 0x155c2c6804505d2 0x2641358101020a))) (q (q (w 0x65c1978329066a 0x1141968624808b 0x12f40a283990c5e 0xb54037850d0956) (w 0x1dc04c8623059e 0x2641968622808b 0x1bc0f9862480df 0x31431c4045808a)) (q (w 0xcd404c826b008a 0x1a9a022c32f0652 0x26413580451346 0x1161978329066a) (w 0x3d2037c01907ad 0xc9c04b4077889a 0x3762bf828e812f 0x82039c5a300e5)))) (q (q (q (w 0x80401040f383fe 0x406099802081eb 0x82082c2090041 0x1394010411989de) (w 0x4962748020823f 0x82094c20d0041 0x1a4010412d83ee 0x19e033802080d3)) (q (w 0x82097c1390041 0x564010413382ae 0x4e60af8020826b 0x8209bc1370041) (w 0x614010413b82ba 0x860c48020827b 0x51a0a0c16b02d1 0x5ac108414382d6))) (q (q (w 0xcd4062826a828b 0x31604c8329065e 0x9ac2bf82e91349 0x1894194832f066a) (w 0x264311804508a6 0xcbc19a80c51546 0x15e401a40458652 0x31610d83d48133)) (q (w 0x51e03382cd0089 0x5c00a80110089 0x561f7840a8023 0xe9c4ef8a29022d) (w 0x263455140178afe 0x556176884a822f 0x55e05b812f0485 0x51a0acc3a703d9))))) (q (q (q (q (w 0x210414241478272 0x92c175802082bb 0x4cc0d0415f848a 0x17cc14b8221048a) (w 0x5761e9815c82c3 0x5760ae83430e01 0x8609c81250041 0x29aa076c15f01d9)) (q (w 0x115408b415f81d2 0x4c208bc34103ca 0xc4413841318aee 0x111c1a5837282c7) (w 0x1654289879b0b4a 0x1834011859282cb 0x1b0c37c83cf00be 0x8e13386fb0dfa))) (q (q (w 0x1d0c04a84250db9 0x14741bd81a30046 0x9c422a84c9111e 0x25437c40238b2a) (w 0x1b7405685070246 0xad40118aa3131a 0x8e356816304e2 0x17e2bb82b5022d)) (q (w 0x17c36e80410df1 0x1ab404a86ad04e2 0x106138805f0dba 0x111c47d852f0991) (w 0x4c415a857702ca 0x25605786a880bf 0x1d0c12e8411084a 0x45e1cc805f0262)))) (q (q (q (w 0x45c47d898d0129 0xad43a1825d0822 0x17e1cc805f0262 0x48c056841b0ba1) (w 0x25b41bc89ea812b 0x2aa08bc48b0472 0x4d402481a10202 0x2aa445683fa8263)) (q (w 0x89c2e8825d0236 0x106c056870d0a1a 0x4204ac3b3012a 0x150a09ac42b0846) (w 0x51629b8723028a 0x46428880f50a8d 0x354256416386f6 0x36c00841658232))) (q (q (w 0x4c6098813c81b7 0x4f61c885170a85 0x129a0b4c8750021 0x1120b5c51b026e) (w 0x88c031c06300ce 0x5ce080840c82e3 0x8920bac0b1050d 0x9d40b941798276)) (q (w 0x5f618c86a882e7 0x2ab20c0c15d0dd5 0x23bc3bf843111e6 0x9e457682ac830b) (w 0x16540b08515030a 0xc44224804a82c3 0x12e001832d08f2 0x11cc218837d02c5))))))) (q (q (q (q (q (q (w 0x56c3a18411134a 0x752025c04b01fe 0x3fc0b0415b8232 0x7141b189f482c3) (w 0x10bc0b3848b0fa2 0x134c17e85af02b6 0x58436d86bb01fe 0x20e2025c04b0dc2)) (q (w 0xcec06088fb05ea 0x1f7c35788e9022e 0x5f435282b500be 0x12c35486b109a6) (w 0x1bac02083108097 0x1b7437d84d30006 0x106073812b0096 0x189a025c0ff03c1))) (q (q (w 0x191c2638149068a 0x51c076405f8d76 0x47c24782550272 0x49409c87ce8183) (w 0x502073c0410a4e 0x14a08bc04d03be 0xc4208fc0191236 0xa8c0738023065a)) (q (w 0x10c42004023823e 0xc029832d134a 0x137c00180230dd6 0x22011c12b01ce) (w 0x14e01185af130e 0x15e440a851d0229 0x8c370829f0862 0x14c01186db0012)))) (q (q (q (w 0x2607384df033e 0x4200bc3ed002d 0x1ccc0044023884a 0x39e388844280a7) (w 0x91208ac0b90089 0x1ba208fc0170272 0x1ba2095c6b9065a 0x4e446041418836)) (q (w 0xc7c17a8092828f 0x25aa049c05500c6 0x4aa0a4c60b05e2 0x11ca095c05305ca) (w 0x5dc113415b8836 0x405687ed0ba2 0x17ac0ad8467005a 0x258c002860b1302))) (q (q (w 0x44409584350876 0x434117400187a6 0x6000880e805b 0x84249805f0dc1) (w 0x6c0d282e70126 0x7a447880a30152 0x99c3db82ad077a 0x2604303897f0862)) (q (w 0x1b8c35d843b064a 0x14c37482af11d6 0x28c0d4894a8037 0xef4233827b11e2) (w 0x99c3db801b055a 0x17fc2f282e50d52 0x1aec371897f0876 0x14c37488eb055e))))) (q (q (q (q (w 0x9940818a6e8037 0x23ac35d86e30292 0x8603480530dd2 0x4a4010802d0d51) (w 0xe1c1bf864b00d2 0xabc00d847106fa 0x24c06340018002 0xae409985008037)) (q (w 0x19641458105048a 0x14c07f80fd0d72 0x304358402181f2 0xc4a016c57f0fbe) (w 0x51c1458653008e 0x15c01f84b7005a 0xe6c32f82f5063e 0x25d41dd83bf058e))) (q (q (w 0x3e400d80a10942 0x11a4235843b0862 0x444000802101fe 0x88c3bb401b87a6) (w 0xbc1dd80bf0522 0x1a4063808f0142 0xb632281290afe 0x68407985010571)) (q (w 0xb8c12282210266 0xe1c1be802d0516 0x6c07c841b08da 0x6e000802101fe) (w 0x6c07f82e50d51 0x15ec06040018002 0x5ec06087be8037 0x419682e50afe)))) (q (q (q (w 0x134c00d86e08043 0x6000802111a2 0x6e10980d31015 0x147c17c85490321) (w 0x119404a40218bb6 0x1640a6876e805b 0xb1c2a582d904c6 0x4743eb83bf044e)) (q (w 0x64a017c435015a 0xa4413185b303ae 0x4743eb82270a96 0x444144802f015a) (w 0x1420d832d07a6 0xb60298001005a 0x33a017c0e91055 0x18c4b2811f01de))) (q (q (w 0xf2c01fc3a70166 0x11e37383a707da 0xe9c05982c10089 0x104420d804680af) (w 0x17e22f8086808f 0x160a017c02f008d 0x3a43f3404781d2 0x6841108248810f)) (q (w 0x25c353408f8c3e 0x11740e9409381ae 0x25e334870a812b 0x1c2c1d3809512c9) (w 0x15c38982d70cd2 0x2534198887b0792 0x10441e986e7074e 0x268c017c41b005e)))))) (q (q (q (q (q (w 0x30604a86f88147 0x34e1c683930021 0x9140b58133011d 0x38409e40d78432) (w 0x5142cc81a10a6e 0xe4401285a50962 0x275c00a80110a26 0x302012c26100be)) (q (w 0xb5c4eb86fb0cd2 0x1b745178295010e 0x441c8842680bf 0x17c1f9801504c2) (w 0x13b40a886f8802b 0x11c05683f30b06 0x1044012404787e6 0x11c03580470546))) (q (q (w 0x560518411002a 0xdb4170840b0021 0x1c0420883f1089a 0x1c0200ac0a3002a) (w 0x6bc35b4025805e 0x560758025002a 0x197c2b481171249 0x3c022402580fe)) (q (w 0x198c43d8056801f 0x9601280f6805f 0x552023c0b300c5 0x27dc01240578172) (w 0x2a9c2bf81b7020e 0x96506807f07e2 0x25341d38475005d 0x15c007402f87a6)))) (q (q (q (w 0xf4c4a682c10126 0x25404b400f874e 0xcc41e482d7007e 0xf4c4a683a701e2) (w 0xe9c1e9894d1452 0x1c4c1b7801d0afe 0x19c19982ee807f 0x3d409b80ab095a)) (q (w 0x46406b829b0c3e 0x36437340578a1a 0xfe01f8109002a 0x277c3f48371005d) (w 0x1b9c1f6801d001e 0x15ec084801501b2 0x2802007c9a3007e 0x19416940158536))) (q (q (w 0x5c4076402f80c2 0x15f409281390496 0x17e0598114807f 0x2a22030c3370e3d) (w 0x15740d089350166 0x35c0b58803094a 0x132c1cd870b0a1a 0x86443287211162)) (q (w 0x914099813b0296 0xfc389806104f2 0x1c7c21c80190dce 0x20a030c00f0dea) (w 0x1bd438f87170da6 0x1860848061001e 0x1e7a032c0190dcd 0x28840d086a704ae))))) (q (q (q (q (w 0x79436883670ab6 0xa844c685950e7e 0x253a035c3e500cf 0x23cc033407f8116) (w 0x1fa041c98d076e 0x18f41c78075040e 0x19c32b84750206 0x10c4373898d00d6)) (q (w 0x3c37a801900c2 0x6437380830212 0x3fc00786f500c2 0x177438040618212) (w 0x3c37a806500c2 0x1861ca8010801f 0x2672007c0eb001d 0xb437b406781d2))) (q (q (w 0x3c00486e90e06 0x1ae402986aa80d7 0x1bac029870280ff 0x25fc4c1860a8107) (w 0x37c07f82af11d6 0x10b4011408784ce 0x854131822c8047 0x1be03786f08117)) (q (w 0x16ca049c0090329 0x256290814f10ba 0x8aa04bc0090dd1 0x3a013c181004e) (w 0x11c06740a3800e 0xa8c05240478196 0xec404f80da8157 0x1bca04fc3f7020e)))) (q (q (q (w 0x1d0c1b382770922 0x1f3409085a900da 0x99c539827911c2 0x16543558579131a) (w 0x28c37b803f00db 0x28c05580a3004e 0x19340348a168157 0x1edc13281ef0142)) (q (w 0x2ac00280ff010e 0x28c01380a30de2 0x2ce17286aa8157 0x1ba2051c0a30156) (w 0x28c020858101ca 0x104a020c00f007e 0x8d402080ab89a6 0x23c205cc00f007e))) (q (q (w 0x3ec15982ad03de 0xe141c0860b04ce 0x154034831f00fa 0x134c31a806f000a) (w 0x10401f823505fa 0x1a6051800f07f2 0x10c343812702a5 0x244c25b88870a42)) (q (w 0x1eb42a88553042e 0x1e417e84d30a0e 0x1a406380a1001e 0xfc11a8041020e) (w 0x2e413883f900de 0x106172800f0146 0x28c020832d0db5 0xfe2020c041004e)))))))) (q (q (q (q (q (q (q (w 0x28c020804385ca 0x5c077801c8083 0xfc00083ed008e 0x18a000c041001e) (w 0x1042bf803f03ea 0x33407c8090802f 0x11e020857f019e 0x11c3ce89bf00c5)) (q (w 0x15fc01f86ad04ce 0x11a031c0010082 0x18c00b874d04ce 0x15c37c40178002) (w 0x99c05688df05ba 0xfc41f686ad0dba 0xfc0298001002e 0xb94020857f001e))) (q (q (w 0x3fc0b780868003 0xc140778050802f 0x5644ef801d06ca 0xe9c51487e90022) (w 0x6c027803f8afe 0xe9c51489df07ba 0x6e00e84310afe 0x1fa4020ca370021)) (q (w 0x28a400d82c300be 0x80a00dc57f074e 0x28408e808b0326 0x844c4803f0676) (w 0x44400286b1012a 0x10c4007800107a6 0x2622010c01b003a 0x84161805f146e)))) (q (q (q (w 0x6e1d3801d0036 0x5e0008005002d 0x44400d802d0d52 0x1da00dc00f07a6) (w 0x761d3801d146e 0x2e00081eb0015 0x16417d8361063d 0x105c00584f10ede)) (q (w 0x1e437f82d90a9a 0x2b42028a0f044e 0x14133801d0dba 0x1ab400083d30222) (w 0x266437d401d8036 0x8617d831f0bf6 0x89c16c84170ede 0x16430286dd080a))) (q (q (w 0x1be408d84f10076 0x164c283800b0aa2 0x1e437f82670f5a 0x6c356801d0142) (w 0xf4c0888001000a 0x1ba40a080ae8037 0x1ba40a08226803b 0xe9c5148040807f)) (q (w 0x1c0c133801d0afe 0xf4c03f87e900a6 0x762bf801b001e 0xab415981cf09e1) (w 0x4002805f0076 0x99c05083d30222 0x28407f8267007e 0x6c03f8703003a))))) (q (q (q (q (w 0x6e007805307a6 0xf4c088801700d5 0x6c1f6802d0d52 0x164010401d801e) (w 0x46c20b86f90ede 0x1bfc2c982d909e2 0x8cc1138551042a 0x283c05684050016)) (q (w 0x1b74000800504ce 0xfb4035801d0d5a 0x6e1e981110036 0x273a00ec2810001) (w 0x944e583091102 0x324557802f014e 0x6dc55381070002 0x2142b483f10afe))) (q (q (w 0xdd42e14021889a 0x29c4e580f7124a 0x1d409a4025954e 0x9406e80d306ae) (w 0x8425080bf0052 0x2a9c04281b70ad2 0xf1c1f8857f1596 0x137c00d844d020e)) (q (w 0x6e1728001001e 0x5c0594021804e 0x5e00d81810de2 0xab413c885900d9) (w 0x2941e080ff04ce 0x60436d80170dee 0x15bc45c40178036 0x1194010402587a2)))) (q (q (q (w 0x10a00bc0170043 0x5c1d98181065a 0x1c00bc0210036 0x1742374021801e) (w 0x3fc005816f02da 0x24a4371800504ce 0x400d81810872 0xc01080090dd2)) (q (w 0x1a1a005c00f002e 0xe943d689150152 0x1c8439385530a9e 0x15419e4029802e) (w 0x42c00f8317021e 0x1f40148431087e 0x6e417e8635003a 0x6c00284930506))) (q (q (w 0x8437180090dd2 0x119400780170006 0xe5c089401d8016 0x29c403e88570fea) (w 0x48c14182df0372 0x2c232801d0dbe 0x24000801b0b02 0x3c00b80030042)) (q (w 0x6c172817c8017 0x137c00780210016 0x200a000c001001e 0x406a811908a2) (w 0x3e29584c28017 0x5e00080bb0101 0x400b80070065 0x405d800a8037)))))) (q (q (q (q (q (w 0x9e444b82448017 0x27438984d714e6 0x31412e80010872 0x2e000800b1082) (w 0x1d0c22386490045 0x2c420871f0732 0x116a005c07b0002 0x10a401284c10026)) (q (w 0x2ec005818107ee 0x127c35b400b8002 0x114c00b801b0016 0x9bc4b9400b8002) (w 0x401940138002 0x4c405880448037 0x111c1378037025a 0x200c0b2844f08a2))) (q (q (w 0x408c80d50a1a 0x7e00c808c803b 0x8fa010c0010475 0x411e40258002) (w 0xb600082428053 0x2d2017c0010161 0x405b40338002 0xee00080bc806f)) (q (w 0x4fa01fc0010435 0x413a40418002 0x11e00087688087 0xa1a027c0010819) (w 0x421b40518002 0x156000844480a7 0x11e202bc001088d 0x40e440598002)))) (q (q (q (w 0x17e000835880bb 0x1212031c00108f9 0x424d40698002 0x1b600084b280d7) (w 0x1db2037c0010969 0x425c40758002 0x1e600084ba80ef 0x12fa02dc00100b5)) (q (w 0x404e407b8002 0x206000822480ff 0x60a042c00102fd 0x404d40878002) (w 0xf6000803c8117 0x2ea048c0010671 0x403940958002 0x26e000812e80e7))) (q (q (w 0x402006c0010019 0x4225409d8002 0x28e00080c48143 0x5d2052c00102ad) (w 0x40b940a78002 0x2b600081788153 0x76a000c0010499 0x25c37340af803e)) (q (w 0x20e0418700812f 0x2c637a80090ded 0x15c0278041011d 0x182047c57f0142) (w 0x2ba030c089071e 0x23c00d40898126 0x5b402584c48037 0x5418b404b8872))))) (q (q (q (q (w 0x4e00989af00ba 0x1b40208043009d 0x12c36e81070026 0x6c00682bf02de) (w 0x25c005801d0dc6 0x6c00c80050016 0x13540be40058712 0xf4c17286b10d6e)) (q (w 0x1400e807f0016 0x1ca002c3890036 0x17c022400b871e 0x1c4048401380f6) (w 0x15fc01f8051009e 0xadc0f4864b0206 0x2a4156825d0562 0x3400082790c3e))) (q (q (w 0x9200ac0170afe 0x142a00dc03b0136 0x9ec4b6849705b6 0x122c15681d10566) (w 0x1442be86ef099a 0x46c04a86ed001a 0x14051825d010e 0x4ec02b8012803b)) (q (w 0x2a430f82450266 0x7437a4013807e 0x14200ac0150db6 0x2b400d80450066) (w 0x1baa00dc57f007e 0x5600a86dd002e 0x5435480170d55 0x5e20c820a802b)))) (q (q (q (w 0xb412c809d0341 0x294022802f00c6 0x2b400080a100ae 0xeb41ce401d8afe) (w 0xf9c02681970186 0x13c022814307be 0x14402b8037010a 0x15fc0508081014e)) (q (w 0xbe2188025800a 0xce00a801d134a 0x1340e0845700c1 0x13c02281430092) (w 0x193c01280a700be 0xab40f481f104ba 0x20413c801d0562 0x342bf803f0002))) (q (q (w 0x1f0a012c033000a 0x1420d86af0522 0x413c801d005e 0x5401286ad0afe) (w 0x15c01e80288003 0x187c12281330276 0x3a00ec03f0152 0x5c045843b12fe)) (q (w 0x1afc00e84db057e 0x3447686f10dda 0x1aac37a80050dd6 0xb2000c0150002) (w 0x1ec022803b0136 0x61728000801f 0x6000808d1346 0x8d409c857d0495))))))) (q (q (q (q (q (w 0x561e9803f0156 0x6400a80130dcd 0x4cc47f40138002 0x5e09d8244802b) (w 0x4cc09d8057001d 0x7c0338322801f 0x4e000801307a6 0x156c03081e3048d)) (q (w 0x7f401f805b139a 0x740058022803b 0x12bc40d8a710cae 0x1c05180570e16) (w 0x2204389400b800a 0xe4018802b0016 0x21c02a80570286 0x11c01f800d0146))) (q (q (w 0x4c21c80070d6e 0x2e00280010032 0x1aa437186bb01c5 0x400580130032) (w 0x1adc26d817c8017 0x2a009c0050d5e 0x7c191401d9082 0x4005801d07a6)) (q (w 0x9fc385400b85ca 0x574000401d800a 0x10cc09a40018016 0x2840288077010a) (w 0x1bb4005c57f0002 0x12741ec4025800a 0x401283d3003a 0xfdc162401d800a)))) (q (q (q (w 0x5a2012c0950002 0x1134083836d05c2 0x2c013402b87e2 0x1f62005c00108ca) (w 0xebc166806d0272 0x2b4054805f008a 0x9e002803f0afe 0x242016c13300ad)) (q (w 0x15c30f8029002e 0x6400a803f0152 0x9403240158016 0x50c0e188da802f) (w 0x1f402f8021072e 0xac4204825d03d2 0x1c1e98001055a 0x22c411a4021800a))) (q (q (w 0x9e4122814b00f2 0xf4c01f800d0042 0x3600a800b003a 0xf4c01282e50025) (w 0x36006800b002a 0x26b400680170015 0x116403740018002 0x16431e80230022)) (q (w 0x1d3c37b400b931a 0x36000801b001e 0x224013802d0f55 0x401f800d012e) (w 0xf4c0038092801b 0x142003c001001a 0xecc04a80870132 0x14c38f400d8002))))) (q (q (q (w 0x1aa003c001000e 0x3e00083b3006a 0x3a4007882b0329 0x1c0af8001000e) (w 0xb240688658800f 0xfb403489710822 0x6ac0028001074e 0x1c7a007c0010e06)) (q (w 0x403a800f1082 0x2e00580010532 0x40058323012d 0x43d280968017) (w 0x1ba401a8086801f 0x27c00740118002 0x39a005c00b0022 0x1c6c4d280ff055e))) (q (q (w 0x1ae446588e90dae 0x438684db0006 0x20c00280070016 0x1c7c38684db0006) (w 0x1400380010016 0xc01580b0801f 0x438f870d09b6 0x14006800b000e)) (q (w 0x1bd448d8001801e 0x6400680010012 0x7c4d180018016 0x172800b0002) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1.H4 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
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
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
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
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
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
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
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
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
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
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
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
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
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
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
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
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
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
  intro h14 h15 h28 h36 h44 h58 h59 h62 h64 h76 h79 h81 h91 h92 h100 h120 h122 h126 h128 h188
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u75 := (R u91 (R u79 (R u76 Z544 76) 79) 91)
  have u12 := (R u76 Z565 76)
  have u78 := (R u14 Z671 14)
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u207 := (R u208 Z3875 208)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2753348 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u120 Z1221 120),(R u37 Z2281 37),Z3608⟩,⟨Z372,(R (R Z1579 u15 15) u27 27),(R Z2484 u128 128),Z4026⟩,⟨Z797,(R u36 Z1775 36),(R u101 (R u85 Z2736 85) 101),Z4138⟩,⟨Z1031,(R u36 Z2018 36),Z3052,Z1031⟩⟩,⟨⟨(R u1 Z43 1),(R u121 (R u91 Z1274 91) 121),Z2356,Z3765⟩,⟨Z459,(R u79 Z1599 79),Z2583,Z4047⟩,⟨Z897,(R (R (R u36 Z1844 36) u44 44) u164 164),Z2824,Z897⟩,⟨(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u57 Z2074 57),(R u126 Z3194 126),(R u85 (R (R Z1075 u69 69) u81 81) 85)⟩⟩,⟨⟨(R u1 Z92 1),(R Z1339 u122 122),(R Z2406 u15 15),Z3900⟩,⟨(R (R (R Z533 u12 12) u15 15) u27 27),(R (R Z1657 u92 92) u128 128),Z2642,Z4084⟩,⟨Z928,(R u37 Z1908 37),(R u120 Z2908 120),Z928⟩,⟨(R u85 Z1108 85),Z2154,(R Z3261 u128 128),(R u85 Z1108 85)⟩⟩,⟨⟨(R u76 Z172 76),(R u14 Z1503 14),(R u79 Z2428 79),Z3990⟩,⟨(R u14 Z683 14),(R u36 Z1728 36),(R u120 Z2674 120),Z4117⟩,⟨Z972,(R u37 Z1961 37),(R u121 Z2940 121),Z972⟩,⟨(R u85 Z1168 85),(R Z2219 u75 75),Z3427,(R u85 Z1168 85)⟩⟩⟩,⟨⟨⟨(R u1 Z16 1),Z1225,(R u101 Z2311 101),Z3644⟩,⟨Z402,(R u91 Z1584 91),Z2488,Z4031⟩,⟨(R u79 Z811 79),Z1808,Z2753,Z4143⟩,⟨(R Z1040 u92 92),(R Z2035 u56 56),(R (R Z3102 u92 92) u122 122),(R Z1040 u92 92)⟩⟩,⟨⟨(R u65 Z63 65),Z1305,(R u126 Z2367 126),Z3817⟩,⟨(R u14 Z476 14),(R (R Z1627 u28 28) u160 160),(R Z2591 u122 122),Z4068⟩,⟨Z901,(R u101 Z1890 101),(R u120 Z2838 120),Z901⟩,⟨(R u21 Z1079 21),(R u121 Z2096 121),(R (R u126 (R Z3207 u122 122) 126) u128 128),(R u21 Z1079 21)⟩⟩,⟨⟨(R u65 Z117 65),(R (R u91 (R Z1390 u75 75) 91) u92 92),Z2413,Z3905⟩,⟨(R u76 (R Z613 u75 75) 76),(R u37 (R u1 Z1672 1) 37),Z2646,Z4088⟩,⟨(R Z933 u81 81),(R u101 Z1932 101),(R u57 Z2923 57),(R Z933 u81 81)⟩,⟨(R u85 Z1112 85),(R Z2164 u122 122),Z3318,(R u85 Z1112 85)⟩⟩,⟨⟨(R u76 Z184 76),(R u14 Z1514 14),Z2439,Z4001⟩,⟨(R (R u14 Z694 14) u142 142),Z1755,(R u120 Z2680 120),Z4123⟩,⟨(R Z985 u81 81),(R u101 Z1985 101),(R u121 Z2944 121),(R Z985 u81 81)⟩,⟨Z1182,Z2250,Z3491,Z1182⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1229,Z2329,Z3666⟩,⟨Z406,Z1588,(R Z2537 u81 81),Z4037⟩,⟨(R u76 Z822 76),(R Z1813 u100 100),(R u120 Z2792 120),Z4149⟩,⟨(R u21 Z1057 21),(R u120 Z2051 120),(R u57 Z3118 57),(R u21 Z1057 21)⟩⟩,⟨⟨(R u65 Z67 65),(R (R Z1313 u58 58) u154 154),Z2382,Z3823⟩,⟨(R u76 Z488 76),(R (R (R Z1631 u28 28) u64 64) u160 160),Z2613,Z4072⟩,⟨Z908,(R u101 Z1895 101),(R u120 Z2842 120),Z908⟩,⟨(R u21 Z1083 21),Z2112,Z3231,(R u21 Z1083 21)⟩⟩,⟨⟨(R u65 Z130 65),(R u21 Z1449 21),(R u79 Z2417 79),Z3910⟩,⟨(R (R u76 Z617 76) u92 92),(R u101 (R u65 Z1698 65) 101),Z2651,Z4094⟩,⟨Z946,(R u101 Z1937 101),(R u57 Z2927 57),Z946⟩,⟨(R u21 Z1133 21),(R Z2169 u122 122),Z3322,(R u21 Z1133 21)⟩⟩,⟨⟨(R u79 Z331 79),(R u126 Z1539 126),(R (R (R Z2460 u44 44) u64 64) u176 176),Z4015⟩,⟨(R u79 (R Z771 u75 75) 79),(R Z1761 u100 100),Z2688,Z4127⟩,⟨Z995,(R u101 Z1995 101),(R u121 Z3028 121),Z995⟩,⟨Z1199,(R u76 Z2256 76),Z3501,Z1199⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),(R Z1256 u27 27),Z2340,Z3690⟩,⟨(R u65 Z437 65),(R u79 Z1595 79),(R (R Z2565 u58 58) u178 178),Z4042⟩,⟨(R u21 (R u1 Z849 1) 21),(R u36 Z1825 36),(R u126 Z2796 126),Z4157⟩,⟨(R u85 Z1064 85),(R Z2059 u100 100),(R u126 (R u121 Z3138 121) 126),(R u85 Z1064 85)⟩⟩,⟨⟨(R u65 Z71 65),Z1331,Z2388,Z3866⟩,⟨(R u76 Z500 76),(R Z1653 u92 92),(R (R Z2619 u59 59) u179 179),Z4078⟩,⟨Z923,(R u101 (R Z1904 u69 69) 101),(R u120 Z2886 120),Z923⟩,⟨(R u85 Z1104 85),(R (R (R Z2138 u44 44) u58 58) u170 170),(R (R (R Z3236 u59 59) u64 64) u191 191),(R u85 Z1104 85)⟩⟩,⟨⟨(R u36 Z151 36),(R u85 Z1487 85),(R u79 Z2424 79),Z3917⟩,⟨(R u79 Z657 79),(R u36 Z1723 36),(R u36 Z2661 36),Z4102⟩,⟨Z968,(R u101 Z1941 101),(R u121 Z2936 121),Z968⟩,⟨(R u85 Z1156 85),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3328,(R u85 Z1156 85)⟩⟩,⟨⟨(R u79 Z343 79),Z1553,Z2472,Z4021⟩,⟨Z777,(R u36 Z1771 36),(R u37 (R u21 Z2710 21) 37),Z4133⟩,⟨(R (R Z1015 u28 28) u148 148),(R u101 Z1999 101),(R u121 (R u91 Z3038 91) 121),(R (R Z1015 u28 28) u148 148)⟩,⟨Z1216,(R u76 Z2265 76),Z3521,Z1216⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),Z1222,(R u37 Z2284 37),Z3610⟩,⟨Z389,(R u91 Z1580 91),(R Z2485 u128 128),Z4027⟩,⟨(R u79 (R u76 Z808 76) 79),Z1782,(R u101 (R u85 Z2742 85) 101),Z4140⟩,⟨(R Z1036 u92 92),(R u36 Z2022 36),(R (R Z3099 u122 122) u128 128),(R Z1036 u92 92)⟩⟩,⟨⟨(R u1 Z44 1),(R u121 (R u91 Z1277 91) 121),(R u126 Z2358 126),Z3773⟩,⟨(R u14 Z465 14),Z1606,Z2586,Z4049⟩,⟨Z898,(R u37 Z1878 37),(R Z2829 u56 56),Z898⟩,⟨Z1076,(R u57 Z2076 57),(R u126 Z3204 126),Z1076⟩⟩,⟨⟨(R u1 Z102 1),(R (R Z1340 u92 92) u122 122),(R Z2408 u15 15),Z3901⟩,⟨(R u76 Z604 76),(R (R Z1658 u92 92) u128 128),Z2643,Z4085⟩,⟨Z929,(R u37 Z1910 37),(R (R u120 Z2909 120) u128 128),Z929⟩,⟨(R u85 Z1109 85),Z2156,(R Z3262 u128 128),(R u85 Z1109 85)⟩⟩,⟨⟨(R u76 Z175 76),(R u14 Z1506 14),Z2429,Z3995⟩,⟨(R u14 Z690 14),Z1729,Z2675,Z4118⟩,⟨(R u91 Z979 91),(R u37 Z1969 37),(R u121 Z2941 121),(R u91 Z979 91)⟩,⟨(R u85 Z1169 85),(R Z2220 u75 75),Z3428,(R u85 Z1169 85)⟩⟩⟩,⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u120 Z1226 120),(R u101 Z2316 101),Z3661⟩,⟨Z403,(R u91 (R u79 Z1585 79) 91),(R u57 Z2490 57),Z4033⟩,⟨(R u79 Z812 79),Z1809,(R (R Z2777 u56 56) u62 62),Z4145⟩,⟨(R Z1041 u92 92),(R u120 Z2045 120),(R (R (R Z3104 u92 92) u122 122) u128 128),(R Z1041 u92 92)⟩⟩,⟨⟨(R u65 Z64 65),(R (R (R Z1310 u28 28) u58 58) u154 154),(R u126 Z2369 126),Z3820⟩,⟨(R u14 Z477 14),(R (R (R Z1628 u28 28) u64 64) u160 160),(R Z2592 u122 122),Z4069⟩,⟨Z903,(R u101 Z1891 101),(R u120 Z2839 120),Z903⟩,⟨(R u21 Z1080 21),(R u121 Z2100 121),(R u126 (R Z3209 u122 122) 126),(R u21 Z1080 21)⟩⟩,⟨⟨(R u65 Z118 65),(R (R u91 (R Z1391 u75 75) 91) u92 92),Z2414,Z3907⟩,⟨(R (R u76 (R Z614 u75 75) 76) u92 92),(R u37 (R u1 Z1677 1) 37),Z2647,Z4089⟩,⟨Z936,(R u101 Z1933 101),(R u57 Z2924 57),Z936⟩,⟨Z1129,(R Z2166 u122 122),Z3319,Z1129⟩⟩,⟨⟨(R Z190 u100 100),(R u14 Z1517 14),Z2444,Z4003⟩,⟨(R (R u14 Z695 14) u142 142),Z1757,Z2682,Z4124⟩,⟨Z989,(R u101 Z1986 101),(R (R u121 Z2945 121) u122 122),Z989⟩,⟨Z1187,Z2252,Z3495,Z1187⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1235,Z2330,Z3668⟩,⟨(R u1 Z408 1),(R u79 Z1589 79),Z2541,Z4039⟩,⟨(R u21 (R u1 Z836 1) 21),(R Z1814 u100 100),(R u126 (R u120 Z2793 120) 126),Z4151⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2052,(R Z3129 u62 62),(R u21 (R Z1059 u5 5) 21)⟩⟩,⟨⟨(R u65 Z68 65),(R (R (R Z1314 u28 28) u58 58) u154 154),Z2383,Z3824⟩,⟨(R u76 Z489 76),(R (R (R Z1632 u28 28) u64 64) u160 160),(R (R Z2615 u59 59) u179 179),Z4073⟩,⟨Z920,(R u101 Z1896 101),Z2849,Z920⟩,⟨(R u21 Z1084 21),Z2117,(R (R (R Z3232 u59 59) u64 64) u191 191),(R u21 Z1084 21)⟩⟩,⟨⟨(R Z139 u75 75),(R u21 Z1458 21),(R u79 Z2418 79),Z3911⟩,⟨Z618,(R u101 (R u65 Z1703 65) 101),(R u36 Z2655 36),Z4097⟩,⟨(R Z957 u27 27),(R u101 Z1938 101),(R u57 Z2928 57),(R Z957 u27 27)⟩,⟨(R u21 Z1140 21),Z2170,Z3325,(R u21 Z1140 21)⟩⟩,⟨⟨(R u79 Z334 79),(R u126 Z1541 126),(R (R (R Z2461 u44 44) u64 64) u176 176),Z4017⟩,⟨(R u79 (R Z772 u75 75) 79),(R Z1762 u100 100),(R u120 Z2691 120),Z4128⟩,⟨(R (R Z1011 u28 28) u148 148),(R u101 Z1996 101),(R u121 (R u91 Z3029 91) 121),(R (R Z1011 u28 28) u148 148)⟩,⟨Z1213,(R u76 Z2259 76),Z3505,Z1213⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u121 (R u91 Z1265 91) 121),(R u14 Z2342 14),Z3752⟩,⟨(R u65 Z440 65),(R u91 (R u79 Z1596 79) 91),(R (R Z2567 u58 58) u178 178),Z4043⟩,⟨Z883,(R (R (R u36 Z1839 36) u44 44) u164 164),(R u126 Z2797 126),Z4160⟩,⟨(R u85 Z1066 85),Z2064,(R u121 Z3143 121),(R u85 Z1066 85)⟩⟩,⟨⟨Z88,(R (R Z1336 u92 92) u122 122),Z2390,Z3868⟩,⟨(R u76 Z501 76),(R (R Z1654 u92 92) u128 128),Z2630,Z4081⟩,⟨Z924,Z1905,(R u120 Z2889 120),Z924⟩,⟨(R u85 Z1105 85),(R (R (R Z2140 u44 44) u58 58) u170 170),(R Z3258 u128 128),(R u85 Z1105 85)⟩⟩,⟨⟨(R u36 Z157 36),(R u85 Z1488 85),Z2425,Z3981⟩,⟨(R u79 Z660 79),(R u36 Z1724 36),Z2662,Z4114⟩,⟨Z969,Z1958,(R u121 Z2937 121),Z969⟩,⟨(R u85 Z1157 85),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3352,(R u85 Z1157 85)⟩⟩,⟨⟨(R u79 Z344 79),Z1557,Z2476,Z4023⟩,⟨(R u14 Z791 14),(R u36 Z1772 36),(R u37 (R u21 Z2716 21) 37),Z4134⟩,⟨Z1016,(R u101 Z2000 101),(R u121 Z3039 121),Z1016⟩,⟨(R u120 Z1217 120),(R u76 Z2268 76),Z3524,(R u120 Z1217 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R u120 Z1223 120),(R Z2299 u173 173),Z3613⟩,⟨Z400,(R u79 Z1582 79),(R Z2486 u128 128),Z4028⟩,⟨(R u79 (R u76 Z809 76) 79),Z1785,(R u101 (R u85 Z2745 85) 101),Z4141⟩,⟨(R Z1037 u92 92),(R u36 Z2024 36),(R (R (R Z3100 u92 92) u122 122) u128 128),(R Z1037 u92 92)⟩⟩,⟨⟨(R u1 Z45 1),Z1288,(R u126 Z2361 126),Z3774⟩,⟨(R u14 Z466 14),Z1608,(R Z2588 u122 122),Z4065⟩,⟨Z899,(R u37 (R Z1888 u5 5) 37),(R Z2830 u56 56),Z899⟩,⟨(R u21 Z1077 21),(R u57 Z2080 57),(R (R u126 (R Z3205 u122 122) 126) u128 128),(R u21 Z1077 21)⟩⟩,⟨⟨(R u1 Z103 1),(R (R u91 (R Z1388 u75 75) 91) u92 92),Z2409,Z3903⟩,⟨(R u76 Z606 76),Z1659,Z2644,Z4086⟩,⟨(R Z930 u81 81),(R u37 Z1911 37),(R (R u120 Z2910 120) u128 128),(R Z930 u81 81)⟩,⟨(R u85 Z1110 85),Z2158,Z3263,(R u85 Z1110 85)⟩⟩,⟨⟨(R u76 Z178 76),Z1511,Z2435,Z3997⟩,⟨(R (R u14 Z692 14) u142 142),Z1732,Z2677,Z4119⟩,⟨(R u91 Z980 91),(R u37 Z1970 37),(R u121 Z2942 121),(R u91 Z980 91)⟩,⟨(R u85 Z1170 85),(R Z2221 u75 75),Z3446,(R u85 Z1170 85)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u120 Z1227 120),(R u101 Z2317 101),Z3663⟩,⟨Z404,(R u91 Z1586 91),Z2511,Z4035⟩,⟨(R u76 Z820 76),Z1811,(R u126 (R u120 Z2790 120) 126),Z4147⟩,⟨(R u21 Z1044 21),Z2046,Z3105,(R u21 Z1044 21)⟩⟩,⟨⟨(R u65 Z65 65),(R (R (R Z1311 u28 28) u58 58) u154 154),(R u126 Z2372 126),Z3821⟩,⟨(R u14 Z478 14),(R (R (R Z1629 u28 28) u64 64) u160 160),(R Z2593 u122 122),Z4070⟩,⟨Z904,(R u101 Z1892 101),(R u120 Z2840 120),Z904⟩,⟨(R u21 Z1081 21),(R u121 Z2102 121),(R (R u126 (R Z3210 u122 122) 126) u128 128),(R u21 Z1081 21)⟩⟩,⟨⟨(R u65 Z126 65),(R (R u91 (R Z1392 u75 75) 91) u92 92),(R u79 Z2415 79),Z3908⟩,⟨(R (R u76 (R Z615 u75 75) 76) u92 92),(R u37 (R u1 Z1678 1) 37),Z2649,Z4090⟩,⟨Z942,(R u101 Z1935 101),(R u57 Z2925 57),Z942⟩,⟨(R u21 Z1130 21),(R Z2167 u122 122),Z3320,(R u21 Z1130 21)⟩⟩,⟨⟨Z247,(R u126 Z1530 126),(R (R (R Z2456 u44 44) u64 64) u176 176),Z4006⟩,⟨(R (R u14 Z697 14) u142 142),Z1758,(R u120 Z2684 120),Z4125⟩,⟨Z990,(R u101 Z1987 101),(R u121 Z3026 121),Z990⟩,⟨Z1193,(R u76 Z2253 76),Z3496,Z1193⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u57 Z1242 57),(R u14 Z2333 14),Z3670⟩,⟨(R u1 Z414 1),(R u91 (R u79 Z1591 79) 91),(R (R Z2562 u58 58) u178 178),Z4040⟩,⟨(R u21 (R u1 Z842 1) 21),(R u36 Z1819 36),(R u126 (R u120 Z2794 120) 126),Z4153⟩,⟨(R u85 Z1060 85),(R u120 Z2053 120),(R u126 (R u121 Z3132 121) 126),(R u85 Z1060 85)⟩⟩,⟨⟨(R u65 Z69 65),Z1319,Z2385,Z3825⟩,⟨Z495,Z1634,(R (R Z2616 u59 59) u179 179),Z4074⟩,⟨Z921,(R u101 Z1898 101),Z2850,Z921⟩,⟨(R u21 Z1085 21),Z2124,(R (R (R Z3233 u59 59) u64 64) u191 191),(R u21 Z1085 21)⟩⟩,⟨⟨Z141,(R u85 Z1475 85),Z2420,Z3913⟩,⟨(R (R Z644 u5 5) u15 15),(R u101 (R u65 Z1704 65) 101),Z2656,Z4098⟩,⟨(R Z962 u27 27),(R u101 Z1939 101),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),(R Z962 u27 27)⟩,⟨(R u21 Z1142 21),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3326,(R u21 Z1142 21)⟩⟩,⟨⟨(R u79 Z335 79),(R u126 Z1544 126),Z2462,Z4019⟩,⟨(R u79 (R Z773 u75 75) 79),Z1765,(R Z2697 u100 100),Z4130⟩,⟨(R (R Z1013 u28 28) u148 148),(R u101 Z1997 101),(R u121 Z3036 121),(R (R Z1013 u28 28) u148 148)⟩,⟨Z1214,Z2261,Z3506,Z1214⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u121 Z1268 121),(R u14 Z2344 14),Z3756⟩,⟨(R u65 Z441 65),(R u91 Z1597 91),Z2579,Z4044⟩,⟨Z894,(R (R (R u36 Z1842 36) u44 44) u164 164),Z2806,Z4161⟩,⟨(R u85 Z1068 85),(R u57 Z2067 57),(R u121 Z3144 121),(R u85 Z1068 85)⟩⟩,⟨⟨(R u1 Z90 1),(R (R Z1337 u92 92) u122 122),Z2394,Z3871⟩,⟨Z505,(R (R Z1655 u92 92) u128 128),Z2639,Z4082⟩,⟨Z925,(R u37 Z1906 37),(R (R u120 Z2906 120) u128 128),Z925⟩,⟨(R u85 Z1106 85),(R (R (R Z2141 u44 44) u58 58) u170 170),(R Z3259 u128 128),(R u85 Z1106 85)⟩⟩,⟨⟨(R u36 Z160 36),Z1500,(R u79 Z2426 79),Z3983⟩,⟨(R (R Z669 u69 69) u78 78),(R u36 Z1726 36),(R u36 Z2663 36),Z4115⟩,⟨(R u91 Z970 91),(R u37 Z1959 37),(R u121 Z2938 121),(R u91 Z970 91)⟩,⟨(R u85 Z1166 85),Z2217,Z3357,(R u85 Z1166 85)⟩⟩,⟨⟨(R u79 Z346 79),Z1562,(R Z2482 u128 128),Z4024⟩,⟨(R u14 Z792 14),(R u36 Z1773 36),(R u37 (R u21 Z2719 21) 37),Z4135⟩,⟨Z1021,Z2011,(R u121 (R u91 Z3040 91) 121),Z1021⟩,⟨(R u120 Z1218 120),(R Z2270 u100 100),Z3525,(R u120 Z1218 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u120 Z1224 120),(R u101 Z2304 101),Z3635⟩,⟨Z401,Z1583,(R Z2487 u128 128),Z4029⟩,⟨(R u79 (R u76 Z810 76) 79),Z1791,(R u101 (R u85 Z2746 85) 101),Z4142⟩,⟨(R Z1039 u92 92),(R u36 Z2029 36),(R (R (R Z3101 u92 92) u122 122) u128 128),(R Z1039 u92 92)⟩⟩,⟨⟨(R u65 Z62 65),Z1296,Z2366,Z3810⟩,⟨Z469,Z1614,(R Z2589 u122 122),Z4066⟩,⟨Z900,(R u101 Z1889 101),(R u120 Z2837 120),Z900⟩,⟨(R u21 Z1078 21),(R u121 Z2093 121),(R (R u126 (R Z3206 u122 122) 126) u128 128),(R u21 Z1078 21)⟩⟩,⟨⟨(R u1 Z104 1),(R (R u91 Z1389 91) u92 92),(R u79 Z2412 79),Z3904⟩,⟨(R (R u76 (R Z612 u75 75) 76) u92 92),(R u37 (R u1 Z1666 1) 37),Z2645,Z4087⟩,⟨(R Z932 u81 81),(R u37 Z1913 37),(R (R u120 Z2911 120) u128 128),(R Z932 u81 81)⟩,⟨(R u85 Z1111 85),Z2161,Z3317,(R u85 Z1111 85)⟩⟩,⟨⟨(R u76 Z181 76),(R u14 Z1512 14),Z2437,Z3999⟩,⟨(R (R u14 Z693 14) u142 142),Z1737,(R u120 Z2678 120),Z4121⟩,⟨(R u91 Z982 91),(R u37 Z1972 37),(R u121 Z2943 121),(R u91 Z982 91)⟩,⟨Z1180,(R Z2222 u75 75),Z3488,Z1180⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u120 Z1228 120),Z2325,Z3665⟩,⟨Z405,(R u79 Z1587 79),(R u121 Z2516 121),Z4036⟩,⟨(R u76 Z821 76),(R Z1812 u100 100),(R u120 Z2791 120),Z4148⟩,⟨(R u21 Z1046 21),(R u120 Z2047 120),(R u57 Z3117 57),(R u21 Z1046 21)⟩⟩,⟨⟨(R u65 Z66 65),(R (R (R Z1312 u28 28) u58 58) u154 154),(R Z2377 u78 78),Z3822⟩,⟨Z479,(R (R Z1630 u64 64) u160 160),Z2594,Z4071⟩,⟨Z906,(R u101 Z1894 101),(R u120 Z2841 120),Z906⟩,⟨(R u21 Z1082 21),(R u121 Z2106 121),Z3211,(R u21 Z1082 21)⟩⟩,⟨⟨(R u65 Z127 65),(R u91 (R Z1393 u75 75) 91),Z2416,Z3909⟩,⟨(R (R u76 (R Z616 u75 75) 76) u92 92),(R u101 (R u65 Z1692 65) 101),(R u36 Z2650 36),Z4092⟩,⟨Z943,(R u101 Z1936 101),(R u57 Z2926 57),Z943⟩,⟨(R u21 Z1131 21),(R Z2168 u122 122),Z3321,(R u21 Z1131 21)⟩⟩,⟨⟨(R (R Z298 u69 69) u78 78),(R u126 Z1533 126),(R (R (R Z2458 u44 44) u64 64) u176 176),Z4011⟩,⟨(R u79 Z760 79),(R Z1760 u100 100),(R u120 Z2686 120),Z4126⟩,⟨Z992,(R u101 Z1988 101),(R u121 Z3027 121),Z992⟩,⟨Z1196,Z2255,Z3500,Z1196⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u57 Z1245 57),(R u14 Z2336 14),Z3689⟩,⟨(R u1 Z420 1),(R u91 Z1592 91),(R (R Z2563 u58 58) u178 178),Z4041⟩,⟨(R u21 (R u1 Z847 1) 21),(R u36 Z1822 36),(R u120 Z2795 120),Z4156⟩,⟨(R u85 Z1062 85),(R u120 Z2057 120),(R u126 (R u121 Z3137 121) 126),(R u85 Z1062 85)⟩⟩,⟨⟨(R u65 Z70 65),Z1322,Z2387,Z3854⟩,⟨(R u76 Z499 76),Z1635,(R (R Z2618 u59 59) u179 179),Z4076⟩,⟨Z922,(R u101 Z1901 101),Z2858,Z922⟩,⟨(R u85 Z1103 85),Z2135,(R (R (R Z3234 u59 59) u64 64) u191 191),(R u85 Z1103 85)⟩⟩,⟨⟨(R u36 Z148 36),(R u85 Z1481 85),(R u79 Z2421 79),Z3915⟩,⟨(R u79 Z656 79),Z1712,(R u36 Z2657 36),Z4101⟩,⟨(R u91 Z967 91),(R u101 Z1940 101),(R u121 Z2935 121),(R u91 Z967 91)⟩,⟨(R u21 Z1144 21),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3327,(R u21 Z1144 21)⟩⟩,⟨⟨Z336,(R Z1547 u78 78),Z2463,Z4020⟩,⟨(R u79 (R Z775 u75 75) 79),(R u36 Z1770 36),Z2700,Z4132⟩,⟨(R (R Z1014 u28 28) u148 148),(R u101 Z1998 101),(R u121 Z3037 121),(R (R Z1014 u28 28) u148 148)⟩,⟨(R u120 Z1215 120),(R u76 Z2262 76),Z3519,(R u120 Z1215 120)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u121 Z1271 121),(R u14 Z2347 14),Z3757⟩,⟨(R Z455 u75 75),(R u91 (R u79 Z1598 79) 91),Z2580,Z4045⟩,⟨Z896,(R (R (R u36 Z1843 36) u44 44) u164 164),Z2823,Z4166⟩,⟨(R u85 Z1073 85),(R u57 Z2070 57),(R u121 Z3150 121),(R u85 Z1073 85)⟩⟩,⟨⟨(R u1 Z91 1),(R (R Z1338 u92 92) u122 122),Z2399,Z3898⟩,⟨(R Z510 u78 78),(R Z1656 u128 128),Z2641,Z4083⟩,⟨Z927,(R u37 Z1907 37),(R (R u120 Z2907 120) u128 128),Z927⟩,⟨(R u85 Z1107 85),(R (R (R Z2143 u44 44) u58 58) u170 170),(R Z3260 u128 128),(R u85 Z1107 85)⟩⟩,⟨⟨(R Z162 u12 12),Z1501,(R u79 Z2427 79),Z3987⟩,⟨(R u14 Z674 14),(R u36 Z1727 36),(R u36 Z2667 36),Z4116⟩,⟨(R u91 Z971 91),(R u37 Z1960 37),(R u121 Z2939 121),(R u91 Z971 91)⟩,⟨(R u85 Z1167 85),(R Z2218 u75 75),Z3424,(R u85 Z1167 85)⟩⟩,⟨⟨(R Z349 u69 69),(R (R Z1574 u15 15) u27 27),Z2483,Z4025⟩,⟨(R u14 Z793 14),(R u36 Z1774 36),(R u37 (R u21 Z2720 21) 37),Z4136⟩,⟨Z1022,(R u36 Z2016 36),(R u121 (R u91 Z3041 91) 121),Z1022⟩,⟨Z1219,(R u37 Z2278 37),Z3560,Z1219⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
