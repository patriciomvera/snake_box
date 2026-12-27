import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1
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
private def s2652808 : Store4 := (node (node (node (node (node (lf 57349) (lf 105015844192430) (lf 7449927759) (lf 16913186902)) (node (lf 117110136283283) (lf 43985364631560) (lf 3227907) (lf 117110136283283)) (node (lf 8486285992611741450374) (lf 5704933395) (lf 1597456) (lf 8486285992611741450374)) (node (lf 4362477609) (lf 6510329936) (lf 16912908340) (lf 4362477609))) (node (node (lf 2483200005) (lf 1613893) (lf 811091) (lf 2064491)) (node (lf 1827007) (lf 1794255) (lf 3326245) (lf 1827007)) (node (lf 1044931881915941000) (lf 120960574963860) (lf 524323) (lf 1044931881915941000)) (node (lf 1482805) (lf 1044961022799544484) (lf 14227767360) (lf 1482805))) (node (node (lf 13355786375) (lf 125908377182341) (lf 16712130775) (lf 13355786375)) (node (lf 55528088969221) (lf 15906480325) (lf 3178821) (lf 55528088969221)) (node (lf 7315234853) (lf 1794139) (lf 1925283) (lf 7315234853)) (node (lf 34088551759894) (lf 9076843046387410583718) (lf 1597536) (lf 34088551759894))) (node (node (lf 1543675923) (lf 127007486189767) (lf 1153060609606910140) (lf 1543675923)) (node (lf 30239321546759) (lf 1712209) (lf 3162467) (lf 30239321546759)) (node (lf 4228243471) (lf 121510666338508) (lf 15771959336) (lf 4228243471)) (node (lf 4362575925) (lf 909419) (lf 136352864600136) (lf 4362575925)))) (node (node (node (lf 1106053) (lf 35738289143856) (lf 7449927759) (lf 1925216)) (node (lf 117110136283269) (lf 1044945627757707400) (lf 3318163) (lf 117110136283269)) (node (lf 22542605918217) (lf 14295916691) (lf 786448) (lf 22542605918217)) (node (lf 1466419) (lf 106993846205060452603936802) (lf 109963377180726) (lf 1466419))) (node (node (lf 13221568645) (lf 55531042086981) (lf 2056439) (lf 13221568645)) (node (lf 319523) (lf 1053962173398220994) (lf 3309863) (lf 319523)) (node (lf 10994736881380318609442) (lf 1761367) (lf 1597603) (lf 10994736881380318609442)) (node (lf 29140413874196) (lf 56631493189671) (lf 15435874368) (lf 29140413874196))) (node (node (lf 1122313) (lf 1630279) (lf 16577650871) (lf 1122313)) (node (lf 88255274414894044026257412) (lf 6376005711) (lf 3211591) (lf 88255274414894044026257412)) (node (lf 15906250925) (lf 14967087323) (lf 98967321215016) (lf 15906250925)) (node (lf 135252212596902) (lf 128108608659657) (lf 15436636262) (lf 135252212596902))) (node (node (lf 10403094675) (lf 127007083520135) (lf 8255299679) (lf 10403094675)) (node (lf 56628540137479) (lf 5436448841) (lf 3342691) (lf 56628540137479)) (node (lf 12819243183) (lf 6510338139) (lf 12080119860) (lf 12819243183)) (node (lf 139100905971885) (lf 1958123) (lf 125358553464916) (lf 139100905971885)))) (node (node (node (lf 1335431) (lf 565315) (lf 7449747505) (lf 15772450916)) (node (lf 1252030384766599174) (lf 745551) (lf 3211543) (lf 1252030384766599174)) (node (lf 26391030824968) (lf 51132995510293) (lf 16643981328) (lf 26391030824968)) (node (lf 3959873587) (lf 55531981545509) (lf 125356540198966) (lf 3959873587))) (node (node (lf 13221798021) (lf 97926681079912863791333380) (lf 2056419) (lf 13221798021)) (node (lf 1368227) (lf 7315529805) (lf 3309867) (lf 1368227)) (node (lf 1925295) (lf 47834259308566) (lf 14362632278) (lf 1925295)) (node (lf 99517749035156) (lf 56631426072614) (lf 2064448) (lf 99517749035156))) (node (node (lf 11342520455) (lf 47833655336967) (lf 17181909224) (lf 11342520455)) (node (lf 125905424130181) (lf 7449862223) (lf 3162443) (lf 125905424130181)) (node (lf 15906349229) (lf 6510321755) (lf 13087604776) (lf 15906349229)) (node (lf 4228341811) (lf 128108608430249) (lf 2064451) (lf 4228341811))) (node (node (lf 5704425491) (lf 8486430125394151096454) (lf 8188182590) (lf 5704425491)) (node (lf 100617059377319) (lf 53331750363153) (lf 3252619) (lf 100617059377319)) (node (lf 35737416622121) (lf 6376087639) (lf 116560312827956) (lf 35737416622121)) (node (lf 35738356211759) (lf 7315497005) (lf 136353669906516) (lf 35738356211759)))) (node (node (node (lf 873787397950718084) (lf 1614019) (lf 7248412720) (lf 15772467302)) (node (lf 6241624085) (lf 1695949) (lf 3178789) (lf 6241624085)) (node (lf 1044931881915957412) (lf 50583239688212) (lf 12080021539) (lf 1044931881915957412)) (node (lf 12550840499) (lf 59380406452260) (lf 136351656640566) (lf 12550840499))) (node (node (lf 2617434119) (lf 125908377215173) (lf 1859763) (lf 2617434119)) (node (lf 29140078370853) (lf 14027432133) (lf 3309875) (lf 29140078370853)) (node (lf 3288703013) (lf 135254830145746) (lf 15435874339) (lf 3288703013)) (node (lf 34638307581975) (lf 128108608413863) (lf 14228676692) (lf 34638307581975))) (node (node (lf 13490266249) (lf 98530627489893313900199942) (lf 16980599003) (lf 13490266249)) (node (lf 8412490009117514285188) (lf 14966972615) (lf 3342667) (lf 8412490009117514285188)) (node (lf 7449485359) (lf 6510321741) (lf 11275075624) (lf 7449485359)) (node (lf 35738222026805) (lf 136904835670185) (lf 13422559304) (lf 35738222026805))) (node (node (lf 5704687637) (lf 40136939708425) (lf 2105592) (lf 5704687637)) (node (lf 127005875314855) (lf 14027440332) (lf 11274616848) (lf 127005875314855)) (node (lf 3288703017) (lf 14967038159) (lf 126455917625396) (lf 3288703017)) (node (lf 4228309039) (lf 1067481769849749676) (lf 126458199326806) (lf 4228309039))))) (node (node (node (node (lf 155653) (lf 35738356260913) (lf 7449927727) (lf 15301640288)) (node (lf 12147925125) (lf 43985364615176) (lf 3252619) (lf 12147925125)) (node (lf 8486322024707295297670) (lf 5839151123) (lf 13422362640) (lf 8486322024707295297670)) (node (lf 3288670225) (lf 6510313552) (lf 12214337590) (lf 3288670225))) (node (node (lf 4630683653) (lf 46734412161093) (lf 811059) (lf 2064619)) (node (lf 122058542629006) (lf 1925327) (lf 3211559) (lf 122058542629006)) (node (lf 385069) (lf 117112082825364) (lf 1335360) (lf 385069)) (node (lf 33538661720085) (lf 1062975421309026468) (lf 14362001472) (lf 33538661720085))) (node (node (lf 13355835527) (lf 7822338331541218279556) (lf 16712130743) (lf 13355835527)) (node (lf 55528894341157) (lf 8707854109071898083468) (lf 3227973) (lf 55528894341157)) (node (lf 7315365933) (lf 6376104027) (lf 16644333688) (lf 7315365933)) (node (lf 104465887019174) (lf 9076870068535266164902) (lf 15301640259) (lf 104465887019174))) (node (node (lf 1812127763) (lf 113812943986823) (lf 1153060609606779068) (lf 1812127763)) (node (lf 56628540153895) (lf 53331750412361) (lf 3195235) (lf 56628540153895)) (node (lf 7449600047) (lf 138553297944780) (lf 136350717116456) (lf 7449600047)) (node (lf 4362575917) (lf 876643) (lf 16913072200) (lf 4362575917)))) (node (node (node (lf 1335429) (lf 4362584112) (lf 7449927727) (lf 16643981408)) (node (lf 954862087049461892) (lf 1044949476249747592) (lf 3326211) (lf 954862087049461892)) (node (lf 26391030841380) (lf 14698602707) (lf 15435874320) (lf 26391030841380)) (node (lf 3691421747) (lf 15504023779) (lf 116560447045686) (lf 3691421747))) (node (node (lf 11074117765) (lf 46734412128261) (lf 2023651) (lf 11074117765)) (node (lf 417827) (lf 1679437) (lf 3326247) (lf 417827)) (node (lf 1433773) (lf 52232641372183) (lf 13423108168) (lf 1433773)) (node (lf 32988905898004) (lf 61029808136231) (lf 876608) (lf 32988905898004))) (node (node (lf 40134925950983) (lf 47834058006599) (lf 2039929) (lf 40134925950983)) (node (lf 99517413531813) (lf 7449747535) (lf 3227975) (lf 99517413531813)) (node (lf 12684992677) (lf 9224371956933029675162) (lf 100066832859176) (lf 12684992677)) (node (lf 135252682399910) (lf 128108608659625) (lf 1925187) (lf 135252682399910))) (node (node (lf 945853788618653843) (lf 127008023109831) (lf 8255168575) (lf 945853788618653843)) (node (lf 88858040197222780681601030) (lf 6510223437) (lf 3309933) (lf 88858040197222780681601030)) (node (lf 12819226791) (lf 53332690001999) (lf 12080144436) (lf 12819226791)) (node (lf 1564735) (lf 2056427) (lf 126458065109076) (lf 1564735)))) (node (node (node (lf 1597575) (lf 581699) (lf 7382859856) (lf 136354743648356)) (node (lf 1252047976952643590) (lf 876623) (lf 3277079) (lf 1252047976952643590)) (node (lf 128104447402121) (lf 50583239802948) (lf 2064400) (lf 128104447402121)) (node (lf 3691405331) (lf 59380406698052) (lf 126456051843126) (lf 3691405331))) (node (node (lf 1105927) (lf 97926681115943859833552900) (lf 2056403) (lf 1105927)) (node (lf 1466531) (lf 6241755205) (lf 3326251) (lf 1466531)) (node (lf 1532067) (lf 51682885550102) (lf 786467) (lf 1532067)) (node (lf 103366241058964) (lf 60480052314150) (lf 13422362691) (lf 103366241058964))) (node (node (lf 13490004103) (lf 56629748359175) (lf 2056315) (lf 13490004103)) (node (lf 125906229502117) (lf 14027448519) (lf 3195211) (lf 125906229502117)) (node (lf 1433647) (lf 6241869909) (lf 109962437656616) (lf 1433647)) (node (lf 12819341499) (lf 136904835899593) (lf 2064579) (lf 12819341499))) (node (node (lf 46732801122323) (lf 8486466157489704943750) (lf 8188051518) (lf 46732801122323)) (node (lf 96218610196615) (lf 5436416017) (lf 3187075) (lf 96218610196615)) (node (lf 3288719401) (lf 6376054863) (lf 117659824472116) (lf 3288719401)) (node (lf 4362592311) (lf 13429720636300764741676) (lf 16913170516) (lf 4362592311)))) (node (node (node (lf 1409359877) (lf 1630403) (lf 1007715) (lf 136354877866086)) (node (lf 6241624077) (lf 1679555) (lf 3195173) (lf 6241624077)) (node (lf 8560081976655523119240) (lf 121510330785941) (lf 12080930868) (lf 8560081976655523119240)) (node (lf 12148170899) (lf 128108474179749) (lf 16912924726) (lf 12148170899))) (node (node (lf 4764917767) (lf 117111478853765) (lf 1728691) (lf 4764917767)) (node (lf 55528357437477) (lf 14832771277) (lf 3211583) (lf 55528357437477)) (node (lf 4094042157) (lf 135254360342726) (lf 15436374118) (lf 4094042157)) (node (lf 34088551858214) (lf 9076870068535266394310) (lf 14362001475) (lf 34088551858214))) (node (node (lf 9887797121270329483268) (lf 98531217785703672605851654) (lf 141304224653501) (lf 9887797121270329483268)) (node (lf 1368103) (lf 16040714439) (lf 3211601) (lf 1368103)) (node (lf 4228243495) (lf 6241820749) (lf 125355600674856) (lf 4228243495)) (node (lf 4362575931) (lf 1117020816129425576) (lf 125357748158536) (lf 4362575931))) (node (node (lf 46732801122309) (lf 44535120437257) (lf 3162371) (lf 46732801122309)) (node (lf 127004935774343) (lf 1728595) (lf 12080021520) (lf 127004935774343)) (node (lf 35737416605713) (lf 53332690051153) (lf 12080472116) (lf 35737416605713)) (node (lf 11732417495893935570990) (lf 1135037413930401964) (lf 14362173526) (lf 11732417495893935570990))))) (node (node (node (node (lf 155655) (lf 35738289143856) (lf 909391) (lf 15435874400)) (node (lf 14295408773) (lf 1044949476249747652) (lf 3260675) (lf 14295408773)) (node (lf 1384489) (lf 14430150867) (lf 14227767312) (lf 1384489)) (node (lf 4362477585) (lf 1859683) (lf 12214362166) (lf 4362477585))) (node (node (lf 4630814725) (lf 55531042054213) (lf 679987) (lf 16913465464)) (node (lf 1335331) (lf 1794243) (lf 3227943) (lf 1335331)) (node (lf 483373) (lf 990909030104334484) (lf 1597475) (lf 483373)) (node (lf 32988906012708) (lf 1892455) (lf 786496) (lf 32988906012708))) (node (node (lf 13356032135) (lf 8412634141899923931268) (lf 16577781975) (lf 13356032135)) (node (lf 88253503491431971867082756) (lf 1695823) (lf 3293509) (lf 88253503491431971867082756)) (node (lf 11879686309) (lf 8255152219) (lf 2064419) (lf 11879686309)) (node (lf 1107989974220161190) (lf 9076870067985174806694) (lf 15302418532) (lf 1107989974220161190))) (node (node (lf 3422740499) (lf 127008023060679) (lf 1139548160517701820) (lf 3422740499)) (node (lf 56627600613383) (lf 6510223439) (lf 3228003) (lf 56627600613383)) (node (lf 4058562945784431820814) (lf 1826911) (lf 16912810024) (lf 4058562945784431820814)) (node (lf 4094074925) (lf 1007723) (lf 117661971955796) (lf 4094074925)))) (node (node (node (lf 1597573) (lf 4362567728) (lf 131407344877774) (lf 2064480)) (node (lf 47832446984211) (lf 1044949476249731208) (lf 3350935) (lf 47832446984211)) (node (lf 22542538801160) (lf 14430134419) (lf 876560) (lf 22542538801160)) (node (lf 3959857203) (lf 1876069) (lf 117659958689846) (lf 3959857203))) (node (node (lf 11074183301) (lf 55531042021381) (lf 2023635) (lf 11074183301)) (node (lf 811043) (lf 5436448837) (lf 3195179) (lf 811043)) (node (lf 1417379) (lf 51682885648454) (lf 14228414548) (lf 1417379)) (node (lf 103366241173668) (lf 60480052543558) (lf 1925184) (lf 103366241173668))) (node (node (lf 40134925950981) (lf 56630151028807) (lf 17181909238) (lf 40134925950981)) (node (lf 99517145063557) (lf 6375989319) (lf 3293511) (lf 99517145063557)) (node (lf 11611185293) (lf 1810525) (lf 11274813480) (lf 11611185293)) (node (lf 1107989974220161190) (lf 136904835915977) (lf 1925315) (lf 1107989974220161190))) (node (node (lf 1220629) (lf 127008023044231) (lf 7449862207) (lf 1220629)) (node (lf 88859811084653856798556166) (lf 53331750395921) (lf 3342701) (lf 88859811084653856798556166)) (node (lf 16040452263) (lf 6510338135) (lf 13087703092) (lf 16040452263)) (node (lf 35738356244535) (lf 1941613) (lf 14227955796) (lf 35738356244535)))) (node (node (node (lf 1335443) (lf 680003) (lf 7382859824) (lf 16913301604)) (node (lf 1212552) (lf 876635) (lf 3293463) (lf 1212552)) (node (lf 128104447385737) (lf 50583239802900) (lf 11274616867) (lf 128104447385737)) (node (lf 92484965266054652776169490) (lf 59380406698020) (lf 12214689846) (lf 92484965266054652776169490))) (node (node (lf 1543577607) (lf 117111747322053) (lf 2056371) (lf 1543577607)) (node (lf 1859747) (lf 7315497029) (lf 3227955) (lf 1859747)) (node (lf 1925307) (lf 1108007568553951430) (lf 1335392) (lf 1925307)) (node (lf 1499191) (lf 135805726957799) (lf 13423370312) (lf 1499191))) (node (node (lf 11342520453) (lf 56630687948871) (lf 1007707) (lf 11342520453)) (node (lf 125906229436549) (lf 14966989007) (lf 3244363) (lf 125906229436549)) (node (lf 3288719399) (lf 53332555767885) (lf 116559507521576) (lf 3288719399)) (node (lf 12819325083) (lf 136904835899561) (lf 116561655005256) (lf 12819325083))) (node (node (lf 3556941829) (lf 1646665) (lf 7382745150) (lf 3556941829)) (node (lf 127005338443943) (lf 6510223377) (lf 3219847) (lf 127005338443943)) (node (lf 4362477615) (lf 12913153249393756520526) (lf 12080382004) (lf 4362477615)) (node (lf 4362592303) (lf 139104127590605) (lf 14362083414) (lf 4362592303)))) (node (node (node (lf 2483101701) (lf 1728707) (lf 1007699) (lf 16913317990)) (node (lf 32987093827596) (lf 1925325) (lf 3227941) (lf 32987093827596)) (node (lf 1044928033423917192) (lf 121510330671253) (lf 12214255651) (lf 1044928033423917192)) (node (lf 12550856883) (lf 1062977070778040516) (lf 1597504) (lf 12550856883))) (node (node (lf 4765048839) (lf 125907571875973) (lf 1126035161941164210) (lf 4765048839)) (node (lf 29139809902597) (lf 15906513101) (lf 3309887) (lf 29139809902597)) (node (lf 7315267629) (lf 135254830145734) (lf 1925155) (lf 7315267629)) (node (lf 34088551858198) (lf 9076870068535266394278) (lf 14362894422) (lf 34088551858198))) (node (node (lf 13892706439) (lf 98531217821735768159698950) (lf 141304224522429) (lf 13892706439)) (node (lf 30239724216359) (lf 16040845519) (lf 3211615) (lf 30239724216359)) (node (lf 3154436111) (lf 139103053766869) (lf 126455112319016) (lf 3154436111)) (node (lf 4094124085) (lf 1049465172316979368) (lf 126457259802696) (lf 4094124085))) (node (node (lf 12147925139) (lf 43985364631620) (lf 3187075) (lf 12147925139)) (node (lf 127005875364007) (lf 5839167571) (lf 12214255632) (lf 127005875364007)) (node (lf 4362477613) (lf 53332622934096) (lf 15772057652) (lf 4362477613)) (node (lf 12819325111) (lf 1957999) (lf 15772336214) (lf 12819325111))))) (node (node (node (node (lf 9518817198302440767492) (lf 4362584124) (lf 909359) (lf 876640)) (node (lf 14295670933) (lf 936859236700815496) (lf 3293443) (lf 14295670933)) (node (lf 26940786663461) (lf 14698586323) (lf 14362001424) (lf 26940786663461)) (node (lf 11879694508) (lf 6913040483) (lf 13087719478) (lf 11879694508))) (node (node (lf 11074084997) (lf 46734143692805) (lf 67076786634802) (lf 11074084997)) (node (lf 303139) (lf 1925339) (lf 3260711) (lf 303139)) (node (lf 876603) (lf 120960574849172) (lf 1335363) (lf 876603)) (node (lf 32988906012692) (lf 61029808365639) (lf 15301640256) (lf 32988906012692))) (node (node (lf 891803995215036551) (lf 8412670172895966150788) (lf 16577781943) (lf 891803995215036551)) (node (lf 88255274378863047984037892) (lf 5436465223) (lf 3342661) (lf 88255274378863047984037892)) (node (lf 12685025453) (lf 6376087635) (lf 2064547) (lf 12685025453)) (node (lf 135252682399922) (lf 136904835916005) (lf 15435874371) (lf 135252682399922))) (node (node (lf 5570224147) (lf 118210990497927) (lf 1153060608667254972) (lf 5570224147)) (node (lf 56628540203047) (lf 53331750395977) (lf 3309923) (lf 56628540203047)) (node (lf 11879702695) (lf 53332690034775) (lf 100067638165556) (lf 11879702695)) (node (lf 139100906021045) (lf 1941739) (lf 14227865684) (lf 139100906021045)))) (node (node (node (lf 1204359) (lf 1597507) (lf 131407344681134) (lf 126459138850916)) (node (lf 47832446984199) (lf 647245) (lf 3178765) (lf 47832446984199)) (node (lf 26391030841352) (lf 1744981) (lf 1925136) (lf 26391030841352)) (node (lf 3557187603) (lf 59930162520101) (lf 12214599734) (lf 3557187603))) (node (node (lf 13221666949) (lf 97926090784102505085681668) (lf 2023603) (lf 13221666949)) (node (lf 1351843) (lf 6241787981) (lf 3244331) (lf 1351843)) (node (lf 1433763) (lf 51682885648406) (lf 14362001443) (lf 1433763)) (node (lf 103366241173652) (lf 60480052543526) (lf 16643981376) (lf 103366241173652))) (node (node (lf 40134926016521) (lf 56630687899719) (lf 16712122600) (lf 40134926016521)) (node (lf 125906229469349) (lf 7449731143) (lf 3342663) (lf 125906229469349)) (node (lf 15906218149) (lf 53332555817045) (lf 11274838056) (lf 15906218149)) (node (lf 4228358203) (lf 136904835915945) (lf 16644595832) (lf 4228358203))) (node (node (lf 3556941843) (lf 7896134315035445444742) (lf 8188182622) (lf 3556941843)) (node (lf 88859811120685952352403462) (lf 6510223433) (lf 3285391) (lf 88859811120685952352403462)) (node (lf 1450033) (lf 6510338127) (lf 109963242962996) (lf 1450033)) (node (lf 4362592315) (lf 7315693613) (lf 15772319828) (lf 4362592315)))) (node (node (node (lf 1597587) (lf 811075) (lf 7382630448) (lf 15435915366)) (node (lf 119859250946194) (lf 12175328519692063703106) (lf 3326231) (lf 119859250946194)) (node (lf 792726454291169416) (lf 46734747664404) (lf 11275624488) (lf 792726454291169416)) (node (lf 12282405043) (lf 55531914428452) (lf 15772074038) (lf 12282405043))) (node (node (lf 4764803079) (lf 125907840344261) (lf 1859795) (lf 4764803079)) (node (lf 1351717) (lf 7315628109) (lf 3277107) (lf 1351717)) (node (lf 1053944579064430754) (lf 122060220809414) (lf 15302156388) (lf 1053944579064430754)) (node (lf 30239992635415) (lf 131407277777095) (lf 14227767363) (lf 30239992635415))) (node (node (lf 13490004101) (lf 56630687883271) (lf 1007675) (lf 13490004101)) (node (lf 6641602578041397330052) (lf 16040730831) (lf 3293515) (lf 6641602578041397330052)) (node (lf 4228259887) (lf 6510321749) (lf 117659019165736) (lf 4228259887)) (node (lf 1548349) (lf 128108474212521) (lf 117661166649416) (lf 1548349))) (node (node (lf 5704425477) (lf 44535120453701) (lf 2105596) (lf 5704425477)) (node (lf 100616656707719) (lf 101553310987325458780586000) (lf 1335312) (lf 100616656707719)) (node (lf 35737416605737) (lf 14967070935) (lf 125356405981236) (lf 35737416605737)) (node (lf 4228341815) (lf 139104127590573) (lf 125358687682646) (lf 4228341815)))) (node (node (node (lf 4630585349) (lf 1859779) (lf 1007667) (lf 16644923512)) (node (lf 1564827) (lf 1695939) (lf 3309861) (lf 1564827)) (node (lf 1044931881915957384) (lf 120960574963908) (lf 12215148598) (lf 1044931881915957384)) (node (lf 12282388627) (lf 1062977070778040484) (lf 13422362688) (lf 12282388627))) (node (node (lf 11208302727) (lf 125908377247941) (lf 16712130791) (lf 11208302727)) (node (lf 55528894308389) (lf 14832738501) (lf 3350935) (lf 55528894308389)) (node (lf 4094009381) (lf 1108007568553951430) (lf 1335403) (lf 4094009381)) (node (lf 30239925518358) (lf 8781695141208057757862) (lf 786499) (lf 30239925518358))) (node (node (lf 360314359609655304) (lf 118211393167559) (lf 1153060609606910172) (lf 360314359609655304)) (node (lf 56628003282983) (lf 16040714383) (lf 3318163) (lf 56628003282983)) (node (lf 7449468967) (lf 139103053717709) (lf 11275165736) (lf 7449468967)) (node (lf 35738221977645) (lf 893035) (lf 13422649416) (lf 35738221977645))) (node (node (lf 14295408787) (lf 40136872591368) (lf 3195139) (lf 14295408787)) (node (lf 127005875298439) (lf 6107603027) (lf 524304) (lf 127005875298439)) (node (lf 35737416572945) (lf 6510329948) (lf 136351522422836) (lf 35737416572945)) (node (lf 12819292335) (lf 909415) (lf 136353804124246) (lf 12819292335))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xcb2313c24f0659 0x72a314c25506d6 0x71a0e1c1c3085e 0xbf419741cb832e) (w 0x18b620e84728c57 0x4a40fc80dd0375 0x120c24c84af018e 0x1c23d848108fa)) (q (w 0x10bc21c83bc8c5f 0x18ce1ff84708c63 0x6f231ac41f0379 0xbf418a46378316) (w 0xcdc216833c8c73 0x22411d8322866f 0x129e27784a6867b 0xcb231dc0870641))) (q (q (w 0x13d4269463d85fa 0x190621083968c7f 0xf02321c3d70739 0x99419d464584ca) (w 0x192600d81a88c8f 0xc7a325c41d08dd 0xbf418b464d846a 0x194613383368c9f)) (q (w 0x242329c1f308e5 0x10bc0d746558922 0x196624880928caf 0x6c32dc18b0351) (w 0x5740dd401d803a 0x7cc105415d82c2 0x197620f846e82c3 0xf6432fc443089d)))) (q (q (q (w 0x122624484948cc3 0x135a24ac3ff082d 0x4a414b84b109be 0x1996220844c8cc7) (w 0x6ba333c4430899 0x113a334c0810336 0x99c00c466b87b2 0x19be1b683808cdb)) (q (w 0x12ce094848d0965 0x70a338c3050641 0x108c1cb467381ee 0x19de1ff84748ceb) (w 0xae614482b90515 0x4da24bc48d092d 0x173c00c4679828a 0x67c00c45cf8a86))) (q (q (w 0x19f607881c28cf7 0xcea336c21b0cd9 0x2c408e467f8876 0xfb42334681815e) (w 0x1a1622a84728d07 0x1a1e216843b0391 0xc5a344c41f08e5 0x12c4094468b884a)) (q (w 0x9a433d81c88963 0x11d233dc0f9088e 0x11240e4468d87fa 0x2c4059851f0d1f) (w 0x1a4e05f81aa8d23 0x69a34ac1f3040d 0x7842d146978316 0x1a6e0f981ba8d33))))) (q (q (q (q (w 0x2fc0d2469d8316 0x1a8603680948d3f 0xcb2351c2390741 0x10940d346a586da) (w 0xee421f844e8d4f 0x1aa6110827c8773 0xdb434d841f0ca5 0x1ab60f0820c8d57)) (q (w 0x1c25784f10901 0x79c0f481368d5f 0x1ac60c581a483cf 0x6c2359c4f109a9) (w 0xd5c1c146b5832e 0x1ae61fa839c8d6f 0xe5a35dc18b0375 0x123424546bd817e))) (q (q (w 0xc4c21083928917 0x7f40a58136891b 0x65c0e581b1035e 0x1b061b6837e8d7f) (w 0x4da361c0bf0215 0x116421e46c5833a 0x1b2603c83148d8f 0x2fc1cc46cb86ae)) (q (w 0x169c112859e8d9b 0x1b4617a83808d9f 0x1a369c2250625 0xc52240c4830902) (w 0x15da241c1a9084a 0x162236ac56f044a 0x71a36bc591044a 0x1b1605880fd0d8a)))) (q (q (q (w 0xa0236cc1970359 0x89c2ed46db85de 0x1abc09446dd845a 0x1b7e177827c8d5f) (w 0xa5a257c4af0251 0xbbc1c144d589aa 0x1b8e112827c8dc3 0x1b0a372c3570631)) (q (w 0x52c0d746e78302 0x1ba61fb839e8297 0xdfa349c1e10d25 0xd5418946eb86ae) (w 0x11f423d80068ddb 0x11f61ab863888f7 0x1ab2377c3570629 0x9041d046f18302))) (q (q (w 0x1bd61b283388de7 0x1b0237bc36d0aad 0x1e423e46f986ae 0x1bee182833888fb) (w 0x137614b863f09b9 0x83231fc1850411 0xc1419146fd82fe 0x1c0621183948dff)) (q (w 0x5140d647038352 0x5160a48461086a 0xf020a4c3ff08dd 0x1c1621f83c70716) (w 0x1124383c30d0675 0x1c2e11083a28e13 0x103a386c0450391 0x10841d8470f85b6)))))) (q (q (q (q (q (w 0x1c4e1e6844e8e23 0x105238ac3ff0759 0x106c1d6471787fe 0x1c6e12483c48e33) (w 0x113a38ec34d064d 0x1c8621f871f878e 0xcc207ec0fd0389 0xffc2f541c58e22)) (q (w 0x1c8e1ff83ae8e23 0x19e2392c24f0661 0x1041e0467982d2 0x1ca604383228e4f) (w 0xf12395c4390359 0xc14394472d888a 0x122e24580068e5f 0x6c2398c0ff0391))) (q (q (w 0x5ac0e440d581aa 0xeba399c1970396 0x9a41454735870e 0x52e0a581b08e6f) (w 0x1ce606d81eb0385 0xe1c1d8473b88ea 0xfb422984648e7b 0x1afe39986be8e7f)) (q (w 0x6c4191823901b1 0x1d0e0da86908e83 0x8c414b86b30985 0x10361f4840c8d67) (w 0x9c2139c21b04e5 0x86c13742718436 0x91e10c824684df 0x912121c2190485)))) (q (q (q (w 0x2c408142458432 0x40605881008207 0xfe2207c3e9081d 0xf9c1fd43f987ce) (w 0x36605780d887f7 0x72a06bc0af01ad 0x110422747458886 0x19e605786788e8f)) (q (w 0xfca1f4c3e90e1d 0x2a407543f387be 0x3be05480ee81d7 0x652076c0a901d9) (w 0x84411941958156 0x8c610882308467 0x97212cc21304b1 0x84c12d425d8426))) (q (q (w 0x31605380c484b7 0xe22117c211045d 0x29c063438987c6 0x32605380c8818f) (w 0x1c4a387c443038d 0x7a40a24713887e 0x1b1622386c4828b 0x18ba33dc21b0cf5)) (q (w 0x121c003462f814e 0x11fe23f8006890f 0x4a2003c485000d 0x12d40ca4129895a) (w 0x12b625b8194890b 0xa5a0cac4b90329 0x134c14b44b589a2 0x12e626b8296896f))))) (q (q (q (q (w 0xe2214bc4d9052d 0x13a41c444d189ca 0x135e271838889a7 0xe2226cc4e70711) (w 0x13cc25a438989c2 0xe262798388896b 0x11fa24dc4f50935 0x13d4094447f89ea)) (q (w 0x12de27a84b68253 0x127226bc4f509ad 0x13c4252449d89e2 0x130e27884c2894b) (w 0x1212265c4f10995 0x13c4268448589e2 0x1e277800689a3 0x1332262c4df0989))) (q (q (w 0x137c24344cd89be 0x12e626f84b8890f 0x12aa250c4bf0941 0x173400c44ab897e) (w 0xa7e14f8018897f 0x6210ec21d0031 0x149400c42198432 0x83e107801889bf)) (q (w 0x6210dc21b0031 0xa6c00c421f843e 0xa9615280188537 0x62270c5510031) (w 0x16d400c44e38b8a 0x139e2dc801889cb 0x62274c59d0031 0x16f400c44ef8ba6)))) (q (q (q (w 0x13ce2c3801889e3 0x6227ac5c90031 0x15b400c45258b82 0x6628080188aa3) (w 0xaa200bc0170551 0x3415445018a52 0x4e00982a8801b 0x12fa154c5410a01)) (q (w 0x29426f44bf8a82 0x83e293820e89bf 0x134a10fc0b5043d 0x2b426c44d3815a) (w 0xe26056838889b3 0x134226bc0ad09ad 0x145c27044d1815a 0x138e29b84e289c3))) (q (q (w 0x139a272c52b09c9 0x148c27444e78a5a 0x13be2a384ee89d3 0x13ca278c53109e1) (w 0x14ec27a44f38a3e 0x140629a852489eb 0x6228bc51b0aa1 0x1b140e1401989ee)) (q (w 0x147e05f870289ef 0x149605f86750349 0x2f40c7818d0d5d 0x362294c1ab034e) (w 0x15060d8814b004e 0x3400980170b9d 0x1c040d245518c3e 0x3e422383c08adb))))))) (q (q (q (q (q (q (w 0xffc39d87348b0f 0xfe40a884628b3b 0x16e603c83168b6b 0x16f603f808509c1) (w 0xf7c09e82b50cc5 0x15e21cac395072e 0x15e22e0c56f049e 0x61410545c587fe)) (q (w 0x173606681b08b93 0x16d422f45d3832e 0xc922dac31f0582 0xff423843258442) (w 0x187e2188453078a 0xa0a33ac02d0359 0x1a2c0d346c585de 0x37c07286ae8d17))) (q (q (w 0x2dc06d810a8e03 0xffc07183ae8e07 0xda43424749870e 0x1d36219833a8e97) (w 0x1cd23a7c41108e9 0x604106475181c6 0xf7c1f084148ea7 0x2a4053810a8eab)) (q (w 0x12e427583f28eaf 0x1d660c981bc89d7 0xd3c3adc36906fd 0xe44077810a8ebb) (w 0x1d6e1a8875a8ebf 0x11ca3b0c0310489 0x1d8e19c845306ca 0xe1c3b2c0e30761)))) (q (q (q (w 0x19361af864c8ecf 0x15423b4c0890641 0x1c523b5c37906ee 0x5c2744715870e) (w 0x11ba3b6c00d0026 0x6ea39fc4130e7e 0xbac1c1476f883e 0x644213477186ae)) (q (w 0x1dd61bc83368ee7 0x1dde0ab815908e1 0x1de610a82110625 0x1dee0ab815908e9) (w 0x55c0aa876f0eed 0x111413283348edf 0x8bc24584c68efb 0x6ba117c2110046))) (q (q (w 0x108c1d844c7832e 0x55c0aa81c08eff 0x2a4053810c8f03 0x1e1601d83b08f07) (w 0x1e1e16682d10759 0x11ba3c2c0390f09 0x11ca3c4c3e507c2 0x8ba3c5c1ef08ae)) (q (w 0x9941dd478d8622 0x1e461c387848f1f 0xdbc1c082cb08dd 0x1e5601882188f27) (w 0x138a3cbc0210219 0x1e6600680170026 0x1e523cdc3050c8d 0xd9419b4795815e))))) (q (q (q (q (w 0x1db62d6876c8f3b 0x1e7e15682b10919 0xe4a3d0c2490f39 0x11c23d1c3df07c6) (w 0xafc1b147a588ae 0x5c10d47a78646 0x5c40bb84b08f53 0x3400984f08f57)) (q (w 0xce23d6c5fd002e 0x52c3a047af8892 0xcf619e819b0102 0xcda3a0c1fd026d) (w 0x92419b47b18ed6 0xc8c15f82448f67 0xa841b147b58642 0x1ede00682448543))) (q (q (w 0x1ee61b783690971 0x1eee1b7836909a9 0x1db205dc0bb072d 0x6b23dec37706f2) (w 0xf023dfc0b3015e 0x1ea23e0c33f086e 0xcda3d4c25f04ce 0xde419a47c384ca)) (q (w 0x1b1c15447c584be 0x1b1e10f821b0166 0x1f1e14580290509 0x6ba3e4c2470509) (w 0xc3410e46758cea 0x3f60ff80fc8f97 0xb8c13e82cd0701 0x1f3e3bc85b68f9b)))) (q (q (q (w 0x9623c3c7870701 0x39c0dd47d1807a 0x6fa3e9c1f101cf 0xb1c1d647d581d2) (w 0x3aa3c3c7870596 0xb6c13847d784a6 0x124c04843b7876e 0xbc41c047d9800e)) (q (w 0x1f7604780ec8fb7 0x1c9a398c4470e61 0xfc04a4727807e 0xbbc1c047df8392) (w 0x1f8e343833a8fc3 0x113a3f2c0530439 0xbd41c147e787a6 0xce416c82708fd3))) (q (q (w 0xc343f6c33b0fd7 0xc41cd80d88fdf 0x11ec26082308fe3 0x1fce167825a88f7) (w 0x1fd61dd83b90779 0xcea3fbc38b073d 0xe2c3fa47f9860a 0x11ba3fac43f078e)) (q (w 0xc1418f47fb880a 0x1ffe0a587f08ffb 0x28a1cbc225072d 0x8e418f4097812e) (w 0x200611283188147 0xd1e1a183470629 0xc82401c1f30379 0x1e52402c31f005e)))))) (q (q (q (q (q (w 0x1e560d981af0336 0x1b7a327c0790c9d 0x1f3a403c2110426 0x1a523e7c5b706ae) (w 0x33c0d9480983c2 0x85410986a49017 0x5c006820e901b 0x204603c81a6901f)) (q (w 0x35a409c4450675 0x16404a4815829e 0x191e2228646902f 0x1d9610b82130ec9) (w 0x1f2240cc2390645 0x114c21347c98f8e 0xcea229c217042a 0x19c240dc33905b2))) (q (q (w 0xafc191481d86be 0x1e9c190481f8642 0x171c3b2854e8f4f 0x20860bf820a8ecb) (w 0x1b4a411c18b084d 0x110437d482586ae 0x20a621f844c904f 0x1aaa415c0790c71)) (q (w 0x7840d346ab81c6 0x20be182864c905b 0xa223bcc3570ef1 0x78434b483184d2) (w 0x20d611c83269067 0xc340354837810e 0x203a035c07d0336 0x1d922e5c5cb0026)))) (q (q (q (w 0x20623b2c3c907ae 0x7cc102480f8612 0x200e0c588029073 0x20ee0c282f3082d) (w 0x83a1fdc15107f5 0xf3c227420f80fe 0x20fe0c08416907b 0x1d1a420c30d0c8d)) (q (w 0x214107484387b2 0x150602c8540841f 0x1c542e384450f89 0x16fc40385b30426) (w 0x14c3b282888b8f 0x2064042807f053e 0x97c2e385c30472 0x161429388070b66))) (q (q (w 0xd742e583050b7e 0x20342df45c786be 0x171e2e385bb0ecb 0xcdc02982d5050d) (w 0x171e2e385d08f8b 0xd342e383130b6d 0xe4a2e3c211042a 0xe4e1f682170422)) (q (w 0x1b436586710b6d 0x16fc10a81d70d2e 0x16142e387650b76 0x62c22985c708ca) (w 0xe4e1c985850ba2 0x19c2229c7790b7d 0x15ac3e78585810e 0x171c2df85c30726))))) (q (q (q (q (w 0x16da1c9c7650b76 0x8e43fe445388a6 0x201c2d984530b87 0x1d942dd83930b7e) (w 0xddc19c43938b8e 0x7ac0e644538616 0x1d9618583388b8f 0xe723bcc19f0391)) (q (w 0x201e21b83a1102a 0xec2407c07f101d 0x1bfc2dd481581b6 0x2840e14845901a) (w 0xcec422820f008a 0xe4c22483050672 0x16fc3e7880d0b76 0x211607c81c8841f))) (q (q (w 0x252423c0870361 0x1f8a014c029005e 0xfe224803f0082 0x16ca3f1c4490df5) (w 0x172c11a838105de 0xce41bb836506f2 0x1a942dd8449060a 0x83c1c982150426)) (q (w 0x6c2107c7cf0b7e 0x16fa10ac0cf00fa 0x150404a420f841e 0x5360a680d6846b) (w 0x139a2a0c0cf0d69 0x17bc009800d002e 0x1f404184e68b67 0xce413687ca8b97)))) (q (q (q (w 0x6b23e5c445066e 0xcc23e7c0cf0332 0xc74123484985fa 0xd0c14b4247805e) (w 0x11143cd431d856e 0x7dc0fc86628f37 0xec40af80ea9097 0xe2c2c3484d875a)) (q (w 0x5440e98136909f 0x1f620a8c46308be 0x6ac0c5818f004a 0x213a0e9c311034e) (w 0xf419847d98796 0x96a427c08f037e 0x20c06a4851858e 0x214e1ff873481ab))) (q (q (w 0x14e242ac147022d 0x11243fc45398e46 0x173604485cc8e47 0x1d5a422c4471089) (w 0x14e23abc5210302 0x174a056c0ad0152 0x111c05645398106 0x1f426f80f70392)) (q (w 0x1d5c28a8539032e 0x3f622380fc8a73 0x14e40d781e7015a 0x15140cb853d014a) (w 0x2b60ff81c2814b 0x1a6a29cc64b065d 0x6c229ec0ab0152 0xc1440c45458876)))))))) (q (q (q (q (q (q (q (w 0x192e1c5878e8ba7 0x29428e853d0a41 0x14f62258478814b 0x211a121c2c10485) (w 0xe0a3abc44f085e 0xc2419e478f85e2 0xef416d826e867b 0x215e0f081a484df)) (q (w 0x6a2341c1d70d05 0x29428c80a70156 0x216e1b6837c90b3 0x21640d280990d81) (w 0x146405380ab0a66 0x10743524533814a 0xe02360c793058e 0x3e4138485d85c2))) (q (q (w 0x12435042d985b2 0x145628a87830352 0x67c19c82d90391 0x15426f830d0e12) (w 0x112404a803f00b2 0x2ac054869b0a3a 0x1b429085330a5e 0x1464055851510b2)) (q (w 0x1362052c0a7014a 0x85c26840a7842e 0x2ae10b84d28153 0x135a16cc2170711) (w 0xafc1234217842e 0xc3604385ca848f 0xcf218ec3df0639 0xf7c275433d802a)))) (q (q (q (w 0x1346214861e8713 0xf0a150c2990541 0x8521dfc3bf0856 0xabc3cf42158336) (w 0x10ae1b686268787 0xa5a269c0bf0cb5 0x1af21a7c34f06aa 0x1e1435744d7870e)) (q (w 0x6940ab81cf00c2 0x1aec0df810b0352 0x136605280e30316 0x1364085813b0349) (w 0x62c32480e30316 0x1d441f081b50726 0x13661c380e3021a 0x211a23dc0a508f5))) (q (q (w 0x10b421787290ffe 0x91226fc087089a 0xeb2122c0310736 0x18443cc439b849e) (w 0x3c004808a89d7 0x2340c981be8a2b 0x147609c80c88a33 0x14860aa815f082d)) (q (w 0xe22297c41d0ff5 0x14ce2098417027a 0x24a226c4770899 0x24e0de81bb0072) (w 0xcda2e5c045066d 0xdc423746118082 0x18d4238461f88aa 0x1a86267825a8c93))))) (q (q (q (q (w 0x2941b883730cc5 0xe04157837e8d5f 0x14a605285288d7b 0xe52380c0a50e01) (w 0x2940034395814a 0x11fe052847e800f 0x1202245c0a50915 0x2942434481814a)) (q (w 0x12c605284b0890f 0x12ba259c0a50965 0x29409444af814a 0x198e05286628253) (w 0x1e32384c0a50f55 0x2941174783814a 0x1e36052884a845f 0x3b2052c0a503a5))) (q (q (w 0x192a0e9c4870952 0xf3c32f464b8792 0x178c17885128f33 0x31c243849e85e3) (w 0x12bc25280ea8f3f 0x1fee1b984748f57 0x14023ffc2ef082d 0x182400b800d0026)) (q (w 0x216624582969097 0x217e0df8423075d 0xcda430c0bf0351 0x1e7a431c7cb04e2) (w 0x1e7e0d281a70042 0x89418b81a30731 0xdcc125832c8347 0x195623f86548733)))) (q (q (q (w 0x2042061c0c30349 0x88c42c481183c2 0x8ec042832690cb 0x62c07181ba90cf) (w 0x21ae1ff87fe90d3 0xeca436c4410fcd 0x1fc25f47b38f66 0x197632e81a690df)) (q (w 0x1a82438c2f5082d 0x11ac21346a18916 0xcbe046832e90e7 0x12fe03e8083097d) (w 0x3e0078043012d 0x252021c36108c9 0x1a410d436180fe 0xd6c26a4069805e))) (q (q (w 0x1b8a43ac48106a6 0x1a240dd48778492 0x21ee0f0820490f3 0x21ba43ec6870671) (w 0xcac0e0486f810a 0x2206316862690ff 0x1dfe071877f0d35 0x1962441c48b099d)) (q (w 0x23c0e2465988fe 0x127425741c584ae 0x221e21781ac910b 0x21ea43ec44910f9) (w 0x21fc43c487b83d6 0x21fe07181f30efe 0x6ba444c04504e1 0xdb43f0488b810e)))))) (q (q (q (q (q (w 0x223e1278714911b 0x215a448c2490e29 0x88438e4857817e 0x224e11283168e3b) (w 0x22561b7840908dd 0xb9c14182b30705 0x22660f787a4912f 0x14be163852f0659)) (q (w 0x226e1648405082d 0x104a44ec17d0409 0x128a09ec417027a 0x7ac103489f8252) (w 0x227e44f80ec9143 0x228e0fa81ef0961 0x22961ff87190c65 0x14a23c8c7911091))) (q (q (w 0xa5a424c1ab0172 0x36c1d948a7859e 0x1b4428748a98386 0x18241b6850f8c12) (w 0x22b620d83ae9157 0x22c61ff88af8292 0x692459c0850129 0x41e10286bb020e)) (q (w 0x22d604980070925 0xdf245bc1f310d1 0x172c25f48b985de 0x143c1b288ab0bfa) (w 0x7ac10381d7035e 0x11240cb81cb0392 0x190225fc8ab0bfa 0xfac0214641844a)))) (q (q (q (w 0xc3c1f382a7053a 0x75c10340438c46 0x165c02181f3053b 0x10e2d6857d097e) (w 0xf9e40884250d95 0x10e30485ad0086 0x1f8c2cb877f0b59 0x92445585fd06ca)) (q (w 0xce4222850f0c32 0x10c2f78305066e 0xd9445585fd0ac2 0x205c13843eb8a1e) (w 0x3a151c2a310de 0xce422282a30402 0x17bc18287e3066e 0x4d409883eb0086))) (q (q (w 0xd9445585fd054e 0x1ec240400f8a1e 0x4c616784168087 0x96c01b803d021d) (w 0xa8e1a984b6826b 0xa9e10681e31145 0x10541e183ef0d5d 0x7bc0fa846d082e)) (q (w 0x101c3af43eb8eaa 0x19422a861f084e 0x133c23f84b70956 0xec10881350992) (w 0x12fc2978130897f 0x82a098c32d0eaa 0x12b421344bf8302 0x1e42093c3e5024e))))) (q (q (q (q (w 0xa9c105425784ae 0x12b61e18382854f 0x1d4428c83e110b1 0x7440ca450f81c6) (w 0x4440aa80ee83a3 0xf4086452f821a 0x32409281948ac3 0x43c09180ee8afb)) (q (w 0x326297851d0192 0x11c22cbc181021d 0x16b608684570756 0x3222f7c1f308e1) (w 0x11fc24384a3093e 0x43428e810e8bfb 0x1e2c38482a68a3b 0x18261d58474854f))) (q (q (w 0x198a30cc3ab0a5d 0x12ac30c462384aa 0x43410982970a66 0x1cfe167873e8c33) (w 0x11cc23a8345114d 0xa9a3afc4871146 0x4c23c8c20f0972 0x9543fd81f30302)) (q (w 0xacc2d28791059e 0x8b431582fd065a 0xc5c18a8353044a 0x14c277413185fa) (w 0x49c28786a08f23 0xf8c2138065000e 0x4c41f28293052a 0xacc107822d044a)))) (q (q (q (w 0xcb401d8315062e 0x109a003c62b05fa 0xd1430f825b074e 0x131415341278522) (w 0x322098c2b30462 0x1284255848b011a 0x92c13c824f052e 0x126425580c88523)) (q (w 0x93c21382d90156 0x1954098806504f2 0xcb401d820f0ca6 0xd1414881308527) (w 0xec159820f0526 0xbf431585a5065a 0x111c30485a88263 0x65c0e181c903d6))) (q (q (w 0x1a341df429181b6 0x38c2d483c90527 0x167c14885830372 0xcb412485690b4e) (w 0x188a148c0db05fa 0x12bc24280ef024e 0x11d2077c1290946 0x3bc0f9887f0fe6)) (q (w 0x1e2c0bb8709099a 0x44408681550522 0xc113801f004a 0xec159820f0262) (w 0x3be31582fd065a 0x49e113824b10b1 0xbf418a80ef062d 0x60c17b4007800e))))))) (q (q (q (q (q (q (w 0x104a077c1110c32 0x1d52098c17907e6 0x1e2400342958302 0xa9e245875e800f) (w 0xbf418a8357000d 0x22c439c8676800f 0xbde03b887485b3 0x83c17b82c70e7d)) (q (w 0xec0038061069a 0xd1631582fd065a 0x7dc20d80bb095d 0x120416787fb08de) (w 0x79c03b82f702a6 0x184188820f068a 0xbf4196803b000e 0x3c29187890c56))) (q (q (w 0x6e43a782828177 0x8408681110522 0xa4631583110036 0xb1c1678131082d) (w 0x122c1ad82f709da 0xec030820f0522 0x1e2431582fd065a 0x1e5a05dc0070176)) (q (w 0x8408841318036 0xb3c17b42918036 0x18410781f308ea 0x18ac17e832d0076) (w 0x9542d442c78f12 0x160c35f82f7088e 0x148c2d5806d041e 0x1c03080bb001e)))) (q (q (q (w 0x18ac17e832d0076 0x122404840bb8b62 0xec03082910e12 0x1e243c582c70caa) (w 0x1c030820f0176 0x18ac17e832d0076 0xf941f184268177 0x2ee0d080ba858f)) (q (w 0xd16196803b0ca9 0x1c24105435b841e 0xe9e3c4878b03e6 0x16921f1c223052d) (w 0x184243835b074e 0x83c05d83130046 0x18ac17e832d0076 0xd1205dc1a1000e))) (q (q (w 0xd16107862b05fa 0x147409381b90d09 0x121c24f82250446 0x18ac17e832d0076) (w 0x2e40ef81aa86b7 0x4441018688874f 0x7c01281a90356 0xc5c1d382b3054e)) (q (w 0x2ee05d85748407 0x11cc1678455052d 0x187c35942a788ea 0x1216127825507fe) (w 0xfdc27b81ff0e81 0x12142d4838b0746 0x88429185830b4e 0x2dc05f8811001e))))) (q (q (q (q (w 0x83c1a2818f0352 0xc5c1598789065a 0x1a12242c2fd062a 0x11ec317812703ee) (w 0x23432d80bf0172 0x18ac196803b0316 0xbf418a83170566 0x1e2410784850913)) (q (w 0x12940a4852e890b 0x63409d8155095e 0x6ac088810d083e 0x2f400f865b0352) (w 0xcb401d8317090a 0x1e43c4862b05fa 0x8942fe44858176 0x9e41ad44998046))) (q (q (w 0x12221adc2fd065a 0x11d2244c65b017a 0x20442d8450f880e 0xd1605e8345031e) (w 0x6a40c782030b61 0xec1078789068a 0xbf418a862b065a 0x1ec03986548407)) (q (w 0xcb4101820f0076 0x1222101c62b05fa 0x2ec310820300f2 0x195205dc20f090a) (w 0xec030820f00ee 0x80e31582fd065a 0xab423d874910a1 0x133c189837d06b6)))) (q (q (q (w 0x1e24107848b06ae 0x18417e832d0076 0x12ca1a2c2030c56 0x11cc153845702f2) (w 0xc4c3bd81b906aa 0x8c0108291021a 0x1c10183450036 0xbf4196862b041e)) (q (w 0x11ca003c0bb0f12 0x1a1a2c457039e 0x1e05d82fd0d96 0x12ba05dc0a7084d) (w 0xfca1adc17902e6 0x9e424c4473856e 0xf8c1894485849e 0x12260c6870887c7))) (q (q (w 0x49e1118251024d 0x43224cc0370ac1 0x12641988039006a 0x204424482048933) (w 0xacc25c88a303c2 0xc5418b8347074e 0xe9e0c0889b052a 0x1acc15682b50831)) (q (w 0xe8c015814c8913 0xbf403c83a68057 0xa020a6c007041e 0xdb42d243a38096) (w 0x2e40f281aa874f 0x1c0a683a68ac3 0x17f60488330829b 0x1826128804b04fd)))))) (q (q (q (q (q (w 0x32230cc0e30765 0x9e6198872504f2 0x188e118848b00ca 0x12e425485ad0a5d) (w 0x12dc24885fd041e 0x7c0ca81d1041e 0x13043118003004a 0x12d414b849f0952)) (q (w 0xacc1a3820f0972 0x65617e8315062e 0x9400f84a70a5d 0x19404886550926) (w 0xb341688331075a 0xc5c211820f032a 0x127c2be406585fa 0xb3416483a2832b))) (q (q (w 0x65426284b90462 0x19400280010932 0xc5418b83470566 0x534003820f05fa) (w 0xc541ab8606800b 0x1e92002c00505fa 0x5dc38483ab1146 0x14bc088810d0662)) (q (w 0xc012801f0122 0xffc05d40658952 0x50408840bb88d2 0x20fc20a827b0712) (w 0xb1c25c81810176 0x12dc24880650d66 0xb1c10783730972 0xacc0038347000a)))) (q (q (q (w 0x19617e8315062e 0x147411884c5093d 0xcc401a80390502 0xd600082cd0592) (w 0x12c28e80390661 0x12e4359849f04a2 0x27201ac001006a 0x7ec09281cf00b6)) (q (w 0x37c031841b08e2 0x32428e8331075a 0x14cc13d827705e6 0x127c24586b30176) (w 0x123c25c84bd0952 0xacc01a8297096a 0xd1c18a820f058e 0xcc202dc2fd062e))) (q (q (w 0x89c00f809101de 0x124402d8003004a 0xacc01a84b709b6 0xd1c18a820f058e) (w 0xd403282fd062e 0xc5c1a383150566 0x1c0a68005058e 0x1c1b982fd041e)) (q (w 0x832001c00706da 0x12a413c40058132 0xcc202dc061093e 0x83c17e8655090a) (w 0xd425c805b0046 0x83c17e80230446 0x16e148820f0912 0x60402d80050625))))) (q (q (q (q (w 0x16e218839c800b 0x1824031c07105ed 0xbf414a800480cb 0x1c2d2837306e2) (w 0x1c1b68003029a 0x1604687588007 0xcc2048c19310e6 0x7c086825b036e)) (q (w 0x109c2458025044e 0xdcc17e80a70122 0x9400f810c8133 0x44204ec5190916) (w 0x1abc012801f02f2 0x26404884570916 0x27406e80e3014e 0x12e425b82970992))) (q (q (w 0xdcc10782fd006a 0xc5c15983470c0e 0x1a8200fc2fd062a 0xa0a01ac023024e) (w 0xdc28e40998036 0xcc2077c0e10193 0x11fc04780e10192 0xfdc06b40c98936)) (q (w 0x4960f984be81af 0x13da09bc00f026d 0x3c35f4195801e 0x73e0078678836f) (w 0x320e8c00f03cd 0x3c009400d801e 0x5e00780168027 0x1ea20f3c00f0f6d)))) (q (q (q (w 0x3c0a84231801e 0x64424e835a801f 0x132442780ef026a 0x32401a812701df) (w 0x105201ac02305fa 0x12bc1ad84b907e2 0x11b40fb80a70152 0x1464002809101ba)) (q (w 0x83c17e8607006a 0xd600f837306e2 0x184047860705ed 0x53400f820f0662) (w 0xc189800706e6 0x115c3b9409185fa 0x132426684b1042e 0xa4412d878102f2))) (q (q (w 0x3bc35040018002 0x192000c0010192 0xdcc1078001041e 0x24419582fd0626) (w 0x534001801f0c0e 0x53400f8071000e 0xd6a000c0070006 0x104c20c80bb0322)) (q (w 0x181c14b82ad056a 0x121c240848b00cb 0x23c107802300c2 0xbf400080350662) (w 0xdc40a68003003e 0x192000c00706e6 0x2741b9837105fa 0x83c0e284870902))))))))) (q (q (q (q (q (q (q (q (w 0x8c00080e30a32 0xc003814d003e 0xc4c3038062806b 0x407181c5006a) (w 0x1c17e801f06e6 0xdb4001820f029a 0x3428b4001800e 0x7e263858e8007)) (q (w 0x1a01ac1f10961 0x18c18b4065874e 0x6041f5820a8123 0x194000820f000e) (w 0x1e1b686068003 0xa032c18b109d 0x6c2001c0170026 0x138204ec0b3015e))) (q (q (w 0x81205dc00d002e 0x3260d2879f0272 0x12c2077c3a901d9 0x170209ac1d903be) (w 0x109a0a6c2490fb2 0x33c36c40ef81de 0x7fc0fe813682a3 0x15d42a0860282f3)) (q (w 0x92c09380908323 0x180a048c35305fa 0x2ea093c6050fb2 0x100c20b40bb8026) (w 0x7f60cb8844838b 0xf4442284390b0d 0x2b607880ac842f 0x3ba125c4c703a2)))) (q (q (q (w 0x6f40df846b03f2 0x18c24583e281df 0x1692128c07700e2 0xc4a13cc3a70dd6) (w 0x1334115825b0122 0x128c25484b708fe 0xeac0af803d01da 0xbf419886490382)) (q (w 0xc5c00d827e84f7 0x89c4324295844e 0xb1c1288316858f 0xc5c174809884a3) (w 0x11fc266822b04b6 0x3b425184a9096e 0x115416783ab02be 0x194c046847510f2))) (q (q (w 0xcb401d800103e6 0x156204cc62b05fa 0x9ea115c0010df2 0x83c1b983710002) (w 0x11c213dc1f3000a 0x27412542cd880e 0xdb4306858f0497 0x7440a842cf8456)) (q (w 0xb46307853b0c3a 0x3dc08b814702f1 0x33c0a880510ce6 0x51e2a3861509de) (w 0xbde36c80cb02f1 0x138c1a3c1d10ce6 0xd4e041807d0a6e 0x7ac1cd841b0c65))))) (q (q (q (q (w 0x74405881c307fe 0x7f4168835302a2 0x2b403e8083028e 0x3ec1e5811c815b) (w 0x18cc0fa80ea828f 0x21341ff841b0766 0x1440a38593049e 0x1b5c27980cf0066)) (q (w 0x413a8225015a 0x1b418b808300fa 0x74417b40ad85fa 0x7fc008834681d7) (w 0x163c30685010ce6 0xb3c03e808303fb 0x942167c22b06da 0x9e40f9800505fa))) (q (q (w 0x205c2ed4251811e 0xb4414e880a85a3 0x18c1898229053b 0xbf403b848b052e) (w 0xa72031c08f041e 0xacc14b848b045a 0xbf40318639062e 0x23c0f980050456)) (q (w 0xb3c13c827b04a2 0x18e1b88373041e 0x33c0a388a50bb9 0xe1440a40778dba) (w 0x51c1d0811d0c0a 0x1dc30180cf07ae 0x8b4110850100a2 0xc5c15982970916)))) (q (q (q (w 0x1b403e80830c72 0xcac047825100c6 0xb3c0f9827b000a 0xdb41b88373041e) (w 0x18e115827905fa 0x6442c740778406 0xc5c11282770702 0x18c17e832d00ee)) (q (w 0xa8c25141478456 0x18e41598399015a 0x84c17e806d062e 0x18c0a382fd065a) (w 0x1622056c22b04f2 0x51e1688541102e 0x18320c8c8170dad 0x51c1c681910496))) (q (q (w 0xbf403b83170df2 0x7f203bc0ad0456 0x1dc03e80830df2 0xcb410980990456) (w 0x18e13c82fd00c6 0x18c03bc36d0ae9 0x18c2b58090815b 0x184189832d0076)) (q (w 0x2b431582fd062e 0x24440b856e8123 0xc5c03680010a92 0x1b52048c06305fa) (w 0x1b440b4147829a 0x14ca0a6c0010a92 0xa1c2ce861f05c2 0x15e402c856b0b8a)))))) (q (q (q (q (q (w 0x53431c82b3042e 0x92410b857904aa 0xbf419681470442 0x18c00085490ace) (w 0x262048c0ad0122 0x18c2b5809100ee 0x1de327806384f2 0x4e4102846d0829)) (q (w 0x7840d580c70282 0x128418880630002 0xdcc1b882b3052e 0x24611282270422) (w 0x169204cc1eb1151 0x1812048c36d0122 0x211424586b304ae 0x6ac0c4818f004a))) (q (q (w 0x84414b81e11022 0xc4415980910b4a 0xdb41b9837100c6 0x163c03b80631056) (w 0x41b6855906da 0x2b61ab858e8123 0x49a0a3c67b042d 0x1dc112824f06ae)) (q (w 0x24417e832d0492 0x176410b860480ef 0x92403b82d90d96 0x24403182fd065a) (w 0x1de031882b015a 0x18c17e86cb0ab1 0x30a03bc00100ee 0xc7421380ab0346)))) (q (q (q (w 0x56c23581f70252 0x6fc0de84a30956 0xbf4195824f01de 0xdcc0da83930316) (w 0x2b6157827c8123 0x23424582c7052e 0x40488331052a 0x6d41c982fd00ca)) (q (w 0xdcc1b8806300ee 0x109c1d4825a8123 0x6f4254846b099a 0xdcc19580ef037e) (w 0xacc01288588187 0x23403c83170352 0xdcc04880c30662 0x1940c5800106e2))) (q (q (w 0x18c0da839305fa 0x7e4153400180ee 0x4fc2458481095e 0x2940d48345004a) (w 0x2342dc83110566 0x62c000863d0c56 0x6d41c982fd00ca 0xbf4364807700c6)) (q (w 0x1c237400180c6 0x600083e107ca 0x1e1e7826f0781 0x221a031c3e90779) (w 0x4da032c0cb10aa 0x7443e7872b0dd2 0x1de08e812102ce 0x246067805907ae))))) (q (q (q (q (w 0x1b82052c1f30ced 0x1a0403b40c386ae 0x10fc41e4077819e 0xe7c017824281df) (w 0x32c09b402f8742 0x49e0d781b30332 0x11c20a6c36d0149 0x14840e9415b82be)) (q (w 0x68e0ba820a8323 0xa2414682d304e5 0x80e1fe83be83fb 0x40a109c70d0435) (w 0x5bc20b410382ce 0xf54227416785c2 0x1e21f8006842f 0x31a101c2490405))) (q (q (w 0x7b401a40c7910a 0x8dc02d845e806b 0x2fc26c405b87ea 0x8b610882c68457) (w 0x90e0d586830a3d 0x35e1ce80d70741 0x22c2125c0590d01 0x18c1e0425181c6)) (q (w 0x3400984e484ab 0x8dc35c4257802e 0x80e06d820284b7 0x652137c6ab0ae9) (w 0x107c3c9419582f2 0xffc3fa859284ef 0x37434e427987fa 0x198a13dc487026a)))) (q (q (q (w 0x12c36d4295831a 0xa8e0ba8134853b 0x192a153c1970b99 0x65c06a42af888a) (w 0xb1e159878281ab 0x1f02167c21108f5 0x1efc09342d1888a 0x84610886b2824f)) (q (w 0xeea17bc09d036d 0x50c20a42fd85a6 0xc5e03c856e8287 0xcc60be81750965) (w 0x11d2093c1d1024d 0xdb435288790406 0x9a6134821a8407 0x12c2121c0bf0485))) (q (q (w 0x2ea1a2c8a30a1e 0xc9a1a3c35d06be 0x2c40e4402d805a 0x1b041c043538166) (w 0x81c151820a86b7 0xb321b8c8a30547 0xd4c0ca437383ea 0xf243514195888e)) (q (w 0xd7c2a843998716 0x19342a8439b86ba 0x228a1cec43308b2 0x34437943a382fa) (w 0x78c25840d18716 0xe8c10643a783b6 0x79425843a3840e 0x48c09a43a983ba))))))) (q (q (q (q (q (q (w 0xcb2091c3710746 0x11d431683fd0e36 0x18e0318704826b 0x77c0d581390419) (w 0xdb43168202865b 0x6fc01e83328407 0x2fc2b64333811e 0xeae0bf811086e3)) (q (w 0xaa400980170431 0xd1211fc241047e 0xd161d181e303b6 0xe1ae835f0005) (w 0x23c0c0817503a5 0x5d640188390d3a 0x822181c303065d 0xa44047806104f6))) (q (q (w 0x83c0c081f31006 0x7e406e86ba8413 0xa461ac866281bb 0x69c424841f06e5) (w 0xdce2e48508865f 0x70c28481eb0b91 0x1bc42ac43a381f2 0xe8e2ba85a50746)) (q (w 0x5d21dfc83309e5 0x2340f0869700ea 0x169410783a51006 0x5d61d185750b1e) (w 0x121a192c06d0649 0xe8e1d4806f00ea 0x11421f1c3ed0e15 0x63c11743eb89be)))) (q (q (q (w 0xc1c18f422f8356 0xd2c2a843f186ba 0xc9619286cc87ef 0x212a20ac1e10b05) (w 0xc7a218c35d06be 0xaa410e446b8432 0x12160a983a688f7 0xb9c244c3590705)) (q (w 0x124e0b8820a891f 0x8d2027c04f0755 0x124a1d5c087032e 0xc94121449383ea) (w 0xd143ad84b88487 0x1b4427f43258d7a 0x189a24dc36d068b 0x146a24ec149083a))) (q (q (w 0x38c42f44a18f7e 0xe041728324894f 0x126c1b68789101a 0x1d4072848a8937) (w 0x2e42b0810b00de 0x105c15882970712 0x42e1ff87170c3e 0x75c2d287530ab1)) (q (w 0x5d430244b58936 0x15d2085c10b097b 0x10cc21a82431116 0x1564233846307da) (w 0x90e24d8603096a 0x63c01187010979 0x14940d583ef031a 0x181c2df83710d3e))))) (q (q (q (q (w 0x63e05f86c30342 0x16920d5c3ff094d 0x7840c743718936 0x126c2ac83710302) (w 0xfbe0928558831f 0x53e1fc814f0db1 0x10a41fcc087036d 0xfbc2c7814f08c2)) (q (w 0x63c2ba824306be 0xdc425a85350c06 0x1c5c25e414f8936 0x15641b8818107da) (w 0x42a0c7c49b0342 0x63c2338431058a 0x12d430385bf0342 0x126c2ac83710302))) (q (q (w 0x7a085c14f071a 0x42c2ba8161010e 0x15641b88181096a 0x5f401a401f8936) (w 0x7a01ac20d040e 0xbac244401f8a7a 0x1a7c11785248217 0x111c1fc414f817e)) (q (w 0x78c0bb820c82fb 0xd9c1a8837e82ef 0x8be0f0832e831f 0x121c3cf87a30961) (w 0x840ab813903da 0x6941068207058e 0xccc0f0818b0d2e 0x83c00f81050316)))) (q (q (q (w 0xd143f0830306fe 0x49c242803483db 0xe9c0f881a28487 0x90a01ac4b9006a) (w 0x143404384b9013a 0x63c17282f509f6 0x1af41c0820f003e 0x16a204ec34503da)) (q (w 0x160c433814705b2 0x140a0a3c5230b3e 0x1b432e41a3902e 0x78435684110346) (w 0x68c04384fa83db 0x1f840a382f503da 0xe041bf834d013a 0xf5c146409d803e))) (q (q (w 0x620a3c23900b2 0x6600a800b0022 0x68e1ef83e10825 0x2720f6c43704b5) (w 0xf5c03b409d86da 0x7c61eb86a280ef 0x203c11c82690511 0xe6405780d100b2)) (q (w 0x4c0f6864c81a3 0xfc414482d304e6 0x7b611c8059028e 0x201a121c09d0b49) (w 0x7842924269810a 0x11d41958648858f 0x90c1ff871503e6 0x2282172c09d0c06)))))) (q (q (q (q (q (w 0x70c2ba830383c2 0x1cd42ec80db0756 0xb942c783ff111e 0xb9604e86030486) (w 0x140433e8081024d 0x20629a82a70ce6 0x14d404081ff01d5 0x3ae1eb81ec8103)) (q (w 0x7fe1ff883b0a11 0x27419480eb0bb2 0x3ae12182e5003e 0x3ae075809d0c09) (w 0x81a153c09d02ea 0x6f2172c1ef03b6 0x624252869b0fba 0x75c09d81af095e))) (q (q (w 0x7cc17282070416 0xe94043812702a6 0x27429a860701d6 0x2042c740eb820a) (w 0x27400f824301d6 0x12742cf401f854e 0x2062d2836d0b52 0x127204ec36d0939)) (q (w 0xca42ac855d0dee 0x1aac373860281d7 0x13413d412781c6 0x23c04686970222) (w 0x2fc40182090302 0x83c09386170c1e 0x1341378578809b 0x22dc2b7404d81d6)))) (q (q (q (w 0x20402685dd0aa6 0x10ac21281a4809b 0x186c2bf80bf03c2 0x182c2f086130ac6) (w 0x2742c4408d803e 0x23432f858f0b26 0x1361ee8081009a 0x182a040c1f31101)) (q (w 0x23e00f808d911a 0x23c075c3eb0099 0xc82088c479011f 0x113c216865708ba) (w 0xf740888127810e 0x49a047c04d011e 0x7bc331411187ba 0x7c07585e082a7))) (q (q (w 0x23c2f08111011e 0x1782026c04d003e 0x1662046c01f011a 0x23e2a181f302fa) (w 0x3ae04688290099 0x10ec394881f0ec1 0x44604381b3035e 0xc9c21d87f1108d)) (q (w 0x4440f4845d0c76 0x113c0ba8111810e 0x234075804d087e 0x5d60f9854a809b) (w 0x132088c111024d 0x1bc42b7404d911a 0x3ac088804d0aa6 0x22342cf404d811a))))) (q (q (q (q (w 0x13602685a5009a 0x68a040c36d0101 0x2fc1cb408d85de 0x44644481c281d7) (w 0x1bd2093c0571165 0x1e2422481c70876 0x5f40f5847082fb 0x5f62ca83e107ca)) (q (w 0x21f40f5836508e9 0x5f42fd41a38386 0x82617d833e82fb 0xeea121c6a70629) (w 0x6042a5426f879a 0xc9c134831e84f7 0x65c03281c884d3 0x19cc07b851502f2))) (q (q (w 0xa9e0f0863e80cb 0x9c619d837904e1 0xf5438887350bd1 0x17ac0e180db0cbe) (w 0x7ac15342e58f32 0x15c428285a105ca 0x14b404a8065061a 0x724089865e80cb)) (q (w 0x15402884e7033e 0x10f2032c44300ca 0x732089c0b3016a 0x42b942a7808a) (w 0x427342e58ae2 0x22b42384327803e 0x17e04d805e8657 0xcea04dc7430a61)))) (q (q (q (w 0x42d9432f8892 0x60c20b43338f5a 0x1e434b418387fe 0xd9e214874c868b) (w 0xdc61b7840508e9 0xe5e21484330ec5 0x162a1ccc43b103d 0xfae2c683ab8002)) (q (w 0xfca1f6c0010b45 0x172a1f7c4b309da 0x7243a2830d0142 0x17940db8443032e) (w 0x6da1f8c4430a5a 0x17520dbc4430a5a 0x214c44685e907a6 0x72406d80ff0bd6))) (q (q (w 0x110c22781b7061a 0x3fe1f885e7032e 0x168407f86f10ae1 0x179a032c0650aaa) (w 0x224a07fc001003e 0xb92075c0eb0842 0x13d20dbc573003e 0x2c439643f187fe)) (q (w 0x1c4c1f843f3816a 0xfc6008800b002a 0x13cc271875109e9 0x13843a1886d0e26) (w 0x4400580150cd6 0x4621f8c3f10882 0x2c4057812d030e 0x61400c4119825e)))))))) (q (q (q (q (q (q (q (w 0xc3406185348033 0x2bc00880b30362 0x138443484f4825b 0x2c00a83d50e42) (w 0x1ffa0c3c1f30022 0x5427283ff0032 0x138200cc0110016 0x6429d83cf10ae)) (q (w 0x113c29a818709c6 0x4b428b818b0882 0x54005801109ca 0x5427483f10d22) (w 0xd4a00cc0110016 0x2c00a84f30886 0x4186412d8022 0x2bc00880b30362))) (q (q (w 0x13920c3c0190a62 0x4641ec85350102 0x13a409680190a62 0x5400580110a86) (w 0x20443484e08103 0x145c274812d03e6 0x540058011030e 0xf3c12540818a86)) (q (w 0x2d40588011000e 0x2c41e68254800f 0x46621f812f016a 0x46402683c700c5) (w 0x1c2a3800109ce 0x14c4040853b087e 0x2d405885430032 0x440058015025e)))) (q (q (q (w 0xf0409783e8800f 0xc9c2788445077a 0x2c00a80b1016a 0xc1408940198022) (w 0x6600c854680c7 0x734040c1f309e5 0x2cc00a811383d6 0x14ea08cc0110016)) (q (w 0xacc05640198032 0x4b61938546815b 0x4400581878a62 0xe5c031424b802a) (w 0x4400a800b09ce 0x13a405880b30226 0x44e008800b002a 0xbbc20c83e304f9))) (q (q (w 0x541e584e10302 0x2d405780110016 0x138c11286de84ab 0x44005801504aa) (w 0xc36124853504ab 0x13a21a9c4dd06e9 0x11141f98113061a 0x139400c824b0a76)) (q (w 0x44e00a80110016 0xaa426482ab096d 0x25c01d82df04ba 0x4bc27982010c6a) (w 0x5429f85270266 0xc2c3a180110016 0xdbc2968255067e 0x11c423a874b00c6))))) (q (q (q (q (w 0x14d419480b109a2 0xedc272853b076a 0x13a408983fd0032 0x25e008800b002a) (w 0x25a08cc0b10231 0xff408c847506ca 0x6429d83b509d2 0x54008800b0226)) (q (w 0x440058015030e 0x25e16e83368033 0xc9c2788265081e 0x2c00a812f0a8e) (w 0x44e00c853b0022 0x4b208cc26507e5 0x4b600580150022 0x44c29d81190495))) (q (q (w 0x4b400340198032 0x112413887e28227 0x1b43da4119860a 0x4641c68305077e) (w 0x2c27884e704ea 0x13a400883a5002a 0x6400880150016 0x4be12f8774825b)) (q (w 0x20bc338835d0552 0x2c00a801109e2 0x112434b84f28267 0x61e008800b002a) (w 0x2c00a825f0d8d 0xde415442018022 0x18c22c8201066a 0x784099806d030e)))) (q (q (q (w 0x4b42958547105e 0x13c4273830509d2 0x18e00880150016 0xefc0f0806f0191) (w 0x2c279818b0a4e 0xe407180150022 0x62c401869b03e6 0x54008800b09e6)) (q (w 0x46440484f28193 0x4400a800b09ce 0x112443d81cc8233 0x7c427080c90302) (w 0x2cc03185370232 0xe9405a80b1015e 0x13a427884e70032 0x18e008800b002a))) (q (q (w 0x139c03188470a35 0x2c00a80af0166 0x1a5427440638022 0x54008800b09e6) (w 0x13c43a184a103ae 0x4400a800b0226 0x1cc03d88b4815f 0x2c1df40b18316)) (q (w 0x2c2059c0150022 0x149c0f9869d01d2 0x18c27480190166 0x44c057809b09e6) (w 0x54008800b000e 0x2e0398042800f 0x1cc008c3010629 0x6604e84f4802b)))))) (q (q (q (q (q (w 0xeb2021c1f70f49 0x202031c3af0fa2 0x86c19d40818892 0x13d204dc007043a) (w 0xd9404d84450cee 0x1c10d83368137 0x20419d409b8136 0x1c10e821b0136)) (q (w 0xa6c152829f0eda 0x5b42074081800e 0x18a04dc3c10776 0xcca031c4d50996) (w 0xa9414d829f0102 0x1a4c3b640af800e 0x1c152829f0536 0x13ac1e980d68167))) (q (q (w 0xc8c03684ef0166 0x87410c821f015e 0xa6c14f81050342 0x13ba059c007054a) (w 0x2cc05ac5cf064e 0xa6c14f80810f5a 0xa9412b8007054a 0x2ce003829b053e)) (q (w 0x326003821d08d5 0xd8a06bc2f90509 0x35c1ec85cf064e 0x2043d6821b0432) (w 0xa6c14f82a504ae 0x32405984e1000e 0x20400087ac8167 0x1c14d829f054a)))) (q (q (q (w 0x2be05980ae8193 0x87410c87290665 0xa6c14f82a50102 0x2be0578517000e) (w 0x87c21f83cf0135 0x64003829f0436 0xa7c04087ad015e 0x212c00382a50536)) (q (w 0x1c14d829f054a 0xf1c02684ee8033 0x27427a843f0136 0x139c13a821b043e) (w 0x2043d680190192 0xa9414d829f1096 0x1eb405a80af000e 0xa9414f829b0102))) (q (q (w 0x2141914019800e 0x1f404184f08103 0x14402a84f0815f 0xf3413087c88167) (w 0x207c1228322816b 0x35e32083128193 0x25a016c0310059 0xab4119403185b6)) (q (w 0x3a61bb823e812f 0x12c2040c23b0101 0xbe2089c4930f72 0x97c006411985aa) (w 0xc404d412d8462 0x99422087f50716 0xa6416b80b48063 0xa3205ac26f0136))))) (q (q (q (q (w 0x1c4c02641338576 0x7c63358548830f 0xcdc3b2825b0259 0x5242bb836507a6) (w 0x146c20d8385070e 0x732100c5810882 0xeb406d82490cfe 0x7ac2208201075e)) (q (w 0x171417281810416 0x15bc09285670af2 0x10dc05a41cd861e 0xf3413286470062) (w 0xc3c1728441039a 0x1e1c03140318ade 0xc40f840638ee2 0xc3c17284410ade))) (q (q (w 0x4b419d40318ad2 0xc1441786fb06ee 0x7361b688b0816b 0xdb405285670e76) (w 0x15bc389857907fe 0x2d2052c5690aea 0x2942b984410a36 0xc42b8856f0b02)) (q (w 0x3bc04e85788063 0x2743908578814b 0x29402641f18062 0xb94018827503e2) (w 0x209a052c5810652 0x2942b9867706ca 0x159c33987ec83e3 0x15a40f881eb03e6)))) (q (q (q (w 0x11040188275060a 0x7c61d280a50ae6 0x7c4100c0c30ae1 0x3bc2bc41f18062) (w 0xf7422741f183e2 0x145c1368377047e 0x19c418f880500fe 0x209c19d881b0006)) (q (w 0x7c40188275060a 0x2942b984410b02 0xc62ba80310402 0x1c8a052c1b70b01) (w 0x1c542bc41f184da 0x104a100c24904ca 0x1e143ea421f85de 0x91601182108463))) (q (q (w 0x92e1fe82af0b89 0x91618982450629 0x15fc0db80030b85 0xdec12240038062) (w 0x1dc403185330842 0x18c20d879308de 0x92c0db40638eba 0xf02122c0310afe)) (q (w 0x9941c583c902da 0x5b6206840f088a 0x1e74125c6d109f5 0x956018857f036e) (w 0xc2bc80630ae1 0x15ec2b5825f04ca 0xe3413a81b70652 0x954018857f048a))))))) (q (q (q (q (q (q (w 0xcdc0db40038aea 0x8041b280310afe 0x15fc0018577036e 0x92c2ba40038062) (w 0x15c3f240038006 0x6de11186ec80c7 0x9f4141803704b9 0xdbc171837c8403)) (q (w 0x92e1368812848b 0x160212ac4490ef1 0x111419c42578006 0x924354831e84bb) (w 0x1f841c1879d069a 0xc2b7830505de 0x1992001c5750b02 0x1a41a5426188ee))) (q (q (w 0x7cc4104069863e 0x9be1ff832a84db 0xdb41ad427183e6 0xae01582c2850b) (w 0xbda14cc35f08c9 0x1cc400c429b888e 0x1f40cb80d5053f 0x42ab429b8536)) (q (w 0x89424642a58aaa 0x73e0ce81ce8553 0x242161c41f0d35 0xf5c0684091800e) (w 0xb561ef83ee81a3 0x35a068c0d103d9 0x83c05840d7844a 0x163441c85a28163)))) (q (q (q (w 0xb6e006801883db 0x86c10e832f09e5 0xb961f685a085bf 0x11141c583c90c89) (w 0x400f85ea861b 0xc9e22485928627 0xcae2b2801f0aa9 0x25e140809704fd)) (q (w 0x20b2197c0010be5 0x1844431433380da 0x9c60718270866b 0x19ba1a5c0570f21) (w 0xd6e40b860d05e2 0x5fc37e805f0705 0xd6c2b2851305e2 0xd2a02fc5b10092))) (q (q (w 0x21c04a8817067a 0x21c04a805f067b 0xa419a405f8c1a 0x1cbc2a38095067a) (w 0xc143d383490542 0x17c3008585010e 0x20c03e821280bf 0x1b442894213832e)) (q (w 0x99c19b83650c1a 0x1804041807d09de 0x205c02f85f30002 0xcd417886b6866b) (w 0xbc6306805f0be6 0xc5417f83010459 0x65c34743358632 0xbb408986ea867b))))) (q (q (q (q (w 0x8341c181db03c6 0x1834289835702fe 0x17cc2b285d10c42 0x17e17885b100be) (w 0xa5c3c684970125 0x44e21282ff0602 0x5fe20180df075d 0xe02176c43f0899)) (q (w 0x5641d942e385c6 0x1b842b742f182aa 0x15c41ab857504ae 0x15fa001c5750006) (w 0xe0018031014a 0x1b8c44982490411 0x794165878c8063 0xab434b862d08de))) (q (q (w 0x1b2c18c841d05fe 0x2961ab837d00f2 0x11c2104c6eb0be9 0x95e0f980e30586) (w 0x92408f81670515 0xf641d7871501b6 0xffc3a8855700b2 0x91419a4167870e)) (q (w 0xb2e12580188587 0xa1a1a5c197108d 0xcbc300435b90ba 0x5963b78164865f) (w 0xe0a073c1f901cd 0x1e5437f42c98592 0x17e02f800286eb 0x17d2189c3130bf1)))) (q (q (q (w 0x112405a40ff81fe 0x4a425d81fa816b 0xdee00085f483f7 0xcea091c7b90245) (w 0x20921bec2ef10ee 0x16242c7837d05f6 0x10fc000858d0e26 0xb7a1bec7210b22)) (q (w 0xb7e18287b500fe 0xb7c01480850dfd 0xc1438987210496 0xdf42c582df800e) (w 0x1634026859a870b 0x1c4c0778721070a 0xa7a1bec37d0b16 0xa7e0cb808300fa))) (q (q (w 0x70c21d83b90675 0xbda1c2c43f0e1e 0xee419b429f853e 0x2841c2439790fa) (w 0x1921c2c37d072e 0x175c2f18001009a 0xece37885a2872f 0xe141768065009a)) (q (w 0xed61be872101de 0x3aa1dbc47d0bed 0xe5c1da83b700f2 0x1c84077837d070a) (w 0x61c15240eb8e26 0x1c8407585650aae 0xa7a075c38501de 0x3ac001829f887e)))))) (q (q (q (q (q (w 0xb1c2d240eb86fa 0x180c38985d9044a 0xa7e14f80030ab2 0xb7c2fa804d0c19) (w 0xdf414f85e70e26 0x3ae075872101de 0xa7e03c8699034d 0x6a4058c0390161)) (q (w 0x62c0f988030d3a 0x6f405881ba854b 0x36c16840b18316 0xdec2f341bb8d3a) (w 0x3ac0f985a4837b 0x41e0c58106858f 0x1692168c6750005 0xb1c0778559097e))) (q (q (w 0x1fc1258218858f 0xc1433887fd100a 0x8640c385a28433 0x167a0c3c0ef000e) (w 0xb1c38982df8186 0x16c40c385a106f7 0xdd61ba8002830f 0x1db42d183051035)) (q (w 0x16841ae835f009a 0x1c4c077843f06f6 0x10fc38f85b1030e 0xdee03f8018830f) (w 0x156a1bec7270e6d 0x3bc0c380eb024a 0x9b61368504870b 0x15521c2c7210709)))) (q (q (q (w 0x198a1cbc553044a 0x58407543b58e96 0xede0c381618302 0x3bc1db80c30aa9) (w 0x5842a943b9858e 0x5861dc818701de 0x20741ae881b03cd 0x58418286ff0432)) (q (w 0xe141c68007087e 0xe5c37241e785da 0xe1407783b70aaa 0x86616381e700da) (w 0xc14042807f0595 0x155a0f3c1e70432 0x79c0b0804d024a 0x3ac077818705da))) (q (q (w 0x1363898385071a 0x1512075c00d08f5 0xb63b48089005a 0x5e00b801305b5) (w 0x5a009c01301d5 0x175a044c35d06be 0x59a075c5d50002 0x210c33083eb0002)) (q (w 0xc8c216844e81df 0x7f20b0c23907a6 0x1a419041878476 0x1f12034c45906ba) (w 0xbc41d341e784be 0xcaa0fec2070416 0x8e413442198002 0x97e31d80028477))))) (q (q (q (q (w 0x2ea134c36b05c5 0x66c00140bb86f2 0xcb414a81a68337 0x55e103820d02ae) (w 0xa562038777082d 0xb1e310801f0bd9 0xa065c0cb0005 0x6c400141ad835a)) (q (w 0x72e0e580028363 0xa0d7c1af0005 0x6cc0014087810e 0x22e0d0808a8367) (w 0xa03ec07d0005 0x33400140838106 0x65e0cb8002819b 0xa0ccc1990005))) (q (q (w 0x34c00140cf819e 0x7a60f4800281a7 0xa165c6d90005 0x1cbc00142db8d6a) (w 0x5160a2800285db 0xa0a5c14b0005 0xbdc00141d183a2 0xbde399800285e3)) (q (w 0xa191c72b0005 0x202c001432b906e 0x1ae0358002865b 0x201a11ac2350005) (w 0x1614001436b8342 0x85610a8002870b 0xa1cbc7570005 0x54400140d581aa)))) (q (q (q (w 0xede32b800282a3 0xc5a048c0910005 0x222c00143178342 0x1de03b80028773) (w 0xa047c08f0005 0x68401543bd8cd2 0xa6e14d80028057 0xa19ec33d0005)) (q (w 0xd2c00142138426 0x2be05780028697 0x8ea001c02d0005 0x1342f5402d8342) (w 0xab420941a18be2 0xab645b85a08477 0x67609b819d038d 0x6c21dfc1f50b49))) (q (q (w 0x8c432c43c1885e 0xf1e2128301037e 0xc5418c82b50225 0xc560c0886a856b) (w 0x17da1e6c6e10be9 0xf342eb80ef0122 0xc3c2ff804d0bf2 0xa7a048c5f506ae)) (q (w 0x24630080910316 0x17d428381850ffd 0x17fc02685f907fe 0x59c2fb40ef8b46) (w 0x3bc2eb83d901a2 0x17e430080910bca 0x175a048c5ff009a 0x2442c684430cd6)))))))))) (q (q (q (q (w 0x17e41ff883b0bfe 0x141c2d185ff009a 0x3be0f086fc8123 0x17d417a83ff107d) (w 0x141c2d180910aae 0x2462ff804d0bf2 0x81c249817702a5 0x57c0b186ba82a7)) (q (w 0x175c027850682bf 0x6bc05b843b1032 0x13e2d180870366 0x168c0b1c6fd0a0d) (w 0x252027c04f03ae 0x13c2ab82150166 0x1dc300404f810e 0x70a03bc2150166))) (q (q (w 0x7cc2c682cb0e06 0x60410581d703d6 0x13b423983348167 0x61425984190802) (w 0x141c3e982f31076 0xcc2fc81db03c6 0x16342eb81890796 0x6b4017806d015e)) (q (w 0xcb40a880770646 0x75c0598557019e 0x13c2f2838d0bf6 0x7ac33981ec80ef) (w 0x61428340b3840a 0x1dc05780b302cf 0xb6c03b81ec8167 0x2ce0b380cf0166)))) (w 0x1dc05981630aad 0x49c10d40778b46 0x18c11c828704c6 0x59c007101e)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,712789),(1,120960574332980),(2,47832917008403),(3,163),(5,14647097636781151133702),(6,119860593524869),(7,77380587633858430155210914),(8,50583239294995),(9,981900731069595794),(10,50583239565331),(11,14631420108),(12,9798992004),(14,30240126607365),(15,139102516093015),(20,1613957),(21,4787215711312213236697871265628213),(22,70126147137343280607723573),(23,70126147164364328548991125),(24,609133602643950569161650413588),(26,32039854985043497655476279),(31,118209782030471),(33,7382458423),(38,2040039),(39,1031441976706908212),(45,77380587552798586611278025),(47,2064436),(49,950370033166598281),(50,136903426236500),(52,626464763342024317485643481222),(53,118207835955252),(59,125908443381812),(62,10000425012),(64,117112082866309),(65,10000310324),(67,14295408692),(68,139103053717710),(69,954845044417790005),(70,7181443145),(71,74961924171201758334804020),(72,14362280022),(73,10256777048639016419346),(75,97926681115942210632744964),(76,824219211861114943),(77,9076843046387410649286),(78,56631359103049),(81,1031445275242807497),(82,32040113311523071429369909),(83,222108194734179),(84,218259904036963),(85,224307217989731),(86,51132458672198),(87,963852242866847796),(88,3173222820734921252885),(89,8449568168492041625801),(90,9335020892328396513442),(93,8228229759804418359336),(97,6510256201),(98,10773132750418941878276),(99,262473513614020486333089488900),(100,8597142120531425009812),(101,95119098552372),(102,92919806599220),(103,125905424130100),(104,76473118411317473239965865),(105,125905692565556),(106,125906363392052),(107,454914145604149284),(108,1026915284316102788),(110,30240126918697),(115,56628540227631),(116,8449613206687674122437),(117,117661972889672),(118,10847144907794660253702),(119,35737685008401),(126,127005875388591),(127,139102583201888),(128,1035923583082487942),(129,1035927981732978822),(131,2398355985748178935849),(133,794701),(136,8486430125394151063735),(137,2150148369366570327995353840148524),(140,14966989004),(145,32040113316021723254497333),(146,4362526761),(147,14295834757),(148,1769972931565568044),(150,8043748802220925706402),(151,14430101705),(152,22542538678277),(153,8560284658432313163912),(154,74357461319966529617059902),(155,102266259734690),(158,7382630445),(161,60477233561645),(162,1153060604707446836),(163,1031441426616492201),(164,8188125278),(165,97868145918004),(166,463924093772111927),(167,250089278182088114108220383238),(168,1031427681043161140),(169,262470492037476332793661718569),(171,2150158270771006118245676798615572),(173,67074370428967),(174,30239925592079),(175,61026586763311),(176,1121522215592468628),(178,4058562949632722518030),(182,1076486219453022409),(186,819747495520755752),(187,4362444841),(188,105015642783906),(190,7181353014),(191,56631425884201),(193,56630217875473),(195,574473699359210129509103747205),(199,6510305367),(200,252563948965760251819355848708),(202,15503646892),(203,12282388532),(204,12550823988),(205,12013690932),(206,9076653868811292082338),(208,116556286443604),(209,118209782268014),(213,56628540153878),(214,103366039732276),(215,103366039601204),(216,97867541938228),(217,103365100077108),(219,436895898602676297),(221,574474001885821943890972172341),(222,14363033696),(225,12752183462),(226,56630217932847),(229,135252682399796),(230,56631359103014),(231,860288146155643045),(232,1139514621251829812),(233,252559716987521837668862312452),(243,968387732828618887),(244,139100905906228),(248,1040449725718257799),(253,32038895686787773938122796),(254,14905446649747365961790),(255,56631291879489),(256,98531217821736868141146180),(257,8560329635047307460663),(260,117654053109845),(263,67),(264,262473514794756239832910438404),(265,9076694401207132921908),(267,136905708314793),(268,92367097618472),(270,950348591616016516),(271,60480388079689),(277,463926290647785513),(278,262470492295739760873408970758),(279,32038969482768518379372550),(280,463924641380319239),(281,11953940565911115702276),(282,1026931227905654836),(285,60480387915845),(287,1031444175731146949),(289,414377898989232148),(290,53332488609865),(291,125359158239381),(293,127008023134343),(296,56631157514281),(298,118209782268051),(299,495452588222111785),(300,12027664488512367419398),(301,9335097462319832735945),(302,127008492937426),(303,120960574963764),(304,16913473751),(308,53332153065545),(310,954809304853438505),(311,6912720934),(312,56629211357225),(313,1035945575865442438),(315,6510207027),(316,1121522213511356470),(317,819747495520682033),(322,6510272591),(328,2150175606465544500002193808932908),(329,8560329690577946525758),(330,8187936815),(331,15053020595190753755202),(332,9335178530960543686844),(333,127008962437172),(334,436889300727308295),(336,16913244367),(337,1819512527936536629),(338,3173222822384188694564),(339,9076694405056833142919),(340,486444291267928137),(342,7821883404197648834601),(343,1071983720276877513),(346,18112881605794428115308804302784790548),(348,1044947826982305928),(353,32040113302515872644104198),(355,66527634841684),(356,53332690042959),(357,103366375276596),(358,8187789359),(359,30225949719762040749342724),(360,103366039478324),(362,4021840609816753848364),(364,12281765982),(365,100616321007668),(367,109957673033792),(369,53332622827593),(370,14363033664),(374,118211795779636),(376,135252212351028),(379,135252212572212),(382,74357719601440902302277839),(385,12818325557),(390,1040457422434017446),(393,1139537163924217958),(394,463924092832587817),(395,900766659550552085),(398,15053034108739421585474),(401,124807187562548),(402,3911146644472561418305),(403,1112515566226948150),(405,1031445275242733620),(407,16913187028),(408,1842030526073356337),(409,81917978779698),(410,32039928803546089866297350),(411,14899929286),(414,118209782267956),(418,46733271162933),(419,9335047913926496157736),(421,117110270623796),(423,123314344747336099095494722),(425,262472306053458114634320543810),(429,7416482938118726230110),(432,14295392392),(435,16846086342),(437,70126147096801535897665589),(440,6510207038),(441,6442983486),(442,7933059321779763331124),(445,117107988676740),(446,74357498236005668173193351),(450,120960709206068),(452,32946918338680239438708780),(457,1491011),(458,2048766033420227578026672261546020),(459,1121523864859607092),(460,117111747141780),(461,9335169515514951745656),(462,76473819473160116897390712),(465,32038969464754120205443078),(467,1819512527936528430),(468,1819512527668027438),(469,116560447070262),(473,117653515968553),(474,2150175601931556113567875984637996),(475,135802303709236),(476,117110606282804),(478,117110606028852),(479,6442967087),(480,135800693096500),(481,55531042119757),(483,2089330851418863430242561637531652),(499,53332018733109),(501,117661972742198),(507,5071216486275903656476699322957944),(509,138554371571901),(522,100059652210741),(553,16510574807),(575,1769950938648330244),(576,1787965337157812228),(577,414377898519330836),(581,1842008532686258180),(582,486444291267928132),(583,6510190665),(585,4362461225),(586,6912868400),(588,391858250309730311),(597,3350823),(598,454916894853079117),(599,1783483730447679532),(600,1819512527466643500),(601,1842030525603495980),(604,14942340130748496445506),(607,4362584105),(609,3252549),(610,3318085),(614,3318087),(617,454893802491289620),(618,14610298737421724516418),(619,463926291520200745),(640,80273342496864),(647,6308741167),(656,5369094183),(660,2150098844208105591415721020260358),(665,33249149793584996378312770),(668,60479448473622),(688,29140078370836),(715,35736879677448),(730,633901773896644841369205645522),(734,959359089606967336),(739,1107986125593821247),(740,4362584081),(741,122060220457095),(743,1116972980930379896),(745,1031442526463664276),(759,67077591801911),(772,391853304319385607),(780,495452588557656105),(788,463924093772251215),(792,1071984270166614182),(795,34088551882774),(801,8707894651363880632489),(806,1139527817807634633),(808,122060220735623),(812,3173137230899041058820),(813,30240126828564),(815,16712007863),(817,262470492037476332793191841836),(818,17181909207),(819,17181909175),(822,7933005284632488460420),(824,120960709206164),(827,6912983102),(835,14161469606),(836,6308741171),(837,382843355748802580),(839,118209782366374),(841,454899300049428500),(842,4362567735),(843,32989040254996),(845,35737819299878),(846,35737819324454),(847,454896551270432809),(853,3800466176181140906025),(854,4362510384),(856,32989040255012),(861,34088551882790),(866,53331213451272),(869,53332018872373),(871,1026930671908069440),(872,6510329873),(873,454914145604223049),(880,6510313545),(885,6510329941),(887,53332018872340),(888,4362510377),(891,963862685744357416),(894,35738154770449),(896,2150190453584585897409895756611588),(899,135254360244371),(902,1107994922022486151),(904,126458065182804),(906,6913040454),(907,7248601136),(908,67627347927110),(910,117107921231941),(922,60480052568102),(926,56631627399206),(931,16712007895),(932,56631627276329),(933,6510305342),(937,4362567721),(941,794715),(942,6510305365),(947,463926291654434857),(949,1117015317564457080),(951,3691388975),(952,6510256205),(954,14430101702),(955,8187682863),(958,1040453574143393993),(959,463909248888660009),(967,53332488560657),(973,127008023158985),(976,14429184071),(981,262460819745340580137078677510),(983,122060220809399),(984,1117010918779699320),(985,999917322159054886),(986,8412674679794329354372),(988,14942340134597927993410),(989,14610298741271156064322),(990,122609976574016),(993,127008492937417),(995,1044949476249747589),(997,1040453574143000708),(998,53331616145476),(1003,727939875633203098366972854311),(1005,53332622778385),(1007,1107986125593673863),(1008,6510329929),(1009,122060220833975),(1011,136905708314825),(1012,6510313489),(1013,74357424376962982667149446),(1015,9076834030390317572230),(1019,1062977070912282788),(1020,135254360367302),(1022,120960709206212),(1023,60479649685552),(1024,454914145604149268),(1025,35737819324438),(1026,120960574963845),(1028,4362526773),(1031,125908377215123),(1037,135254360342735),(1039,117112082899092),(1040,35738288988177),(1041,549493036112338997),(1043,136904097587413),(1046,35737685082132),(1047,1139528917520589001),(1048,8560329692229227577479),(1049,35737819324436),(1050,1031445275242733716),(1052,35738154885168),(1056,127008023060627),(1062,88859848212345678522023942),(1069,53332488675408),(1072,454892702778335252),(1075,120960574890117),(1076,463904850171043881),(1078,136904567349449),(1080,60479649480721),(1089,1472713363241877508),(1092,1035941177416278183),(1094,6510272585),(1096,13355507813),(1098,67077122302031),(1099,53331481927688),(1100,7382507579),(1101,6375989296),(1102,35738289143853),(1103,262474118076930293647676858374),(1105,1819512527936544812),(1106,6912786494),(1110,67627347927078),(1111,60480052510758),(1114,212945636320753039272520499204),(1115,463906499438485545),(1116,53332622934089)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2652808,get4 s2652808 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2652808 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x1c03180870129 0xc6c04a4163901e 0x59e407800700c6 0x8320f1c70d04e5) (w 0x7840f1869704f6 0xac1fa85b100da 0x4c0b18167106a 0xa3414383c90166)) (q (w 0x10ec2168239028e 0x18c1828307086e 0xd8a015c80f000e 0xb4c00640b38576) (w 0xc1c059802a801b 0x14a4211817e82c7 0x7120b3c561034e 0xd44148417382e6))) (q (q (w 0x59c0b981dd10b6 0x187430685610c52 0xcc31086010aca 0xb410e806d0792) (w 0x83c0b18867106a 0xac170830505f6 0x4a016c80f000e 0x190c14482bd05a6)) (q (w 0xc1c21b823907ae 0xac407800700c6 0xdac12d800c82c7 0x141a006c4370512) (w 0x60c28841678306 0x155a0b9c5630c36 0x59e00f831302ce 0xf4c1e4830502e6)))) (q (q (q (w 0x18c11c802d001a 0xc1c003802b05c2 0x5ca006c163101e 0x7c059402d85c2) (w 0xa241e4802d009e 0xaec0b0801305a6 0x58c006832b010e 0xc1c18280630056)) (q (w 0x364078239000e 0xaec17c81670541 0x1fa4289401385c2 0xa1c13180890c1a) (w 0x4e029834d0026 0x2ca015c3c91061 0xcdc14380890692 0xb6029826703ce))) (q (q (w 0xaec17c40138026 0xf5c06881470542 0x14c0158013009f 0x2044078019005a) (w 0x4e11c800d0146 0x203c00c802d009d 0x8e400680a30102 0xaec16982f8805b)) (q (w 0x1892027c00d0146 0xf4c0b940638112 0xac170804f0512 0x203c00c801300a6) (w 0xb411c800d0102 0xf4c13180628057 0x4c015828d050e 0x8e4407801900a6))))) (q (q (q (q (w 0x3600680a30102 0x4e1b683ff0a71 0x2ea015c0370915 0x7f42ae402d86ee) (w 0x1f8c222824902ea 0xb440d87750972 0x88415f83470f9a 0x159418282ed070a)) (q (w 0x154c2af875b091e 0x8642ab854f0ab2 0x20b413b8156809f 0xb2031c1e10eb6) (w 0x18c3d7806d103e 0x13c0f0820702ea 0x155c182854f0abe 0x15642a9848f0432))) (q (q (w 0x4bc1a3404f8a9a 0x8642ab804f0aca 0xb432885bc80c7 0x13c32680630ce2) (w 0x8642ab83050aca 0x158c22087f8805b 0x1c542ae404f805a 0xc7c11f855b009a)) (q (w 0xc141bb8379068e 0xb42b1804f0492 0x158c22083050672 0x13e2016c565005a) (w 0x156401686f70da2 0xf601e87aa805b 0x1ac2027c1f50a1d 0x148445640638272)))) (q (q (q (w 0x9f2040c3ff052a 0x22b2051c22305ce 0x18da059c77702aa 0x220a01cc6bb0072) (w 0x804180803700f6 0x6dc05183190d8a 0x81a03dc2ef0446 0x112417840a39146)) (q (w 0x11e02e80468177 0xd5c1c182f509f1 0xb62ac802d0aaa 0x74a02ec2d705f9) (w 0x65c11a40d18072 0x56c35d4139810e 0xb8c14b414783f2 0x12cc3ad848f0f72))) (q (q (w 0x54401641558962 0x9f400d802a82a3 0xd5c2c5401b8506 0x141400085068057) (w 0x586225809082b7 0x6b2090c1210059 0x33c01641638332 0x59e21d81ae819f)) (q (w 0x5ce03e819b0361 0x17520bac3570585 0x1c443ff417f86ae 0x1040b3833a8307) (w 0x85c0164041812a 0x19603285f082cf 0x164a028c0510059 0x16d422f4199813a)))))) (q (q (q (q (q (w 0x164400685888337 0x47608e802c835b 0x4b20dbc8410031 0x99c182882f00d2) (w 0x7161df82cc80d3 0xfaa0e9c2b105a9 0x171a0f1c58d003e 0x416341e78892)) (q (w 0x7f600387ca83db 0x23a102c4430fbd 0x564059408f809a 0x4e600681388167) (w 0xb20acc20f0cb1 0xf5401640cb8196 0x85e1ec802c842b 0xb210cc3cb0059))) (q (q (w 0xf44016421b87ae 0x16602c802c843b 0xb202ac0550059 0x3c401640cd819a) (w 0x3ce079802c81e3 0xb207ac0f50059 0x3e401640fb81f6 0x45608a802c81f3)) (q (w 0xb207bc0f70059 0x47c0164117822e 0xb608d802c823f 0x362080c1050201) (w 0x4141ee40d9820a 0x41608283da8237 0x168211cc0590511 0x8fe2d3859f001a)))) (q (q (q (w 0x70a12dc1970771 0x109424c427381f2 0x620a7c1a5029e 0xd3a12ac05504aa) (w 0x9de1c1838106de 0x16a213dc2950cc5 0x5a40e14287809a 0x240c3416981e2)) (q (w 0x7ac21c81348013 0x111c07c81c30392 0x61e0f1859a826b 0x4420f1c3130c39) (w 0x112418287f91036 0xa360ef889c8223 0xb5c1be87c70031 0xabc1e4838b02da))) (q (q (w 0x1a3a0b6c265088a 0x8543a3429181f2 0xc241028018852b 0x3341a542058876) (w 0xa863f587f8853f 0x1eca157c217089d 0xb640d1836501b6 0x62441641a387fe)) (q (w 0x19dc3d088a48563 0x5b6420816c8577 0xe5a120c24105d9 0x3340d942bd819e) (w 0x81406440cd8106 0x32632f80870696 0x81622088910ff1 0x952150c3050541))))) (q (q (q (q (w 0x5ac080425581f2 0x3540644101838e 0x67c08081c882d7 0x13402980570a02) (w 0x20cc2d241018886 0x1340ff8604833f 0xaf20ffc5a50bb2 0x42f34215842a)) (q (w 0x484081811c857b 0x7240e7811e8207 0x85c32f411f8386 0xafe22e860c839f) (w 0x67a161c3b904be 0x10bc161809500da 0x163c0de844f085a 0x7fc10b845100b2))) (q (q (w 0x67e0ff81cf0652 0x110c0ffc1250b1d 0xb0e0cf85a5089e 0x163c0de86930271) (w 0x169402686050e92 0xf4c301809500da 0x4e60cf83290586 0x4042c780e30b2d)) (q (w 0x13430281390092 0xa080c19f0b4a 0x199c064825b057e 0x16940ff82bd0202) (w 0x22dc3024139833e 0x26445241bd809a 0x4e40de858f07fe 0x67c08085d9049e)))) (q (q (q (w 0x26602686050b4a 0x182c19480ff0c19 0x8c32d41018132 0x5cc00c4023804a) (w 0x960288055022a 0x120a08ac11f0239 0x47e05f807906ae 0x13241d8828f04b1)) (q (w 0x11fc2108701059e 0x2f436583190022 0x90c0f281dd0906 0x15400c401180f2) (w 0x32c165413980a2 0x6f604685de833f 0x67a0ffc0f70679 0x7ac151419f83d2))) (q (q (w 0x93e08085f483d3 0x6a151c331052d 0x1b12039c0730622 0x21c200ec023003a) (w 0x11408142bd830a 0x8f40db4045823a 0x3ec132821d0472 0xbbc0c840fb861a)) (q (w 0x6460da8393003a 0x6ca0dbc1970521 0xe8401782c107f6 0xe2c10c80cf073e) (w 0x1bac16480348473 0x1dc40da839306ae 0x42c1428034847b 0x94c14e410b831e))))))) (q (q (q (q (q (q (w 0xbe191802e84a7 0xa460c98301084d 0x64e0c98061037d 0x53a025c04b0459) (w 0x1041ba414f817e 0x1061c2808708ba 0xb0434b81d70531 0xd7c40f831f00da)) (q (w 0xcec1b0866c837f 0x8b61828059024e 0x442042c0850031 0x21c40f427384e6) (w 0x1ee43f04299860a 0x1cd402187d6853b 0xe2433184ab0e2a 0x87c09e8359063a))) (q (q (w 0x60c2f587110166 0x1f841c1836f06ae 0xd040c1c08d05de 0xd5c09185a0857f) (w 0x23419f8249015a 0xbbc3f0838306ca 0x83c15f84450616 0xcfc16e83c4857f)) (q (w 0x3e434786870872 0x1642160c26b088a 0x11a441183bb0432 0x2a417d843707fa) (w 0x1eec018833f0a66 0xbbc13b835500e6 0xd0c1b28445074a 0x12ac07686ba8063)))) (q (q (q (w 0x87c267840708da 0x225c15b8201006e 0xde17782b3015a 0xc401b80350b41) (w 0xb1419482c10056 0xbbc1c187e10686 0xd0c0c1826b074a 0x83c17787e10706)) (q (w 0xc615f8017011a 0xd60bf87e90a05 0x30c2d040318062 0x6f410787e10246) (w 0xc601a80310556 0xf941f085ef02f9 0x7e40af8474806b 0xc64011847e806f))) (q (q (w 0xe404980b10922 0x5600a818b041e 0x133405583910401 0x12a425584270352) (w 0x644076806700c2 0x62c22b804307fe 0x88c08940618a42 0x774111827a80cf)) (q (w 0xc64122841d05fe 0xd5c2b086cb0486 0x1ce10782ef00f2 0xffc21080e5075d) (w 0x5fc2ee86cb0022 0x5f4107838d00e6 0x5d2039c0310652 0x183a049c25300f2))))) (q (q (q (q (w 0x47c2ed40a9823e 0xc403980a90126 0x1a22039c32902fa 0xaf2049c18903ce) (w 0x2a6368882108da 0xbfc03d81dd04f5 0x1b2c1228243083a 0xbbc1ab80790ac2)) (q (w 0xca40be8031041e 0x167a039c073074a 0xa02039c07307ce 0x1c62025c27d0096) (w 0x1ee44a8409049a 0x158436580670631 0xd5c046824500f2 0xc4039820f0652))) (q (q (w 0x1ee415a823a80cf 0xc6400a836f08da 0x15841a280a50752 0x177c0bf831701ba) (w 0x83c194807300ce 0x28413940678062 0x1662039c6970b32 0x78403987af0d2e)) (q (w 0xc14190806d060a 0x1dac03487b080e7 0x17c40038073105e 0xaa039c34d06ae) (w 0xd5c0f080650d2a 0x164c102859080cb 0xabc05081111066 0x209c338806d052a)))) (q (q (q (w 0x1cc026844100ca 0x9843128065869a 0x5e40ce406580ca 0x11041574073800e) (w 0x2ae1bc80e8811b 0xaea032c6f100c9 0x2ac30140ad83e6 0x884026860509ae)) (q (w 0x13410286048163 0x1ff405882950c06 0x163a058c5e7104e 0x181445b80c38346) (w 0x89434540e9809a 0x113c30182170bb2 0x1e40f080e9052a 0x1941a680b10882))) (q (q (w 0x1682032c0650c16 0x1942d740b186ae 0xd5c10285a081d3 0xa1c14a85a70b4a) (w 0x46a076c06501d2 0x209c02687470156 0x11043fc82670ffa 0x1fc18288050032)) (q (w 0xd341ab85a10ce2 0x3b407480650b4a 0x574290816480cb 0x114c00b40ab83f2) (w 0x3b6003813681d3 0x4b208dc00703a1 0x1c0074123800e 0x4b60038178801f)))))) (q (q (q (q (q (w 0x2d209bc0070425 0x1c33640b5800e 0x1a6003806882bb 0x31a003c0070459) (w 0x6a40a381e503ba 0x31e0c58079068a 0x16e11b813300b5 0x186c05681a30b31)) (q (w 0x19437041338b5e 0x51e2f0860b00cb 0x1ec202dc21b00b5 0x99402c821d0572) (w 0x7840a381330ea6 0x1d445a41338b5e 0x43a0a3c18b00de 0x30a059c0df0166))) (q (q (w 0x19430285a5015a 0x1622032c133009a 0x17742cf80ad0346 0x1960998065009a) (w 0x169c3a481a30b05 0x2b6046828710da 0x19405686f10119 0x98c02340658266)) (q (w 0x23640485ae808f 0x1942ff888d0bc1 0x21603f8084815b 0x28404f864d07ed) (w 0xe6c0e18687073a 0x173c31280f7008e 0x17c4093809500fe 0x16403285ff0002)))) (q (q (q (w 0x11e0468599015a 0x16bc02380ef0a21 0xe8c0d440478c16 0x274281407f834a) (w 0x1b44283850b0a12 0x11c026810106da 0x242046c0650122 0x2024143409f80ca)) (q (w 0x6e433b40ad808e 0xdb40568013039a 0x4c36884fc8027 0x1852009c09f06da) (w 0x107c0a440ad801a 0x692077c8610187 0x1cd2061c0bf0186 0x30c0ee81e50e02))) (q (q (w 0x83c077806f00ea 0x1f9c2d383ff06da 0x73c22182870b56 0x1bc40e740c3808e) (w 0x23400980470186 0x4e032824f013e 0xa72023c0ad0bc5 0x57c0554065891e)) (q (w 0x4ec0a1408d8316 0x80400d84ce813f 0x2ae22283268037 0xf61d6803d075d) (w 0x226c22a82e906a5 0x1dbc0e2808d006e 0x227c0ec8206806f 0x7cc1468039006e))))) (q (q (q (q (w 0x179201bc18b0d36 0x17aa056c5e70062 0x4fc32d40c380ce 0x18c41c40ef8d2e) (w 0x194051406383be 0x34435d40a383c2 0x6340ee81a681a3 0x183c2e985ea821f)) (q (w 0x1fda099c5dd03c6 0xd94149413b8432 0x7cc34e81bb01b6 0x50e0f685fa827f) (w 0xf4426840904b1 0x4a425184b1099a 0x102c06f88ae807b 0x224091877481bf))) (q (q (w 0x26a091c67106ba 0x7f421b87c700ba 0x17613284450efa 0x26e12887a10c31) (w 0x62c10781471059 0x70a094c1f30072 0x4fa0a3c0f90606 0xdc2ec8265043a)) (q (w 0x17d410781470b1e 0x4042d286050c0e 0x111c07c8114806f 0x87402c858d0203) (w 0x1940f441158f36 0x16342eb80f90386 0x2520a3c17d041e 0x1f6c27e414984aa)))) (q (q (q (w 0x5242c4833906ca 0x1114182824b010a 0xe9401b8115028e 0xdb409a8186822b) (w 0x4541d280370652 0xc1412e41158026 0x4564048114826b 0x4c0a3c01f0b61)) (q (w 0x206c0444149822a 0x111412580850642 0x4542d885a3060a 0x13c06841158292) (w 0x83c1b68005003a 0x198a002c1f3006e 0xdc40308355011a 0x14056801505de))) (q (q (w 0x200c34d80390e96 0x3ac0a181f300c6 0xdc0c5820f05ca 0x160098115074a) (w 0xb400ac16f0415 0x36c2f282a5016e 0xb940f9869b0406 0xdc0028059043a)) (q (w 0x160c58115074a 0x99409f87bd00b9 0x16410e82650572 0xe9401b80050062) (w 0x1e3c0ad4005822a 0x11e421a800f069a 0x6540e181c90256 0x3ac0c380f9088e)))))))) (q (q (q (q (q (q (q (w 0xdc002844b065e 0x3e0098115074a 0x16410e810107d5 0x3e08a8005001e) (w 0xae400ec12f01d1 0xc402c821d04ca 0x454002800f0156 0x144a002c3a5006e)) (q (w 0x4c00f86ad030a 0x3e009801f0b62 0x168a016c36d05b1 0x55201bc00f0252) (w 0xbbc01cc043027a 0x62c073820f07fe 0x1ab40bd85068087 0x175c2fd820f0146))) (q (q (w 0x168c00785f5001e 0x3dc1bd404f801e 0x7ac0e18127012a 0x61c02c81e1040e) (w 0x168c009804f006e 0x53407f400f801e 0x78c0c382e50026 0x3c0098005065e)) (q (w 0x4c00281e3005a 0x3c009832f01fe 0xb41f385e4805b 0xb9401685f5001e) (w 0x10c2d4400f801e 0xcda016c5ab000a 0xde32687bd00d2 0x3c182802d0b3e)))) (q (q (q (w 0x4a4016c5830b62 0x13f2021c00f0652 0xcc01e404f82f6 0x19340918387010a) (w 0x13c0518589035a 0x81c10681f503de 0x10c2c9859b082a 0xca4107802d006a)) (q (w 0xb60078305000a 0x3c01ec3290251 0x13e2d2858f0087 0xc1401b402d805a) (w 0x10c1f3858a806f 0x8a40634043805a 0xc6420e81130046 0xd5c36580ef06de))) (q (q (w 0xca41078079014a 0x16842c1800f0b56 0xb6027802d0086 0x1c00281a30bd5) (w 0x1e007802d0892 0xd943d782fb0ddd 0x1b400380438dd6 0x3c0168059012a)) (q (w 0x7ac15881c6800f 0x16940f0804f840e 0x16404a806d000e 0x1e007802d0892) (w 0xc408880a10fc5 0xc6007802d000a 0x112404a806d009d 0x4e2027c00f005a))))) (q (q (q (q (w 0x784027803f0fde 0xb422480050b4a 0x160038031001e 0x1e2c5826d0b41) (w 0x3e2c588090b41 0x1bc4123819b0b61 0x4140ae828906ce 0xc14006812706c2)) (q (w 0x14009844b012a 0xbac0118210805b 0xc641b785ab0b06 0x1bac1f3875d0706) (w 0xb4007811f06ae 0x254036827508f2 0x8e00280130896 0x254045802906b5))) (q (q (w 0xd9413288410f36 0x13f2011c0230f86 0x1440481e10dfa 0xb401b85b0805b) (w 0x10841188010805b 0x16a42d58583084a 0xf9c3778357023e 0x83c016800700f2)) (q (w 0x210413a80050652 0x8c02b80530032 0x12bc00584d2800f 0x1e6c0ec86030bce) (w 0x3843028107061a 0x37445b81f301b6 0x169430380630d3a 0x1410780070b1e)))) (q (q (q (w 0x83c01a822e800f 0x3740aa400b800a 0x2c2d585830b3e 0x2140198561021e) (w 0x14107809500da 0x19c156858a8017 0x28a008c0050186 0xd401e858902ee)) (q (w 0x8e0028329041e 0xd9c2d881bf0f79 0x131404b8249066e 0x7dc05c80bd0962) (w 0x38c434822b021a 0x16ac2c1859f0166 0x2c02480230b52 0xca4008830f060a))) (q (q (w 0x1c7413f400b800a 0xd94124804906fe 0x111409a87f9012a 0x167c182824b010a) (w 0x2e003800b0046 0x1c0058067001d 0x163c09485a4800f 0x144a003c0070652)) (q (w 0x1405a81e10dfa 0xe6405082a68017 0x5c15087f90fc6 0x1124182881b08a6) (w 0x22240498333001f 0x1124182881b0ff2 0x2e00587e306ca 0x214229881f002d)))))) (q (q (q (q (q (w 0xc1440d800b03e2 0x1fa005c0070892 0x37c06d80e50126 0x8fc2d480bf0e7a) (w 0x5f410782750f36 0xc3c0028329036a 0x1fe412487e306ca 0xed2008c0070892)) (q (w 0x1b42b0810f03f6 0x1ec3de800f0556 0x5f410785a901be 0xd940028329036a) (w 0x442cf80070fc6 0x207c3de400f8016 0x2c00781f1010a 0x2e00383050fc6))) (q (q (w 0x10a007c6f10009 0x1c00785a100f2 0x3c2d240078016 0xecc0024007800e) (w 0x6341ca400b800e 0x53c34f828f0846 0x1ab40238171017e 0x4107818f03c2)) (q (w 0x4c005801f000a 0x4c0a3800a8023 0x1c1278011002f 0x1a7c11986088023) (w 0x1d4037818d0916 0x13540ab86630986 0x5dc1348171052e 0x78431086ad091e)))) (q (q (q (w 0x14000820f031e 0x2c003824f003e 0x1600b80110026 0x1c002800f05c9) (w 0x1dfc1248774800b 0x21c18781ad0266 0x1402f83850112 0x2e1d38152800f)) (q (w 0x124c01a875b00ca 0x83c003838305ce 0x224162834d0652 0x1e002805f070a) (w 0x21c06783c11035 0x62007c005060a 0x1114125826b0e0e 0x1c370859e8023))) (q (q (w 0x1e0028385069a 0x16942c782710c09 0x3c006838d000e 0x17c1c280890022) (w 0x2ec00283050482 0x102003c005010e 0x4600286650882 0x3c2d781250b31)) (q (w 0x1400883850112 0x224003881b0892 0x1402f8305070a 0x17c00f8076800f) (w 0x1782007c005000e 0x1410a401182ce 0x86407a86308027 0x7cc23a861b07fa))))) (q (q (q (q (w 0x1408d836d013a 0x4400985990c16 0xb6c0d881b30782 0x140068087019e) (w 0x186c047820a8023 0x342f08181013a 0x142a009c0050022 0x5e0f986ab0b92)) (q (w 0x8e002800d02d5 0x5c01181990359 0x441c68013009a 0x262008c24f0122) (w 0x16bc2cf8287013a 0x1c00780910022 0x1e002805f001a 0xbbc1ff80810071))) (q (q (w 0x3e0028076801b 0x14224808705e1 0x6402a81028023 0xa2c08c83368027) (w 0x86c02c805b008a 0x5e00280cf01f6 0x3cc08d816301d9 0x144090811d028a)) (q (w 0x3d408d4023800a 0x4c02a80cd023a 0x140b980230032 0xd640ed82a28047) (w 0xe0c3ff820706d2 0xbbc0f9847506e2 0x17b42ea858b0e22 0x1d2c11e402d8726)))) (q (q (q (w 0xbbc299403183e6 0x9141ff875b091e 0xc401585930b12 0x1c1c6802d006a) (w 0x5c01182190726 0x11e400780cf00be 0xae408c4017800a 0x47402285cb0516)) (q (w 0x3ec10d80590026 0x4e00280cf02e6 0x5a018c00500bd 0x2a427e4033824a) (w 0x2c200bc0170066 0x342d44033800e 0x1c2d58239001b 0x3201bc0050b3e))) (q (q (w 0x167c01b80230432 0x160c1c980cf0026 0x26a006c0050b56 0xde0b685a907fe) (w 0xcd4098819302b1 0x91412980e30356 0xc64038801a8073 0x38401d81c08037)) (q (w 0x11b414884810096 0x14cc3dd80a708d2 0x6c11382230972 0x91445c83690072) (w 0xdc2cf82ef0066 0x16842d58479001a 0x1c2c18393071a 0xb2006c0170b46))))))) (q (q (q (q (q (q (w 0x401182190436 0x33c1948007065e 0x4941d54017800a 0x1c0068479002e) (w 0x1c19482e4802f 0x3600b800d005b 0x58200bc02f0365 0xa52017c86d029a)) (q (w 0x68404e85e5062a 0xbc2ea844b000e 0x168422580070342 0x5a017c00d000e) (w 0x24200bc005000e 0x12fc2258001052a 0xce006802f03e6 0xb7c003886d05c9))) (q (q (w 0xbe019800d005e 0x34003886d07d5 0x9e420b4033805e 0x604019858905de) (w 0xbc2c1800d052a 0xdc04e8090806f 0xbc2c980330b12 0x36006844b009a)) (q (w 0x6ba017c00102c1 0x140d94033800a 0xe6002807c806f 0x31201dc0050105) (w 0x140cb403d800a 0x10600280d2807f 0xb2a021c00504bd 0x1416d4045800a)))) (q (q (q (w 0x12600282ec808f 0x46a025c0050295 0x1417b404f800a 0x15600282d080a7) (w 0x8d202bc00500d5 0x1406a405b800a 0x17e00282f080bb 0xef2030c005076d)) (q (w 0x140434063800a 0x1a6002829a80cf 0xd2a035c005026d 0x14057406d800a) (w 0xe002800280df 0x32a038c005019d 0x140644075800a 0x1e6002817280ef))) (q (q (w 0x542012c0050049 0x1412d407b800a 0x1fe00280cc80fb 0x7fa040c005033d) (w 0x1414f4083800a 0x21e0028298810b 0x72a044c005036d 0x5408b4005800a)) (q (w 0x5a00ac1f301b6 0x4ec10c802308b6 0x54137401780e2 0x5c0118605004a) (w 0x1c414a801308f2 0x12fc00685a503e6 0x342d281f30062 0x3a009c00d049e))))) (q (q (q (q (w 0x4c2c740158002 0x1e400c400d801a 0x4e006807100ba 0x45a00bc00d0106) (w 0x1c4009805102d2 0x1ec027800d01e2 0x4e00385f3001a 0x4e00980170029)) (q (w 0x13c022804100e5 0x56006844900a6 0x105c38b809f03a5 0xe343a984931132) (w 0x4e1ff80130302 0x5600780150061 0x1a400380130bd5 0x1e00a8001001a))) (q (q (w 0x13c2d84013805a 0x14c0398041008a 0x34009800f0892 0x10bc02d4007800e) (w 0x21c01487b5003a 0x1c18280670092 0x3e02c8094801b 0x4e2d0800d0b45)) (q (w 0x13c03180550031 0x4b40e180f101ee 0x141200ac03f0102 0x342c581f30b92) (w 0x7cc2e48506801b 0x36009800d0b1a 0x60404440118022 0x7ac137820b0bd6)))) (q (q (q (w 0xfc0e480db000a 0x3400885a10892 0x1d4c00a80308023 0x168c2f2807d03ae) (w 0x8f2006c00d0022 0x340f9874b006a 0xac3f484fc8023 0x46006830f0022)) (q (w 0x442c781f306e5 0x4e1aa84ac8023 0xcdc01c803b02b9 0x1643758365012a) (w 0x19424f40158b4a 0x20040108141007a 0x167c36780d7091a 0xd5c2d585a7002a))) (q (q (w 0x16a200ac0070b4a 0xcdc3e182490ece 0x1c2d386eb06ca 0x6c08483c6802f) (w 0xe3c08983c30506 0x1b4c12281410182 0x167c36782a901ae 0xe4c1ab8015002e)) (q (w 0x16942d585830b4e 0x46003800d0022 0xdc0ea807501d9 0x1fc00c803900ae) (w 0x540278030802b 0x1124041800500a6 0x17c0358336802b 0x5200bc3650892)))))) (q (q (q (q (w 0x112400281eb097e 0x5c37540058022 0x4400680050b4a 0x1d2c2fd823c800b) (w 0x17d400685a303e6 0x1bc0194011800a 0x70c07880f7009e 0xfc0188081025a)) (q (w 0xdbc3dc800a802b 0x5424980130412 0x1d742fd85f70b76 0x442c680070bea) (w 0x1600680050b46 0xffc12b87490b4d 0x494143400b800e 0x1174021400b8016))) (q (q (w 0x85c228842d00c2 0x51c2d7400d855e 0x36422e80028023 0xfc023804b0066) (w 0x1662001c0070cce 0x3c2f04013830e 0x14018801f00ce 0x3e002836d0fc2)) (q (w 0x460028011024a 0x442d085ed0215 0x1400081b50726 0x41400485e08023) (w 0x1c19483a5013a 0x2407e861a8013 0x12c02780d9004e 0x19c03e806d003e)))) (q (q (q (w 0x3c003803f0062 0x1419480110026 0x16dc1428324800f 0x400385a10bda) (w 0x32000c00506da 0x1342ee800780ce 0x1b4400385028013 0x36002836d013a)) (q (w 0xdb400687e10011 0x260008031000a 0x26004800b0001 0x1624005c08500ed) (w 0x2c2c94007800e 0x1340038275013a 0x125417a84fc800f 0xc2c185930302))) (q (q (w 0xc4003804d00ce 0xe00080050012 0xbc0d0814d0b41 0x1419480010896) (w 0xb642c540078006 0xbc0d0836d000e 0x1419480010896 0x14194824f0006)) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1.H3 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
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
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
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
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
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
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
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
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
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
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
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
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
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
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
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
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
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
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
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
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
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
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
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
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h12 h14 h28 h44 h52 h56 h58 h59 h62 h63 h64 h75 h76 h79 h80 h92 h108 h120 h122 h188
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u78 := (R u14 Z671 14)
  have u15 := (R u79 Z724 79)
  have u16 := (R u80 Z777 80)
  have u72 := (R u80 (R u79 (R u76 Z808 76) 79) 80)
  have u96 := (R u80 (R u79 (R u76 Z809 76) 79) 80)
  have u112 := (R u80 (R u79 (R u76 Z810 76) 79) 80)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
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
  have u136 := (R Z3394 u210 210)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2652808 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z1601 u96 96) u127 127),(R u56 Z2812 56),(R Z4131 u62 62)⟩,⟨Z495,(R (R (R Z1843 u44 44) u52 52) u164 164),Z3321,Z495⟩,⟨Z985,(R u57 Z2074 57),(R Z3905 u72 72),Z985⟩,⟨(R u56 Z1200 56),(R (R (R (R Z2460 u16 16) u44 44) u64 64) u176 176),(R Z4048 u62 62),(R u56 Z1200 56)⟩⟩,⟨⟨(R u1 Z43 1),Z1712,(R u57 Z2926 57),(R Z4158 u62 62)⟩,⟨(R u80 (R u79 Z760 79) 80),(R u101 Z1895 101),Z3496,(R u80 (R u79 Z760 79) 80)⟩,⟨(R Z1041 u92 92),(R (R Z2166 u108 108) u122 122),(R Z3987 u96 96),(R Z1041 u92 92)⟩,⟨Z1288,(R Z2591 u122 122),(R Z4068 u96 96),Z1288⟩⟩,⟨⟨(R u65 Z118 65),Z1758,(R u121 Z3028 121),(R u65 Z118 65)⟩,⟨Z899,(R u101 Z1937 101),Z3632,Z899⟩,⟨(R u21 Z1083 21),Z2276,Z4008,(R u21 Z1083 21)⟩,⟨(R (R (R Z1366 u28 28) u59 59) u155 155),Z2644,(R Z4086 u112 112),(R (R (R Z1366 u28 28) u59 59) u155 155)⟩⟩,⟨⟨(R u1 Z408 1),Z1797,(R Z3206 u122 122),(R u1 Z408 1)⟩,⟨Z944,Z2011,Z3765,Z944⟩,⟨(R u21 Z1143 21),(R (R Z2377 u78 78) u112 112),Z4029,(R u21 Z1143 21)⟩,⟨(R u14 Z1512 14),(R u37 (R u21 Z2716 21) 37),Z4111,(R u14 Z1512 14)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R (R (R Z1630 u16 16) u64 64) u160 160),(R u63 Z2823 63),(R Z4136 u112 112)⟩,⟨Z505,(R Z1868 u108 108),Z3326,Z505⟩,⟨Z992,(R u121 Z2100 121),(R (R Z3909 u72 72) u112 112),Z992⟩,⟨Z1235,Z2511,Z4053,Z1235⟩⟩,⟨⟨(R u65 Z65 65),Z1729,(R u121 Z2935 121),(R u65 Z65 65)⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 (R Z1904 u69 69) 101),Z3505,(R u21 (R u1 Z842 1) 21)⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2170,Z3992,(R u21 (R Z1059 u5 5) 21)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),Z2610,(R Z4072 u96 96),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩⟩,⟨⟨Z141,Z1765,(R u121 Z3041 121),Z141⟩,⟨Z908,(R u37 Z1960 37),Z3644,Z908⟩,⟨(R u85 Z1106 85),(R u101 Z2304 101),Z4017,(R u85 Z1106 85)⟩,⟨(R (R Z1391 u75 75) u92 92),Z2676,Z4090,(R (R Z1391 u75 75) u92 92)⟩⟩,⟨⟨(R u65 Z437 65),Z1801,(R u63 Z3225 63),(R u65 Z437 65)⟩,⟨Z956,(R u56 Z2023 56),Z3774,Z956⟩,⟨(R u85 Z1157 85),(R u63 Z2385 63),(R Z4035 u96 96),(R u85 Z1157 85)⟩,⟨Z1544,(R u101 (R u85 Z2742 85) 101),Z4116,Z1544⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u37 (R u1 Z1666 1) 37),(R u56 Z2869 56),Z4143⟩,⟨(R (R Z533 u12 12) u15 15),(R u37 Z1879 37),Z3424,(R (R Z533 u12 12) u15 15)⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),Z2135,(R Z3915 u72 72),(R (R (R Z1015 u28 28) u52 52) u148 148)⟩,⟨(R u57 Z1248 57),Z2551,Z4057,(R u57 Z1248 57)⟩⟩,⟨⟨(R u65 Z71 65),Z1735,(R u121 Z2939 121),(R u65 Z71 65)⟩,⟨(R u85 (R u65 Z868 65) 85),(R u37 Z1908 37),Z3524,(R u85 (R u65 Z868 65) 85)⟩,⟨(R u85 Z1068 85),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3998,(R u85 Z1068 85)⟩,⟨(R (R Z1338 u92 92) u122 122),(R (R (R Z2618 u52 52) u59 59) u179 179),(R (R Z4077 u62 62) u96 96),(R (R Z1338 u92 92) u122 122)⟩⟩,⟨⟨(R u76 Z175 76),Z1774,(R (R (R Z3104 u92 92) u108 108) u122 122),(R u76 Z175 76)⟩,⟨Z925,(R u37 Z1972 37),Z3661,Z925⟩,⟨(R u85 Z1111 85),(R u14 Z2333 14),Z4021,(R u85 Z1111 85)⟩,⟨(R u21 Z1458 21),Z2683,(R Z4099 u62 62),(R u21 Z1458 21)⟩⟩,⟨⟨(R u14 Z466 14),Z1814,(R (R (R u63 (R Z3233 u59 59) 63) u64 64) u191 191),(R u14 Z466 14)⟩,⟨Z967,Z2029,Z3854,Z967⟩,⟨Z1187,(R u63 Z2394 63),Z4039,Z1187⟩,⟨Z1558,(R u56 Z2769 56),Z4121,Z1558⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u101 (R u65 Z1692 65) 101),(R (R (R u56 (R Z2885 u52 52) 56) u64 64) u184 184),Z4149⟩,⟨(R u14 Z690 14),(R u101 Z1889 101),Z3488,(R u14 Z690 14)⟩,⟨(R Z1037 u92 92),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3983,(R Z1037 u92 92)⟩,⟨(R u121 Z1268 121),(R (R (R Z2567 u52 52) u58 58) u178 178),Z4062,(R u121 Z1268 121)⟩⟩,⟨⟨(R u1 Z102 1),Z1752,(R u121 Z2943 121),(R u1 Z102 1)⟩,⟨Z894,(R u101 Z1932 101),Z3560,Z894⟩,⟨(R u21 Z1077 21),(R (R Z2219 u75 75) u108 108),Z4003,(R u21 Z1077 21)⟩,⟨Z1358,Z2630,Z4082,Z1358⟩⟩,⟨⟨(R u76 Z187 76),Z1787,(R u121 Z3137 121),(R u76 Z187 76)⟩,⟨Z932,(R u101 Z1995 101),Z3670,Z932⟩,⟨(R u21 Z1133 21),(R u14 Z2344 14),(R Z4025 u112 112),(R u21 Z1133 21)⟩,⟨Z1501,Z2693,(R Z4105 u112 112),Z1501⟩⟩,⟨⟨(R u14 Z478 14),Z1822,(R (R (R (R Z3315 u96 96) u112 112) u120 120) u127 127),(R u14 Z478 14)⟩,⟨Z971,(R (R (R Z2061 u72 72) u112 112) u120 120),(R Z3900 u72 72),Z971⟩,⟨(R u56 Z1195 56),(R u79 Z2426 79),Z4043,(R u56 Z1195 56)⟩,⟨(R u63 Z1571 63),(R Z2802 u120 120),Z4126,(R u63 Z1571 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),Z1608,(R u56 Z2813 56),(R Z4133 u112 112)⟩,⟨(R u76 Z499 76),(R (R (R Z1844 u44 44) u52 52) u164 164),Z3322,(R u76 Z499 76)⟩,⟨Z988,(R u57 Z2080 57),(R Z3906 u72 72),Z988⟩,⟨(R u56 Z1201 56),(R (R (R (R Z2461 u16 16) u44 44) u64 64) u176 176),(R Z4050 u96 96),(R u56 Z1201 56)⟩⟩,⟨⟨(R u1 Z44 1),Z1723,(R u57 Z2927 57),(R Z4159 u62 62)⟩,⟨(R u79 (R Z776 u75 75) 79),(R u101 Z1896 101),Z3500,(R u79 (R Z776 u75 75) 79)⟩,⟨(R u21 Z1044 21),(R (R Z2167 u108 108) u122 122),(R Z3988 u96 96),(R u21 Z1044 21)⟩,⟨Z1305,(R Z2592 u122 122),(R Z4069 u96 96),Z1305⟩⟩,⟨⟨(R u65 Z127 65),Z1760,(R u121 Z3029 121),(R u65 Z127 65)⟩,⟨Z901,Z1957,Z3635,Z901⟩,⟨(R u21 Z1085 21),(R u37 Z2278 37),Z4012,(R u21 Z1085 21)⟩,⟨(R (R Z1388 u75 75) u92 92),Z2645,Z4087,(R (R Z1388 u75 75) u92 92)⟩⟩,⟨⟨(R u1 Z417 1),Z1798,(R Z3207 u122 122),(R u1 Z417 1)⟩,⟨Z945,Z2016,Z3767,Z945⟩,⟨(R u21 Z1144 21),(R (R Z2379 u78 78) u112 112),Z4031,(R u21 Z1144 21)⟩,⟨(R u14 Z1514 14),(R u37 (R u21 Z2719 21) 37),(R Z4112 u62 62),(R u14 Z1514 14)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R (R (R (R Z1631 u16 16) u28 28) u64 64) u160 160),(R u63 Z2824 63),(R Z4138 u112 112)⟩,⟨(R Z510 u78 78),(R Z1869 u108 108),Z3327,(R Z510 u78 78)⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),(R u121 Z2102 121),(R Z3911 u72 72),(R (R (R Z1011 u28 28) u52 52) u148 148)⟩,⟨(R u57 Z1239 57),(R u121 Z2516 121),Z4054,(R u57 Z1239 57)⟩⟩,⟨⟨(R u65 Z67 65),Z1730,(R u121 Z2936 121),(R u65 Z67 65)⟩,⟨(R u21 (R u1 Z847 1) 21),Z1905,Z3506,(R u21 (R u1 Z847 1) 21)⟩,⟨(R u85 Z1060 85),Z2188,Z3994,(R u85 Z1060 85)⟩,⟨(R (R (R Z1314 u28 28) u58 58) u154 154),Z2613,(R Z4073 u96 96),(R (R (R Z1314 u28 28) u58 58) u154 154)⟩⟩,⟨⟨Z151,Z1770,Z3052,Z151⟩,⟨Z920,(R u37 Z1961 37),Z3645,Z920⟩,⟨(R u85 Z1107 85),Z2325,Z4018,(R u85 Z1107 85)⟩,⟨(R (R Z1392 u75 75) u92 92),Z2677,Z4092,(R (R Z1392 u75 75) u92 92)⟩⟩,⟨⟨(R Z455 u75 75),Z1808,(R u63 Z3227 63),(R Z455 u75 75)⟩,⟨Z957,(R u56 Z2025 56),Z3816,Z957⟩,⟨(R u85 Z1166 85),Z2387,Z4036,(R u85 Z1166 85)⟩,⟨Z1553,(R u101 (R u85 Z2746 85) 101),Z4117,Z1553⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u37 (R u1 Z1672 1) 37),(R (R (R u56 (R Z2880 u52 52) 56) u64 64) u184 184),Z4145⟩,⟨(R (R Z534 u12 12) u15 15),(R u37 Z1880 37),Z3427,(R (R Z534 u12 12) u15 15)⟩,⟨Z1025,(R (R (R Z2138 u44 44) u58 58) u170 170),(R (R Z3916 u62 62) u72 72),Z1025⟩,⟨(R u57 Z1251 57),(R (R (R Z2562 u52 52) u58 58) u178 178),Z4058,(R u57 Z1251 57)⟩⟩,⟨⟨Z88,Z1737,(R u121 Z2940 121),Z88⟩,⟨(R u85 (R u65 Z873 65) 85),(R u37 Z1910 37),Z3525,(R u85 (R u65 Z873 65) 85)⟩,⟨(R u85 Z1069 85),(R (R (R Z2195 u44 44) u59 59) u171 171),(R Z3999 u112 112),(R u85 Z1069 85)⟩,⟨(R (R Z1340 u92 92) u122 122),(R (R (R Z2619 u52 52) u59 59) u179 179),Z4079,(R (R Z1340 u92 92) u122 122)⟩⟩,⟨⟨(R u76 Z176 76),Z1775,Z3105,(R u76 Z176 76)⟩,⟨Z927,(R u101 Z1985 101),Z3663,Z927⟩,⟨Z1129,(R u14 Z2336 14),Z4022,Z1129⟩,⟨(R u85 Z1475 85),Z2687,(R Z4100 u62 62),(R u85 Z1475 85)⟩⟩,⟨⟨Z469,Z1817,(R (R (R u63 (R Z3234 u59 59) 63) u64 64) u191 191),Z469⟩,⟨Z968,(R u56 Z2030 56),Z3866,Z968⟩,⟨(R u56 Z1189 56),(R u63 Z2399 63),Z4040,(R u56 Z1189 56)⟩,⟨(R u63 Z1560 63),(R Z2778 u62 62),(R Z4122 u62 62),(R u63 Z1560 63)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u101 (R u65 Z1698 65) 101),(R u57 Z2923 57),Z4151⟩,⟨(R u14 Z691 14),(R u101 Z1890 101),Z3489,(R u14 Z691 14)⟩,⟨Z1038,Z2150,Z3984,Z1038⟩,⟨(R u121 Z1271 121),Z2583,(R Z4063 u62 62),(R u121 Z1271 121)⟩⟩,⟨⟨(R u1 Z103 1),Z1753,(R u121 Z2944 121),(R u1 Z103 1)⟩,⟨Z896,(R u101 Z1933 101),Z3608,Z896⟩,⟨(R u21 Z1078 21),(R (R Z2220 u75 75) u108 108),Z4004,(R u21 Z1078 21)⟩,⟨(R (R (R Z1363 u28 28) u59 59) u155 155),Z2641,Z4083,(R (R (R Z1363 u28 28) u59 59) u155 155)⟩⟩,⟨⟨(R Z270 u5 5),Z1788,Z3199,(R Z270 u5 5)⟩,⟨Z936,(R u101 Z1996 101),Z3690,Z936⟩,⟨(R u21 Z1140 21),(R u14 Z2347 14),Z4026,(R u21 Z1140 21)⟩,⟨(R u14 Z1503 14),(R Z2695 u120 120),Z4106,(R u14 Z1503 14)⟩⟩,⟨⟨Z479,Z1831,Z3317,Z479⟩,⟨Z972,Z2064,(R Z3901 u72 72),Z972⟩,⟨Z1196,Z2437,Z4044,Z1196⟩,⟨(R Z1574 u15 15),(R Z2803 u120 120),Z4127,(R Z1574 u15 15)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R (R Z1628 u28 28) u64 64) u160 160),(R u63 (R u56 Z2814 56) 63),(R Z4134 u112 112)⟩,⟨(R u76 Z500 76),(R Z1865 u108 108),Z3323,(R u76 Z500 76)⟩,⟨Z989,(R u121 Z2093 121),(R Z3907 u72 72),Z989⟩,⟨(R u56 Z1202 56),Z2488,Z4051,(R u56 Z1202 56)⟩⟩,⟨⟨(R u1 Z45 1),Z1726,(R u57 Z2928 57),(R Z4165 u62 62)⟩,⟨Z830,(R u101 Z1898 101),Z3501,Z830⟩,⟨(R u21 Z1046 21),(R Z2168 u122 122),Z3990,(R u21 Z1046 21)⟩,⟨(R (R (R Z1310 u28 28) u58 58) u154 154),Z2594,(R (R Z4070 u96 96) u112 112),(R (R (R Z1310 u28 28) u58 58) u154 154)⟩⟩,⟨⟨(R u65 Z130 65),Z1761,(R u121 Z3039 121),(R u65 Z130 65)⟩,⟨Z904,Z1958,Z3639,Z904⟩,⟨(R u85 Z1103 85),(R u37 Z2284 37),(R Z4013 u62 62),(R u85 Z1103 85)⟩,⟨(R Z1389 u92 92),Z2646,Z4088,(R Z1389 u92 92)⟩⟩,⟨⟨(R u1 Z420 1),Z1799,(R Z3209 u122 122),(R u1 Z420 1)⟩,⟨Z946,(R u56 Z2019 56),Z3769,Z946⟩,⟨(R Z1154 u151 151),Z2382,(R Z4032 u62 62),(R Z1154 u151 151)⟩,⟨(R u14 Z1517 14),(R u37 (R u21 Z2720 21) 37),Z4114,(R u14 Z1517 14)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R (R (R Z1632 u16 16) u28 28) u64 64) u160 160),(R (R Z2853 u120 120) u127 127),(R (R Z4139 u62 62) u112 112)⟩,⟨Z528,(R Z1870 u108 108),Z3328,Z528⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),(R u121 Z2106 121),(R Z3912 u72 72),(R (R (R Z1013 u28 28) u52 52) u148 148)⟩,⟨(R u57 Z1242 57),Z2541,Z4055,(R u57 Z1242 57)⟩⟩,⟨⟨(R u65 Z69 65),Z1732,(R u121 Z2937 121),(R u65 Z69 65)⟩,⟨(R u21 (R u1 Z849 1) 21),(R u37 Z1906 37),Z3519,(R u21 (R u1 Z849 1) 21)⟩,⟨(R u85 Z1061 85),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3996,(R u85 Z1061 85)⟩,⟨(R (R Z1336 u92 92) u122 122),(R (R (R Z2615 u52 52) u59 59) u179 179),(R Z4074 u96 96),(R (R Z1336 u92 92) u122 122)⟩⟩,⟨⟨Z157,Z1771,(R (R (R Z3101 u92 92) u108 108) u122 122),Z157⟩,⟨Z923,(R u37 Z1969 37),Z3649,Z923⟩,⟨(R u85 Z1108 85),Z2329,(R Z4019 u96 96),(R u85 Z1108 85)⟩,⟨(R Z1393 u75 75),Z2681,Z4094,(R Z1393 u75 75)⟩⟩,⟨⟨Z459,Z1811,(R u63 Z3231 63),Z459⟩,⟨Z959,Z2026,Z3817,Z959⟩,⟨(R u85 Z1168 85),(R u63 Z2388 63),Z4037,(R u85 Z1168 85)⟩,⟨Z1554,Z2753,Z4118,Z1554⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u37 (R u1 Z1677 1) 37),(R (R (R u56 (R Z2881 u52 52) 56) u64 64) u184 184),(R Z4146 u62 62)⟩,⟨(R (R (R u76 (R Z615 u75 75) 76) u92 92) u108 108),(R u37 Z1885 37),Z3428,(R (R (R u76 (R Z615 u75 75) 76) u92 92) u108 108)⟩,⟨Z1031,(R (R (R Z2140 u44 44) u58 58) u170 170),Z3981,Z1031⟩,⟨Z1256,(R (R (R Z2563 u52 52) u58 58) u178 178),Z4059,Z1256⟩⟩,⟨⟨(R u1 Z90 1),Z1749,(R u121 Z2941 121),(R u1 Z90 1)⟩,⟨(R u85 (R u65 Z875 65) 85),(R u37 Z1911 37),Z3557,(R u85 (R u65 Z875 65) 85)⟩,⟨(R u85 Z1073 85),(R Z2217 u108 108),(R Z4000 u112 112),(R u85 Z1073 85)⟩,⟨Z1341,Z2625,Z4080,Z1341⟩⟩,⟨⟨(R u76 Z181 76),Z1782,(R u63 (R u57 Z3117 57) 63),(R u76 Z181 76)⟩,⟨Z929,(R u101 Z1986 101),Z3665,Z929⟩,⟨(R u21 Z1130 21),Z2340,Z4023,(R u21 Z1130 21)⟩,⟨(R u85 Z1487 85),Z2688,Z4103,(R u85 Z1487 85)⟩⟩,⟨⟨(R u14 Z476 14),Z1818,(R (R (R u63 (R Z3236 u59 59) 63) u64 64) u191 191),(R u14 Z476 14)⟩,⟨Z969,(R u56 Z2031 56),Z3868,Z969⟩,⟨(R u56 Z1191 56),(R Z2404 u15 15),(R Z4041 u112 112),(R u56 Z1191 56)⟩,⟨(R u63 Z1562 63),Z2796,(R Z4124 u112 112),(R u63 Z1562 63)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u101 (R u65 Z1703 65) 101),(R u57 Z2924 57),(R Z4152 u62 62)⟩,⟨(R (R (R u14 Z692 14) u16 16) u142 142),(R u101 Z1892 101),Z3491,(R (R (R u14 Z692 14) u16 16) u142 142)⟩,⟨(R Z1039 u92 92),Z2161,Z3985,(R Z1039 u92 92)⟩,⟨(R u121 Z1274 121),(R Z2588 u122 122),(R Z4066 u96 96),(R u121 Z1274 121)⟩⟩,⟨⟨(R u1 Z104 1),Z1754,(R (R u121 Z2945 121) u122 122),(R u1 Z104 1)⟩,⟨Z897,(R u101 Z1934 101),Z3611,Z897⟩,⟨(R u21 Z1080 21),(R (R Z2221 u75 75) u108 108),Z4006,(R u21 Z1080 21)⟩,⟨(R (R (R Z1364 u28 28) u59 59) u155 155),Z2642,Z4084,(R (R (R Z1364 u28 28) u59 59) u155 155)⟩⟩,⟨⟨(R u79 Z344 79),Z1791,Z3200,(R u79 Z344 79)⟩,⟨Z941,(R u101 Z1998 101),Z3752,Z941⟩,⟨(R u21 Z1141 21),Z2361,Z4027,(R u21 Z1141 21)⟩,⟨(R u14 Z1506 14),(R Z2696 u120 120),Z4107,(R u14 Z1506 14)⟩⟩,⟨⟨(R u76 Z488 76),(R (R (R Z1839 u44 44) u52 52) u164 164),Z3318,(R u76 Z488 76)⟩,⟨Z980,(R u57 Z2067 57),(R Z3902 u72 72),Z980⟩,⟨(R u56 Z1197 56),(R (R (R Z2456 u44 44) u64 64) u176 176),Z4045,(R u56 Z1197 56)⟩,⟨(R u79 Z1591 79),Z2806,Z4128,(R u79 Z1591 79)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R (R (R Z1629 u16 16) u28 28) u64 64) u160 160),(R u63 (R u56 Z2815 56) 63),(R Z4135 u112 112)⟩,⟨(R u76 Z501 76),(R Z1866 u108 108),Z3325,(R u76 Z501 76)⟩,⟨Z990,(R u121 Z2096 121),(R Z3908 u72 72),Z990⟩,⟨(R (R (R Z1232 u72 72) u96 96) u120 120),(R u57 Z2490 57),Z4052,(R (R (R Z1232 u72 72) u96 96) u120 120)⟩⟩,⟨⟨(R u65 Z64 65),Z1727,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),(R u65 Z64 65)⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 Z1901 101),Z3503,(R u21 (R u1 Z836 1) 21)⟩,⟨(R u21 Z1057 21),(R (R Z2169 u108 108) u122 122),Z3991,(R u21 Z1057 21)⟩,⟨(R (R (R Z1311 u28 28) u58 58) u154 154),Z2606,(R Z4071 u96 96),(R (R (R Z1311 u28 28) u58 58) u154 154)⟩⟩,⟨⟨(R Z139 u75 75),Z1763,(R u121 Z3040 121),(R Z139 u75 75)⟩,⟨Z906,(R u37 Z1959 37),Z3641,Z906⟩,⟨(R u85 Z1104 85),(R u37 Z2287 37),(R Z4014 u62 62),(R u85 Z1104 85)⟩,⟨(R (R Z1390 u75 75) u92 92),Z2675,Z4089,(R (R Z1390 u75 75) u92 92)⟩⟩,⟨⟨(R u1 Z421 1),Z1800,(R Z3210 u122 122),(R u1 Z421 1)⟩,⟨Z954,Z2022,Z3773,Z954⟩,⟨(R u85 Z1156 85),Z2383,Z4034,(R u85 Z1156 85)⟩,⟨Z1533,(R u101 (R u85 Z2736 85) 101),(R Z4115 u112 112),Z1533⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1659,(R (R Z2856 u120 120) u127 127),Z4141⟩,⟨Z532,(R u37 Z1873 37),Z3372,Z532⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),Z2117,(R Z3913 u72 72),(R (R (R Z1014 u28 28) u52 52) u148 148)⟩,⟨(R u57 Z1245 57),Z2548,(R Z4056 u112 112),(R u57 Z1245 57)⟩⟩,⟨⟨(R u65 Z70 65),Z1734,(R u121 Z2938 121),(R u65 Z70 65)⟩,⟨(R u85 (R u65 Z862 65) 85),(R u37 Z1907 37),Z3521,(R u85 (R u65 Z862 65) 85)⟩,⟨(R u85 Z1065 85),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3997,(R u85 Z1065 85)⟩,⟨(R (R Z1337 u92 92) u122 122),(R (R (R Z2616 u52 52) u59 59) u179 179),(R Z4076 u96 96),(R (R Z1337 u92 92) u122 122)⟩⟩,⟨⟨Z160,Z1773,(R (R (R Z3102 u92 92) u108 108) u122 122),Z160⟩,⟨Z924,(R u37 Z1970 37),Z3651,Z924⟩,⟨(R u85 Z1109 85),Z2330,Z4020,(R u85 Z1109 85)⟩,⟨(R u21 Z1449 21),Z2682,Z4098,(R u21 Z1449 21)⟩⟩,⟨⟨(R u14 Z465 14),Z1813,(R (R (R u63 (R Z3232 u59 59) 63) u64 64) u191 191),(R u14 Z465 14)⟩,⟨Z962,(R u56 Z2028 56),Z3823,Z962⟩,⟨Z1182,(R u63 Z2390 63),Z4038,Z1182⟩,⟨(R u63 Z1557 63),(R u56 Z2766 56),Z4119,(R u63 Z1557 63)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u37 (R u1 Z1678 1) 37),(R (R (R u56 (R Z2884 u52 52) 56) u64 64) u184 184),Z4148⟩,⟨(R (R Z669 u69 69) u78 78),(R u37 (R Z1888 u5 5) 37),Z3430,(R (R Z669 u69 69) u78 78)⟩,⟨(R Z1036 u92 92),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3982,(R Z1036 u92 92)⟩,⟨(R u121 Z1265 121),(R (R (R Z2565 u52 52) u58 58) u178 178),Z4060,(R u121 Z1265 121)⟩⟩,⟨⟨(R u1 Z92 1),Z1750,(R u121 Z2942 121),(R u1 Z92 1)⟩,⟨Z883,(R u37 Z1913 37),Z3559,Z883⟩,⟨(R u85 (R Z1075 u69 69) 85),(R (R Z2218 u75 75) u108 108),Z4002,(R u85 (R Z1075 u69 69) 85)⟩,⟨Z1355,Z2626,Z4081,Z1355⟩⟩,⟨⟨(R u76 Z182 76),Z1785,(R u63 (R u57 Z3118 57) 63),(R u76 Z182 76)⟩,⟨Z930,(R u101 Z1987 101),Z3668,Z930⟩,⟨(R u21 Z1131 21),(R u14 Z2342 14),Z4024,(R u21 Z1131 21)⟩,⟨Z1500,Z2689,Z4104,Z1500⟩⟩,⟨⟨(R u14 Z477 14),Z1819,(R (R (R (R Z3314 u96 96) u112 112) u120 120) u127 127),(R u14 Z477 14)⟩,⟨Z970,Z2033,(R Z3899 u72 72),Z970⟩,⟨Z1193,(R u79 Z2421 79),Z4042,Z1193⟩,⟨(R u63 Z1566 63),Z2797,Z4125,(R u63 Z1566 63)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u101 (R u65 Z1704 65) 101),(R u57 Z2925 57),Z4157⟩,⟨(R u80 (R u79 Z753 79) 80),(R u101 Z1894 101),Z3495,(R u80 (R u79 Z753 79) 80)⟩,⟨(R Z1040 u92 92),(R (R Z2164 u108 108) u122 122),Z3986,(R Z1040 u92 92)⟩,⟨(R u121 Z1277 121),(R Z2589 u122 122),(R Z4067 u96 96),(R u121 Z1277 121)⟩⟩,⟨⟨(R u65 Z117 65),Z1755,(R u121 Z3027 121),(R u65 Z117 65)⟩,⟨Z898,(R u101 Z1936 101),Z3613,Z898⟩,⟨(R u21 Z1081 21),(R Z2222 u75 75),Z4007,(R u21 Z1081 21)⟩,⟨(R (R (R Z1365 u28 28) u59 59) u155 155),Z2643,(R Z4085 u112 112),(R (R (R Z1365 u28 28) u59 59) u155 155)⟩⟩,⟨⟨(R (R Z379 u16 16) u136 136),Z1796,(R Z3205 u122 122),(R (R Z379 u16 16) u136 136)⟩,⟨Z943,(R u101 Z2000 101),Z3756,Z943⟩,⟨(R u21 Z1142 21),Z2372,Z4028,(R u21 Z1142 21)⟩,⟨Z1511,(R u37 (R u21 Z2710 21) 37),Z4108,Z1511⟩⟩,⟨⟨(R u76 Z489 76),(R (R (R Z1842 u44 44) u52 52) u164 164),Z3319,(R u76 Z489 76)⟩,⟨Z982,(R u57 Z2070 57),(R (R Z3903 u72 72) u96 96),Z982⟩,⟨Z1199,(R (R (R (R Z2458 u16 16) u44 44) u64 64) u176 176),Z4047,Z1199⟩,⟨(R u79 Z1596 79),(R u63 (R u56 Z2811 56) 63),Z4130,(R u79 Z1596 79)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
