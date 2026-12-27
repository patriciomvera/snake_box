import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1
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
private def s2732114 : Store4 := (node (node (node (node (node (lf 57349) (lf 12684992653) (lf 14698602707) (lf 1148555359906676926)) (node (lf 110512261243017) (lf 104465954128022) (lf 4501428942933745877018) (lf 3309885)) (node (lf 1252047976952643590) (lf 55530236715013) (lf 130307497435301) (lf 125353990062096)) (node (lf 125905692598437) (lf 181425459019852) (lf 140203773452463) (lf 139652204838996))) (node (node (lf 10000343173) (lf 16040452263) (lf 52232641470535) (lf 3293443)) (node (lf 1812127763) (lf 4094124083) (lf 12839366271999003951132) (lf 3162443)) (node (lf 88520954929301) (lf 1026937276964839556) (lf 127008828350631) (lf 98966515908636)) (node (lf 11342766215) (lf 13758931085) (lf 1007667) (lf 11342766215))) (node (node (lf 10134560903) (lf 797232803100295312) (lf 123709622509781) (lf 3227927)) (node (lf 29139004497941) (lf 4094124061) (lf 140202833862863) (lf 3293533)) (node (lf 119859250946194) (lf 118210990497927) (lf 128108608430249) (lf 1884262)) (node (lf 101716705222823) (lf 14966972559) (lf 140754200232120) (lf 101716705222823))) (node (node (lf 40133852274697) (lf 32988906012692) (lf 136904298930377) (lf 3162411)) (node (lf 86321931657349) (lf 1432213954964701230) (lf 9445746397715736690848) (lf 3244399)) (node (lf 123705863905425) (lf 43985364631560) (lf 1941677) (lf 125356405981236)) (node (lf 12483674284) (lf 114912724066449) (lf 16779149500) (lf 12483674284)))) (node (node (node (lf 1106053) (lf 1433647) (lf 1744981) (lf 17249067257)) (node (lf 86321394720901) (lf 12416622761) (lf 14698569883) (lf 3350935)) (node (lf 118207768879239) (lf 11953940561512800755716) (lf 1062975421309026468) (lf 92369177608216)) (node (lf 125906229436549) (lf 14631420108) (lf 17248919785) (lf 136353804124246))) (node (node (lf 13221601413) (lf 3288719401) (lf 51682885648454) (lf 3178761)) (node (lf 12013707411) (lf 8254906427) (lf 53332690001999) (lf 3293515)) (node (lf 119307817394325) (lf 56630687899719) (lf 1044962122311188646) (lf 123155772080156)) (node (lf 1035923583082487942) (lf 5436465223) (lf 67076786634802) (lf 1035923583082487942))) (node (node (lf 13355901063) (lf 1378133375302656018) (lf 123709622509769) (lf 3244315)) (node (lf 46732801155093) (lf 4094009373) (lf 1144037465621479630) (lf 3244383)) (node (lf 51131384569869) (lf 127007486173319) (lf 136904835899561) (lf 109962437656616)) (node (lf 6789194545579406164104) (lf 53331750395977) (lf 8523833435) (lf 6789194545579406164104))) (node (node (lf 79791760605864921497911300) (lf 103916265447573) (lf 9150593986187843240136) (lf 3309867)) (node (lf 117108257235077) (lf 4228358193) (lf 194620404039779) (lf 3252619)) (node (lf 29140078370853) (lf 119311039013061) (lf 15906480301) (lf 116561655005256)) (node (lf 3288702989) (lf 123709085524113) (lf 69827243663423) (lf 3288702989)))) (node (node (node (lf 1089541) (lf 4228243495) (lf 46734747664404) (lf 2105569)) (node (lf 113261375774854) (lf 16711622825) (lf 51133398294557) (lf 3260741)) (node (lf 963853893275631750) (lf 125908377215173) (lf 61029808365607) (lf 117657945423896)) (node (lf 1368103) (lf 7315529805) (lf 1153052362330144976) (lf 136354475212896))) (node (node (lf 7231862348606289805445) (lf 3288670225) (lf 119311441748167) (lf 3178765)) (node (lf 7748434236364146507923) (lf 16845873339) (lf 69825364418639) (lf 3244369)) (node (lf 7969714099905612644488) (lf 56630687883271) (lf 136904835916005) (lf 139648446742556)) (node (lf 26940786663433) (lf 7449731143) (lf 1859795) (lf 26940786663433))) (node (node (lf 13745036271623) (lf 1532083) (lf 119311441666201) (lf 3309861)) (node (lf 83417800140907063963435012) (lf 12685107357) (lf 53332622934096) (lf 3228003)) (node (lf 103914654638229) (lf 1035945575865442438) (lf 15638012073) (lf 125355600674856)) (node (lf 8560118009301034123400) (lf 12396644407632502292496) (lf 2056411) (lf 8560118009301034123400))) (node (node (lf 110511187370119) (lf 846777897163571348) (lf 9150593986187708924056) (lf 3244337)) (node (lf 117110136348821) (lf 4161241136) (lf 55531981545509) (lf 3309947)) (node (lf 55528088969221) (lf 7969930299079227113608) (lf 1648378493358686254) (lf 126457259802696)) (node (lf 7315234853) (lf 5839167571) (lf 69827176546366) (lf 7315234853)))) (node (node (node (lf 2483200005) (lf 11879702695) (lf 972894631594852500) (lf 3195139)) (node (lf 97317584773257) (lf 136901614182553) (lf 51132995575837) (lf 3211591)) (node (lf 1677901844) (lf 125907840311429) (lf 60480052543526) (lf 136349643374616)) (node (lf 1324114368627269638) (lf 7315628109) (lf 1153052362061512880) (lf 139653278580836))) (node (node (lf 4764803079) (lf 11879702673) (lf 999917878962176150) (lf 3227925)) (node (lf 46730922074131) (lf 16845856923) (lf 123710025195735) (lf 3178845)) (node (lf 7969822190145161560200) (lf 118211393167559) (lf 15638257865) (lf 1736788)) (node (lf 22542538801160) (lf 16040730831) (lf 2039929) (lf 22542538801160))) (node (node (lf 13745036271621) (lf 33538661834789) (lf 123709622493337) (lf 3227943)) (node (lf 117108257235091) (lf 851282596235411612) (lf 1153045214564909264) (lf 3195245)) (node (lf 846764701413179532) (lf 44535120453641) (lf 1941733) (lf 109963242962996)) (node (lf 163831125229612) (lf 123709085573265) (lf 16846119099) (lf 163831125229612))) (node (node (lf 110511187370117) (lf 12416606375) (lf 8255152219) (lf 3178813)) (node (lf 1237015) (lf 46734412161093) (lf 55531914428452) (lf 98965710602256)) (node (lf 10773132750418941878276) (lf 8560262142083443753096) (lf 16040911023) (lf 123159530176596)) (node (lf 15906250925) (lf 5839151123) (lf 1153061709118554334) (lf 15906250925))))) (node (node (node (node (lf 155653) (lf 15906349229) (lf 14430134419) (lf 17249067257)) (node (lf 7379454313395251101828) (lf 101167016493206) (lf 14967070931) (lf 3162431)) (node (lf 10268893331) (lf 55531042086981) (lf 1062977070778040516) (lf 139647641436176)) (node (lf 99517145063557) (lf 1695949) (lf 1144045712428351662) (lf 123159664394326))) (node (node (lf 11074084997) (lf 12819226767) (lf 52232641470487) (lf 3318163)) (node (lf 3422740499) (lf 8254890043) (lf 1826911) (lf 3195211)) (node (lf 88520954929289) (lf 1630279) (lf 131407143297191) (lf 109961632350236)) (node (lf 15503532199) (lf 15906480269) (lf 811091) (lf 15503532199))) (node (node (lf 13355786375) (lf 1466419) (lf 119311441764553) (lf 3277079)) (node (lf 46731190542357) (lf 33539064504349) (lf 140202699612375) (lf 3342685)) (node (lf 1286173) (lf 127007083520135) (lf 16712016101) (lf 2031736)) (node (lf 101716705222821) (lf 1712209) (lf 136904768684216) (lf 101716705222821))) (node (node (lf 40134926016521) (lf 29140413874196) (lf 123709622395033) (lf 3195179)) (node (lf 99516339658901) (lf 17114325179) (lf 1153045214162190496) (lf 3285391)) (node (lf 88521156264080) (lf 43985364615176) (lf 15906480301) (lf 126455917625396)) (node (lf 1417261) (lf 15101206733) (lf 17181802684) (lf 1417261)))) (node (node (node (lf 1204357) (lf 3288719399) (lf 51132995510293) (lf 17249067233)) (node (lf 95118293082253) (lf 12416622745) (lf 1126021967331868826) (lf 3178821)) (node (lf 14429659287) (lf 11953940565911115702276) (lf 1062977070777794724) (lf 98966247473176)) (node (lf 810742502202318980) (lf 1679437) (lf 15906709681) (lf 139652339056726))) (node (node (lf 11074183301) (lf 3288719377) (lf 51682885648406) (lf 3211529)) (node (lf 14161191059) (lf 12819341499) (lf 69825498701911) (lf 3342667)) (node (lf 119307817394313) (lf 47833655336967) (lf 1071984270166769830) (lf 125354795368476)) (node (lf 1384489) (lf 6376005711) (lf 2056419) (lf 1384489))) (node (node (lf 13356032135) (lf 1482931) (lf 136904298930391) (lf 3277083)) (node (lf 46731190509573) (lf 33538661785629) (lf 1144036915530088654) (lf 3318163)) (node (lf 270231922305826828) (lf 127008023044231) (lf 128108474212521) (lf 116559507521576)) (node (lf 8560118009301034123428) (lf 53331750395921) (lf 8523833403) (lf 8560118009301034123428))) (node (node (lf 92918464454791) (lf 101716973625493) (lf 8265118743802991411352) (lf 3326251)) (node (lf 117110136316053) (lf 4161241136) (lf 15504023779) (lf 3162491)) (node (lf 55528357437477) (lf 128107668906181) (lf 1957999) (lf 117661166649416)) (node (lf 7315267629) (lf 14027399313) (lf 69827243532351) (lf 7315267629)))) (node (node (node (lf 1409359877) (lf 7449468967) (lf 50583239688212) (lf 17249018081)) (node (lf 1187857) (lf 16711622809) (lf 53332555767885) (lf 3293509)) (node (lf 1253401) (lf 117111478853765) (lf 56631493189671) (lf 123155503644696)) (node (lf 56628003282983) (lf 5436448781) (lf 1153052362330144944) (lf 139653010145376))) (node (node (lf 1105927) (lf 11215841098488869093392) (lf 122610110881991) (lf 3326221)) (node (lf 1220629) (lf 12819325083) (lf 12913153249393756520526) (lf 3260753)) (node (lf 7969822190145161576596) (lf 12027664488512367419398) (lf 128108608659657) (lf 1376296)) (node (lf 26940786647049) (lf 7449862223) (lf 1859763) (lf 26940786647049))) (node (node (lf 22541666164743) (lf 1466515) (lf 136903762043033) (lf 3326245)) (node (lf 83418980840616371454885892) (lf 12685058221) (lf 6510329948) (lf 3309923)) (node (lf 103914654638221) (lf 1646665) (lf 9150634525732254580904) (lf 126455112319016)) (node (lf 385069) (lf 123709085573321) (lf 2056379) (lf 385069))) (node (node (lf 110512261111943) (lf 828761849185206420) (lf 1794139) (lf 3195187)) (node (lf 117110136283269) (lf 507952) (lf 59930162274341) (lf 83572547584016)) (node (lf 55528894341157) (lf 8560226109437932765320) (lf 1648386740299874350) (lf 136352864600136)) (node (lf 7315365933) (lf 6107603027) (lf 69827176415294) (lf 7315365933)))) (node (node (node (lf 4630683653) (lf 12819243183) (lf 117112082825364) (lf 3227907)) (node (lf 7674638247921714299016) (lf 1116994424494424216) (lf 12839366271999406669852) (lf 3227975)) (node (lf 13745371906056) (lf 125908377182341) (lf 56631426072614) (lf 139648178307096)) (node (lf 11745435815) (lf 3984911095072614285324) (lf 1153051262549885104) (lf 136354877866086))) (node (node (lf 2617434119) (lf 11879686313) (lf 972895731106496662) (lf 3277077)) (node (lf 46731190509587) (lf 9224227824150620029082) (lf 140202833862875) (lf 3195229)) (node (lf 1270046982634954770) (lf 127007486189767) (lf 15638257833) (lf 1753174)) (node (lf 26391030841352) (lf 14966972615) (lf 141303956054201) (lf 26391030841352))) (node (node (lf 22541666164741) (lf 29140480991253) (lf 136903762026697) (lf 3260711)) (node (lf 99516339626131) (lf 1564735) (lf 1013431976446263456) (lf 3309933)) (node (lf 88521223381137) (lf 44535120437257) (lf 15906676941) (lf 116560312827956)) (node (lf 1433773) (lf 14027448465) (lf 17181917420) (lf 1433773))) (node (node (lf 110512261111941) (lf 12819308711) (lf 6376087635) (lf 3195197)) (node (lf 47830433718291) (lf 55530505183301) (lf 59380406452260) (lf 109960827043856)) (node (lf 10773348923201055662084) (lf 647245) (lf 17114718415) (lf 125358553464916)) (node (lf 12684992677) (lf 14430150867) (lf 1153061709118554302) (lf 12684992677))))) (node (node (node (node (lf 155655) (lf 15906218125) (lf 14698569875) (lf 2105599)) (node (lf 1155085) (lf 104465954029718) (lf 16846151899) (lf 3211583)) (node (lf 118207768879251) (lf 55531042021381) (lf 1062977070778040484) (lf 85772107743256)) (node (lf 125906229469349) (lf 1794253) (lf 17248936173) (lf 125358687682646))) (node (node (lf 13221568645) (lf 16040583343) (lf 47834326425623) (lf 3326211)) (node (lf 5570224147) (lf 4228341811) (lf 53332690034775) (lf 3244363)) (node (lf 119307817394327) (lf 47834058006599) (lf 1071984270166999238) (lf 116558702215196)) (node (lf 15503581351) (lf 1062963875027648652) (lf 811059) (lf 15503581351))) (node (node (lf 11208351879) (lf 3959857203) (lf 136903762043093) (lf 3293463)) (node (lf 29138736029701) (lf 4094074925) (lf 140202699579599) (lf 3162463)) (node (lf 51131384569883) (lf 127008023109831) (lf 15638241481) (lf 2080894)) (node (lf 101716168319113) (lf 53331750412361) (lf 1153058409375531192) (lf 101716168319113))) (node (node (lf 40134926082057) (lf 32988905898004) (lf 136904298930329) (lf 3244331)) (node (lf 117108525703317) (lf 17114325167) (lf 1859683) (lf 3309935)) (node (lf 123156108116112) (lf 119311039013063) (lf 15906676941) (lf 136351522422836)) (node (lf 3288703013) (lf 123709085556881) (lf 2089087) (lf 3288703013)))) (node (node (node (lf 1204359) (lf 4228259887) (lf 50583239802948) (lf 2105593)) (node (lf 112710479126669) (lf 16711622837) (lf 53332555817045) (lf 3195205)) (node (lf 14429642899) (lf 117111747322053) (lf 1892455) (lf 109961363914776)) (node (lf 1026915284316102788) (lf 5436448837) (lf 17248919761) (lf 125359358771296))) (node (node (lf 13221666949) (lf 3288703017) (lf 47834259308566) (lf 3293449)) (node (lf 14161207443) (lf 12685107379) (lf 69825498701903) (lf 3178833)) (node (lf 119309428072601) (lf 56629748359175) (lf 1071983720075411622) (lf 126454307012636)) (node (lf 26940786663461) (lf 7449747535) (lf 2056403) (lf 26940786663461))) (node (node (lf 7305658333200028598407) (lf 12550840499) (lf 123709622509721) (lf 3178789)) (node (lf 46732801187861) (lf 11658617006051033448476) (lf 1843297) (lf 3342687)) (node (lf 414347110381682700) (lf 963883583378350214) (lf 16712016073) (lf 117659019165736)) (node (lf 8560081976655523119240) (lf 53331750363153) (lf 1702429936633724986) (lf 8560081976655523119240))) (node (node (lf 110510650499207) (lf 103915996881045) (lf 9150593986187843240088) (lf 3178801)) (node (lf 99516339626117) (lf 4161241136) (lf 15436906723) (lf 3187075)) (node (lf 29139809902597) (lf 119310502109321) (lf 69826438291535) (lf 123158724870216)) (node (lf 4094009381) (lf 15101206673) (lf 69826438225983) (lf 4094009381)))) (node (node (node (lf 2483101701) (lf 4228243471) (lf 118761551708356) (lf 3162371)) (node (lf 44533509398537) (lf 101716973658265) (lf 53332555767837) (lf 3342661)) (node (lf 13745439023113) (lf 125907571875973) (lf 61029808136231) (lf 125354526933016)) (node (lf 56627600613383) (lf 6241755205) (lf 1071986469257216176) (lf 126459138850916))) (node (node (lf 1543577607) (lf 97318524493969) (lf 119311441649815) (lf 3178773)) (node (lf 15944596496403) (lf 16845889723) (lf 12913288357932669026382) (lf 3293521)) (node (lf 7969822186296669536392) (lf 12027736546106405347334) (lf 128108608659625) (lf 1474612)) (node (lf 216195324652584968) (lf 14027448519) (lf 1728691) (lf 216195324652584968))) (node (node (lf 40133852209159) (lf 12550824083) (lf 123709622493385) (lf 3162407)) (node (lf 86321931657363) (lf 12685058205) (lf 6510329936) (lf 3342691)) (node (lf 846764701413228692) (lf 44535120453701) (lf 1941613) (lf 136350717116456)) (node (lf 483373) (lf 14027448521) (lf 17114816731) (lf 483373))) (node (node (lf 84122371432581) (lf 846776247694688404) (lf 6376104027) (lf 3227955)) (node (lf 6641530511650192507012) (lf 491568) (lf 59380406698052) (lf 85771570872336)) (node (lf 55528357404677) (lf 8560262138234951729288) (lf 17114718439) (lf 139651399532616)) (node (lf 11879686309) (lf 5704933395) (lf 69826371108926) (lf 11879686309)))) (node (node (node (lf 4630814725) (lf 12819226791) (lf 118761551593620) (lf 3252619)) (node (lf 1543675923) (lf 1531963) (lf 12839366271999406604316) (lf 3293511)) (node (lf 1677901832) (lf 954875284611965060) (lf 60480052314150) (lf 1277980)) (node (lf 96218610196615) (lf 15906513101) (lf 1007715) (lf 139653412798566))) (node (node (lf 4764917767) (lf 11879686289) (lf 999917878962077846) (lf 3162391)) (node (lf 46732801122323) (lf 1548349) (lf 123710025162959) (lf 3244381)) (node (lf 1270064576834265106) (lf 113812943986823) (lf 136904835915977) (lf 1835104)) (node (lf 26391030824968) (lf 16040714439) (lf 140754200363224) (lf 26391030824968))) (node (node (lf 40133852209157) (lf 33538661720085) (lf 119311307448473) (lf 3309863)) (node (lf 117108525670547) (lf 8523341883) (lf 1153045214564909216) (lf 3342701)) (node (lf 123705863938201) (lf 43985364631620) (lf 15906676909) (lf 117659824472116)) (node (lf 1532077) (lf 123709085556937) (lf 140754267504828) (lf 1532077))) (node (node (lf 92919001391241) (lf 12416508055) (lf 8255168603) (lf 3244349)) (node (lf 47830433718279) (lf 55531042054213) (lf 130307497681061) (lf 116557896908816)) (node (lf 10773348927599370608644) (lf 745549) (lf 17114718383) (lf 126458065109076)) (node (lf 11611185293) (lf 14698586323) (lf 1153061709118423230) (lf 11611185293))))) (node (node (node (node (lf 141838207991812) (lf 8707709976289488437388) (lf 981902380739747986) (lf 17249067233)) (node (lf 9887797121270329483268) (lf 104465551376534) (lf 14967070875) (lf 3277119)) (node (lf 10268893319) (lf 11953868503918762827780) (lf 1044961022799544484) (lf 1245208)) (node (lf 125906229502117) (lf 1794255) (lf 17248936113) (lf 126458199326806))) (node (node (lf 11074117765) (lf 1450033) (lf 52232641372183) (lf 3350935)) (node (lf 10134659219) (lf 4228341787) (lf 69825498701915) (lf 3260747)) (node (lf 101715631349909) (lf 56630151028807) (lf 1071984270166999206) (lf 117658213859356)) (node (lf 15503515783) (lf 1695823) (lf 679987) (lf 15503515783))) (node (node (lf 11208417415) (lf 3557187603) (lf 119311441764505) (lf 3326231)) (node (lf 46730922074117) (lf 4094074909) (lf 1008928926708973774) (lf 3211615)) (node (lf 51131384569877) (lf 118211393151111) (lf 15638241449) (lf 98967321215016)) (node (lf 128105521160357) (lf 53331750412305) (lf 2056315) (lf 128105521160357))) (node (node (lf 79791760533807327459983364) (lf 103916265447589) (lf 136903761928345) (lf 3260715)) (node (lf 99516071190661) (lf 139650796044462) (lf 6913040483) (lf 3342703)) (node (lf 1351717) (lf 119310502125705) (lf 15906676909) (lf 139650057355316)) (node (lf 4094042157) (lf 15101206729) (lf 69827243663455) (lf 4094042157)))) (node (node (node (lf 9798992004) (lf 7449485359) (lf 50583239802900) (lf 17249018081)) (node (lf 918828892453707908) (lf 12416524441) (lf 53332555816989) (lf 3227973)) (node (lf 14429642887) (lf 125907840344261) (lf 61029808365639) (lf 116558433779736)) (node (lf 1026919682631049348) (lf 6241787981) (lf 17248919729) (lf 126458870415456))) (node (node (lf 13221798021) (lf 3288702993) (lf 51682885550102) (lf 3326217)) (node (lf 14161240211) (lf 12685107355) (lf 69825364451415) (lf 3211601)) (node (lf 6789122479188201341064) (lf 56630687948871) (lf 15638257893) (lf 136349911810076)) (node (lf 22542605918217) (lf 6375989319) (lf 2056371) (lf 22542605918217))) (node (node (lf 1122313) (lf 12148170899) (lf 136903762043081) (lf 3227941)) (node (lf 46732801122309) (lf 12685107381) (lf 53332690051153) (lf 3162467)) (node (lf 103914654638235) (lf 1035941177416278150) (lf 16712016041) (lf 123156577386536)) (node (lf 8560118005452542083208) (lf 12396576851988690042896) (lf 2089211) (lf 8560118005452542083208))) (node (node (lf 92919001325703) (lf 846777897163571364) (lf 9150593986187843141784) (lf 3211569)) (node (lf 117108525670533) (lf 507964) (lf 1876069) (lf 3219847)) (node (lf 55528894308389) (lf 8560262142083443769540) (lf 69826438291503) (lf 125357748158536)) (node (lf 3020201997) (lf 1728595) (lf 69827176546398) (lf 3020201997)))) (node (node (node (lf 4630585349) (lf 7449600047) (lf 118761551708308) (lf 3187075)) (node (lf 360314359609671688) (lf 136901614280857) (lf 53332555702301) (lf 3162439)) (node (lf 13745371906056) (lf 125908377247941) (lf 60480052543558) (lf 126454038577176)) (node (lf 1324083581899038726) (lf 7315497029) (lf 1153052362329948336) (lf 136354743648356))) (node (node (lf 2617319431) (lf 11879702697) (lf 999917878962176198) (lf 3195157)) (node (lf 29138736029715) (lf 12550824091) (lf 12913288357382577635406) (lf 3342673)) (node (lf 7969822190145161576584) (lf 12027736550504854511622) (lf 16712016103) (lf 1638472)) (node (lf 26391030841380) (lf 14966989007) (lf 137454121795762) (lf 26391030841380))) (node (node (lf 40134925950983) (lf 1482805) (lf 136904298930389) (lf 3211559)) (node (lf 99516071190675) (lf 12684992669) (lf 6510313552) (lf 3178861)) (node (lf 846763051944411276) (lf 40136939708425) (lf 200118431744044) (lf 139649252048936)) (node (lf 483375) (lf 15101206735) (lf 17114816699) (lf 483375))) (node (node (lf 92919001325701) (lf 846777897163456660) (lf 6241869907) (lf 3309875)) (node (lf 7822122132367603810436) (lf 1613893) (lf 59380406698020) (lf 1179664)) (node (lf 55528894275589) (lf 8560262142083443769480) (lf 16040911055) (lf 117661971955796)) (node (lf 12685025453) (lf 6107619411) (lf 140203773386943) (lf 12685025453)))) (node (node (node (lf 9463472261) (lf 11745419407) (lf 1761367) (lf 3260675)) (node (lf 3422724115) (lf 4228358203) (lf 12839352759550854397980) (lf 3342663)) (node (lf 1677885448) (lf 1026932878649892996) (lf 128108608413863) (lf 92369446043676)) (node (lf 127005338443943) (lf 15906480325) (lf 1007699) (lf 139654620758136))) (node (node (lf 4765048839) (lf 11879653521) (lf 999917328870719638) (lf 3211543)) (node (lf 15944596496389) (lf 4094124085) (lf 140202833862871) (lf 3277149)) (node (lf 102265051635858) (lf 127008023060679) (lf 136904835915945) (lf 1867876)) (node (lf 92919941079177) (lf 16040845519) (lf 140754200363192) (lf 92919941079177))) (node (node (lf 22541666230281) (lf 32988906012708) (lf 136903762026649) (lf 3326247)) (node (lf 117110136283283) (lf 8523341871) (lf 1153045214564843680) (lf 3211631)) (node (lf 123705863938193) (lf 40136872591368) (lf 1941709) (lf 123157382692916)) (node (lf 1532079) (lf 14027432137) (lf 17181917372) (lf 1532079))) (node (node (lf 110511187435657) (lf 104465954128038) (lf 6376087579) (lf 3277117)) (node (lf 1252013892092182534) (lf 46734143692805) (lf 128108474179749) (lf 117657408552976)) (node (lf 99517413531813) (lf 745551) (lf 16040714415) (lf 136353669906516)) (node (lf 15906218149) (lf 14295916691) (lf 1153061708313116862) (lf 15906218149))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x10a23d0c3290851 0x17823d1c32f0952 0x32408c47a5857a 0x1ea612582808f4f) (w 0x17ca3d5c3f10855 0x32413047ad8b3e 0x1ec6194835e8f5f 0x149a3d9c329085d)) (q (w 0x16b42fc47b58b66 0x1564016831e8f6f 0x17442ed8415082e 0x169c21547b987fa) (w 0x176c2d684168f77 0x1efe2e785da8f7b 0x10f23e0c3f1081d 0x10623e1c4bd0672))) (q (q (w 0x30413047c58626 0x196a3e3c5a7058e 0x180c3df465b8dc6 0x1f2e2ac87608f93) (w 0x1d6a3e6c4e70a2d 0x1f3e3b2875908b6 0x1f4623384650ed9 0x1f443c884630ee5)) (q (w 0x1c3423087128fa3 0x1d6a3e8c7d10e32 0x105a3e9c75908ba 0x15643df47d581d6) (w 0x1f663ab87510faf 0x13623edc6ef0d45 0x173c2ef47dd87ce 0x173c16985de8fbf)))) (q (q (q (w 0x16f23f1c6070fc3 0x168c27c47e58c06 0x1fa62a587148fcf 0x14a23f5c5590a05) (w 0xcfc21d47ed867e 0x1fc62cf85ee8fdf 0x1e4a3f9c30d0829 0x17723fac77508c6)) (q (w 0x181c3ef47f78b9e 0x1fee2a685c48ff3 0x1ff639080eb0e49 0x138a186c30d0839) (w 0x118c39447ff87ce 0x15642f148018e46 0x188e31186449007 0x19163b380eb0f01))) (q (q (w 0xe0433486cb0d51 0x15f40f0480583b2 0x20260d08282900f 0x3a405c24f04e1) (w 0xaf42ef480d8682 0x19aa408c14b101f 0x105a335c1d90c4e 0x12c0e7481387f6)) (q (w 0x205e0d08284902b 0x13e2026c1a10099 0xb542ef48198b4a 0x190637486409037) (w 0x1ff407180e50eb5 0xa2c14787468ffb 0x191e3138646903b 0x178a40fc1f503c1))))) (q (q (q (q (w 0x119c3c448218abe 0x114c3b5482388a2 0x9c2411c8230ee6 0x66c142482585aa) (w 0xb8e17181e0904f 0x178a414c15d0e79 0xfc4208482b8aaa 0x20be2e485f2905b)) (q (w 0x122a418c5b50505 0x169c20848338ba2 0x19a633481d8906b 0x20de2b0823b0b35) (w 0x209241cc7ad0855 0x40c00748258496 0xb1c130483b820e 0x20fe0b78264907b))) (q (q (w 0x1bda03fc07f0261 0xa3438548418462 0xa4c38748438526 0x211e2ec85b6908b) (w 0x16f2424c0b304c9 0x213622d884b8c1a 0x10a2427c5a704c1 0x12ac26948518956)) (q (w 0xe043ed86de90a7 0x17e242ac2df0ae2 0x18c37948578b9e 0x216e374861a90b3) (w 0x78242ec0070cca 0x5bc0db485f85a6 0x217e167885e90c3 0xe04003885b0d49)))) (q (q (q (w 0x218e30685be90b7 0x9ca432c6e90d49 0x159428148678496 0x9542e985b690d3) (w 0xb4416b81e084ab 0x24610f809090d7 0x189210fc16f09f1 0x93c05846258c4e)) (q (w 0x10342d184f48c4f 0x21be0fd81e090db 0x202a438c2510b6d 0x9440f040db81b6) (w 0x3b607688249017 0x103a439c5d10b6d 0x214243ac495019a 0x17441c448778646))) (q (q (w 0x21ee1b2859890f3 0xe2243ec0c9081d 0x16642c983b50ac6 0x16640fc859090ff) (w 0x220622285bc83f3 0x16622ebc5d703c1 0x21ee43d834d076a 0x472441c06506c1)) (q (w 0xbf4206488581f2 0x22260618720910f 0x186e30e861b000d 0x103a30ec2fd0825) (w 0x47a445c2630b4e 0x1941af488d80ca 0x224602f811c911f 0x1d82423c401108d)))))) (q (q (q (q (q (w 0x1b9a449c75905fa 0x3e408c48958cd6 0x6944058280912f 0x226e125826e9133) (w 0x76244ec19f03c1 0xa34433485d90ba 0x199633281d8913f 0x21c2352c6a50701)) (q (w 0x7e410c81e10ba6 0x16bc13a48a18b32 0x47a451c2d51036 0x156428248a5809e) (w 0x22a61738280914f 0x9c2455c02b04e1 0x32413148ad83f6 0x22260648888915f))) (q (q (w 0x1ea2458c28d1135 0x159c28248b3851a 0x21fc0fb85e2916b 0x174c1c481e10ad2) (w 0x9e42b4c5b70ba2 0x147c21c88630b76 0x6941a285210a46 0x21fe218884a8b77)) (q (w 0x212c21984350b75 0x17ca219c51f10fe 0x124c20645bb8b42 0x185c30a800690ff) (w 0x185e064811e8c2b 0x134a45bc495081d 0x3e421748b9892a 0x22f605981189177)))) (q (q (q (w 0xbd245fc5cf0bf5 0x16b42ef88c1857a 0x148c2cc82271142 0x16f423583650a42) (w 0x1024219851f0c1a 0xfc42164433899a 0x231610182d89187 0x85c2b882dd1129)) (q (w 0x16f244ac5ef0be6 0x12c43dc41f10f6 0x1cfa463c5230a3e 0x16442ac873510c2) (w 0x2142464c2270322 0x1d5c450c8a107de 0xc8c1a683b51192 0x12c13d88bf083e))) (q (q (w 0xd944508780876b 0x148419183b508b6 0x22fc14685bd0866 0x148c28f85bf04f6) (w 0x70443d43b5918e 0x16fc291804b076a 0x116c3bb41c18a3e 0x10c42b443b5867e)) (q (w 0x147c266846b068a 0x9e613c85210a46 0xed413c84450e75 0x16f421981a50382) (w 0x6e20e0c51f0b7e 0x13c08e427982de 0x70630681c0876b 0x47a218c31b0a0d))))) (q (q (q (q (w 0x19408e4433818a 0x15a612182808a43 0x47a18dc31b0839 0x194399487b8182) (w 0x2cc20d48a18e6e 0x23260328278918f 0x232e3a684ab0ead 0x704149851f10c5)) (q (w 0x147e22f85c28383 0x10e2466c0cd04c1 0xa4c28f48cf87f6 0xae415b85b68a3f) (w 0xe043ed86c6856f 0x20409c42b9896e 0x1f6e07c842c8273 0x170a468c23105e9))) (q (q (w 0x210a469c4530526 0x168c42848d58226 0x236622f85bc91af 0x16fa46dc4610b79) (w 0x59c13248dd851a 0x238617b841c91bf 0x98c471c5a509ed 0x239e22285c291cb)) (q (w 0x23a621685a30a2d 0x1702475c44b0b81 0x184c2df48ed88ae 0x77417348ef8a6e) (w 0x2408848f183b6 0x22ac45841118016 0x100c21d48ab8496 0x17c37d48f3821a)))) (q (q (q (w 0xbdc28448f580ca 0x1a36377868c91ef 0x63413748f98d5e 0xa0a47dc1dd049a) (w 0x201247ec0490096 0x146a47fc56d0ade 0x13ac29349018b46 0xf5c25e84e09207)) (q (w 0x241e25c84dc920b 0x24262b583230a59 0x242e0c880f90505 0x2cc2ef85af04e1) (w 0xbdc27c490d8822 0x24462ac85dc921f 0x207a489c3290859 0xe74271481f8436))) (q (q (w 0x18963128006873b 0x2456275852f0a51 0xa0a48bc06306c5 0xaac1734919834e) (w 0xb8e17282e29237 0x9fa48ec18904e5 0xb942fd891f8442 0x87414149218b9e)) (q (w 0x784491c24b0f52 0x139c28c49258ba6 0x1ea4491891a924f 0x22b645682729237) (w 0x146a494c2e30f51 0x24b6194892b89ce 0x9c2497c5c70bc1 0x178a498c24b1236))))))) (q (q (q (q (q (q (w 0x248442f493383fe 0x14e41bb49358496 0x2407b493787ce 0x11c13f40f7801a) (w 0x156c18785029273 0x24f627585249277 0x24da49fc4610ff5 0x15f42eb49418686)) (q (w 0x1a3a4a1c5ff0bfa 0x2196184838110ca 0x25162ed85ab0a11 0x7f601381fd0319) (w 0x1f0a022c0450121 0x184c49f40918892 0x22ae14688aa8f87 0x1a310c621000d))) (q (q (w 0x187c00346198c32 0x187e33081d8800f 0x762330c66303b1 0x19d412441d98cce) (w 0x199e33982488cc7 0xe02124c6770491 0x1a8c1c046738d42 0x19de35383808ceb)) (q (w 0xe02350c6a90701 0x1b4427443818d56 0x1a9e36a84e88d47 0x13a2354c6d309d1) (w 0x1bc42e644e98d9e 0x173637585cc8d57 0x18f2341c6ed0d05 0x1bb432a463d8dda)))) (q (q (q (w 0x1a5e37686968cab 0x187a362c6ed0d89 0x1bb4339461f8dda 0x13a637684e88ce7) (w 0x18da2e6c6ed0b99 0x1bbc33d46378dde 0x1aee37786ba8cf7 0x1862367c6ef0db1)) (q (w 0x1bbc33046198dde 0x199e37786668cc3 0x18e233ac6ef0ce9 0x1ba432746398dd2) (w 0x196637486588c9f 0x1a6a347c6e90d1d 0x1ba4331469b8dd2 0x1a8e37486a28cc7))) (q (q (w 0x1aca348c6e30d21 0x1b8c00346b38dc6 0x76637181d8800f 0x18b233bc6e30ced) (w 0x1b2c349462d8d96 0x1a76365869c8d27 0x1b0235ac6cb0d69 0x1b2c31046c18d96)) (q (w 0x1a8636586a08c43 0x197a329c6890ca5 0x1a24317465f8d12 0x18ce34486328c5f) (w 0x1ee2344c8990509 0x169413146cb870a 0x1b4e0b788e48da3 0x1b563db857b0711))))) (q (q (q (q (w 0x97a36cc16f09f5 0xe22371c16f1032 0x157c36a86e98982 0x1b5620b87bd07fa) (w 0x10741ff8313001d 0x91442e46eb882e 0x9840b686ed848e 0x8c0c646ef84ca)) (q (w 0x14a2011c273115a 0x8ec16c46f18346 0x178c2ed859b0ba6 0xa023dbc5470ab2) (w 0xb1c17a47b985c6 0xf9c2a883769033 0x7ac1cb88049133 0x186a472c4f709f2))) (q (q (w 0x10ac21783f90656 0x1e6417e8774927f 0x25260c18272928f 0x684007494b8496) (w 0x253e1eb84d8929b 0x25463ea83ff001d 0x9ba4a9c2f70835 0x23ec12689558056)) (q (w 0x9dc0fe815891f7 0xfd41f9885a92af 0x9824adc05312b3 0x65442e495d906a) (w 0x173c2fe495f8326 0xac0ff818c92c3 0x177c2d7826f04e2 0x23ec13849638bc6)))) (q (q (q (w 0x129c4174965849a 0x259e2f485a8905f 0x47a4b4c5ad0875 0x128c2fc496b817e) (w 0x17b426a496d8ad6 0x25c6003864292df 0x25d601d89738202 0x4740dd80c70172)) (q (w 0x16c4ad4977823e 0x1254061811f081e 0x25e6246840c92b7 0x12344bdc4a709a5) (w 0x25fe0cc81b692fb 0xe224c0c4f10b51 0x59c13a49838986 0x177a4c2c24b0166))) (q (q (w 0x76433f49878ba6 0x1c31d4989859a 0x25ee247897a9317 0x25d2047c3a1011d) (w 0x4740dd80b5017e 0x5c41834975823e 0x16744c6c4f509ee 0x2646017831e931f)) (q (w 0x105a4c9c1f31311 0x2d4310499581e2 0x19417e8362932f 0x266e22184169333) (w 0x6f427d805b060d 0x83410785f0933b 0x83410785f4933f 0x6e401d86149343)))))) (q (q (q (q (q (w 0x31c05c84f3023a 0xf3c207840d00be 0x1b6c33986b507e6 0xe441d585570dae) (w 0x7ac4d1c4d709a6 0x2cc08f49a586a6 0x26a633a86ae934f 0x26a44d5c231079d)) (q (w 0x26be1258274935b 0x14c08e803b0371 0x189435b89aa9363 0x2e44d781671362) (w 0x26b41f9840f0166 0xc14181835305aa 0x134c1d589a510da 0x26a41e749ab89ae))) (q (q (w 0x26ac4ad871c9353 0xc0c26b84d30756 0x155a4adc9a510da 0xe444d2c6730dae) (w 0xfcc44349ab83d6 0xeac0f589ab1346 0x1cda4d1c4d709a6 0x268c43689ad85fa)) (q (w 0x16c0dc495b92b6 0x26ce0f589a49347 0x155a4dac01b09f5 0x189434a49b783d6) (w 0x26ee00d83071373 0x1ce41fd84430871 0x13ec0d9811d01f2 0x26a44dec38d0722)))) (q (q (q (w 0x128c253823106a6 0x181442b49bf8756 0x270e3a085751383 0x26dc4c684e70e8a) (w 0xf3c357868d0d9e 0x26f41a983ab0946 0x6c08f49bd8946 0x26fc11889bc938b)) (q (w 0x26f626984d712b6 0x26c408086470701 0x271e0d2885e937f 0x8a417782dd1009) (w 0x59c0f289af057a 0x474059809d137e 0x1cdc03283c9023e 0x13b24dfc4a70756))) (q (q (w 0x215c12585b70aea 0x1dd41fd85cf0c0a 0x13cc44749c98ed2 0x18f408089b1007a) (w 0x2740f585570dae 0x13ce032811d023e 0x13ec080830112e1 0x47408f809d1362)) (q (w 0x198c332463d80ca 0x271c3ce4971854a 0x272e110885e938f 0x25cc01e8981111d) (w 0x26bc15e82ef12e2 0x11f431e816702e2 0x8a411682b908f6 0x474059809d09e6))))) (q (q (q (q (w 0x272403283c9023e 0x26fc1d584a304ae 0x135c269895b137a 0x256e2b885f089e7) (w 0xf3a4c0c1710371 0x262c06948f991f2 0x26f601e851a9317 0x26fe107820b124d)) (q (w 0x272602d80c7023d 0x25624e6c4e709ed 0x273e20784130606 0xebc4e8c3b30a2d) (w 0x271602d89c493a7 0x47c08e809d0c49 0x26f24eac1b302e2 0x186c33849bd8076))) (q (q (w 0x275e1c683068ce3 0x1dd43ce85390fd9 0x276627384f48fdb 0x268a4dac1711369) (w 0x1b5c36e861513aa 0xdfc1be83ce9347 0xe541cc84fa93ab 0x2e405a849e93b7)) (q (w 0x19dc30d86bf13bb 0xfec4cd49df8d4a 0x263420584f49337 0x9d42d785de931b) (w 0x278e1cc89b293c3 0x124c24b863b01a5 0xbbc16e880503b2 0x2cc04e89af057a)))) (q (q (q (w 0x6cc0b8811d023e 0x8b4114825702ce 0x256a4f2c4ad08ea 0x201433a82dd0dbe) (w 0x276c27b89cd0b3a 0x12b44f189e512b7 0x8b411484f308ea 0x26dc33586dc93cb)) (q (w 0x123424780d293cf 0x26342ce85ee81a7 0x34c40283c5075a 0x764335863b0d2a) (w 0xaf417782dd13ce 0x47c059809d135e 0x59c0d98171023a 0xe3c116822904ae))) (q (q (w 0xb7441741d989aa 0x225231dc9e713c6 0x18ec27b89cd0b3a 0x16744f384f68c77) (w 0xeb42fa85ef05ba 0x13540ec838f0c76 0x8a427989e503b3 0x139c4c6463b845a)) (q (w 0xf42f883610ae2 0x1b7c34782dd0b96 0x19d4352880513be 0xb742e585f2931b) (w 0xae623a82b893cb 0x13d24f4c40b1375 0x1af424f49eb8732 0x27a418380b50d1e)))))))) (q (q (q (q (q (q (q (w 0xcfc29249ed8816 0x27c627389bc93df 0x19d24f9c2d50e39 0xf3c357863701a6) (w 0xa1c30289c681a7 0xaf417782db0496 0xfec20d4637935e 0x25cc4f8863693eb)) (q (w 0x59c04e80b301f2 0x6cc08e811f02e2 0x271c4e588be8c6f 0xaf417782db050e) (w 0x25cc4f8824b13c2 0x5c40b3863701f2 0x47408f809d0166 0xae231bc63b0366))) (q (q (w 0x26dc27d42b993b6 0x1abc34686cf060e 0x135406983cf0172 0x19408c89db0572) (w 0x2772069c11d00b6 0x26dc36d89a30d82 0x34c1bf89ed09f6 0x464032805b0362)) (q (w 0x34e4ed89b1023a 0x13ec4eb848d0ce9 0x1abc34686cf136e 0x662183c9db079e) (w 0x195c4db868d939a 0x27431286190dba 0x1352367c1b9023e 0xdca15cc2b9060e)))) (q (q (q (w 0x1c0c29c833f07d6 0x1814183c7750f3a 0x277620889a385ee 0x277424f82c10295) (w 0x1b6c31986c1010e 0x27764db89e70dba 0x276c4ee89a309f5 0x173c4e387ec9347)) (q (w 0x1fb62f185db0b56 0xb6c4e3c2bd05dd 0x173c4b089dd8bbe 0x13ec17b830713db) (w 0x24ac4d187ed0aaa 0xebc4b980a50142 0xa1a4fbc37f0946 0xbbc16d88bf1396))) (q (q (w 0xc1c2e785df057a 0x1fb42aa84fb05ee 0x294050824b1346 0x13541d4892b12e6) (w 0x45415c837f13ee 0x1b3c02780650362 0x3e44ed89b1045a 0x95c118822901a6)) (q (w 0x1b5c32a819881a7 0x13ec27c89b709ce 0x34c02d89c50372 0x13cc31b89b113b6) (w 0x176a069c2290c76 0xeb42f741b18aaa 0xbba15cc4ad09aa 0x2744c544f385ba))))) (q (q (q (q (w 0x18ee017800e8c6f 0x1a32069c0d30e7d 0x5ac0f981b71362 0x1a1434386610cb6) (w 0x1944c782b88cb7 0x125c4ba86a10aae 0x1a2c36b82cd091e 0xb8430f86690cf2)) (q (w 0xbcc17a829f0cb6 0x66432f86948d0f 0x26c431e89cd133a 0x5ac0f981b713b6) (w 0x6f231ec2f50d0e 0x1352343c17100b6 0x1352346c47513aa 0x127c1bd838f096e))) (q (q (w 0x1b1435986c10d1a 0xb3433c867f0d02 0x173c30288108d1b 0xfec22187ee8d9f) (w 0x1e043ce87750fdb 0x51c0a288970d9e 0x17c3468149124e 0xb7c10881bb00ca)) (q (w 0xa7c12b81d3042e 0x95c31e82f505e6 0x19d415c82e0828b 0x16744d881990cae) (w 0x7cc0db89cd09ee 0xa7c32d898902d6 0x95c24684950926 0x173c30285de828f)))) (q (q (q (w 0x104417b83070293 0x17c30a80b907ea 0x19e4027806500a6 0x8441668977124e) (w 0x51c0e9821705be 0xbcc14f82bd04ae 0x51424a868705ea 0xec31b414581a6)) (q (w 0x196e0dd811d023e 0x6f2346c5750a55 0x106a367c11f130a 0x17ca408c3fb01e2) (w 0x1944ba497785b6 0x2e430d86b092eb 0x14c02f89cf079e 0xe341c8886c8d63))) (q (q (w 0x1ac446086ce90db 0x134c1d5886d1392 0xec4ac46b189ae 0xf1408e81bb081a) (w 0x47c063836310da 0x15c24c2c06505fa 0xe3447c498f8dc2 0x8444c948f993ae)) (q (w 0x264e14f81b709f6 0x275425b82df1311 0x19e433f86c50d66 0xeac4c9816b059a) (w 0x19640cc44b7853e 0x13e4108866509ce 0x1ada33cc2f3036e 0xe4c04383cf0c66)))))) (q (q (q (q (q (w 0x4f4003864a8727 0xe4c0a680a108fe 0x59c4d780b30232 0x23e425b82c90cf2) (w 0xa7c367805300be 0x95c17a82f3057a 0x135c26983ab0d0e 0xe4e0a280d3029b)) (q (w 0xe4c03289750cb5 0xe4e069868704ae 0x215a23fc5cb0be1 0x261435844b78af6) (w 0xe4c0a280d30c67 0xbd415e814881a7 0xe4e0c88286828b 0x81a069c0d30e7d))) (q (q (w 0x1862045c08b0ac2 0x14b434c81911302 0xc8c2868575066e 0x1b744db82f4840f) (w 0x5c44d78625057a 0x139c27a84f902ce 0xea41e482070f0e 0x16c41af8363007a)) (q (w 0x2cc20e841705ee 0xf44b94207813a 0x272417e865b86be 0x19408e811f013a) (w 0x18944bd83808cf3 0x26aa31bc09d0c6e 0x16742738895094e 0x1a1c4da84f9045a)))) (q (q (q (w 0xea41e4863702e2 0x1e2c1af8363007a 0x1ddc20e820705ee 0x47408f80b30cf2) (w 0x44c3b5846f00ca 0x34c3c28257099a 0xbbc16d88be840f 0x18de42f82bd0afa)) (q (w 0x217a33cc1490c0a 0x181442b867f8afa 0x134c25186b18292 0x8a411686688d8b) (w 0x8b411481d88d9f 0x4744c6811e83b3 0x26cc4ad81b302e2 0x26ba47cc22d0452))) (q (q (w 0x59c4adc0f105aa 0x25d624b89db0e4e 0x133c23a84ad11f1 0xb7c31e41d983b2) (w 0x95c4ba81d905e6 0xb7c179463d8812 0x15e40d2852691f3 0x26bc4c0c85f12eb)) (q (w 0x47c3c380b30a72 0x59c0d984e509ce 0x26a41c684fb09ea 0x129c0a682311356) (w 0x18f426984d70756 0x1e1420486790f16 0x536103835301a6 0x1c9c31ec2d50291))))) (q (q (q (q (w 0x5343bb86c5092a 0xb7c0a346c581a6 0x124c0ec82f505e6 0x8c41d589a8828f) (w 0x18cc26984d710da 0x1b143c5897d028e 0x81c1a9814d0eee 0x1f820a3c0d30f0a)) (q (w 0xf1426a414d8c0a 0x81e032836283b3 0x18ce1a0810f0875 0xd7a362c2c105dd) (w 0x2794402498585ee 0x264e1f9840c931b 0xd7a4cec5d30bc1 0x139c27c49a38602))) (q (q (w 0x26c637285709357 0x7824e2c56b0bdd 0x174c29485250442 0x178c2ef85610b56) (w 0x27de19f83769397 0xf7c1c449f98a72 0x174c2ee43df87aa 0x27f61d584d293f7)) (q (w 0x27fe14688850f51 0x24c448d88fb05cd 0x221644288b31246 0xa3444d88ab0319) (w 0x23ee2bc852a9157 0xb6c47889c71155 0x15842ee491b93fe 0x1a824e3c1e110be)))) (q (q (q (w 0x1a924ffc4ad094e 0x25e2500c4ad094e 0xf2426b497987e6 0x111420b4a038926) (w 0x180c3fb4a0587f6 0x22860d588a0940f 0xe22504c0f3001d 0xcfc21e4a0b8672)) (q (w 0x282606f8a08941b 0x1b603683eb06ed 0x283e1bb802506dd 0x9c2508c32106dd) (w 0x43c21e495592aa 0x2340ac4a138682 0x285e2af87be942b 0x286614689351155))) (q (q (w 0x51c30481ab0fc2 0x286e30688dc8fc3 0x1dac03281ab1109 0x51c14680d30fc2) (w 0x1f8650d814681a7 0x28642ee81ff1161 0xa3430185cf126a 0x51c2a680d2910b)) (q (w 0xebc26a40d38fc2 0xbca0a3c3c506ba 0xc9c4e847e1937e 0x286e1cf831e9433) (w 0x135250ec32706b9 0xfc19949d393a6 0x27f64fe84d6943f 0x145a510c04f0399))))))) (q (q (q (q (q (q (w 0x274c511c3ad0752 0x289636f857293a7 0xbd2513c16704e5 0x66c13f4a29845e) (w 0x28b626184369457 0x104a0bcc1f102f1 0x632517c305018e 0x190c07f4a318622)) (q (w 0x116c3fd4a33800e 0x28d61e684d48ff7 0x28de0c880f90509 0xd4251cc60f0b81) (w 0x18442ed4a3b8776 0x28e251fc559147b 0x15642ed4a3988ca 0x12f4021834e9483))) (q (q (w 0x13d2521c4390876 0x42c21c4a458aaa 0x292630685c0948f 0x292e08588310875) (w 0xd3a526c071001d 0x294621c8a4f8776 0x294e01784ff0319 0xc22518c3131461)) (q (w 0x63252ac6150d16 0x24043d04a57915a 0x3e414281911203 0x141252cc7b305b6) (w 0x16fa2aec55d030e 0x7042934a5b8a6e 0x13ac28241c18a4a 0x297e2a185be94bb)))) (q (q (q (w 0x10ea48fc225123d 0x28c420e4a6187f6 0x92c49c88b29463 0x24e63068a5e9167) (w 0x173c30189350bbd 0x11e02381a894bf 0x1892531c1f11349 0x24fc532c0fb01fa)) (q (w 0x1052533c6a50702 0x247c2eb4a6987f6 0x175e17185ff0bfa 0x10522ffc2fd09f1) (w 0x28c2535c4550622 0x11044094a3188aa 0x29be518827294db 0x22b2538c3e70b35))) (q (q (w 0x43c5304a738166 0x13861f384e094eb 0x11ee23a847b081d 0x105a53bc0c90821) (w 0xbca53cc415005a 0x93c31d4a7b8462 0x29f620d827704e2 0x22e253fc61309b1)) (q (w 0x11643ea4a818956 0xf9c22484d89507 0x3bc189841c950b 0x2a261f684de950f) (w 0xcec2924a8b8c22 0x2a3e2ba85f8951b 0x106a548c1ff0315 0xc4420c4a938a02))))) (q (q (q (q (w 0x157c5078a108833 0x283e53883e70892 0x3840ac801f0261 0x10e41dd843a803f) (w 0x1f962a687e49423 0x1322466c2c71199 0x105a54ac43b0776 0x14dc2de4a9788ae)) (q (w 0x10dc02484389533 0x2a6e2438140886f 0x10da1a3c3470879 0x16f254ec3fb088a) (w 0x141254fc44b0c26 0x156450d4aa184ce 0xfec22187f29547 0x2a962d685de8fe7))) (q (q (w 0x178a0a7c14f0bbd 0xc4420e439d873a 0x100c0584aa781d6 0x93e08280d7049e) (w 0x27ea554c3ff082d 0x4241a349fb8ab2 0x12e44194347897a 0x12ec2ea848a9067)) (q (w 0x10de20084368917 0x8a555c4030fdd 0xb5440140238102 0x173c16a8910955b) (w 0x2ac62bf8592955f 0x10f403883b706e1 0x11745534ab38212 0x3ac2238812954f)))) (q (q (q (w 0x29a61888a689027 0x128c55ac4010871 0x141c5488502956f 0xf9c1bc4a918b62) (w 0x2aee16382ee9573 0x200a55ec071026d 0x18142ed4abf8c22 0x15ca560c5cf0ab2)) (q (w 0x117c2e04ac38426 0x6c60d884f4958b 0xa0a563c2310379 0x3ac1394ac98346) (w 0x2b361c284c89597 0x2922567c5b30505 0x218a568c29308be 0x20409b4ad38a6e))) (q (q (w 0x4d256bc46315ab 0x130425b40238046 0x130615482ec896f 0x2b661e886b50cb9) (w 0x9c256dc2a905dd 0x7c42ab4add8512 0xa240c2886695bf 0x35c073800e90cf)) (q (w 0x354070800e95c3 0x15e411b859295c7 0x742572c5e310d6 0xd42573c19f046e) (w 0xdbc1bc83bd0086 0xe6423a838095d3 0x2bae22b85bc8733 0x7ec576c02f0315)))))) (q (q (q (q (q (w 0x16ac2828aef8a06 0x18342ac88030bb6 0x146c109819695e3 0x13ac3784af38a2e) (w 0x784435899c95eb 0x2f40678624933b 0x20ce200883295ef 0xf4e1e983dd0711)) (q (w 0x7821eec2e3117d 0x177c2ed82030556 0x1bb6376826095f3 0x22b2516c4011459) (w 0x745194afb81ce 0x102c1308265048e 0x2bd629a8af495fb 0x1aaa57fc3a90669))) (q (q (w 0x12ac3d54b018d42 0x23ae30988ea9607 0x103a582c28d1271 0x3cc4a44a7394e6) (w 0x202608788089293 0x2c1e14480e71295 0x13da481c1a51205 0x1fc42154b098aaa)) (q (w 0x24be49785ee8fe3 0x15c41e786b50dc9 0x134c1c785ef0572 0x47a585c4ab09aa) (w 0x110c20c4b0d80be 0x15d445f441987f6 0x2c461e184d4961f 0x2b12589c39f0639)))) (q (q (q (w 0x67c47d4297852e 0x23ee1aa84d0833f 0x1ffa2e1c2910b85 0xaf441547ff88c6) (w 0x4e62318138958b 0x4cc097808108d1 0x28e61498a3888d3 0x212258ac80f04bd)) (q (w 0x16b420d4849857a 0x238605988e0962f 0x2a9622c8aa5082d 0x16a258cc3b709c5) (w 0xe3c24f4b1b8b92 0xea42cf8850963b 0x128c5884b1f8572 0x10bc48487f09623))) (q (q (w 0xa1413f80f90b66 0x41455549098956 0x166c1dc85829557 0xbc18e43b98b26) (w 0x2c8e2b085e29643 0x2c962af83e30b35 0x22ca3f7c4510fdd 0x181458748b3851a)) (q (w 0x29a62218a68961f 0x252a555c4511555 0x1814557494b8512 0x2b9e29d8ae6955f) (w 0x1baa0cfc53b033d 0x182c36a46eb88aa 0x29be4568a6e8dab 0x2b92507c611141d))))) (q (q (q (q (w 0xe3c4364ae58a76 0x2bc62a18af090db 0x2c9e24684930701 0x265a594c4e7043d) (w 0x16b45494997817e 0xb542ef85e313c2 0x15fc1c44a9381e2 0x71c0e183690b32)) (q (w 0xbc1cf818d063e 0x105c20d827103c2 0x16bc2e985d103fe 0x206c4f085e30b5a) (w 0x1c320e1c0f105aa 0x1b620e3c8f510b2 0x98a1b4c6e3158a 0x14c0dc485982ee))) (q (q (w 0x181c42b48f5832a 0x2a263058a889657 0x166a596c2910b7d 0x502597c561047a) (w 0x7f40c681570016 0x2cc62e8881a83fb 0x178a599c54f10c5 0x2bdc5934b35873e)) (q (w 0x3ec2164b378822 0x2cb259cc32907f2 0x19c41194b3b8a9e 0x139c1948516967b) (w 0xd741f78952967f 0x173c2db4b418852 0x158416985e29687 0x80c57c8942968b)))) (q (q (q (w 0xe2425d88570afa 0x12dc3fc85db0abe 0x115426c4b478b9e 0xec28e4b4987ce) (w 0x2d3601b81969697 0x73a5a7c0fb0855 0x216a5a8c06f0342 0x10a407d8b53865e)) (q (w 0x1b1c25a4b558f56 0x18d40684b578cea 0xa5423446358c2a 0x2d6e0f2817c96b3) (w 0x295e0758a571595 0x1d125aec31f0835 0x13d25afc73b0956 0x2b7e2d184f915be))) (q (q (w 0x137a58ccb1909b9 0x110420a4b6187c6 0x2b761258adc96c7 0x10602080430879) (w 0x2d962e484af0bdd 0x20125b3c69f0669 0x1eba5b4c4af0962 0xf641c447af848a)) (q (w 0x16c420d4b6b87ca 0x13541c784d296db 0x170e2a485c296df 0x2dc638c84470f11) (w 0x2dc4222845f0e21 0x1ddc229870e96e3 0x2dd63068b3a96e7 0x2c745bbc6770d7d))))))))) (q (q (q (q (q (q (q (q (w 0x15c430d86e096f3 0x1e8442883b10656 0x26a4117880496f7 0x2df626a8b6f045f) (w 0x2dc62dc8b7116e5 0x97a5b9c7b50505 0x14d42934b7f82de 0x1d3229ac4eb0346)) (q (w 0x155a5c0c78502de 0x139c59484f7072e 0x5040ab4b8382de 0x9e005802b004e) (w 0x5060ff81f50b29 0x55e03486150c51 0x18a63328659032d 0x2c025c2c4b10be9))) (q (q (w 0x2c062d489cf08f2 0x2e1e252848d09a5 0x2e26201810d0871 0x98a5c5c5590b35) (w 0x16bc2ed4b8d82de 0x3240608724971f 0x81410181589723 0x2e4e44e852a840b)) (q (w 0x4c25cac28b1245 0x233a020c1090082 0xc9421448cf8216 0x77c16c4b978962) (w 0x5cc12f4b9983b6 0x2e76144889a9737 0x1a9231ac09d0c69 0x15c25cfc4a9094a)))) (q (q (q (w 0x66c4054ba1841e 0x2472405c2850f72 0x18025d1c0e70516 0xbe442d460185c6) (w 0x3a422e841c974b 0xa244a44ba78626 0x10e021834c9293 0xcd25d4c16f0379)) (q (w 0xa0a5d5c6a50d36 0x59c47b4bad8216 0x2ebe064811a91ef 0x11e13f80470501) (w 0x22ea5b3c62516cd 0x14b445dc2870646 0x141457685029763 0x41406c81349767))) (q (q (w 0x2ed60858136820b 0x2ede125828b04e5 0x295e125828b14ad 0x29e25b1c3fb16c5) (w 0x243c20d4bb987f6 0x7b40f984f6921f 0x2ef610b88049777 0x2efe15f82c50cd5)) (q (w 0x257a5e0c7ad0f41 0x2ca25e1c245048e 0x5b40de4bc585fa 0xb6c07c8286978f) (w 0x240619489009793 0x6f25e5c1ed05e9 0x12c1a74bcd80ca 0x2f3e07582708097))))) (q (q (q (q (w 0x25725e8c6210cb9 0xc0427c4bd38192 0x9c0c64bd582e2 0x2f6617e841097af) (w 0x62a5edc1670a11 0x5e427a402b8056 0x2dc42d417989f2 0x12b42b685ee97bb)) (q (w 0xfdc257842897bf 0x91c4b94be18652 0x5ac11681bc97c7 0x27c42138af297cb) (w 0x2e408d4be789ce 0xc1427c4be981f6 0xcc44954beb82e2 0xe5426b4bed832a))) (q (q (w 0x135a5f7c3c906c6 0x2fc61e482fb13d6 0x8cc02e80550ce1 0x47c02d86208ce3) (w 0x2fd61fc861a97e7 0x19a25fbca2900d1 0x230a5fcc2df05ba 0x5a45fc4bfb93e2)) (q (w 0x8c403182ed037a 0x2ffe1d8838097fb 0x206218dc0ef0635 0x167428c4c018462) (w 0x84410b85189807 0x301e0748134980b 0x1f9e44382fd0fcd 0x302646685a710e9)))) (q (q (q (w 0x46a605c0cf0c35 0x6ea606c05301fa 0xcd401c8c0f807e 0xbd41648bf89823) (w 0x10a401e86349827 0x6f231ac3f10f56 0x25820b8c01302e2 0x7b43344c158c0e)) (q (w 0x6f43108211053e 0x3f417982f50376 0x2f2c0be4c17822a 0xcc42164bcb836e) (w 0x264a60cca650c4a 0x1a541c0830908ea 0x6ec01a88c29327 0x2e12461c1950662))) (q (q (w 0xc24432869317f2 0xa9415082ec9837 0xe6427a4c1d8492 0x11f43528303081a) (w 0x305c3d5842d075e 0x16a405c80c707e2 0x3064310861b183a 0x230c05c80c707e2)) (q (w 0x184440d439989ce 0x2eec34082cc88fb 0xbcc17a8621053e 0x1032461c4e713e2) (w 0x1e4a4f5c30313d6 0xec42b94c1f8d62 0x27340d689271256 0x26fc36e86e7136e)))))) (q (q (q (q (q (w 0xe0425789e49843 0x249c2b686691847 0x30844db89cd035a 0x8b460c86210dba) (w 0x31c4dbcbed0452 0xfc427389eb0172 0x228e30888a2984b 0x307424e84790b51)) (q (w 0x309e60c86210d86 0xebc614cb770939 0x3ec3d5842d08f6 0x103c1ca8257184e) (w 0x139c1f88411060a 0xcbc4e84c2797da 0x2d561c089d196aa 0x249c0db816b11fd))) (q (q (w 0x4645328b549857 0x139c5f68c270922 0x1044182840f072a 0xcc45fd4b5587e2) (w 0xebc4d989cc97f7 0x1eac21681b308f6 0xe544db80fb17d2 0xfc42088305081e)) (q (w 0x186c4e886a497d3 0x2d543a049d187e2 0x2d545f4874096ab 0x11ec361849c96ab) (w 0xe54216842914ca 0x309e1f8840f0822 0xdd41b983e708d9 0x2fe4587874486eb)))) (q (q (q (w 0xbcc17a82db0592 0x309c07d80fd0c42 0x16e41ba8323085a 0xbdc089841f0812) (w 0x30b629c83f10822 0x30b2617c37f0939 0xfc42088305114a 0xc8c4528374985b)) (q (w 0x52a1bac113083e 0x19a416082ef054e 0x188430a8631010e 0x10b461380fb01fa) (w 0xbdc20485b906ea 0x1044182840f072a 0x8a4116823107e2 0x21e5aa8c2d0a72))) (q (q (w 0x21c1f889ad0821 0x16742738b0a810f 0xb340e98bbb05c2 0xa9e17982f5053e) (w 0x2e7c26a8aff0851 0xbf41ca82a717d2 0x47c02f840f092a 0x1a14532869f0c36)) (q (w 0x3ec31086810c32 0x1044182811901fa 0x95c04382a787e2 0x95c1cc80878e66) (w 0x303a1bac087184a 0x2994312842d00a6 0x84416682ea8c63 0x6ec0cc81d7059b))))) (q (q (q (q (w 0xcd2340c11517ca 0x3042452c42d075e 0xfc43d5842d075e 0xfc4318869f182e) (w 0x1eaa4d6c0b9018e 0x19f432b84750d02 0xc9430d86190702 0x221c436888f0656)) (q (w 0x18c44d6899905fa 0x31c061825707e2 0x228c38e467d8172 0x6e40b3873d0d03) (w 0x30c05987ab022a 0x12c45d0847e935b 0x1a0460f4b0b97f2 0x2c2e58586648d03))) (q (q (w 0x4540dc81670d01 0x128c58588a50166 0x1b9c32b8199135a 0x186c30c86210d3e) (w 0x31c06183f10c4a 0x1a06114822d0172 0x3f4452c0530239 0x1a0633e8681135b)) (q (w 0xc9431286b707a1 0xbf4436888f0656 0x2e406386811332 0x21c1ba867d0462) (w 0xe644f589b686eb 0x2e406383f109ce 0xea424686a48733 0x13542148b6f09a6)))) (q (q (q (w 0x21b426b467d87e2 0x19f42548b9f164e 0x1a0607e8a650c36 0x12a4029806516cd) (w 0x1a043d5842d023a 0x95c1ba839907e2 0x1ccc04380b9018e 0xdd6181840c810f)) (q (w 0xe663128b270702 0x662152c2a50491 0x1ade0dc81bd0416 0x309c35c83af0ce5) (w 0x10441ca847b093a 0x2c9a4ccc3f1081e 0x103c254811914ca 0x14c08d49b787e2))) (q (q (w 0x6e2585ca650c4a 0x14c2168b55807e 0x1ae424e4ba181fa 0x5f40ea824897d3) (w 0x194423c86b70b52 0x1941928a670cae 0x295430c86210d4e 0x10a407e80fb14ca)) (q (w 0x18445c54c0f872a 0x18445564b8b8a8a 0x30463cc8793155b 0x3044612c7f90e79) (w 0x272452a4c118e3a 0x27246074c278652 0x30b41ca8c26985b 0x10a412b840f0822))))))) (q (q (q (q (q (q (w 0x1eac07e80fb07e2 0x6ec0e98198984f 0x30b635b8b5b02fa 0x18844f286cf182d) (w 0xbaa618c0fb01fa 0x7540e981ed05c2 0x30420becb5b02fa 0x19f4618871d05aa)) (q (w 0x309c06180c70c36 0x1eac07e80fb010e 0x303c1948a5485c3 0xe5421480fd01f6) (w 0x304632f86b6981f 0x295444183ab0701 0x309e21380fb14ca 0xa8423f85110b51))) (q (q (w 0xe544e48c268a23 0xb8423d8c0d081e 0x4641f88411010e 0x30c5cf849c9863) (w 0x2e430a86b90c36 0x30ce23a80fd018e 0xb742e5851105dd 0x305c5ad86cf0372)) (q (w 0xdec2498511896a 0x1b1c17084751866 0x18843288c2d07e2 0x45405c86190cae) (w 0x21c07e8c31018e 0x8c41e84c1784ae 0x12bc441817d037a 0x309c5cf8a5506fe)))) (q (q (q (w 0x1abc342861b084e 0x3f430c86210ca2 0x1b1c288468584ae 0x195c3108651185a) (w 0x95c07e81150c32 0xdec1be838d09ae 0xfc460b840d0d0a 0x2e406382e1010e)) (q (w 0x2e82288cc31022a 0x194c318862516b6 0x143c15085a88c63 0x2fe42e5847f05de) (w 0x16a2342c22d0d9e 0x2f2c60e85eb0a26 0x2d9c328868505e6 0x1a1608e80530c42))) (q (q (w 0xe3c10386cd096a 0x31c05c86310702 0x10b41d78257010e 0xb8423a83f10a22) (w 0xebc5938c310816 0x144431882e1085a 0x21c61880c70172 0x16a2363c3f104ae)) (q (w 0x19446164ba18d56 0x2f2e30c86210cae 0x264c03283290656 0x1a1225ac4b506fa) (w 0xebc257838105f2 0x31c05c8631085a 0x10b41d784b507e2 0x31c05c86310d9a))))) (q (q (q (q (w 0x30c428882e107e2 0x1b1c2068257010e 0xe3418442e187e2 0xb8408e84d700ca) (w 0x2e428886310d2a 0x95c0438c31018e 0x21e1f886c7081a 0xb860dc8b5b0375)) (q (w 0x295225ac1ed0379 0x2192288c01706ae 0x46c1d7801706ae 0x5c08f4685885a) (w 0xfc420889b70d8f 0x21e04387328d9b 0x10344c9c38d09ad 0x21824dbc381164e))) (q (q (w 0xb145c14b5b8a2a 0x2d9c39a816f04ca 0xbca5c1c49d06fe 0x305e3678c139826) (w 0xb1c1324c3193ca 0x2e0c39a8c3382de 0x1b0c07e840f072a 0x3ec2148b0b0dba)) (q (w 0xfc420882fd0f56 0x2e0e288811e9617 0x1eac07e80fb1616 0x103c20883950852) (w 0x1cd2585c9c907e2 0x21c5858c358192 0x30de19788049617 0x5bc13282c71331)))) (q (q (q (w 0x309c34249998e6a 0xe5423d8999181a 0x2c2c1f8840f0822 0x18841244999810e) (w 0x173c3e585da8493 0x30d2585c7670c0e 0x21e4e48999010e 0x10443d582a7181d)) (q (w 0xa9e4e483f1081e 0x19f243fc30310fd 0xa9c06389998c36 0xa9e3d580fb01fa) (w 0x2c9c607c3a909a9 0x1eac1828a65184f 0x32420784110852 0xc941c04c3987e2))) (q (q (w 0x3f407d8a6514aa 0x124c61c8b829877 0xa9c064840f0822 0x1eac21480fb01fa) (w 0x299445242a787e2 0x12a45cf83810c36 0x1b3405c80c7094a 0x21fe1f8887f054e)) (q (w 0x2e443f8631136d 0x12a41f886cd018e 0x18c604382a7094a 0xa9c31880c90d99) (w 0x5cc1324087810e 0x11e45ff42a7858a 0x18845fc85f30bea 0xc141538a650c63)))))) (q (q (q (q (q (w 0x3f407d83950192 0x21fe53281188d9b 0x26c2452c0870e65 0x16a427383350d3a) (w 0x2d9416f8a330146 0xdfc214803d0be6 0x1eac45283f108f2 0x11f24dbc2fd060a)) (q (w 0x19cc1d885ef0b8e 0xe54382849d0d72 0x30c223ec7130852 0x18442ef4bff8d42) (w 0x30e62f785c70e26 0x217c0d2824b050d 0x2e1438b82db1872 0x11f45ff83b1065e))) (q (q (w 0x10a4207839501f2 0x1c2c1f884110f56 0x19cc5ff8be888fb 0x2ffe14587a897d3) (w 0x2ffa61cc6110ffd 0x2fa41d88b8505b6 0xfc4214839501f2 0x26dc23e87350f56)) (q (w 0xfc4208840f114a 0x18946108c1c88fb 0x139c2d480a30c42 0x75c0e982cc936f) (w 0x19c11881b70332 0x197c31784f10d6e 0x1a6434f85a90cf6 0x26dc5b383350146)))) (q (q (q (w 0x12441ca8429007a 0x22941f8837f08f2 0xb3617e83050f56 0x249a33dc8a50e0d) (w 0x15cc4e689b7835a 0xaa41768b859366 0x16a458081d70582 0x28c19a849d09ce)) (q (w 0x189434d86b90dbe 0xe0435286730cea 0xc1401e840f072a 0xaa61f8841105fa) (w 0xa2c5ca885f12c5 0x2fa6145892892c7 0x258e07c861112c5 0x2ffe33d84ef0f56))) (q (q (w 0x22b40d380d7001d 0x92c5f4828315f6 0x2ffc3c787930516 0x1eac07c82a9065e) (w 0x104423e82cd0852 0x1cd433d83f1081e 0xcd428785a88553 0xb361bf847916ca)) (q (w 0x1af41668c310939 0x1a2c349868f0d2e 0xe5452a83090146 0x1a9a23ec429007a) (w 0x6442d482e10ca6 0x15ac519852d0146 0x30b235ec47916ca 0x19cc352864d0cb2))))) (q (q (q (q (w 0x1c5c27586bd15f7 0x11f419283570652 0x10a401e8323072a 0x1af63d583f10e2a) (w 0x2ffe2ac85450b35 0x8c437983e91715 0x7438681bd044e 0x1c4c35e82ff002e)) (q (w 0x181c3eb46bd8e2a 0x1af438d87150e26 0x197e32f8c2c8d7b 0xc941ab832915f5) (w 0x103c35e84109717 0xa2c41246bd87e2 0x193432f4c1d81c6 0x16a4274c4e90d4e))) (q (q (w 0x11f405183570652 0x197e214803d1466 0x197c23c8b8b08f9 0x1eac214803d072a) (w 0xb3461b447d87e2 0x195c33286630332 0x8b4367869d0cc2 0x6f40dc820b13ca)) (q (w 0xc17f8017003a 0x10a401e839508fa 0x1fe223ec7ab07e2 0x2194248874513e6) (w 0x25fa32fc395065e 0x8c42e6817d03ae 0x1aa41bf80670b52 0xfc432f8335185a)))) (q (q (q (w 0x295439a86930146 0x1a5c32a8683007a 0x1a5431786530d16 0x19e39e83950612) (w 0x13a42d4847915f5 0xca40becbcb0146 0xfc4033832506ae 0xa0a033c03d072a)) (q (w 0x16a412181d78516 0x190407f433588f2 0x1d7a274c6a506ff 0x304435345cd9616) (w 0x3fa289c1b90a26 0x1adc32e862f8c46 0x144c19a84e9065e 0x64401e80f907e2))) (q (q (w 0x5c00e85cd0372 0xe543d580670006 0x19e23e83f10852 0xcd617f832510b5) (w 0xfc420780670821 0x19e45282a90d7a 0xdba154c6250c61 0x178440d858d0b12)) (q (w 0x11f624a870505aa 0x2eac36785151855 0x171c2f783b10d42 0x123419189e508fa) (w 0x52438d44e98e1a 0x11b438282d509d2 0x107c20485b90e16 0xfc4214803d114a)))))))) (q (q (q (q (q (q (q (w 0x13a624a84cd0f56 0x27941148c0f1009 0xcbc0c988048a27 0x144e11685128c63) (w 0x30ac3188bbb05e9 0x2eaa318c48d09ce 0x144c318865f981e 0xfc4214803d13ca)) (q (w 0xbf41ca848d0f56 0x2eac3728b848a27 0x1cc2318c2290d42 0x5345f44683983a) (w 0xa8c260468b8d06 0x3e434544c18d56 0xa8e15185a88d17 0x144c24a868b0f55))) (q (q (w 0xbdc17e84e90e6a 0xc07f44e9872a 0x144e59388650c8e 0x11f42e385ef0762) (w 0xc8c1ca82f70e1a 0x5f2323c48d007a 0x1e8417f832506ae 0x5f601e839507e2)) (q (w 0x16e420f846d0c8d 0x1c6a345c4cd0812 0x1c54382868b155e 0x10a40be84950e16) (w 0x144a345c7ab07e2 0x1c72289c48d072a 0x1af624a8697983a 0x13ac29987cb0a05)))) (q (q (q (w 0x144c3b087a30ec6 0x5f434586bd0eb2 0xf417b88a509d2 0x19c3d583f10852) (w 0x19e1f8840f0822 0xa020bec1a70a51 0x216a274c5c712ee 0x1a2e06584910932)) (q (w 0x1af600980190379 0x1af4317c62f0d9d 0x2794519803d013a 0xf4033809d114a) (w 0x25fe3d583f10852 0x165a0ebc24b03ad 0xa1c2fb82e3040a 0xfb40af8a890c16))) (q (q (w 0x1c6c38286f30496 0x92c14142058e26 0x6440eb82048bef 0x1af40dc82270462) (w 0x2cc31a80130032 0x28ca102c7ab01f2 0xf404e82050196 0x8163d583f10852)) (q (w 0x1a3231ec63d0e39 0x58437b468d8a72 0x2a26341871a93e7 0x173c38286051035) (w 0x3e454481d715f7 0x2c2e32b86b683af 0x2e160b482c504c9 0x9940de82e90b75))))) (q (q (q (q (w 0x2e2e00b801d04c6 0x2fa606780bd1465 0x2e141ca8b8b0551 0x17241c04b8b8822) (w 0x30462fa85f30762 0x308611482e90cd6 0x17d42e483b11851 0x6640dd4c2b8be6)) (q (w 0x196418483570652 0xb7c5fc86650d26 0x23340b78c211856 0x2e2c123826304c2) (w 0x10a401e89e5170a 0x103c20883950f56 0xc5c5419987e2 0x10a401e840f0332))) (q (q (w 0x25fc5f487ab07e2 0xfc4214803d114a 0xbf45e541998f56 0x7cc2ab4bcb8036) (w 0x30860b786d304ca 0x10a4618c03d1465 0x1ada61bc7ab07e2 0x30da61ec3570652)) (q (w 0x5bc1828263048e 0x2e2a61fc3f10822 0x21925c5c263048e 0x17ca3d1c7a30f42) (w 0x17d214fc5cb053e 0x26840dd8bf90426 0x2eac350880506ae 0xa7e14f8493091a)))) (q (q (q (w 0xa7c1d883251835 0x30dc12382610f46 0x10a401e816d02d2 0x124c24684110f56) (w 0x2e2c1f8840f187e 0xfc4214803d081e 0x309c269429f8f56 0x10a401e829f15ee)) (q (w 0x22944bf87ab07e2 0x5b451941998332 0x18bc0de429f807a 0x98c1228c31002e) (w 0x10a4208803d053e 0x142214fc7ab07e2 0x139417b873f0ab2 0x59c1f884790b52))) (q (q (w 0xc9418445cb82de 0x1ae435f86730d22 0x172c317c395093a 0x1aa22e5c16f119a) (w 0x1a4619283290d42 0xc9434886a11741 0x91c2e582628d53 0x103c208829f0006)) (q (w 0x229403383f10852 0x1c5461c876e853f 0x1c54395815d0f1a 0x5743ff45cb8f1a) (w 0x15642a2850a8f47 0xca41ab8bca92ff 0xdee1bd8c2e9717 0x27401e80cf1465)))))) (q (q (q (q (q (w 0x10a414f88a51743 0x2b625e5c7ab07e2 0xd8c35b8231071e 0x18d400980190d7a) (w 0xca45c5840d0d16 0xbd256cc3f1064a 0x28ca60dc22d0592 0x10a401e8c2f813a)) (q (w 0x30de3d583f11863 0x1be4231816100fd 0x8143af870b0eb2 0x2b6461b86bd0462) (w 0x3e40598199114a 0x10a401e829f013a 0x1fe5e587ab07e2 0x103c208839514a9))) (q (q (w 0x2cdc1aa84d4840b 0xa7e192803d07e2 0xfc414f88fb0819 0x1aa41518260853f) (w 0xfc43488335048e 0x1eac14f84288547 0x303c289429f87e2 0x1eac1f88429007a)) (q (w 0x14445e34325853e 0x33c4cc451194aa 0xfc4214803d013a 0xc9420886918f56) (w 0xe34268432587e2 0x103404e80cf14aa 0x10a401e8325081e 0x1fc14f87ab07e2)))) (q (q (q (w 0x2b043b0429f914a 0x6440eb83258ece 0x18d400980190372 0x12540cc88a50f56) (w 0x134c14f806700fe 0x1b74610401980fe 0x124c18282470c4a 0x5bc207841104c6)) (q (w 0x10a43d5803d0d22 0x66600c83f100fe 0x5c44da8c0f1365 0x123424984950c6a) (w 0x19c00c807f114a 0x661f884290332 0x6600c84d300fd 0x1b3a033cac10e7d))) (q (q (w 0x2334175807f848a 0xcac1514171858e 0x144403f82628333 0x2194001800102da) (w 0x237c4a2407f8332 0x2afc308816d857a 0x5b440141998ab2 0x16ac5ed416d8ab2)) (q (w 0xaf412385e104c6 0x75e17b8afd01fe 0x401a83610611 0x75e1ca842703ae) (w 0x1a3c0eb807f0859 0x133c5cf86a10c82 0x15640cc87930952 0xe5417b80670f32))))) (q (q (q (q (w 0xfc4207841108f6 0xbe4195833480ff 0x215c15588068333 0x24444bf81fb1286) (w 0x118c27041d78b9e 0xa8e1eb8878853f 0x5745b084df147a 0x2d7c3c942eb8c22)) (q (w 0x1e64398855905d6 0x1fc06680670e36 0x6425188a5083e 0x12a4360837a80ff) (w 0x155c4d282c70db6 0x11ec5c2826513b6 0x5bc1f8840f0da6 0x1cf43d1871c85d7))) (q (q (w 0xe45aa43358e6e 0xbf419a870689c3 0x14463028369019a 0x2e7c30d8bed1385) (w 0x128c30283690606 0x144605e80cf0a22 0xbaa31ac0350371 0x144645280190a22)) (q (w 0x18441b487a3128d 0xec31a436989de 0xe64270c4e1085a 0xda43c984a9094a) (w 0x2f4288871b0e62 0x5bc17580cd019e 0x6445283f100fe 0x1afc0b8849c80ff)))) (q (q (q (w 0xe54350867717f2 0x5c62078411170a 0xd8412e8bfd07a1 0x1abc0cc805709c2) (w 0x1a8433a886515ee 0x2f406783f10702 0x290415184de86d3 0xa7e308829f0ede)) (q (w 0x1cf414f815d0e39 0xda41c582f90e0e 0x21e4520429f819a 0x2a2c26f870107ae) (w 0x2afa151c61113e6 0x8c448b85cb1182 0x6425188a50546 0xe2c1c787070e7a))) (q (q (w 0x128c14f840d1852 0x12bc2588171019a 0x229403f80190956 0x276c1ba417187e2) (w 0x33c05e86250702 0x5c40b782eb09c2 0xfc403f84af0962 0x1e94130407f8032)) (q (w 0x5a4165826482e3 0xebc07f842c853f 0x2bdc00383810c86 0x1e05e80cf07e2) (w 0xb2e195805706bd 0x10b448983571859 0xda61ca8b5685d7 0x290438d828b1249))))))) (q (q (q (q (q (q (w 0x1e4a1bac7d7168a 0xdd41ccc6050c22 0x10b439a80f90e7e 0x21ba1b4c369075e) (w 0x176c4a28b990ba6 0xdd63b087cb0bc6 0x2afc2ac82671289 0x249461e87da87a3)) (q (w 0x2d14520894502ce 0xf44288c2f70ab2 0xa2c28843d185ee 0xdd439f83d10e26) (w 0x304a1bac14305ee 0xdd443243d18462 0xe54350865d1852 0x14545fc847e86eb))) (q (q (w 0x6e4216822d0d9e 0x5c07f86b7037a 0x11fe32e8003003a 0xdd4288c6110e79) (w 0x19d431f847f00fe 0x6425883f10d42 0x22941b48395114a 0x104400c847b00fe)) (q (w 0x19421b4c3f1081e 0xb841bac3090d26 0x10b401a803b06c2 0x11fe00083af0756) (w 0x15c170803b0859 0x1a8443286510656 0xda4170c00108fe 0x103c208847b072a)))) (q (q (q (w 0xda603f801907e2 0x1cd423fc0671511 0x12ac1f8840f092a 0x1fc00c88a506d2) (w 0x1cfc560874486d3 0x194432e82ea8b97 0x2e2c21642eb813a 0xbac00d83f11466)) (q (w 0x6c17c82e10d42 0x6c43282e187e2 0x18841e882a285d7 0x59c270871d0176) (w 0xfc41458c1d04e6 0x140a151c24b0166 0x29042a286358b56 0xa8c38a870d0ab2))) (q (q (w 0xb84251801b05ee 0x12bc25882eb0716 0x1a2a151c5110e7a 0x138438e82e18176) (w 0xa2c60e827302ce 0x1c1c12580b307e2 0x12c415183f1081a 0x1382151c7350b96)) (q (w 0x229415145cb944e 0xa8e1b4807f0032 0x1294254899305d5 0x125423f42eb8816) (w 0x12ac1f882eb081a 0x22941b482a30e6a 0x140a151c07f0032 0x2ec38e42eb8a5e))))) (q (q (q (q (w 0xbae27582ea86d3 0x6c31289930701 0x199435185a888ff 0xa8e0d582a28d1f) (w 0x16a2348c91f0c01 0x18c45d584e70982 0x30bc23f842d013e 0xb0456d447f8d42)) (q (w 0xa9436244c18d56 0x13c426085a90cc6 0x11fc00284e101a2 0xc0c5cf86a10c72) (w 0x103c443840d060a 0xa8c043807f07e2 0x6425284ab0952 0x1a5c38340d18356))) (q (q (w 0x21c06884950e6a 0x9c2068c1ab00fe 0x181c125828b126a 0xa9639e87070e8a) (w 0x11fe300891f10bd 0xa2c2e788ad04e2 0xa92260c7930496 0x103c05980d1010e)) (q (w 0x1fc39a83f10356 0x21c38342a58356 0xda430d44f18356 0xa2c139816709c2) (w 0x1a94182824b183a 0x12bc20683030962 0xfc420780b3054a 0x13c40d580190546)))) (q (q (q (w 0xa960d5807f0e6a 0x173c3f182e30bf9 0x1c2c389871b0c0e 0xebc4b1842c86d3) (w 0x2d5a2fec4ef0356 0x180623a86970932 0x92c30387e30bad 0x2cc2e582e08c63)) (q (w 0x17f430045cb87e2 0xda415183f1183e 0x6425180d1054a 0x1cd40d5808700fe) (w 0x2eda043c1ab00fe 0xc0c0b384110166 0x1bea1b4cc2913b6 0x104417e8a8b1872))) (q (q (w 0x27cc125828b0b96 0xda424c86a107a2 0x128c1f884f10e7a 0xa9423a80d10546) (w 0x21c0d580190962 0x660d5807f0e6a 0x2e41818c190701 0xfc4517840f081a)) (q (w 0x2042a88ab880ff 0x3460c088b4810f 0x24d456e41818a8e 0xa9661a87068547) (w 0x2bca1b4c2890cf5 0x22401843d1937a 0x189401c842c8063 0xfc405c8a65023a)))))) (q (q (q (q (q (w 0xda614583688113 0x22424cc38d0701 0xfc4206801b09ae 0x15441b944f18f82) (w 0x17f60f282f48b97 0x180615f82c50cd1 0x18e638980c90ebd 0x2262331c0b30f81)) (q (w 0x13c2351c4630102 0x11fa278c4a9094a 0x1f040598add115a 0x92c33d871b0b9e) (w 0x181c2eb447f86d2 0x209445687290e62 0x13c420780b30186 0xfc4125836908fe))) (q (q (w 0x118c043447f8946 0x1a462e78690810f 0x9c4456885f16be 0x128c20f87c10166) (w 0x175a354c3690496 0x1d5c3a7860714e6 0xda4125801907e2 0x130430382a28baf)) (q (w 0x13062eb83690cc6 0x221c4a387f50045 0xfc44338799081a 0x20ec331824b06d2) (w 0x1aa42eb8b070982 0x75a23fc4a308fe 0x33438541d78c0a 0x1c52260c8890e0a)))) (q (q (q (w 0x198e3b085d78192 0x1c72354c3030e7d 0x75c39b46ab9052 0xbdc18182f90e7e) (w 0x10b42b58b4a83af 0x270c302833110ae 0x128c39a81d7000e 0xfc420687c1094a)) (q (w 0x56c37b41d789e2 0x21ac3ef42f98e3a 0x2584172860709e3 0x1f0426086390c0e) (w 0xfc4449840c8c73 0x154453846af89de 0xb8c2b0823b0d5e 0x643a3875f0b9a))) (q (q (w 0x21ac59145cd8c0a 0xb94302872905c6 0xcd444380668d5f 0x173420780cd0c0a) (w 0x18e41f8860512c2 0x75e251847f03ae 0x1c7219ac2c51009 0x1d1223fc2e509e2)) (q (w 0x31c04441d783ae 0x75c24a863c8113 0xb8c51544f18e7a 0x18c61b486308b9b) (w 0x118e04084630269 0x1cd4251863109e1 0x18c630389ec89e3 0x78231cc107102d))))) (q (q (q (w 0xa9231ec2370476 0x2fec4e146bf84ae 0x2c9c57b86c580ce 0x128c0eb84f10952) (w 0x98415f8b008db7 0xc14273861b048e 0x19c4e187a38822 0x1a9436d83f10d8a)) (q (w 0x11d427884a90926 0x19e39e84a303ae 0x19e03384a30c61 0x2bca0ebc1851739) (w 0x19c3a2447589ce 0x2994363841080cf 0x1c2a044c3f10112 0x22461344f195f6))) (q (q (w 0x1eac21484f10d8b 0x19c1f884d3092a 0xdbc3d187e889e3 0xbdc1aa870d1756) (w 0xea45938af7105a 0x11b426a867d0786 0x133420485b9083e 0x12341f884290646)) (w 0xf433d84d30926 0x13c43d583f10852 0x36f80ce 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,1927051767851252924137896237244422),(12,66526292647977),(15,65288930955623952536486021),(17,4624924240484863793642370216673428),(19,8043627195132965789829),(21,810742502202318997),(24,59243416400319521383055493),(32,67103352950413652806238343),(33,963883583378350217),(34,13825794191),(35,8486358059002610696360),(37,1035941177416278183),(38,7305671843998910709895),(51,567520079878217813),(54,8560262138234951311495),(63,255046176864339887379362463769),(67,1013420430231675033),(68,1842020082054799383),(69,6936768500367971557521),(71,887303695062114436),(72,1013428127551529110),(104,1044961022799356073),(105,8412530502476195242009),(109,846777897163399315),(118,101167217746053),(123,954848893111279751),(130,65289927318509556509859976),(136,117657945956485),(156,68009493773195773224362132),(160,1071984268623061157),(162,2089008),(163,53331616145476),(164,2089148),(166,17114243245),(167,1153058954366132379),(171,21762140573662811898560516),(182,1153047411841998868),(184,1126029652771880980),(188,88255311515560969450618884),(190,1044962122311188615),(192,125909249401001),(204,27204041057644087159070738),(207,127006881996969),(216,1153058950339117124),(224,9187550532977523703905),(225,1153046863228084381),(227,900803498021822473),(235,125906699329705),(236,53332622827593),(252,1153052362061512877),(254,4624929188316085767854326434472084),(258,247613700556333164107648778244),(259,360328106927792153),(271,454917442998018089),(279,222853690697250034379311685678),(292,2140056527769685770244),(295,968373436022988947),(298,124258908332179),(316,454892702174330888),(331,1153058408100176025),(335,238715522013962260),(337,9445881484811487748244),(338,98966247743509),(339,55528894341140),(340,2576098780501477326252078119567364),(347,124258908332187),(348,69827176439887),(357,391853304319385607),(358,54168616924539339162553746534389137414),(368,3431477246561202905094),(369,17114325164),(373,129757876101316),(380,88520953921552),(387,628938526951513701686440427536),(390,972894631259349140),(397,1031443076219117701),(402,98964503035956),(410,27203708975711765798494254),(419,8302007728900203028615),(436,833265444986740821),(439,631395363865813791569064140824),(442,10810242428942808555524),(445,1567305453124837404),(447,1787942247749271558),(448,224306412503116),(457,104465551245351),(460,17248010336),(462,9445746394416463446176),(474,9194119190),(476,77380624464302782478155950),(488,10847149439983603220503),(489,123709689569481),(494,140754603065516),(495,14631444681),(524,1031442526463664276),(536,8560320698775009263749),(537,29138735923205),(539,999919528296767623),(561,68009493773195772754575508),(564,41210611658986026705938331489403060372),(570,10847149441632870662150),(573,52232909922324),(574,340318260154079270025529343096641676812312),(575,140754602680348),(581,1148541614736162970),(588,1837518131426869317),(602,274745968568901640),(603,140754602959055),(608,810733705034899477),(624,391858250309730311),(628,9261094285200233324638),(632,631395363865813791569064140852),(633,8523317307),(648,2105440),(649,16617317571325542482092625744701349894),(655,136904768659609),(656,40134926082070),(666,130857387729065),(686,1044961022799421613),(692,104465953898547),(733,69825297104947),(737,136904567357609),(741,7674750867053080813704),(742,9408668237791587827881),(747,8412399899736201928725),(763,101167217819798),(766,4026900517),(767,454917444139032612),(768,222105442885678),(778,213856219611140),(779,46732801155080),(780,216055242866692),(781,218254266122244),(782,454914145604149268),(783,213858904293420),(784,222652312633348),(785,3318039),(786,224851335888900),(787,7748447747163028619411),(788,2140029502325107515398),(790,3318025),(791,2028478672963555947233106666422276),(792,17114603742),(793,972895731106521223),(794,1130533264413204676),(795,140754602664117),(796,855785095612801159),(797,108312969494662),(798,12483698857),(800,3252503),(802,9371635122109512581172),(803,161646924008001036517284861504423928240333249549893655),(807,3252517),(809,3350821),(810,3186983),(812,3252519),(813,25994598652606709103656964),(815,252569087933736482447041290246),(816,216057927548972),(817,8412526029114077519893),(818,217707194990636),(819,1769946542883889170),(820,222105241501740),(821,224854020571180),(824,1480737233094692327419541605974025),(825,213861052039244),(826,216060075294796),(827,220458121805900),(828,2089141),(829,756688308402839637),(830,1783478785061609557),(831,140203773108405),(832,250093207596888758826337189892),(833,1144013821423108124),(834,16617276999079299553541270503644381204),(835,454889953395154949),(836,1040435979876663446),(837,28110661603829374198628358),(838,1148544912062988454),(839,302088200883751101919889047596),(840,9408839377876164141228),(841,3318085),(843,12147957788),(845,3252551),(846,3318087),(848,222657145061452),(849,1013420430365892761),(850,217709342736460),(851,224307217989731),(852,125350030450757),(853,88520954478620),(855,1148541063100366876),(856,17114579125),(857,3285329),(858,3318097),(859,10847144905045612494854),(861,3219805),(862,26391030702085),(863,83568588398613),(864,3318109),(866,240188780809610974727602642967),(867,37934829043717),(869,1153041915627348168),(870,172880225806060309890126654625872573833239),(871,222105241526313),(872,54429382639636),(873,486444288650321940),(874,1148541614534860948),(876,486444289657053225),(881,454900949786730537),(884,1148541615004664012),(885,1013427027636813958),(886,18135842856281024290144260),(887,18135842856281025699545094),(888,1044962122311188649),(976,463922444504809545),(979,46732801155094),(980,104465954152598),(981,51682885672982),(982,69825297276990),(983,382838957635182617),(984,463918595274473480),(985,463922444504735766),(986,1071984270166614182),(987,9445764404415248539804),(988,1148519071996018838),(989,51682885394454),(990,1153051261476184212),(991,17181958380),(992,50583374045204),(993,136904298799288),(994,7969952822025367224453),(995,45633289560089),(996,17114800364),(998,60480052568134),(999,8006697641899207491636),(1000,977347096280104984),(1001,8006697660041149349940),(1002,972894631594729625),(1003,17181958373),(1004,1153013872040116264),(1006,1153045214564909257),(1008,56631627333679),(1010,140204444418249),(1011,454914145604149284),(1013,127558718603460),(1014,1040449725718405270),(1015,8523364151435908554902),(1016,572017632124526614),(1017,118211795853513),(1019,140754603049148),(1020,17114603708),(1021,1153058408100339896),(1022,689132662241525788),(1023,1153045213155164313),(1024,8006589573650897764380),(1025,17181745340),(1026,3320765255823988736044),(1028,968375086901174407),(1029,9408695262687685582998),(1030,968384434159108228),(1031,17181917245),(1032,968391031027835037),(1033,118211795656857),(1034,70125040170545079710187655),(1036,3557163037),(1037,140754267054237),(1038,101715093651496),(1039,105015844151461),(1040,17181548732),(1041,977365239832690760),(1042,101167217746068),(1043,855785096015585430),(1044,88521223381088),(1045,17181409389),(1047,69825498669118),(1048,116010826121366),(1049,123709756727450),(1050,46733808001044),(1051,1153049061915730089),(1052,572008835561537558),(1053,10268893316),(1054,29140413816852),(1055,454896551270359060),(1056,9664077865),(1057,136901613223960),(1058,1121512867863625752),(1059,1017933926738911410),(1060,103913848479780),(1061,16712007896),(1062,136904768659657),(1063,45633759518740),(1064,572010484829143110),(1065,69825498677335),(1066,38387490409365485067534399),(1067,140754603065566),(1068,454892702778163205),(1069,3320765255821304053764),(1070,2140029502323630850052),(1071,12685058222),(1072,454892702644117542),(1073,16712007864),(1074,30226466255621554296102916),(1075,125906229469332),(1076,1044961022799618244),(1077,12685000861),(1078,55531042119757),(1080,137454121795771),(1081,124259512500402),(1082,436895898602479645),(1083,896286151345365074),(1085,29139004497928),(1086,414377900465627161),(1087,1842020078028226564),(1088,1153058409375523029),(1089,360328107062009881),(1090,1148554809479438504),(1091,454914145604223049),(1092,810733700538114069),(1093,414377898519330836),(1094,40134926082068),(1095,328801260268757017),(1096,22541666271249),(1098,4686022489958167199788),(1099,10133643284),(1101,103366442524836),(1102,1040433780048076967),(1103,136901345706132),(1104,109953914445833),(1105,1013409432967815316),(1106,756671263690891289),(1107,127558718603428),(1108,9371783760142159691926),(1109,9187505472788638302376),(1110,828761849185280148),(1111,382835108740366361),(1112,136901815607460),(1113,136901949825159),(1114,1044961022799356068),(1115,436895898602283028),(1116,53332622876701),(1117,7342659923133277651031),(1118,9999425558),(1119,140754603065534),(1121,255046175388411177858494513156),(1122,1067457028019355804),(1123,117112082825237),(1124,3726571094801937383449),(1125,9371909852130196578344),(1126,46732801359901),(1127,999917878962200729),(1128,4026867729),(1129,136904768675993),(1130,136901614051380),(1131,572011585011900486),(1132,1153058409375506585),(1133,1153058409375604937),(1134,140754200363189),(1136,118761550553109),(1137,59380406312996),(1138,250093509938992619872183500836),(1139,1121523864994226360),(1140,495452589698629654),(1141,136904298913976),(1142,1153058408905744568),(1143,136904701649080),(1144,17047216301),(1145,118761685827731),(1146,463893304023654407),(1147,1062975421307985957),(1148,8523218991),(1150,109413756452999),(1151,38387490413869084560539692),(1152,463922444504735782),(1153,1071984270167023791),(1154,9445746394417134690464),(1155,9445746396066469306528),(1156,69822476674246443893792855),(1157,101167015452695),(1158,77378189259869824916013124),(1159,7859258812692656046116),(1160,140754267447484),(1161,463918595878494230),(1162,127008962560166),(1164,1040432680938946695),(1165,76775977050997892067827720),(1166,8449437547608159715461),(1168,1153061704688877743),(1169,101167217893526),(1170,1130504673687863446),(1171,60480052568102),(1172,1148519072197345430),(1173,56631627399206),(1174,463926292795432998),(1175,1062952874676174942),(1176,1144015472569794708),(1177,140750106239141),(1178,1153061705024471221),(1179,8523409190730717511816),(1180,16711983288),(1181,1044961022799618249),(1182,1071984270167023814),(1183,14647138180724011745284),(1184,8523409190730717003911),(1185,1153061707239112876),(1186,1153051262348460196),(1187,9371972920119111884869),(1188,959366238378991749),(1189,99517144924293),(1190,92919940923524),(1191,1153045214564909263),(1192,7969952806079227281540),(1193,117112082432069),(1194,846777897163571333),(1195,564557484216872355952596328596),(1196,3136320334185749331972),(1197,117110136406173),(1198,382843355748802580),(1199,31131979875570177766735876),(1200,140754602934462),(1202,8412562077158187901096),(1203,4685972948162437439538),(1204,1130522268155822230),(1205,15944596389893),(1206,1153061709117513823),(1207,572018182081609791),(1208,2324523968508660645906),(1209,387322213545590788),(1210,127558852821167),(1211,105011884277854),(1212,53332421550148),(1213,69825498669085),(1214,69825498669141),(1215,125907571867812),(1216,1044962122311114933),(1217,1148540514956067020),(1218,108306794856456),(1219,17181409467),(1220,2250764014361342476316),(1221,25389360799403214108672004),(1222,38386863166017186210103340),(1223,1783486482179801134),(1224,1026932878649893029),(1226,972894631594729629),(1227,1823973793681547270),(1229,118211795820692),(1230,129754050429085),(1231,69827176046639),(1232,69825296998447),(1233,454903699236519941),(1234,490941842641748012),(1235,9999425544),(1236,3320778767723590647824),(1237,56631627382820),(1238,47831507476487),(1239,103366241058964),(1240,1819515279198765102),(1241,490941842641748017),(1242,486444287844851717),(1243,4058747622506346389541),(1244,178671847522308),(1245,25390246441303524251942918),(1246,56631425687559),(1247,56631627227183),(1248,17114710238),(1250,131400163344478),(1251,1153058956044050606),(1252,46731995848709),(1253,1153049063459438780),(1254,59380540940324),(1255,30528771529027799841030148),(1256,17115798344727454071571910245534973956),(1257,56631426293839),(1258,1513259508011958288),(1259,11953868506667541897220),(1260,59380540940356),(1261,55531578957860),(1262,17181917375),(1263,230284051016056423103342886916),(1264,1153024870847905940),(1265,490943492714512433),(1266,8523595835),(1267,4021732513529488326700),(1268,28110329535436439895031814),(1269,454917444139106381),(1270,17181958366),(1271,8781695141208057897161),(1272,56631627014151),(1273,123705863905296),(1274,118211795779732),(1275,70126220906306276918108296),(1276,8523368657784785150088),(1277,140752857825467),(1278,6510313551),(1279,1824027674583752780),(1280,1783495277937418316),(1281,53332018831433),(1282,136903627808916),(1283,140204444582076),(1284,117110136283270),(1285,981902929958609095),(1286,8523395679932774949014),(1287,574473095302137705067057823920),(1288,972895731106570390),(1289,999917878962102407),(1290,7564011834922329342097),(1291,17181958349),(1292,463924644064911433),(1293,1067478469435760772),(1294,463914747386470468),(1295,12027664488512367419431),(1296,8560081976655523119113),(1297,56631426162767),(1298,1765480330611507246),(1300,4026900497),(1302,1148538315999994054),(1303,454914145603756037),(1304,68009936571616385723310228),(1305,108099036648620036),(1306,53332622778385),(1307,104465952989207),(1308,16711950489),(1309,1035950524204638342),(1310,16779149537),(1311,16779092193),(1312,17181917413),(1313,569520428118590078569229238409),(1314,130298906689604),(1315,999917878962176153),(1316,16711876792),(1317,7969961822626411495577),(1318,905307647540011140),(1319,1035950523265114246),(1320,569517707998579934010404946054),(1321,1049447026616762533),(1323,8412674663849263308932),(1324,55614388154938324832272447),(1325,140754200355000),(1326,1062977070912282788),(1327,140204444156085),(1328,972895731307823254),(1329,490941842641748005),(1330,1842020078028251140),(1331,232759931426677612220204130308),(1332,125908511531209),(1333,1031448024021876937),(1334,123709488275604),(1335,557137400394735482188583993492),(1338,972895731307823239),(1339,382851052867067929),(1340,118761551708293),(1341,4161085457),(1342,64383048373767858728108166),(1343,1121520017173315792),(1344,572010484829167645),(1345,1013427028241064089),(1346,1153045214564901065),(1347,972894630990553221),(1349,123709957603473),(1350,8781695141208057831625),(1351,1153061709118496990),(1352,70126147096801536703266948),(1353,1153047412983898269),(1354,628941248031101359237451366550),(1355,1121520016569286804),(1356,140754200355032),(1357,122608030015634),(1358,1121518367436087431),(1359,136904768757975),(1360,71335183677961894706487477),(1361,130305551278212),(1362,9445746392766054867092),(1363,1031441426146566297),(1364,118761551200403),(1365,1040449724912705683),(1366,125909182357661),(1367,140203101954205),(1368,9445795942808591663279),(1369,534855084371945943980223701127),(1370,999919528296767638),(1371,986407080079573087),(1373,4161183773),(1374,65289410679057909309161607),(1375,15369773244),(1376,2089189),(1377,1648386740299874343),(1378,17180762173),(1379,22542404427784),(1380,1040432680939102358),(1381,7859141737249454194841),(1382,1144037465621381325),(1383,124806919143574),(1384,16711852185),(1385,16711999672),(1386,65289410679062857581273238),(1387,68009493773195773224362134),(1390,103366241099924),(1391,1639365795270721604),(1392,99516071190662),(1393,86321931657350),(1394,1153051262482456733),(1395,1040432680737775752),(1396,591805464962424588981524570308),(1397,1153058409375604949),(1398,887308094182588581),(1399,584377824689863841435209760933),(1400,136904567062696),(1401,10847149439983603220486),(1402,127008962560169),(1403,1842018980395655174),(1404,140754267136174),(1406,230282539526668469289428901894),(1407,12027736547755672788998),(1409,572010484829167638),(1410,16711983285),(1411,99517144965253),(1412,130298906689572),(1413,14462706743492684611590),(1414,22541666254865),(1415,17114652862),(1416,14966988897),(1417,1067469673342738564),(1418,1153058947117498404),(1419,138003005079700),(1420,1153045214162182304),(1421,572011034853392434),(1422,12839352759550854438940),(1423,572010484829134927),(1424,954875284611965093),(1425,17181409453),(1426,1153049063056842928),(1427,1837521980522930254),(1428,463926291520200745),(1429,140203706294494),(1430,140754200363177),(1431,1153049061915730065),(1432,140752186679453),(1433,16711614633),(1434,140751247286460),(1436,463918595274121235),(1437,17181909161),(1438,121332028120386467543837097988),(1439,495452590638293065),(1440,64380760554111020678324294),(1441,140202900865202),(1442,17181352109),(1443,17181958369),(1444,1153045214564884681),(1446,1324083581899038729),(1447,423386199231766547),(1448,8560118005452407775367),(1449,255042852133805447216663412740),(1452,41210611658986026595257867047145750676),(1453,33551491978487742350098473),(1454,68916630976877348584063108),(1455,139652338819167),(1457,123709488275652),(1458,69826371084375),(1459,30830486416546749686530052),(1460,38386900045993434027507756),(1461,123709689569425),(1462,124808865546388),(1463,6510329933),(1464,1121515609998917656),(1465,8781695141205238923414),(1466,2039977),(1467,191870819483724),(1468,28110846098320300186370076),(1469,21103746020740325405992516473046843396),(1470,240188780698889970741001199662),(1471,454896551270432809),(1472,8412679160296561352741),(1473,247610980067397153520426827782),(1474,29140078370836),(1475,53332421566549),(1476,122060287959187),(1478,454892702778335252),(1479,17181802675),(1480,954848886466486293),(1481,71939646596761015184359593),(1482,99517547618454),(1483,572004986935435337),(1484,103915929854108),(1485,454896551270432813),(1486,103366241099940),(1487,1783478785128718412),(1488,3136266277242836017173),(1489,1031423832416788613),(1490,222854899623056136557652131844),(1491,117111478493317),(1492,454892702644117512),(1493,30830929165428868883472390),(1494,968375086901149849),(1495,382835107062530056),(1496,589329282504707858800415850583),(1497,71335183677961894102401192),(1498,7969961814928219381896),(1500,118761685950597),(1501,55531914371117),(1502,33551012259561783922475052),(1503,224854221955118),(1504,4685936917166730846270),(1505,31131795439656287464644612),(1506,3800484189480675614761),(1508,97867675459607),(1510,328789163828871193),(1511,7859159753297432559769),(1512,162179173105668),(1513,382843355748802585),(1514,454917443333464069),(1515,564566551308115938458780082333),(1516,454910297112125460),(1518,222852783928994738480156295172),(1519,572024229798355023),(1520,572013783632502857),(1521,3173078699497383575556),(1522,55528357437448),(1523,88859848225870223514075159),(1524,3136185196506557620230),(1525,454917444138770437),(1526,463926292795170823),(1527,53331481927688),(1528,454917444944371785),(1529,14942047361034696671238),(1530,1787976886391980036),(1531,653654103621245821291096752132),(1532,222109872152620),(1535,1153047412648517808),(1536,29139809837073),(1537,67627347927078),(1538,56631426015279),(1539,65289853400911829846261893),(1540,53332018634781),(1541,14647097629632178044934),(1542,391835709247488007),(1543,53332622827591),(1544,15053115172981817532478),(1546,140202833854654),(1547,1819524072338694173),(1548,123616465476733266517180420),(1549,3020234781),(1550,12147990681),(1553,15053115169133661093947),(1554,17114300512),(1555,15052980064994137382983),(1556,3542193746400837730332),(1557,314465787666564103333518753820),(1559,108099036849946628),(1560,28412966863720976195166212),(1561,454892702174257172),(1564,123708548317337),(1565,2028463815869179212355103745040388)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2732114,get4 s2732114 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2732114 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x10a41b786c510f9 0x19c1f884f10f56 0x22fc1df84c686df 0xb8c40544c792c2) (w 0x1b162b087be89e3 0x1b6e38f8c1d0e8d 0xe4a3d1c6050d89 0x1d4c0f0892704a2)) (q (w 0xf74587856b0afa 0x1f5c3d1875105c6 0x643d580f90c0a 0x1e8c278439380ce) (w 0x19c3d580f9051e 0x1cfa033c39306de 0x16621b7c737110e 0x8121c9c3e70aa2))) (q (q (w 0x2bd43c647a3803a 0x19c39e47a58f1e 0x11a6571846880cf 0xe223dfc2c51735) (w 0x181c5a347cb8abe 0xb1c57e406780ce 0x1f6e24a87308faf 0x2262698089164d)) (q (w 0x2b22033c0670e89 0x3e43d547df8496 0x2b242d986f08fc7 0x29941d483808fd3) (w 0x31c26a897d16de 0x13c0e447f58956 0x202e2aa84fa900f 0x1cca40bc2ff1749)))) (q (q (q (w 0xc1443f482d8032 0x31c312486f8816 0x21bc34248798172 0xb54308890c8d0b) (w 0x221e412872c90df 0x209439548938fbe 0x30c412871c9133 0xe02412c3690e0e)) (q (w 0x10443e083950d0a 0xfc403384b1095e 0x21fa342c707104a 0xe541c086c78d8e) (w 0x21fe433873e904b 0x16a417782a10ccd 0x139c32b85ed0bce 0x22644438be70f9a))) (q (q (w 0x109c00c83f10186 0x1042150c0fb06d2 0x1c1c15087c1104a 0x3e41b488670fbe) (w 0x12bc41683f10d0a 0x1c52150c0670962 0x1c1a2f3c71715ea 0x1f041ca83810d8e)) (q (w 0x2cc20884b1095e 0xa86150806707e2 0x1cda333c2fd10fd 0xd41af46858272) (w 0x1d02363c32b085a 0xcc400781030fbe 0x1cda412c033052a 0x10b407c873d08c6))))) (q (q (q (q (w 0x209614a894b104a 0x102c34b82e10d8e 0x19c25884ab07e2 0xa82170c2a1105a) (w 0x199c416487f8d2e 0x23061f882e1081a 0x209431286a90701 0x2ec46083f110ce)) (q (w 0xb84206801b10fe 0x12c425784ab07e2 0x2ee41682a100ce 0x1cf439b883b08c5) (w 0x199c170c2951296 0x12ac1f880bb0822 0x2ee41682a100ce 0x68442f821b0391))) (q (q (w 0x6140eb806f0c72 0x35c14a873f001e 0x2cc20882fd01ce 0x21c39b446387e2) (w 0xbdc23180878e7a 0xfc405d80b30822 0xa8441680670956 0x1c8c4008ad48177)) (q (w 0x85c2b842a18d56 0x28cc06586968d53 0x1eac04e8429007a 0x1a5e05d811307e2) (w 0xfc434b86670821 0x118e4168463105a 0xa84355886f16b1 0x1024519801b0196)))) (q (q (q (w 0xf407c85b9083e 0xa5408983f10852 0x118c41687ab013a 0xdfc33e40cb8176) (w 0x10a401e809d0196 0x44c05d87ab07e2 0x2df45dd82f08197 0x139c2fa856f11fe)) (q (w 0x17a40cb89268543 0x139c2d482a105be 0xe5407f85130146 0x190432c8bab091a) (w 0x123426a867d0752 0x1f04208839505c2 0xf44f280190196 0x2ec3d583f10852))) (q (q (w 0x118c416811300ce 0x21e17b80868197 0x2be42f0858d0b95 0x134274822310be) (w 0x3c040824b0c72 0xbdc0438a810e46 0x38c06b80e70822 0xa5423180cb0166)) (q (w 0xc8c3d580f9105a 0x19c1f880bb0852 0x10440598892809b 0x21e1f880f906d2) (w 0x32e38b83690fbd 0x103404e868b010d 0x1eac194803d0822 0x19c1f88b970852)))))) (q (q (q (q (q (w 0x9243538b1a810f 0xbfc17e819914ca 0xca4065808701f6 0xf407c89e5105a) (w 0x2ec3d583f10852 0x13d2043c04d00ce 0x230c27382cd13c6 0x92444c869f065e)) (q (w 0x31c0618879110e 0x279443387070fbe 0x1034214803d01f2 0xfc4208809d0166) (w 0x139c4f540cb8f56 0x20b41b480ca8447 0x2ec0338087009a 0x139c58d807e8197))) (q (q (w 0x219c4498899065e 0x3e461780c307e2 0x102c1b480b3007a 0x1eac1f884290036) (w 0x27400d824900ce 0x10a401e89e5105a 0x32c03387ab07e2 0x47c383407f8176)) (q (w 0x2fdc08f42a1802e 0x18ac166849d0592 0xaa4519869f0d86 0x279431286190492) (w 0xaa61f88429007a 0xe54154804d0541 0x1eac043807f0f82 0x32c00c80670176)))) (q (q (q (w 0xa8407d87068543 0xa8605d804d0f56 0xfc410286811465 0xc1408f86468553) (w 0xda427442e1802e 0x3e4386824b08fa 0xfc421483230f56 0x16e420f84cd08da)) (q (w 0xb8415442f18812 0x133423682f101f6 0xbdc03f87c10542 0x102402680870196) (w 0x10a401e85b9083e 0x19c05d87ab07e2 0x303c044404d8e6a 0x73a03fc3f10852))) (q (q (w 0x1cfc4ed81670a76 0x13c3a081a315ea 0x10b448983630646 0x10440038be9071e) (w 0x12bc02683f10d8e 0x1e089828f00ce 0x95c1f882a50821 0x10340038087809a)) (q (w 0xa3c342400787e2 0x104405980cd0d56 0x1c255804d07e2 0x1aac097400780ce) (w 0x1cf2044c0b3019a 0x21c03384ab000e 0x52a003c0190e66 0x9140bd813d03de))))) (q (q (q (q (w 0xb1c4668265048e 0x192c205804d0032 0xe541c086530cee 0xbfc03384b1095e) (w 0x1d02043cc2905fa 0x10b4489832315ea 0xe5425880868177 0x21e03384ab095e)) (q (w 0x2fe45b4899f05d9 0x91400e8865054e 0xb1c46682650b42 0xe543508c29010e) (w 0x12bc255804d0816 0x21e00380670962 0x137a05dc0f90175 0x13c1b083c30c22))) (q (q (w 0x1f0405e80890332 0xdbc39b80bb009a 0x2cc06686ab0272 0x1341f880870f82) (w 0x19c25784ab0946 0x12ac39e828f000e 0x1afc3e0400780ce 0x1ccc0268007010e)) (q (w 0x2e8421440078032 0x22629d87e8810f 0x104421480c91741 0x1c02683f10f56) (w 0xf43128c268177 0x104421480bd019e 0x1c02683f10f56 0xb14123868e8197)))) (q (q (q (w 0xb7c2e48afd1466 0xe541f88c2b0c5e 0xbf417f89e5007a 0x91c16641398652) (w 0x188c34e86a101fe 0xb143b88bf9065e 0x1aac57e81a315ae 0x30ac09c82db050a)) (q (w 0x44c26683950fae 0x10a401e80f9051e 0x13403387ab07e2 0x18d209ec0bb000e) (w 0x29042a381ef8ab2 0x124461d87d68543 0xbf417f803d072a 0xa9408f8138854b))) (q (q (w 0x10a4205806706ae 0x13400387ab07e2 0x1b3407d8b828273 0xa9601e83950816) (w 0x10a402680670e0e 0x2ec00387ab07e2 0x5ec131413d827a 0x28cc32982c5048e)) (q (w 0x6409c8b2715fa 0x1eac01e840b009a 0x19c5cb82fd05fe 0x4e600383f10852) (w 0x17d2154c1130176 0x2bf2166cbf911fe 0xe5435082cd058a 0x20a431c8468859b))))))) (q (q (q (q (q (q (w 0x12343948c2b05b6 0xa3c2dc841f0812 0xf419782cc85c3 0x68c26a878e859b) (w 0xec42fa82db050a 0xb841668bab0752 0x44c1ca89e50fae 0xaa401e80f9051e)) (q (w 0x19c1f887ab0852 0x4f405d8007009a 0xb860ff81e08553 0x1e942468a670bcd) (w 0x10a45cb83230652 0xe5417f82fd07e2 0xa96152871285e3 0x1fc166c2cd0cbd))) (q (q (w 0xe544f282a5091a 0x1eac1f88429007a 0x4f4154804d05e2 0x1fe03380070176) (w 0x12341ca89e50599 0xaf413040bb807a 0x1c04387aa827b 0x1fc1f8840f10fa)) (q (w 0x2fa4208407f809a 0x22940268139010f 0x1eac1f88429007a 0x30e209cc00700fe) (w 0x1f5c38f82a582ba 0x19ec452804d010e 0x1eac1f88429007a 0x6409c8749000e)))) (q (q (q (w 0x2fa4207408780fe 0xf4452804d010e 0x1fc3d583f10852 0x7b40bd4087800e) (w 0x98c0f6c2610273 0x2c9c12386530553 0x2e5c17f82fd0332 0x2ec205848d07e2)) (q (w 0x10a445280670196 0x21c3a780070f56 0x6403f804d07e2 0x1fc043874f09a6) (w 0x24b2003c0070032 0x2c1c41d40198322 0x1c1c061871c809b 0x1fe3f1893080cf))) (q (q (w 0x10a2043c0fd0c41 0x2ee1f887ab0fea 0x32e5ba80070e85 0x16fa0ccc04303a1) (w 0x15e429342cd8a7e 0x8dc0ce81d085e3 0x18441f684e2833b 0x1a8c2a8881486d3)) (q (w 0x184c2e2436f8102 0xe3e25187a086ff 0x118e3968a810f1d 0x2f62234c8510f19) (w 0xb4589446d87e2 0x78223ec5070a0a 0x9c413b824d02fe 0x1246197842e891b))))) (q (q (q (q (w 0x1ba224ec15f1515 0x222445b44df8976 0x96c27c45138e42 0x66229fc5a90822) (w 0x9443da83bd0c7a 0x2260d18ac90112 0x216a0ccc4b10921 0x23f4007432b8656)) (q (w 0xd7c01b851a8923 0x16641eb80428b1b 0x179e1f184e28b97 0xb322a4c5491659) (w 0xd9c0e842cd8522 0x2d4a1b3c1a30de2 0x18443c8462f8662 0x19063108bf88c6b))) (q (q (w 0x10ca323c22b05e5 0x324236464b80b2 0x197e1f183888ca7 0x1edc2e8866787ae) (w 0x1e8c1324677947e 0x54132467b92ba 0x67c43589ca8cfb 0x14fc2e381b0833f)) (q (w 0x177a0d8c2fd09ce 0x27140e0453f90d6 0x178c2aa86d88383 0x14f423385bc8d03) (w 0x14dc2a187948d0b 0x17ec1df89608d17 0x14f446d43bf8b9e 0x17ee15e82648a7b)))) (q (q (q (w 0x1b4a14fc29f0ddd 0x14aa347c265158a 0x62428346978aee 0x48c04446bf862a) (w 0x2260d181d10102 0x2ffa091c82b0da5 0x91c10246c787ce 0xcee19d8696840b)) (q (w 0xe2234bc98703c1 0x15840f046cd8aee 0x174c4ba85e30dd3 0x1dca378c5df0b56) (w 0x1bc43d1c5370a72 0x1eae06482648f4b 0xaf439a87b782de 0x9ec1b2868c8f83))) (q (q (w 0x15d458783dd03f2 0x69443b852a83f3 0x1a3643583658af2 0x7e438d8a810e0a) (w 0x16fc2de87c10fa2 0x7e63d183f10d0a 0x1a162b081f70b25 0x1e9439f81f90e85)) (q (w 0x2fe417941f98e6e 0x18343a147a58d9e 0x2a320fcc1f90f83 0x8642c947d78aee) (w 0x48e06481228433 0x5bc09189cd0e2d 0xa4c2f185550e7e 0x178a091c60d0b7e)))))) (q (q (q (q (q (w 0x153439b45939612 0x1cd40fc81230fc7 0xaf43d587168247 0x1fd62be83dc8fd3) (w 0x5bc2aa89cd0fd1 0x173c3d5871a8fd3 0xaf40b787e90bb6 0x18342df82930e7e)) (q (w 0x21ac16b87f48f57 0x1c8c066883e8fd3 0x15343b787750fd2 0x7e415e860d0f56) (w 0x88410c47ab8246 0x88614987068433 0xaf43db860d0b7e 0x3ec33d47b78fc6))) (q (q (w 0x1c543318b0301fa 0x1dbc2a685bf0526 0xaf430683f10f6e 0x32415e883e8cc7) (w 0x1dbc230878c8cf7 0x1c323dbc7d10cf6 0x1534149876f0cf6 0x198c3db85bd0b82)) (q (w 0x198e091860d0f56 0x144e1f887e90a25 0x3ec2498beb13a1 0x4645c384d301fa) (w 0x1d9c25580bb09ce 0x210c230875f0a26 0x153430685bf0b7a 0x198c3b087630eb2)))) (q (q (q (w 0x98a091c1f90246 0x48c3a141f9848e 0x7d4282412395e2 0x48c3a145139766) (w 0x198e2e885e08247 0x11aa091c1230e65 0x16fe2df85bd0526 0x178a33dc2fd0dc5)) (q (w 0x5bc17e860d1016 0x1ede4ba81e08f57 0x1cfa3e8c5ab0ba6 0xaf433d47ab8f56) (w 0x1eae3d5873f0cf7 0x48a3f1c2bd0dc5 0x20ac27a47ab8f56 0x1eae3d587348feb))) (q (q (w 0x140c2828b351641 0x156430689110b56 0x2bc43d548018a86 0x14dc0d887528f57) (w 0x107c20484cd0b7e 0x6c6306835307e2 0x1c222dfc2fd14ed 0x6c43a78a390ca6)) (q (w 0x2bc43a841b18e8e 0x48e09187ab0362 0x6c617e867b0d01 0x194e28281fb1005) (w 0x24ba091c1230e85 0x297233dc5950ad6 0xa4c2e047ab8a5e 0xf742c0886a8b83))))) (q (q (q (q (w 0x16ac2e381c09017 0x16062c083dc8383 0x201240ac3c709a9 0x5742714825848a) (w 0xaac16c482988ca 0x194e2b386529057 0xe92416c1fb0a11 0x159418783e1011a)) (q (w 0x2bc2448406811b 0x2be12888710576 0x2522014c029011d 0x111c467408f8496) (w 0x12261258ba28577 0x18e22b2c4411771 0xa243ef4639851e 0xcee29c833a8fbf))) (q (q (w 0x2d42432c39513d1 0x181c25b4867851e 0x21be3088b24896f 0x1b1a082c4470209) (w 0x14e43eb46c78c22 0x21c60f589e68faf 0xa8a3f4c6050fd1 0x76c34842a38512)) (q (w 0xd9e2a083668d23 0x13a2363c6c7141d 0x14ec0cf44e98b5e 0x36e16a80da833f) (w 0xc7c1b6836b0339 0x9340f08417073e 0x29f400481ff031a 0x17842da841b0a02)))) (q (q (q (w 0x3c413b82710b5e 0x183c476419d85aa 0x70e54981c2849b 0x48c1b5c28d15a5) (w 0x21de307853c86db 0xd4c1f889470821 0x218e2a6886290fb 0x221e3ba887f851a)) (q (w 0x24d41718567140d 0x180c4908047110a 0x21f2023c24b051a 0xa3402388871272) (w 0x16da2b3c36d0246 0x7fc331840709d2 0x12ac20f84ed1156 0x1024006885f1136))) (q (q (w 0x248c12582830352 0x46407c8939051a 0x218c3864407851a 0x2a04391487d851a) (w 0xa3443e8c1d10c6 0x1f0c39e4407880e 0xdb42038737051a 0x17121b6c5670246)) (q (w 0xa34524440788ce 0x2f641f8846888cf 0x11ac60e84630652 0x24e41f8841f1492) (w 0x210c569840906a6 0x1c521f8c88d04ae 0x210c51c893908da 0x1ccc1f8888d04ae)))))))) (q (q (q (q (q (q (q (w 0xdb6091856706da 0x177c2f185d30dd1 0x2dd41b643f190d6 0x118e030811e86db) (w 0x1d0a234cae90b21 0x16bc143436d86da 0x159e2d585e088db 0x171660e8a810e5d)) (q (w 0x1d52374c07106ed 0x19fc1ee47c3911a 0x2594170467f8292 0x248449a826f0fee) (w 0x48a137c24b0516 0xed41b942e190fe 0x48c2358466876b 0xb86204841f05c2))) (q (q (w 0x2cc20f8b5f00fd 0xdb4091873d0526 0x2ec38c407f85c2 0x48a05dc4ab06da) (w 0x1e443cf80bb0b8a 0x19e4091407f80fe 0x14c446e407f80fe 0x632023c603008e)) (q (w 0x227c49888ad0222 0x2cc20f828d0496 0x7f205dc12306da 0x178c4f085d303fe) (w 0x28e405d41fd9662 0x2c14091407f80fe 0x11c442407f80fe 0x1fe091807f008f)))) (q (q (q (w 0x2ee39180cd0eb1 0x184416a81fd1035 0x1fe03f87428247 0x12320fec60d1531) (w 0x32c03f42e190be 0x5341718b0e80ff 0x158434285dc8197 0x1814587857505c6)) (q (w 0x1c03f436d8b9e 0x119e2d9828080ff 0x11ae2758aef0f55 0x17d2246c28f09e1) (w 0x16cc2b5828705b6 0xc8c07c85290a56 0x171625588510856 0x1a16308855915c9))) (q (q (w 0x21f63ce87e90e59 0x2e4a34bc85f0d2d 0x77c2bc8ae70086 0x221e2d585de90ff) (w 0x1e02444c45b0b79 0x1bc2449c79f109a 0x213439248998f82 0x21343bc472f8e5e)) (q (w 0x2e343cb484d8f22 0x1d2a452c7650eaa 0x1f3c22d877b171a 0x2f2408c48ab8b7a) (w 0x1a3444c48c185de 0x1a3603f836d1126 0x1d2a43bc8770e85 0x116c163877b107e))))) (q (q (q (q (w 0x1d0c1a985bd0f9e 0x1fc29c868d0e5e 0x169c45588a48d1b 0x1fc29c83530d1a) (w 0x1a3443b884c8d1b 0x1a363e0807f0a72 0x1cbe3ba888d0ead 0x17ee0b785fb0de1)) (q (w 0x20fe3ac87490ede 0x1bc21b2c36507e1 0xae442a413d827a 0x2fe2426c7ad0bde) (w 0x188416382ef054e 0x19402e87510e3e 0x46408f80fb01fa 0x21de446874690ab))) (q (q (w 0x22521b2c36510aa 0x4f443b485597ca 0x1cbc41f83650b4e 0x22343b9413d86da) (w 0x4f4306875506cb 0x1cbe3088aea827b 0x1dcc3b48aeb0ed9 0x21de446874a907f)) (q (w 0x1f0a449c88d0e9d 0x1fc43b889315d6 0x18d241fc07f107e 0x4f609e883f0c1a) (w 0x1e8a31ac16f0d1d 0x1a3409e85370f86 0x14dc30685fa827b 0x1c6438587090e2a)))) (q (q (q (w 0x3ec08c413d827a 0x1a3607e81188bf7 0xa9c13281770dd9 0x2bfc23b84288d1f) (w 0x10aa3d1c69d0d42 0x1a843d1847701fa 0x1dec397878c88ef 0x2bc409e47c38f2e)) (q (w 0x21de18887ea907f 0x1fc3bf84eb0a66 0x11ac55f436586ca 0x24fa299c52f0ab2) (w 0x20fc1b2489381f2 0x2bc43aa4365827a 0x1c621b2c13d06ca 0x4f609e836515e2))) (q (q (w 0x16621b2c0dd1551 0x1fc39c483f8af2 0xbd40d982649133 0x22ae29c86f0914b) (w 0x1dd2274c4ab09d1 0x177c2e784e91156 0x19407c88a5057a 0x1ccc39a811f0232)) (q (w 0x230e09e85b90536 0xd6453383f710a1 0x1d12466c05d078a 0xbcc5fc88cf8c0a) (w 0x188445286010452 0x16c07d8735170a 0x230c606811f0232 0x15a616d85689187)))))) (q (q (q (q (q (w 0x1cca46dc2ef04c2 0xec45b348c39186 0x1eac0b7871491bf 0x178415e81fb04ca) (w 0xeb44c641fb8ac2 0xbcc41785f50452 0x2dbc0fd868905b6 0x1c6c25584e909aa)) (q (w 0x1b1417141fb970a 0x23b630283ad961e 0x2ef20fdc70903f6 0x1fc41fb87ad0762) (w 0x27945b7842b085e 0x23b438d48fb8956 0x2e140fd80f911f6 0x16e4384870b0536))) (q (q (w 0x1d1209ec13d1186 0xafc3d241fb984a 0x7ec5c288a50c42 0x7ec15e88a483f7) (w 0x47c07e80fb00b6 0x46439a813d0e66 0x10b41d78b66827b 0x7ee2d382470f76)) (q (w 0x78209ec13d0e0d 0xf14533421b8436 0xae416f83348f4b 0x167c1fb87ad04c2) (w 0x17144f28b6f0b4e 0x90c46042b98956 0x89c510433584c2 0x9940b382f5023e)))) (q (q (q (w 0xaf439a81a3114b 0x21c427b48c38de2 0x68c15c874491ff 0xb1c19a42b98e7a) (w 0xae630282b8866b 0x17142cf83f71099 0x1d7c3b384ab16de 0x68c28686050572)) (q (w 0x22ea15cc13d1186 0xb6c2b5852b0f6a 0x17142cf87ad0bde 0x89417345c58956) (w 0x221c2e9846d0a4e 0xaf430881a30bbe 0x68c08c80f9114a 0x1c74101880a909b))) (q (q (w 0x1fe42e786070bb6 0x1cd40d18335109a 0xe2215cc2b9027a 0x14ec09e43358692) (w 0xb041648668827b 0x4f609e82b88693 0x19da15cc01709f1 0x4f438346778d0a)) (q (w 0x68c29d85c4827b 0x202e12282608d0b 0xb6c29685b304fd 0x1fc43d683230ad6) (w 0x3a426c42b085e 0x17f413240dd81ba 0x18f443745fd858a 0x174429385770712))))) (q (q (q (q (w 0x229629d85ab0ba6 0x7840e685790b95 0x1c74168819f0c7a 0xaf4101825f02ce) (w 0x68c45285df0bb6 0xd4c060841f0a76 0x229458485da8b97 0x172c2d2825b0346)) (q (w 0x172c5a487368b97 0x19dc39f45cb8946 0x172e39e813d0b96 0x16bc2e389c51761) (w 0x16be2e389770b56 0xc8c2cc83c31681 0x21ac0cf863d0af2 0x177c39b82d10a76))) (q (q (w 0xff4265419f914a 0x11545a4833b082e 0x1c7420f85e5033e 0x4f406080b30346) (w 0x2b1a0cfc5cb0e7a 0x1cfc37b816f038e 0x12745a485330e66 0x4f406084a30e3a)) (q (w 0xc5e18b838885a3 0x69436780871099 0x1944f283f1037a 0x1ccc39f873702de) (w 0x14cc09e80b7018a 0xcee0d283f0837b 0x105c2d8897507e1 0x2cc0de84550a72)))) (q (q (q (w 0xa6c168871d027a 0x67c39e813d0182 0x17120cfc07f0e72 0x1a140cf41bd8346) (w 0x156436c872a85a3 0x10743de82f70aaa 0x21c47d453388de 0xaf417a822d0d9e)) (q (w 0x1c7c4f285331156 0x21e25584cd083e 0xcec2d789dd1211 0xb4414d80870956) (w 0x2dc06280c10166 0x1fc39c819f027a 0xd8417d832a810f 0xec44c7419f86c6))) (q (q (w 0xb4621787f1127e 0x2d9a043c511010d 0x10bc3f883b10072 0x12ac05b80c5022a) (w 0x20bc16f8b7a8657 0xf1453383f716ca 0x2dbc16d8c108763 0x10ac07c8a650502)) (q (w 0x105c2da83ef10a2 0x314059841f08de 0x1cfa288c4ab099a 0x1ccc2aa85590db2) (w 0x3f427488650bc2 0x2dc429811d01f2 0x1c74435850d0656 0xd4c29c85c5034a))))))) (q (q (q (q (q (q (w 0xcae34280c10a22 0x1ce21d8c4ab0761 0x21c342829b0656 0x2c2a043c13d00fe) (w 0xfbc215432b8c32 0x14461c6835e89d3 0x1fc4032805311bd 0x1cd2299c11d085e)) (q (w 0x85c3d64087810e 0xb4616887f10856 0x16be2ef833b0b5d 0x29122e5cb75010d) (w 0x13945b685db05ee 0x1f0c0ed89750fa2 0x115c3948af107e2 0x1fc0fe860d0a6e))) (q (q (w 0x30404385b90166 0x135233bc5cb027a 0x1eb62558bef0762 0x1943e1c0c5016e) (w 0x69429f871f0e46 0x12ac06085c50382 0x1fc60b786b68383 0x183429b845b0381)) (q (w 0x4f4043867703fa 0x21ac37841c18b96 0x183422dc5c5034a 0x22622e2c0870a6e) (w 0x115c0fe41c18382 0x172c2e2875e8b97 0x1fc0e0875b010e 0x19de16e86ce8b8b)))) (q (q (q (w 0x1943d6484d85de 0x213642682f48f5b 0x183459d87ad0e8d 0x2d40fe85b90f9e) (w 0x1d7c2e28721017e 0x21c03f875b0b96 0x14fa043c1c1027a 0x4f62e786c50b02)) (q (w 0x1d120e0c7e91041 0xb42043c08711da 0x7f625783f71862 0x6f2043c0870e0d) (w 0x169c12f41bd8a82 0x176c12888c48b03 0x171623682870bbe 0x172e06c80e9001d))) (q (q (w 0x138c58c86cb0cbd 0x197e30884590ffe 0x89c17a82bd0de1 0x14ec147865f0112) (w 0xb1c35540898c22 0x1bc442082f48de3 0x22432f81610e66 0x2dfa378c087083e)) (q (w 0x1e342aa816f11c6 0x254a3adca410bb6 0x1d7e31a86e30166 0x7f45cb84e110b5) (w 0x169c123801b05f6 0x5bc5bf86e304ca 0x1b8c470826483fb 0x1bc439e47ad82de))))) (q (q (q (q (w 0xc7c20a46f18e6a 0x7f461781fa8f9f 0x169c132801b09c2 0x7ee5bf816f0dc6) (w 0x11aa0fec6f11131 0x165a235c5590a5e 0x243a1edc70307b6 0x2d0a378c3ef0b46)) (q (w 0x1b1427682d9055a 0x1f52156c3fd1582 0x19e43b247d588ba 0x1ffe1fe85b68ecb) (w 0x131a22fc45f0b81 0x165a156cb0f055a 0xb62420c56103ee 0x14fc15642d98fd2))) (q (q (w 0x173c45f857d0bbe 0x14fe1db8840855b 0x222200cc01904fd 0x90c58a48538a9a) (w 0xc5a42dc28708da 0xa8652082a10ba2 0x219614b80470e35 0x1d6e3af85ad0eb5)) (q (w 0x155420d82f70db1 0xaf42ef85e30b5a 0x18d4059875b0db3 0x16945848a3c8eb7) (w 0x5bc3af8b7f0b5a 0x1b6631a80b30db2 0x5b23afc5ad0829 0x106a444c41b0166)))) (q (q (q (w 0xab2015c5090056 0x2296362850985c6 0x14fc42b48ab883e 0xb6229fc57b07ba) (w 0x522157c48b055e 0x22f420b42d98c6e 0xbc565463788aa 0x10742da828b14ae)) (q (w 0x215e07584591506 0x2d1442b867f0e35 0xb6616c87448cff 0x9ca0d6c1ad11c9) (w 0x16d42af8a6f1322 0x16d620b87bd083a 0x164429787b10f39 0xbdc18b83d70afe))) (q (q (w 0x16b453587750836 0x1dd434b8065134e 0x13bc5a287d90e36 0x2a0c2e885591582) (w 0x164652085ad14d6 0xca4217890b1259 0x18f455881e08f63 0x15642d585d301a2)) (q (w 0x2cfc38640d18a8e 0x1f2c3de48bb8e2e 0x1b1424648bd8d96 0x132c1f184d8891b) (w 0x22f4090848d0712 0x123622c865f0d96 0xb8c1c484bb12c1 0x12ee38d8a170d8a)))))) (q (q (q (q (q (w 0x63c044886706a1 0x15443518ba7106e 0x107c25d848d07ce 0x1fe41fe82ae8113) (w 0xabe50b83890d8a 0x14ec2b58b3f0f39 0x1d121a8c86f0b2e 0x37c5ae42af855e)) (q (w 0xff4245813f0016 0x77c0e18a170712 0x22f209fcb450d2e 0x47a245c45901d6) (w 0x106c059826d100e 0x23c144819b063e 0xe142e883fd0bbe 0xf8c1a84385846e))) (q (q (w 0x1c6c1c283890abe 0x4fc3cc87750916 0x4fe5a28697046e 0x4fc1c9857d0e89) (w 0x4fe5a28697046e 0x364093836f001d 0x132c0c783fd082e 0x1b820c7c455174e)) (q (w 0x12dc3a243518cb2 0xe1653c87ce86df 0x3d2068c0d10541 0x16ac55042a1814e) (w 0x290449c880315e2 0xe12245c5430ab2 0x286c3af43858b5a 0x9a407985e30bbe)))) (q (q (q (w 0x12de36c8732891b 0xfbc1eb838f09b1 0xe3e22b8a97117a 0x58c01283c10135) (w 0x162c50d802909b2 0x1ef420e83d71632 0xe3a012cb45117a 0x117c38a8065134e)) (q (w 0x1dbc22b85bd0d16 0x2eec4d240298ea2 0x2ca45bf89cd05f6 0x1a5a17dc4e702de) (w 0x28642b9438f968a 0x2cfc3d086df0326 0x6c4dd8619125a 0x2dfc13285a7013e))) (q (q (w 0xe5c2aa87f7057a 0x5bc5f68b29139a 0x1ccc27385e500fe 0x203c5bf409f8e7e) (w 0x14fc3fb43c18ea6 0x13dc1fe85550712 0x5bc12185a51686 0x173c27687530782)) (q (w 0x13843104243942e 0x914123801b0d9e 0x2dfc37182650b4e 0xeb412143c182de) (w 0xeb43ca4243813e 0x1d0204fc09f0486 0x15ac1ee424391da 0x1cd439b814d167e))))) (q (q (q (q (w 0xe22121c243013e 0x11bc17186cb077e 0x90c3b0826f029a 0x16e420f8a17013e) (w 0xfdc2b682fa813f 0x1cdc3d08b3f0b4e 0x18a2121c4ab0e66 0xbee2d3826f8f7e)) (q (w 0xeb616383c11031 0x1c72121c2430e89 0x44c0fd82bd0b5e 0x12ac12b8741010e) (w 0x90c3a28733075a 0x1d6c3a741fb813e 0x135a0fdc73f03f6 0xefe1e48243892e))) (q (q (w 0x305a1e0c22905e5 0x22521eec97b0d42 0x12ee1fb85c90f42 0x13ec27b835511ad) (w 0xd2417a887103ca 0x2d1434b8209100a 0xefc26a83c50d42 0x232c38f89e512f6)) (q (w 0x1c721aac41f0eae 0x2dbc26a83c507ba 0x12ac4f284ab0386 0x1cd40e183550e8a) (w 0xf721aac09f03f6 0x2dbc27bc4d5163e 0x70c25589e50e46 0xd543a487590eea)))) (q (q (q (w 0x2b1a1aac1fb013e 0xd5439e453f80c6 0x162e1a482f486ab 0x1a841c786cf0412) (w 0x2dbc26a897b078a 0x70c255872b13ca 0x1dbc3a887610f32 0x27c0fd83550f1a)) (q (w 0x26a402c8624813f 0x47c2fd868d0702 0x13545b7897b0182 0x26ec34041fb8956) (w 0x1f8a1aac07f16de 0x138404e83551376 0x18d405986f10856 0xd560b7807f16de))) (q (q (w 0x18d42ed80b3162d 0x16be5d38a5689c3 0x131a31ac45d0dd1 0x13b42e7824b0ffe) (w 0x107c17782db161e 0x1b142ef82bd0a12 0x131e3a285cf083e 0x29ec17a8c050691)) (q (w 0x1a0635089a90462 0x1a041c6839109e9 0xd5439944f589ce 0x27321aac4ab06a6) (w 0xbd4347887104b6 0x116e29c845a8d17 0x26a440282c91451 0xe3c10482c9963e))))))))) (q (q (q (q (q (q (q (q (w 0x1c7c4bd84d516de 0x27941a987470386 0x16c5f2468d8956 0x2f92347c9710492) (w 0x25c4124816b0572 0x1d8c27385a90146 0xf438e81c308b6 0x20bc428842b05be)) (q (w 0xf745bc83f70b92 0x13542698b6f163e 0x1a3425589e500fe 0x16bc382416b86aa) (w 0x5ac26342498e42 0x25ec164409f813e 0x12ac4f284d516de 0x27e04f873e82d7))) (q (q (w 0xb264cb85fb17e5 0x14ca1aac6cf0b15 0x140008bed01fa 0x164f283550592) (w 0xb742f689b711c9 0xb2627382f505de 0x273421381af1255 0x265c2aa8119023e)) (q (w 0xb2415e83490bc6 0x1425784b117da 0x27e04f873c86ab 0x11b21e0c2df0781) (w 0x240416d80f90322 0x1d4c3a485f30f66 0x171c20f87d91196 0x1e840d7858087bb)))) (q (q (q (w 0xca41af8b5f1202 0x116e20f879d0eea 0xbd41e182270b2d 0x12ac2f7856b09aa) (w 0xc441ee845b098f 0x95c235888905ee 0x16b42ac8ac109de 0x200c15e8a410b8e)) (q (w 0x2514136841a87bb 0x89c11883da88b7 0x116c18b857f05ea 0x13bc3ec8767071e) (w 0x17442d68ac10ab2 0x131c40182bd1482 0x200c2e382bd07ba 0x27e04f85591482))) (q (q (w 0x1cf211cc23903c1 0x117420a409f813e 0x1d7c2ef43db8622 0x1a8425d83ce87bb) (w 0x2dbc5fc8b1f0d6a 0x8b411882ef09aa 0x299a25dc4ab05ea 0xbca263c8cd12d6)) (q (w 0x5ac16f85339342 0x2dbc26a8b1f098e 0x18143ab88cb12f6 0x27520b5c709083e) (w 0x1ad431087a10c96 0x17241628601112a 0x10ac07d882f05be 0x2ddc24f44c787ee))))) (q (q (q (q (w 0x29922c0c9db093f 0x14c4ef45af80b6 0x192e5328119023a 0x10ca346c05b12d5) (w 0x127c26946b580b6 0x1ba658f84d48d9f 0x13d459f8ac31259 0x44449893089eb)) (q (w 0xeb43b38a570516 0x25441a186348023 0x1dd422e8ba70a72 0x1b7c27a879d0022) (w 0x123c5b786750d4a 0x1d9c26a83c309a6 0xfbc3ea4011875a 0xea41e284290eea))) (q (q (w 0xeb432287670022 0x279427b401189aa 0x4227acb6f075b 0x133404f807f0c0a) (w 0x1b3a008c73309ea 0x191600884f780fe 0x1b3e3d0835910a9 0x18041748b5b0f45)) (q (w 0x135426982df0976 0x307412487228de3 0x135436786f10e6a 0x233c2e4882f16ca) (w 0xfdc214842b007a 0x1ccc266809f0c8a 0x465b780110226 0x27c30286e90e89)))) (q (q (q (w 0x460088249899a 0x27c20f860516bd 0xe02008c011099a 0x275c56f46458c96) (w 0x10bc53286950dba 0x19141d483c50852 0x135438d848f0d1a 0x13d627a8b6f09a6)) (q (w 0x224408e8065079d 0x19143568a6509ae 0x13d21e7c6730702 0x1fc20f860516be) (w 0x4439984cd013e 0x1c1a27bc4f709eb 0x1b3c3a246458022 0x11dc4d8464b8852))) (q (q (w 0x1bc434785a909ce 0x27944178b650782 0x191407d864b0e8a 0x10ac01e84d308f2) (w 0x13dc26a83f70852 0x1ccc266809f0c0a 0x26d2124cb6f0492 0x16c343811f1366)) (q (w 0x256c3b343cf879e 0x13ea27bc16702de 0x160426b8391071a 0x1c6c39883cf09ee) (w 0x92425584a9094a 0x133404f807f0c0a 0x4627a80110e66 0x1cfa124c4ab0759)))))) (q (q (q (q (q (w 0x12ac37440118022 0x1af411688948723 0xe4444683b10f42 0x12ac21580fb09aa) (w 0xe4426384ba875b 0x12ac1fb842b01fa 0x11ac289867a8763 0xf3e2ac852f09d6)) (q (w 0x2d9a235c6a90bdd 0x47405a80531832 0x1a34532842d0232 0x107227ac381085b) (w 0x8040f044f781ca 0xc4422e84f68403 0x15ca27bc7750e62 0x2b0400844fb8326))) (q (q (w 0x16061e8842e8a27 0x19163d083290b46 0x144c39982490e89 0x123c269464b877e) (w 0x18143ba467b894a 0x1cda343cb6f0492 0x1514548464b8c96 0xc445d383db154e)) (q (w 0x192e008864b07b7 0x1d4c1e782570db5 0x12d417a468f8eae 0x1a3c3a28895045a) (w 0x11e421487a106b2 0x1fc1e28b7907ee 0x134c5b7864b0022 0x16a225ac4d50786)))) (q (q (q (w 0x145428781b704b2 0xf3c25d877105d2 0x2d9460e84290eb2 0x2de41fb8479105e) (w 0x1d2427b87230722 0x13545b783c3096a 0x192c008807f09a6 0x107c2898b5f0a26)) (q (w 0x1a1a0dbc01107b6 0x92438d868d0f4a 0x135433d860502d6 0x274c34042e996de) (w 0x92427284eb0f3a 0x15642a2816b0a06 0xba41a983110c0a 0x133404f84d516de))) (q (q (w 0x92633d81b70022 0x1a341c08a650239 0x1dd438d83bf00ca 0x12ac33d860502d6) (w 0x2fd45cf42e98952 0xf3e34684a909ea 0x145c28d86e709f5 0xf6e1fc84210c4a)) (q (w 0xed619184270769 0xed428b84fb0a35 0xf0c1ed842d0dce 0x23d41e7849709ae) (w 0x1a3427284eb0f3a 0x5ac38d850302ce 0x18142ac854512fe 0xd4c25484ab0cf6))))) (q (q (q (q (w 0x924174831105d2 0x6dc00884cd013e 0x14bc0d3852a82d7 0x274c02d86b68493) (w 0x168c07e8a6502ce 0x10a4217831112fe 0xea432a871b0eea 0x1ae436186e9078a)) (q (w 0x135403f8b1d093e 0x92400742e996de 0xd9418d87170ad6 0x1c6c38287a116ca) (w 0x1d12124c3f70e1a 0x178218dcb6f075a 0x1d6416a89950b5a 0xc6c39187750762))) (q (q (w 0x16e420f846f0492 0x11e42ac84d5099a 0xba41fb84290646 0x994385424989a6) (w 0x2cc15e826d023e 0x16ac5b6804f0bc2 0x25fc281837302ce 0xc8c12483110a8a)) (q (w 0x156417483f70852 0x13541e184d30c0a 0x44266809f0e66 0x1072124c16b036e) (w 0x4740598427130a 0x11bc3ba8065111a 0x1c6c26685b9083e 0x99419242e98956)))) (q (q (q (w 0x178405980f1057a 0x140c0b385ab16da 0xba4188854512fe 0x13bc30285590e62) (w 0x5ac12487330956 0x44266809f036e 0x27e14a82e08023 0xfdc32b86bb1639)) (q (w 0x1d12078c7a10c8a 0x19143ce416b855a 0xbbc16d816a836f 0x95c266841f058e) (w 0xb6c587887c8493 0x173c2ef82bd05de 0x1fc12480f10e8a 0x134c26a80110356))) (q (q (w 0x11fc0b54249919e 0xab63a282958c0a 0x1b142ef89350a11 0xba640e841f0b9e) (w 0x13432c87df036d 0x6ac17487670d4a 0xba636284f0836f 0x3e417486830ecd)) (q (w 0x6dc1fb848f0856 0xf140d5881d099a 0x13542698b6f119e 0x1a920dbc0110492) (w 0x167c1fb865917be 0x1d02124c7a10c8a 0x6ac5b782490d0a 0x5aa0dbc011036e))))))) (q (q (q (q (q (q (w 0xb6c0b5c7450c0a 0x133420f82c705de 0x133420f82ad04ae 0x181445242ad84ae) (w 0xa8a18dc76705d3 0x117401142a38c0a 0xa8c3ba824b009a 0x133420f831b01d6)) (q (w 0x4415681ab103a 0x8341174023836e 0x25ec163881905de 0x180451489d4809b) (w 0x190c31186610d66 0x143c44a42a38c7e 0x27405185fd0b52 0xb7c01e82a301fe))) (q (q (w 0x20bc5b2842b0852 0x13424f83f70b92 0x1354374811313ca 0x1602026cb6f09a6) (w 0xddc3b1832309ce 0x1f4c0408551037a 0x28e0d587610eb2 0xb84104822f0b15)) (q (w 0x1a8432c80a301d6 0x2dbc374897b0d4a 0x6ac40e84d50786 0x6dc03f804d13ca) (w 0x209a051c0230022 0xb8421582db01f2 0x127c39a83f7105e 0x13440e80a30ffa)))) (q (q (q (w 0x1fc37484d316de 0x8c0db80110356 0x13641d81348047 0x1174040854b06f1) (w 0x13541e187370622 0x8e0088023036e 0x27e39a80eb013d 0x24b433a82131449)) (q (w 0x92c34840a3967e 0x6ac40e8735013e 0x3fe16d8aba813f 0x133420f816b052a) (w 0x27c01182570956 0x2d7c01184a30022 0x1892011c41f0046 0x10ba04fc0c5016e))) (q (q (w 0xefc5cf84d506b2 0xea424789de82d7 0x13542698b6f085e 0x2e7c1e58242836f) (w 0x18ac0b58069036e 0x4c05a861b0c32 0x152c188837282d7 0x133420f82e8836f)) (q (w 0xb4c2e6885e837b 0x1c1a117c24b0512 0x108428b42438046 0x3140ab42a38b46) (w 0x10ac08c811d07f2 0x277a0abc42f0662 0x10ac08c83f7018a 0x3c2156cb6f09a6))))) (q (q (q (q (w 0xab2078c7a10f8e 0x47421783c70072 0x18ba0abc4d502ae 0x19ec08f89a900b2) (w 0x2de2156c32f0182 0x168c1fb87c713a6 0x5ac1fc898a85c3 0x10ac21780130072)) (q (w 0x16520b5c11d0232 0x1a2c3b785470ab2 0x143c17a85a9044e 0x2d9426382df0ad6) (w 0xf0c3ba89e5105e 0x2de423c842501fa 0x6ac0ab80fb055a 0x1fc19784d516de))) (q (q (w 0x1a2c2d442e989a6 0x20bc26384e705be 0xc6e3a2873f13ca 0x5de21981770571) (w 0x11e45b7831b09a9 0x6fc56742b989a6 0x6dc2858503038a 0x154415c85590622)) (q (w 0x3f407c83c305d2 0xab45bc84250646 0x6ac078815701f6 0x134c26a8b6f0022) (w 0x10a403f832f0486 0x13545b7807f05c2 0x6f439a824309a6 0x23343e1811e81e3)))) (q (q (q (w 0x15c20abcb6f09aa 0x2de44178b6505be 0x55c23b81fb0dca 0x1d8c0de879d0722) (w 0x13542698b6f01e2 0x8c043824300fe 0x5436883d081e3 0x46408f842714ca)) (q (w 0xe0424f86590182 0x55e25284a9173e 0x107c0ab84970529 0x440d584cd00fe) (w 0x55e12180f10956 0x3f404a80151679 0x47c2fe820d048e 0xbbc13282610232))) (q (q (w 0xa5440c82c70182 0x133420f815709ae 0x3c425580110356 0x3c420f8b5f0486) (w 0x8c04387410e6a 0xb6c413885e8047 0x25614482bd05de 0x16242c7894d03a1)) (q (w 0x47c2ef85e1009e 0x2cc06f817f124a 0x23c04a8add1136 0x1fc0b580f90512) (w 0x95c12180110356 0x225c3dc408f8046 0x2b7444d80b302fe 0x8c144824b045e)))))) (q (q (q (q (q (w 0x23c5af82430022 0x8dc41f4011883e 0x21242f04023871e 0x47a047c5ab16da) (w 0x13a431b40958cfa 0x132a078cb490946 0x1b541fe8635067a 0x11540758a830dd6)) (q (w 0x55e3088b4907ce 0x28ca0b5c329111d 0x6de3d087b307f2 0x23a0dec0110e79) (w 0x265c33b408f82ce 0x6fe08f82ef05ea 0x174c09381211151 0x2b045c787bd1732))) (q (q (w 0x4862ac8abf147e 0x10742da85010f79 0xa2c07584591596 0x1c02093c24b0c22) (w 0x71630886f90db2 0xf742af80e9063d 0xbd415e85e3154a 0x184439981c50462)) (q (w 0x48432f816108b2 0x184422c865f02ba 0x184436c873e81d3 0x6f4090c7330e6a) (w 0xbdc0b5873682c3 0xae416802a838b 0x1c1c01581c50e81 0x28fc2d585ad0e66)))) (q (q (q (w 0x3a40b08559157e 0x12bc164402b837a 0xbcc16081ac81d3 0x6dc25785ed01d2) (w 0x24b4104856d17aa 0xe3c2738bed1176 0x1c5c38a867f0e0a 0x49c30881c30e1a)) (q (w 0x3a639981bd0056 0x288c4af86251845 0x2fb44968be50602 0x26e20b0c38d09ce) (w 0x1a3408e830b01fa 0x220c1c681610e56 0xca40328b3902d6 0xe3c104835482c3))) (q (q (w 0x1fc0b0876f0e46 0x67c24c888e82c3 0x12c4257842714ca 0x2234002811d013a) (w 0xe3c032868d0412 0x5843b887950e5a 0x70c39980e905b2 0x160de802b0c22)) (q (w 0x1cb403282cb037d 0x1ccc38381c50ee2 0xaf42d6845b05ee 0x156455f8a3f0b22) (w 0xac0e18127000a 0x11a2002c1bd0c22 0xae2ac83110a8a 0x1d0439f83550e39))))) (q (q (q (q (w 0x1ccc38382d90782 0xac09081c3024e 0x1844002845507ce 0x1eca002c41f037a) (w 0x1862015cb3f0bda 0x65c2d48657048e 0x22204ecc050bd6 0x4fa044c61106de)) (q (w 0x224074c61106de 0xca41e8802a8113 0x28ec351412189ce 0x28dc01541279692) (w 0x18e40938737125a 0x107c16d873f051e 0x128c33384d8827f 0x184436587371782))) (q (q (w 0xcf40c7416188b2 0x1a8c0938157106e 0x5842a883e71692 0x17943088005083e) (w 0x1844002813f0cbe 0x6f400280890e0e 0xcc42d0826e8113 0xb7449387cd0bde)) (q (w 0x27c417d412785be 0x4fe28a842f0852 0xa9a0abc0b70bf5 0xcc404e8629018a) (w 0x17b449387cd0546 0x27616f82dd09ce 0x1efc4f880fb10b9 0x27942dd88390ade)))) (q (q (q (w 0x31442c41618bea 0xaba0b0c5bb02c2 0x1cd4308836f04ae 0x3a600281bd01d2) (w 0x1eec1fc87bf0c81 0xe5c345418f8856 0x18040b984f9139a 0x109431085a917f2)) (q (w 0x146c198818f01f6 0x139c09385e9027e 0x2740bb82df05ba 0x108c08c409d89ce) (w 0x171c12c825d0b52 0xaf415f85df11ca 0x139c17982ef137e 0x18440b084b1095e))) (q (q (w 0x27c45e8409d813a 0xae59c802b0242 0xca4015805d1345 0xa2441386968057) (w 0xf9c41b873501f2 0x1cdc30880f10aa2 0xae0d582db0056 0xb045ce816711c9)) (q (w 0x1c7417982ef057a 0x2f042b7856d095e 0x1cd40e18737167e 0x27401584e70c22) (w 0x2240de80e90356 0x89c1c940f1800a 0x128c2fa82f30ad6 0x27401580f11692)))))))) (q (q (q (q (q (q (w 0x140de86110356 0xae39f808901d2 0x28fa044c3f9169d 0x140de861101a2) (w 0x7f2002c7410056 0xbb2008c0050022 0x215c008402b85be 0x346383809d837a)) (q (w 0x3a607c88a10239 0x1ccc17782db050e 0x69430885df057a 0x1ccc447873681e3) (w 0x14b420d832305ee 0x34407885ab0b5a 0x141c78579034a 0x440de86110496))) (q (q (w 0x2cc15e88c081e3 0x3a07dc1a50496 0x17442af852d066a 0x3ec2ef85e3110e) (w 0x1c1c1c78579034a 0x184407880df01e6 0x6f404e8011000a 0x217c4998696813b)) (q (w 0x16c44c089e081e3 0x14e422a84171462 0x282207dc611168a 0x2cc08f804f1282) (w 0x4400280d101f6 0x2760de809d08aa 0x8a068c1df071d 0x3ee2a0861107ce)))) (q (q (q (w 0x21fc02182670399 0x18f42bc83d70a56 0x227429d838f0046 0x8e3088b4501a2) (w 0x8c2bc88870a4d 0x2d14068889d071e 0x1420f853b0c22 0x3ec04e8011037a)) (q (w 0x6f40028011013a 0x156410c82f08047 0x217c30884eb0a5e 0x6f40088023000a) (w 0x1601181bd157e 0x155427040118e86 0x139c27c89cd05ee 0x147c008402382de))) (q (q (w 0x10c56885528087 0x8cc30f866c8087 0x13541e48248813b 0x107c3a988cb0eae) (w 0x8e011871481f7 0x1d145e082db10b5 0x6440b7811d01f2 0x107c5af8065125a)) (q (w 0x1fc2011c0230e7e 0xb4407e86210cba 0x12ac03280b7018a 0x1e543ce8717111a) (w 0x22ac39e80fb0046 0x183438c40238086 0x3e4418841681f7 0x24b4059811d0322))))) (q (q (q (q (w 0x11bc14d8065111a 0x107c30687970eaa 0x8c021800501f6 0x10c306879a8087) (w 0x8e39b8023000a 0x1cd2021c3f70851 0x1b643cb40238046 0x184425b875081f7)) (q (w 0x184436c802881fb 0x1430880fd01f6 0x1d92011c7350046 0x1ec2014c257000a) (w 0x12ac14580fb8496 0x1e5c38c80290f3e 0xa600280230f22 0x2194255884301f5))) (q (q (w 0xa414b87130e2a 0x1d5a014c02304ae 0xa3407d40fd808e 0x1d3c3a880fd0956) (w 0x3f6023874481f7 0x8c07e85e51235 0x4401480fb00ca 0x248c1c740298046)) (q (w 0x143e0802881f7 0x24c407c82d08053 0x12ac08f80b3017e 0x1e3c14688850f3a) (w 0x1c5c03281c30e5a 0x1d4c002879b052e 0x1e6c30680290046 0x26a2014c0050052)))) (q (q (q (w 0x25ec26a8b6f0332 0x3ec07c811d00be 0x11c3ba84ab051a 0x1c340e187230e92) (w 0x1db40028773052e 0x183401487710046 0xa600280290ee6 0xa5c24680250e5d)) (q (w 0x70c0088457049a 0xa430880290046 0x236446e80868047 0x8c008860d0a6e) (w 0x9608587ee8047 0xa12014c16f0bfd 0x1e460340478096 0x3ee064888c817f))) (q (q (w 0x24f207ec4031485 0x213c20741218aee 0xeac2d18428824f 0x23f41a6413f9446) (w 0x14a41418577086a 0xf9c36541618a4e 0x5de17e89d882e7 0x1fc39d810b1569)) (q (w 0x1d740308616831f 0x66637f87110ed6 0x174426e814f1065 0x53c03f8198829f) (w 0x1f7426e81631036 0x13641f685d1031e 0x13640b98738829f 0x1745f1414f829e)))))) (q (q (q (q (q (w 0x46408f8261006a 0x5ce002873882c7 0x300c2f8418f8e76 0x53e25c814e8333) (w 0x10f421d84830991 0x43c086800e833f 0x6de25f8c14835b 0x46408f8035139d)) (q (w 0xc5c20a41bd945e 0xdc01c851a837f 0x2c20e1c9f1023a 0x2c62018253021a) (w 0x694344822516e5 0x18242e041c583b6 0x23a44b6842e83f7 0x1fc002877883fb))) (q (q (w 0xa42d18bd88413 0x8662a684068053 0x2caa117c5590f55 0xa2c5654243897e) (w 0xaec527843a8493 0x96622383fb0216 0x2f0a137ca231439 0x1814488401b8036)) (q (w 0x2f460542958b9e 0xab61fa840e8547 0x145a157c0c90051 0x46a15cc519143e) (w 0x168c3fa42c9806e 0x2e406386208597 0xb6605b861885a3 0xb862738c050fc1)))) (q (q (q (w 0xee2090c3450241 0x7d60ed81f503fe 0x472174c3c509ad 0xbd217dc0550076) (w 0xc2a0f5c1f303d6 0xaf416541f3871a 0x2ad2165cbd30822 0xf5c53f43018972)) (q (w 0x113c2a6884a8637 0xcbe11281e0864b 0x122a198c60d10a5 0x2407a43358c1a) (w 0xd561508416867b 0x24141b7c5e70711 0x57c2714391829e 0x1664101832e8727))) (q (q (w 0x29d2197c2ab0b36 0x12142db43978696 0x2a605380a90872 0xd3a1d5c55b05d5) (w 0x186a1a7ca2d086e 0x177a1d6c05d00aa 0x16b41d8c5e10b0a 0x29321dac5b113de)) (q (w 0xe0c56643b980f2 0xf2e30289ec878f 0xf3e2bd84c51381 0x17ca090c52f0241) (w 0x181450b43d788d6 0xd8c01c833687b7 0xf1426843f986ba 0x4341414407895a))))) (q (q (q (q (w 0x3419e441b84a6 0xc4c0d687ec867b 0x26fc0e1885c8627 0x31416c441d89ce) (w 0x4fe1d4813e85b3 0x7de15581f70435 0x304393421b8392 0x168c1e844218e22)) (q (w 0x126a1e8c42f0852 0x5f21bec4a106fa 0x9f431343438686 0xa1a13ec24b04e2) (w 0x8960d28903044a 0x108e1c4893b0699 0x342758529077a 0x9c2212c4050806))) (q (q (w 0x9ee12582ab04f6 0xc74155c7d70711 0x99c2838505073e 0x2c27580af0f52) (w 0x2b420183ff0b5a 0x1094293400b880a 0x13ac055800b04f6 0xef408684228017)) (q (w 0x342948527050e 0x2c2db82b50bb2 0xaaa056c4eb0496 0x11f42838505073e) (w 0x37c05387a904d6 0x176415a80ad04fa 0x2c2db82b70562 0x782005c24b09d6)))) (q (q (w 0x2c27581a50aba 0x78413588b4815b 0x92c05382250506 0x29e27580ad0016) (w 0x61c282820304e9 0x2bc17881e0815f 0x13ac00580ad014e 0x11f448e400b8496)) (q (w 0xec2053c1890d7e 0x124112885f0fa2 0x92c0d385290a4e 0x2b600784eb0aba) (w 0x217c13a42038016 0x1afc088847d044a 0x92c27582030312 0x2038516))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,14295179351),(3,8120885333),(5,1044962122512375955),(8,16644743255),(12,57430765635211376213024841),(13,255036504018761268568699232277),(15,65288930955623952536486021),(17,1026937826451980375),(18,1040449725517078681),(19,8043627195132965789829),(20,3726625148993387438100),(21,69823015288879),(24,59243416400319521383055493),(32,67103352950413652806238343),(33,51683154124870),(34,13825794191),(35,69520835587228885514125462),(37,1035941177416278183),(38,7969822186296535220356),(51,85772108210197),(54,8560262138234951311495),(63,712789),(67,127005673848919),(68,51682885181459),(69,6936768500367971557521),(70,1031437028099858577),(71,8707885637017464512565),(72,1013428127551529110),(74,270245116378251269),(78,2140043014223769698320),(79,1842001386330562566),(81,311992023466418580665611681865),(83,574473397570472570678383362181),(84,68312389455026564260602003),(86,8560329707621383815300),(87,70126147164347284642439316),(88,118207835963539),(93,7379508363184359145493),(95,65289853477490066143232133),(101,17114652853),(104,17181401269),(105,8412530502476195242009),(109,101167217746067),(110,959353042293014660),(116,109961296551961),(118,101167217746053),(120,140749636485285),(123,954848893111279751),(125,382846104058011673),(126,569520428118590073068315631753),(127,12818227229),(130,7933059319581075726472),(136,117657945956485),(144,127008962699471),(145,8412728707044791787668),(147,414377898989232148),(156,10773348932546904498180),(158,140754603008157),(159,56630687965263),(160,1071984268623061157),(162,2089008),(163,53331616145476),(164,2089148),(166,17114243245),(167,1153045214363582679),(171,47832312782867),(176,574474002033404904787401916582),(177,3173168776439746732052),(181,3800421132488487018521),(182,1153047411841998868),(184,1126029652771880980),(185,8120885332),(187,486445391383535689),(188,88255311515560969450618884),(190,1044962122311188615),(192,125909249401001),(199,14362288212),(204,572017632728301606),(206,117110337872029),(207,76775054659769705311027350),(214,14429642884),(216,9445187876035798409257),(219,140202833797310),(222,3726656680789526388756),(223,8449590689239293116622),(224,140754602795165),(225,463926293533237255),(226,1044962119492427926),(227,900803498021822473),(235,125906699329705),(236,53332622827593),(245,892973),(246,722987208043732520057752944644),(247,138004280418500),(249,11953940565911451246596),(250,9445877007603427811493),(251,12819341489),(252,29139474219027),(253,140204444418201),(254,77380661420770396583018518),(256,103916332499085),(257,70126220964852522586415285),(258,2028451434957481429006789376000004),(259,360328106927792153),(260,123153423269975),(268,1153058407294894233),(269,57733181584613656612864136),(271,454917442998018089),(272,16711622680),(273,463926292661289037),(279,15504023716),(284,102266461061265),(289,140203706294487),(292,959366238378950809),(294,136904298897592),(295,968373436022988947),(298,124258908332179),(300,8486470664937689784454),(311,463924642991120452),(316,454892702174330888),(330,17114636476),(331,1153058408100176025),(335,18135842856279375626797062),(336,6641530511650326749316),(337,1787975784867209222),(338,123708548292761),(339,55528894341140),(340,88255274419400942389723140),(342,50583239294995),(343,3726625148993387438105),(348,98531513046213137300832328),(349,122060220833945),(356,175654130839355399),(357,77374979080482511789432852),(358,140754200354985),(360,1824004580007124998),(364,1769943792292634630),(368,6913040431),(369,17114325164),(372,53332488609865),(373,129757876101316),(380,88520953921552),(381,40134791864327),(384,1013430327178879126),(387,628938526951513701686440427536),(390,972894631259349140),(393,1040449725718405317),(395,1031444175731146949),(397,1121520017173315791),(402,16711868617),(405,30829121195326570865147908),(407,9445777915214869012656),(408,16711852233),(410,16711983272),(413,140752991871133),(414,810733705035423879),(417,1044962122311213191),(419,8302007728900203028615),(420,222105442828317),(423,631418941461512557183219908808),(424,3006759),(426,534854480019622002423021887620),(434,118761551274131),(435,69823804988457783964074153),(436,123709554950289),(437,16711999669),(438,17114661095),(439,9445746395516713418912),(442,10810242428942808555524),(445,1567305453124837404),(446,1567305453124878364),(447,1121523865665339576),(448,224306412503116),(450,9261292464478787043528),(455,17181352110),(456,1153045214162247840),(457,9445746394416664518801),(459,1040450275608535175),(460,17248010336),(462,9445746394416463446176),(469,127008962617540),(470,1787969185918369801),(474,8560329699926816137404),(476,110511187443849),(479,53331481927709),(480,8523210793),(483,139653010940109),(485,2089182),(487,17114521807),(488,10847149437785721061416),(489,123709689569481),(491,13503588686185123004494),(493,2089165),(494,1153040266158440636),(495,14631444681),(504,17181294749),(508,98531217821736868141146180),(515,572010485164662857),(524,1031442526463664276),(525,118209849376915),(526,255046175609776619138863742980),(528,7895909108658213396501),(536,8560320698775009263749),(559,140754200207513),(561,40133852299281),(563,124807321944214),(566,138001461330070),(570,10847149441632870662150),(573,52232909922324),(574,70126147164364328548991125),(580,125906229338245),(581,140754200338600),(584,896317492863058052),(590,123709957578897),(608,810733705034899477),(623,140202833862860),(633,8523317307),(648,364833905914200072),(655,136904768659609),(656,40134926082070),(665,69825297104943),(666,130857387729065),(670,1153058409308496073),(671,40134926172177),(676,140754200338601),(686,1044961022799421613),(690,123709488275589),(691,15839551676),(692,101165136601139),(710,3800470672084522532871),(713,1153024865478656036),(727,15089828488003660734473),(735,3726625153942532038681),(736,140754200232089),(737,136904567357609),(738,9445588748635678670998),(741,117108257235078),(747,8412399899736201928725),(763,101167217819798),(766,3557138452),(767,454917444139032612),(768,222105442885678),(778,213856219611140),(779,46732801155080),(781,218254266122244),(782,454914145604149268),(783,213858904293420),(784,222652312633348),(785,3318039),(786,224851335888900),(788,2140029502325107515398),(790,3318025),(792,17114603742),(793,972895731106521223),(797,108312969494662),(803,4161134609),(807,3252517),(809,1153049063325450413),(812,3252519),(813,25994598652606709103656964),(816,216057927548972),(817,15839486140),(818,217707194990636),(820,222105241501740),(821,224854020571180),(824,1480737233094692327419541605974025),(825,213861052039244),(826,216060075294796),(828,2089141),(829,53332421566493),(838,22541934731269),(841,3318085),(845,3252551),(846,3318087),(848,222657145061452),(850,217709342736460),(851,224307217989731),(853,88520954478620),(855,1148541063100366876),(856,17114579125),(858,29139809804293),(864,3318109),(867,70125999540872143038890160),(869,1153041915627348168),(870,131407143452876),(873,486444288650321940),(881,454900949786730537),(886,18135842856281024290144260),(887,18135842856281025699545094),(919,136904768757973),(979,46732801155094),(980,104465954152598),(982,7969952762092520382505),(983,382838957635182617),(985,463922444504735766),(986,1071984270166614182),(987,1044962122311090348),(988,1148519071996018838),(994,7969952822025367224453),(996,17114800364),(997,15906586830),(998,60480052568134),(1000,138004280434860),(1003,127008761307337),(1005,9371648620262064889941),(1007,127005741097110),(1010,140204444418249),(1011,454914145604149284),(1012,17114308765),(1013,127558718603460),(1014,1040449725718405270),(1017,118211795853513),(1019,140754603049148),(1021,1153058408100339896),(1024,1121522215525351612),(1025,17181745340),(1026,3320765255823988736044),(1028,968375086901174407),(1029,32989308690452),(1030,968384434159108228),(1032,968391031027835037),(1033,118211795656857),(1034,53332622827537),(1035,27203967239142594794635270),(1036,3557163037),(1038,101715093651496),(1039,105015844151461),(1040,17181548732),(1041,977365239832690760),(1042,27203708975707367282163756),(1044,9445854485755523735705),(1045,860291444757594268),(1049,123709756727450),(1050,46733808001044),(1053,10268893316),(1054,29140413816852),(1056,1153052360450744493),(1058,1121512867863625752),(1059,1017933926738911410),(1061,16712007896),(1062,222109872128041),(1065,140754200207561),(1068,454892702778163205),(1071,12685058222),(1072,454892702644117542),(1073,16711753912),(1076,1044961022799618244),(1077,12685000861),(1078,55531042119757),(1079,127558449995952),(1080,490934144717955118),(1081,124259512500402),(1082,436895898602479645),(1083,1044961022799683785),(1084,1842018978516606982),(1085,29139004497928),(1088,1153058409375523029),(1089,360328107062009881),(1093,414377898519330836),(1094,40134926082068),(1095,328801260268757017),(1100,1736791),(1101,103366442524836),(1103,136901345706132),(1105,1013409432967815316),(1107,127558718603428),(1110,828761849185280148),(1111,382835108740366361),(1112,136901815607460),(1113,136901949825159),(1115,436895898602283028),(1116,53332622876701),(1123,117112082825237),(1124,3726571094801937383449),(1128,4026867729),(1129,136904768675993),(1130,136901614051380),(1133,828744798835220500),(1134,140754200363189),(1139,1121523864994226360),(1140,495452589698629654),(1141,136904298913976),(1143,136904701649080),(1144,17047216301),(1145,118761685827731),(1146,463893304023654407),(1147,1062975421307985957),(1148,8523218991),(1150,109413756452999),(1151,30528992849413294539522084),(1154,9445746394417134690464),(1155,9445746396066469306528),(1160,140754267447484),(1161,463918595878494230),(1162,127008962560166),(1164,1040432680938946695),(1166,8449437547608159715461),(1169,101167217893526),(1170,1130504673687863446),(1171,60480052568102),(1172,1148519072197345430),(1173,56631627399206),(1174,463926292795432998),(1176,1144015472569794708),(1178,1153061705024471221),(1179,8523409190730717511816),(1180,16711983288),(1185,1153061707239112876),(1189,99517144924293),(1191,1153045214564909263),(1194,846777897163571333),(1195,564557484216872355952596328596),(1196,3136320334185749331972),(1199,31131979875570177766735876),(1200,140754602934462),(1203,4685972948162437439538),(1204,1130522268155822230),(1207,572018182081609791),(1209,387322213545590788),(1210,127558852821167),(1212,53332421550148),(1213,69825498669085),(1214,69825498669141),(1215,125907571867812),(1217,1148540514956067020),(1220,2250764014361342476316),(1222,38386863166017186210103340),(1229,118211795820692),(1230,129754050429085),(1231,69827176046639),(1232,69825296998447),(1234,490941842641748012),(1237,56631627382820),(1238,47831507476487),(1239,103366241058964),(1246,56631425687559),(1251,1153058956044050606),(1252,46731995848709),(1257,56631426293839),(1260,59380540940356),(1266,8523595835),(1270,17181958366),(1272,56631627014151),(1273,123705863905296),(1274,118211795779732),(1275,70126220906306276918108296),(1276,8523368657784785150088),(1277,140752857825467),(1278,6510313551),(1279,1824027674583752780),(1280,1783495277937418316),(1281,53332018831433),(1282,136903627808916),(1285,981902929958609095),(1286,8523395679932774949014),(1288,972895731106570390),(1289,999917878962102407),(1290,7564011834922329342097),(1291,17181958349),(1306,53332622778385),(1308,16711950489),(1310,16779149537),(1311,16779092193),(1312,17181917413),(1315,999917878962176153),(1316,16711876792),(1317,7969961822626411495577),(1320,569517707998579934010404946054),(1321,1049447026616762533),(1324,55614388154938324832272447),(1325,140754200355000),(1327,140204444156085),(1328,972895731307823254),(1329,490941842641748005),(1330,1842020078028251140),(1332,125908511531209),(1333,1031448024021876937),(1334,123709488275604),(1340,118761551708293),(1341,4161085457),(1346,1153045214564901065),(1347,972894630990553221),(1351,1153061709118496990),(1354,628941248031101359237451366550),(1356,140754200355032),(1357,122608030015634),(1358,1121518367436087431),(1359,136904768757975),(1361,130305551278212),(1365,1040449724912705683),(1366,125909182357661),(1367,140203101954205),(1369,534855084371945943980223701127),(1371,986407080079573087),(1373,4161183773),(1374,65289410679057909309161607),(1376,2089189),(1377,1648386740299874343),(1379,22542404427784),(1384,16711852185),(1392,99516071190662),(1393,86321931657350),(1397,1153058409375604949),(1398,887308094182588581),(1400,136904567062696),(1401,10847149439983603220486),(1403,1842018980395655174),(1414,22541666254865),(1415,17114652862),(1416,14966988897),(1422,12839352759550854438940),(1424,954875284611965093),(1425,17181409453),(1427,1837521980522930254),(1428,463926291520200745),(1431,1153049061915730065),(1432,140752186679453),(1433,16711614633),(1434,140751247286460),(1436,463918595274121235),(1442,17181352109),(1446,1324083581899038729),(1455,139652338819167),(1457,123709488275652),(1461,123709689569425),(1462,124808865546388),(1463,6510329933),(1464,1121515609998917656),(1466,2039977),(1471,454896551270432809),(1472,8412679160296561352741),(1474,29140078370836),(1476,122060287959187),(1478,454892702778335252),(1479,17181802675),(1480,954848886466486293),(1482,99517547618454),(1484,103915929854108),(1491,117111478493317),(1492,454892702644117512),(1494,968375086901149849),(1495,382835107062530056),(1498,7969961814928219381896),(1503,224854221955118),(1504,4685936917166730846270),(1505,31131795439656287464644612),(1506,3800484189480675614761),(1510,328789163828871193),(1511,7859159753297432559769),(1513,382843355748802585),(1515,564566551308115938458780082333),(1518,222852783928994738480156295172),(1519,572024229798355023),(1520,572013783632502857),(1522,55528357437448),(1525,454917444138770437),(1527,53331481927688),(1528,454917444944371785),(1532,222109872152620),(1536,29139809837073),(1537,67627347927078),(1539,65289853400911829846261893),(1540,53332018634781),(1548,123616465476733266517180420),(1549,3020234781),(1550,12147990681),(1561,454892702174257172)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2732114 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13ac10180a70159 0x3a053c00b0496 0x141c016847d0686 0x92c2758187015e) (w 0x21a41c440ad8016 0xad42db83fd062e 0x148c1a68049050e 0x25d42ae81e10496)) (q (w 0x1262bb80a709d6 0x1faa057c431001d 0x14a40d380af0c76 0x29c00584eb0092) (w 0x3c0c480ae8093 0x13ac29381a7015f 0x1220d3c0a70016 0x13ac05381a710ee))) (q (q (w 0x13ac00580ae8093 0x2be1a5817c814f 0x1fac00783190d99 0x69405681e1108e) (w 0x2c12585290a4a 0x13ac02480af014e 0xe2442387b682fb 0x3c0c485070632)) (q (w 0x29c005824b015a 0x5f41a284eb015e 0x1004439400b8092 0x2e297800a8093) (w 0x29e0c382d304e9 0x24c2056c1071231 0x2be12588ad0f72 0x41e387807f0e21)))) (q (q (q (w 0x5f63a5807f0e99 0x2fa0d2c251103d 0x151428240bf88ba 0x2b0c3e641a78ab2) (w 0x7dc19742039256 0x7e605b81f8844b 0xeaa133c0c90595 0xb8c4a1426b861e)) (q (w 0x1e34594878e84f7 0xaae03f877a84fb 0x2a7a15ac6110bc5 0x143be42b78a86) (w 0x241c5b542cb80fe 0x136a169c15f09c6 0xc6a178c3d9097a 0x12f44a7430f897a))) (q (q (w 0x6040f043198712 0x14720c0c5b304a2 0xd7a108c211042e 0x6a20f9c36103e6) (w 0xff453540f781ee 0xbcc0f382ee842f 0xc762288a0c8637 0x5860d1836702c1)) (q (w 0xca42558a591781 0xfcc1fa8816865f 0x2af21a1c413081e 0x1c9a1a2c10908a2) (w 0x223405980c30246 0x1d7406987830356 0xda2061c4ef055e 0x16bc08f412382be))))) (q (q (q (q (w 0x14441b0434b8232 0x1b7c3708675075a 0x8f411c434d8ae6 0x10e25280428473) (w 0xa1a11ec4a903b1 0x83c28e42878f6a 0x84610882f30416 0x10421afc4bf0c61)) (q (w 0x2d7c45c436792b2 0x122441d87a8873f 0xec658787868757 0xf5a061c0c30eed) (w 0x110448343bd8b92 0xffe30884d887b3 0xe92155c0050555 0x92c12444058abe))) (q (q (w 0x104e07787c48493 0x6d2211c2f71651 0x27f40de41b584ba 0x23cc1808a0a837b) (w 0x1cd2212c449021a 0x282c21f4427938e 0xb2e16587868853 0x1e12215c2090f05)) (q (w 0x3145ee442d8556 0x10c615f87ae885f 0x10ce1e086011099 0x6040b044358c42) (w 0x25d414885490b0e 0x122a0b0c4eb0a62 0x170a0c0c60d16ea 0x112c0a7416182c2)))) (q (q (q (w 0x19443d44378c1e 0xcd40b085348873 0xf961f284e282c3 0x10f6392807f0e4d) (w 0x41c3bb82af0ed5 0x1caa22cc17d0f0a 0x1cd222dc723055e 0xc943b640d381a6)) (q (w 0x234c389445d855e 0x212a22ec53708ba 0x11743bc8469888a 0x117629b81610f1a) (w 0x11743c1807f0ef1 0x1de2235c76d0662 0x11743c1807f0046 0x6ac235835302c2))) (q (q (w 0x11745ba874e88bb 0x11741b5873488bb 0x1cd4043845886d7 0xa4c1488a9f0a7a) (w 0x184c46e8aeb02c2 0xa461b588ef0a6e 0xdae39982af0e6d 0xdae1b580fb0ea1)) (q (w 0xbf439a84e5043d 0xa41f884c0843f 0x1c2438a821f12ea 0x296c14982cd06d6) (w 0x58429b88dd0e6a 0x1cdc54c84450e72 0x2374043873a843f 0x87c52d82930a6e)))))) (q (q (q (q (q (w 0xcec2bc8286843f 0x177c21e886b044a 0x1e9c07c81bd092a 0x1bfc1f58b2f0fa2) (w 0x1ddc064861700be 0x21c083817d0f0a 0x58410f8853089e 0x14dc46e87350522)) (q (w 0x296c1498a99059a 0x9e417d832a820f 0x1a84219416180ca 0x2dc062816082fb) (w 0x586032816f023e 0x1e2a083c60d020d 0x111420a41bd80fe 0x1fc39d421f87f6))) (q (q (w 0x1fc0118738844b 0x9e61fe84168047 0x2012143c60313d9 0x30c3c242918582) (w 0x57e0af83e48187 0xc4410b83d306f1 0xa5e14b8734842f 0x2aca160c9550e69)) (q (w 0xf6c4c142cd8672 0xcca195c3cf0796 0xf8c1ff433b874e 0x38e071873486d7) (w 0xd3e1c384c3069d 0x8342fe882504c1 0x17f21c3c2ef05ea 0x5fc39a43a78182)))) (q (q (q (w 0x9ce139873482ff 0x1cd21e5c7a90e69 0xa3439a427184e2 0x3ae0758734851b) (w 0x1cd213ac2750e69 0x95c07a427784ee 0x35e06b873481eb 0x1cd206fc0df0e69)) (q (w 0x9a439a40e781ce 0x3ce079873484d3 0x1cd20c1c1830e69 0xa2c39a42898512) (w 0x92e12587348517 0x1cd2167c2cf0e69 0x61c39a4185830a 0x6260c48734830f))) (q (q (w 0x62a14dc2570535 0x9b439a418b84ae 0xb5616a873484db 0x1cd21e9c89b0e69) (w 0x3b439a43e59162 0xffe44f873481db 0x1cd2227c8dd0e69 0x217c39a445d915a)) (q (w 0x11be498873488d7 0x1cd223bc9350e69 0x248c39a447d9252 0x120e48e873488ff) (w 0x1cd2242c94b0e69 0x53439a448b8d62 0x12364d78734829b 0x1cd2247c8b30e69))))) (q (q (q (q (w 0x93c39a449792ae 0x12664098734849f 0x1cd224dcae10e69 0x95c578449f955e) (w 0x12965a287348943 0x1cd2257caad0e69 0x95c57644b19662 0x12de5ca8734896b)) (q (w 0x2e62244c4890e69 0x249439a44bb84ae 0x131e60e8734898b 0x1302265c8a30e69) (w 0x1f7c39a44c184ae 0x75e0eb873489a3 0x1cd20cec19d0e69 0x95c05d40db81b6))) (q (q (w 0x136e33c87348177 0x1712065c0cb0e69 0x95c41544dd84ae 0x3c6078873489c3) (w 0x1cd2068c0d10e69 0x297c39a438f871e 0x21e12b808689d3 0x1cd2150c2570541)) (q (w 0x95c1aa44eb979e 0x2be057873486ab 0xcf2053c0a70e69 0x2c39a425784ae) (w 0xcf62fb87348017 0x1cd2277c8110e69 0x92439a43ab8756 0xc1441a88588493)))) (q (q (q (w 0x10442d388ae860b 0x5600b801509e3 0x5e3bf81070ef9 0x2442018c0e10061) (w 0x22620f7c54303de 0x89439c44f5800a 0x5c03f8786844b 0x13de22489f6802f)) (q (w 0x6fe22083fb037d 0xf2a06eca8701b9 0x306c5fc44f98516 0x109227dc6a105de) (w 0x112453c44258fe6 0xfec319800f07f6 0x17e2212c4250892 0x2d8a280c5d50986))) (q (q (w 0x109415a85651546 0x141e00580d2856b 0xde2284c0b304e5 0x1e221efc54507be) (w 0xa64599450b9472 0x2f14237450f8f12 0x208c09481250f0a 0x44c524893916e2)) (q (w 0x143c3a681070f0e 0x4963c482930bca 0x1e243b588230fc9 0x7ee0fd87888253) (w 0x24e43c28bc509d1 0x44c0fd8b71025a 0x1d34092878b0252 0x1e2408387870a1e))))))) (q (q (q (q (q (q (w 0x1dac5e28b70824b 0x24e44318a490f0a 0xa4c287874d0226 0x4a63c481070f0e) (w 0x1f9c30e81670a11 0xa5c3bb84950496 0x24e428587830f0a 0x4a446a82190ed6)) (q (w 0x125a096c7890c1a 0x235409282d501c6 0x4963c4850f0252 0x24e4092812d0e4d) (w 0x4963c4812911aa 0x4a617782db0755 0xaf4096c24b04e1 0x24420fdc0eb0252))) (q (q (w 0x13141cf87830c22 0x20ec1e9818708fa 0x4b407180e70e4e 0x4a415e81fb0eee) (w 0x4b64ac85be8253 0x21da0c3c3fd0711 0xc4404741fb8a8a 0xc444bf81fb09fa)) (q (w 0x15145b687ea811f 0x9b42b341fb8622 0xc442ac897f0a06 0x23e0fd808f0a8a) (w 0x7ee1a589ad013d 0x6be0d78bc304c5 0x18a210cc0390c49 0xafc4054263807e)))) (q (q (q (w 0xbdc0b384f084db 0x9c606485030a0a 0x82e4cf820b1805 0x10fa093c2c7024d) (w 0xd0a14bc403021a 0x33c18242a38546 0xc163f48148819f 0x1044188c3f31349)) (q (w 0x16a423c89a48697 0xd2c12d8311081a 0xb542f141f183e2 0x2084505425b8c22) (w 0xe12188c449029e 0xd2e1ee85df166a 0x9fa1c2c6b50869 0x75c399421b8436))) (q (q (w 0x14e41f58140873f 0xd7400982188283 0x6f43c0401386c6 0x14142d585dc837b) (w 0x8662ac85430c1a 0x16f4230833508b1 0x16e4092844f0e5e 0x1eb21b1cb750c1a)) (q (w 0x115c146834b057a 0x1e143b580c3049a 0x1ccc1b185430a9a 0x16e4092871116ea) (w 0x23d44b940c38c1a 0x2dc06281070f0e 0x15343b58065023e 0x150c06981ab1702))))) (q (q (q (q (w 0x1e0c2dc81250e22 0x15343b585210186 0x30e2dc81250e22 0x1e1c273860d0b25) (w 0xd2e15e816f020e 0x8640f781f50969 0x7be3068107052a 0xaf40f7834b0f09)) (q (w 0x7d613281ab0186 0x1e145c084e70b25 0x30c083878703de 0xe120f7c60d0356) (w 0x1fa43c5821991ea 0x2dc21084a11702 0x6ac38881070f0e 0x7d40f785b9024a))) (q (q (w 0x7bc19a8b8083df 0x1834061844f0356 0x7be5ba87328187 0xc03440c38186) (w 0xa2c09440698202 0x7d62a283208253 0x1c8a0c2c1850e65 0x12da19ac769092a)) (q (w 0x1bc399434b8216 0x2b612580ac80df 0x11f20e7c1cf0e65 0x19aa1b1c10b0516) (w 0xbbc17a82dd045a 0x1bb21d5c3c1177e 0xd417783a7041a 0xb1c08f811905ea)))) (q (q (q (w 0x66c10d420d8182 0x1214160802108d6 0x860c182890496 0x3c210dc455150d) (w 0x894087847f0c22 0x67416a83d3001e 0x96a06dc0db01da 0x20841c440ed8ac2)) (q (w 0x127430884b9097a 0x1fdc0ff83d281e3 0x181c0db82e308ee 0x1cec475873c833b) (w 0x24e4399802301a6 0x8e146886316ea 0x19c0ffca6d0e71 0x27e407b425b8166))) (q (q (w 0x13c19e847f08de 0x109408c811f01f2 0x223439b83e70892 0x44c06d819d04b6) (w 0x1d0c39984f50e76 0xf044c440db8046 0x22dc177831b053a 0xfd416d82e70e8a)) (q (w 0xf2c23f87391582 0x16c07c808f12e6 0x47c08c873700a6 0x13d439980d3111a) (w 0x8c3a180db0e7a 0x2bc24181ac81ef 0x1cf406980f70166 0x13d439d824b01b6)))))) (q (q (q (q (q (w 0x36e39980230e86 0x148439c808f0e6d 0x62413a82d500ce 0x2cc27a811301a6) (w 0x132c068802681ef 0x184412d82d50962 0x43400780f70e7a 0x44c12580f9021e)) (q (w 0x1d0c39984f50e76 0x2f5a013c0b30046 0x3b425884cb01a2 0x184412d82d5095e) (w 0x128c21440d18166 0x1484269838b0e6e 0x25f44b98b270702 0x1cec06380b910f2))) (q (q (w 0x16542bf899c8173 0x81c5e683c3044e 0xbdc18b8a530e6e 0x2e439c84ef011e) (w 0x17842d685c717be 0x12343a2816711ea 0x1ccc16a849f0cc6 0x34439e85590166)) (q (w 0x1d0c08984f50e76 0x223c27288f68173 0x25cc19689bd11ea 0x1ce404787370a42) (w 0x1c74033868d016a 0x156405387410172 0x34439e80d30a0e 0x44c12580b3004e)))) (q (q (q (w 0x1d0c39984f50e76 0x282c1b940278046 0xb54331808d05ee 0x1ce445b871d0822) (w 0x23c1f58545014a 0x17c39b89730dee 0x2234027805300b6 0x34c2ac811f0232)) (q (w 0x1bda033c4f50e76 0x1cec16a80f1161a 0xb413a408d89ea 0x151459a8321005e) (w 0x1124188837706e2 0x13c032873707ce 0x214202402d8c22 0x10440a5838905ee))) (q (q (w 0x112405280a1029e 0x2444b982bd07ce 0x14c02d802d0e6e 0x46408f888d01f2) (w 0x184427a873b0e72 0x29b2016c08d0e3a 0x1cf401682b504d2 0x1ccc06d802700ce)) (q (w 0x1d0c27a873b0496 0x9540f040278046 0xf4c0eb817f09da 0x100c23f84d108d6) (w 0x2024010800f021a 0x13d439d80270512 0x8612580230e86 0x1772011c6111041))))) (q (q (q (q (w 0x15443994027857a 0x14e17e8266805b 0x2b200bc2cb002d 0x1144166405b8516) (w 0xc603a803080cf 0xf7a03ac2d70115 0x10943634085862a 0x23605580a88117)) (q (w 0x52048c20f0415 0x139c0e14015818e 0x29e14c87328143 0x1cca054c54f0e65) (w 0x5fc39940ab8476 0x2d62a38732815b 0x1cca05cc54b0e65 0x8fc39940c78a76))) (q (q (w 0x34e11b873281a3 0x1cca06dc2350e65 0x204399407d80fa 0x1de03b87328103) (w 0x1cca035c06b0e65 0x60c399407380e6 0x3c6147873281db 0x1cca07bc2890e65)) (q (w 0x68c399414b8336 0x1ee03d873282ff 0x1cca0c1c1a10e65 0x72439941898396) (w 0x6760e887328337 0x6a20d0c1cd0e65 0x6ac0c641a38356 0x62e0d5818a831b)))) (q (q (q (w 0x20a0d4c1ab0481 0x6ac14d40838356 0x92c14584ea8357 0x2a4232837e835b) (w 0x26b41c240a7814e 0x2764cf809c8387 0x80c1fb8c190dcd 0x72659c83290146)) (q (w 0x6820e5c1f90431 0x686068817f018e 0x3c403b841b001d 0x7462d38204839b) (w 0x75e20883950611 0x2eba102c3e709ed 0x2eb2105c9f1006e 0x254106420f81e2))) (q (q (w 0x188204ac0c1058e 0x2e32106c2d1055a 0x78210cc40f0b4e 0x292a055c0ab01a6) (w 0x34e57183410306 0x204228810b026a 0xb41bb423581e2 0x18cc06e42378102)) (q (w 0x3761fd8443082e 0x2a7a0e0c6050381 0x112c187423b8152 0x90634a81f2847f) (w 0x5a12ac0050e1d 0x5e20f8087000a 0x11a12dc0050ed1 0x11e1fd8a611422)))))))) (q (q (q (q (q (q (q (w 0xe601c803d0235 0x106c14082e50345 0x1c40078aab04a6 0x42c09a80790102) (w 0x9a6072827884cf 0x2cc06484190ef1 0x9e650981a284eb 0x922023c10b008d)) (q (w 0x1dc603424981da 0x1141d0809a8513 0xb4068819d06f2 0x2982022c3e10706) (w 0x944055409b94a2 0x346078820f033a 0x12a107c0cd1865 0x3b413b404b8776))) (q (q (w 0x2a5454e428f81ce 0x183436583fb021e 0xd94077800e8533 0xfec04d40ef940a) (w 0xa6e145846e8137 0x106c140821d0345 0x147a086c253021a 0x6940ce41a38152)) (q (w 0x7820cec2850506 0xb8c12882850296 0x6740e741a58f72 0x9fc0fb8188833b) (w 0x841b187128313 0x30ca0a6c42b029a 0x9f45bf89270036 0x2b04163878f0f1a)))) (q (q (q (w 0x15ac13d86af03c6 0x130c2808961151e 0xe2200dc5cf0856 0x10ac1e7801b07b6) (w 0x260c4f6401b829a 0x53621583cf07b6 0x5dc4d5826f14c5 0x12c5c441cf89ce)) (q (w 0x4ac0e6800f11e6 0x2c82025c06f00ee 0x2ac28188a710de 0x200c52082b10b56) (w 0x165a055c0b50ab2 0x4ae2c188410352 0x5b415e82f717a5 0x62a0b6c0c91006))) (q (q (w 0x158c2cb402f805e 0xf641b7418b87c6 0x3a0d4c441120a 0x20f2037c06f00ee) (w 0x2ba03bcabb0ad2 0x66a081c10301ae 0xcf2035c18300d6 0x43e07b8183021e)) (q (w 0x66e05e840b0025 0xa020e6c979039d 0xbba0e7c605171e 0x15840e782db004e) (w 0x173c078810b034a 0x274c0f840278c0a 0x139c0bb82fd0bfe 0x280c3f482950f0a))))) (q (q (q (q (w 0x9c3c3876b087a 0x5220bbcc09000e 0x2074302814988ee 0xbf40e6417782ee) (w 0xd3c50b8388834b 0x5220e6c605079e 0x10b20a4c60501ee 0x1dac5608a03034a)) (q (w 0x16e423881cd0f0e 0x65a0bbc177000e 0x24b410189f106a2 0x2b0411e82110556) (w 0xca40fe83290bca 0x69630285cf0eee 0x139c5f880430145 0x1794560823d0556))) (q (q (w 0x9c0d240438652 0x9e0bb87690efa 0x9c2dc84710399 0x9c0218776804f) (w 0x9e0bb87690efa 0x9c021c6050299 0x28e0788bb4804f 0x1c39d835f004d)) (q (w 0x5363058b22804f 0xe240f082b31065 0xf3c011814d0afa 0x1cea0a6c1b70486) (w 0x9c39c4177800e 0x3c40698266804f 0x158413d40d388a2 0xf3c1c485e30986)))) (q (q (q (w 0x6960e087e90c0a 0x73660481c18e3a 0x10a0e7c3750551 0x740e74043839a) (w 0x7620784110926 0x10c25f860b1509 0x2cc03b4043804e 0x42c06982670e4a)) (q (w 0x1c92069c45101e2 0x34c3878095034a 0x1ce40bb8043004e 0x2841998af2804f) (w 0x92c024404389ce 0x9c0a440498712 0x9c063836c804f 0x285c2808388804f))) (q (q (w 0xab2069c3cf0c0a 0x26f44b940bd817a 0x56e0ad8a148293 0x1cea0e6c3090821) (w 0x42c27c41c18382 0x15e02b8816839f 0x70200dc6050035 0x1caa0e0cc09000e)) (q (w 0xc0c47f41a5834a 0x2dfc37185a5048a 0x285c02441e382de 0x6c0e08605079e) (w 0x12656084ed004e 0x302445c84a30915 0x70418287268383 0x1c0248783000e)))))) (q (q (q (q (q (w 0x34c2be846a8093 0x14bc1b641f1852a 0x15d406941f78092 0x5043b540d38092) (w 0x70421e81b100ea 0x1bfc3c282e30c0a 0x7dc06983b10196 0x51411380270462)) (q (w 0x1c02485750a1a 0x6da00dc0270036 0x6c56081a501fe 0x1cec00d84bf0916) (w 0xaf40a64049800e 0x9c245822903c6 0x6c25f8049028a 0x6e39c80070e76))) (q (q (w 0x11a013c0610ce1 0x2032023c44701e2 0x20405f843b020a 0x110c1fd80f10216) (w 0x1e0460487308093 0x1d63ed878080c3 0xbbc1798091177d 0x20f205fc5fd17f2)) (q (w 0x7e2065c8750b4e 0x4b432783ad0272 0x15400a84ad1402 0xf141ad836681a7) (w 0x106c03740ff89aa 0x346063817f01a2 0x272082c32b0e89 0xbcc11582a90b42)))) (q (q (q (w 0xafc30082ff05fa 0x17f41c383f917f2 0x25f41c0819b017e 0x1a6c05fc4d71406) (w 0x107c50089ff0c9e 0x222a096c4ad1406 0x4e630e85fd02f6 0x4be078810b025d)) (q (w 0x1f437b414185f2 0x50c09c80b30282 0xa8c000864f079a 0x133c2568a031402) (w 0x4b60828707025a 0x1a844c68bf90a65 0xf5c196858c8283 0x79412f85a10b4a))) (q (q (w 0x17f417a8af70816 0xe042698141058a 0x13541e286a10dca 0x4b40a0ca0312fa) (w 0x58a096c739020a 0x47c501841f01a6 0x414069c0ff0192 0x280c08f805d00aa)) (q (w 0x1cdc09687390192 0x186195806081ff 0x12b43508651017d 0x280c500869b094e) (w 0x2cc03e812e817f 0x4e438286f505f2 0x129c35086511812 0x280c50082a30002))))) (q (q (q (q (w 0x2fc1e684cf095a 0x50407f8061083e 0xd0a030c0ff00c2 0x280c069807505d2) (w 0x2e4408f805d00aa 0x1ce407f832b00c2 0x1c8c05d80ca80c3 0x18607f80610ed2)) (q (w 0x11ec1d782151009 0x97415f82c506c2 0xf3451a8a03012e 0x234453d853f00c6) (w 0x43400740638462 0x12b41d58b2680eb 0xf240be407d8282 0x15c1b04097894e))) (q (q (w 0x18c37b405786ba 0x59c018406380c2 0xcc01f800f0372 0x103417b881706ae) (w 0xc8c21f829707de 0x128c253809700ae 0x2f420381410216 0x414030806300fa)) (q (w 0xc9c2ce85168063 0x1c1a01fcbdf0ada 0x1cdc030803101f6 0x15e604871c8063) (w 0x42c38340318062 0x1f64de810080c7 0x1a6204bc1ef0e85 0x1f2a05dc33705b2)))) (q (q (q (w 0xf3c3e482870986 0x2fe054884a817b 0x29a41c484ed0119 0x3d404d8a110fe6) (w 0x2361fd82a104ae 0xe22065c2fb0a35 0x34e2ac826b0cc6 0x1d0207ac5390769)) (q (w 0x218207dc743020e 0x3fe4e4811f035e 0x3fc11488710da5 0x5bc13282c5057e) (w 0x43605e878081ff 0x150c59481a50f31 0x43410f888105ee 0x140a086c1430c1a))) (q (q (w 0x29042d588a7005e 0x4b6211821e805f 0xc94222829901dd 0x1794266873901df) (w 0x25c3a180fb021a 0x281453c808c821b 0x4be08383fb088a 0x16ac2e9865303c1)) (q (w 0x20042a18a410976 0x1834192812f0ef6 0x114c30685c08273 0x150c14988e68283) (w 0x5160a081388287 0x1c3c39284390669 0x21120a6c325025e 0x114c0898a49025a))))))) (q (q (q (q (q (q (w 0x25c0868145029a 0xba086c0fb0e86 0xbe30685430ab2 0x175c3b7888d0e29) (w 0xc941f881db005e 0x3fc38641458c1a 0x102c59440ff8052 0x3fe192849301fe)) (q (w 0x5120a6c8351719 0x1c1207fc14101fe 0x51624a84c1111a 0x5140b1c4530b81) (w 0x3fc3068325066a 0x1d0c07d810d0812 0x54415a40ff812e 0x1e343bd8a6d0352))) (q (q (w 0xb4c29f86fc821b 0x1de43b4844b028b 0x4340b78325025a 0x18341f881db005e) (w 0x220454f8778825b 0x1d04306812d0152 0x1e32054c0ff020e 0x7bc017c02f055e)) (q (w 0x1db430683f103b6 0x58c389412d864a 0x14fa096c60d025a 0x1c3438a86f302de) (w 0x54c1d282f717a6 0x57c15e882909c6 0xe242af882107c6 0x112c11f8437017e)))) (q (q (q (w 0x1834192812d056e 0x2a605480ff025b 0x12ec1d285d30401 0xf8c01182f7147a) (w 0x4e41c48b290abe 0x1dea09cc437047e 0x2e4411d82b71866 0x4bc3bc87250e1e)) (q (w 0x150c2d58652825f 0xabc2b0878d0bb6 0x1834192876d005e 0x62a017c71303de) (w 0x174c0f085830472 0x8c51e84bb0256 0x8fc1c4855f07c6 0x10dc30780bd020e))) (q (q (w 0xbc11d802f0047 0xbe05480ff025e 0x1e3c59481430f19 0x87c0d182f7020e) (w 0x29c011812b8ef2 0xa43c640238256 0xc94425876d0a86 0x1ca405f80cd08a6)) (q (w 0xbc0118a3908a6 0x6a2011c0ff0152 0x29b415a861102a2 0x8e01187428053) (w 0xc62017c8f109c1 0x29e308836b029e 0x2a6193832d085d 0x105453c83130119))))) (q (q (q (q (w 0x2361fd84431336 0x29c25c84bd037d 0x36403740a78882 0x33607880d0817f) (w 0x940cf85b10fad 0x9619f84510216 0x11441ea8339046d 0x366226834681a3)) (q (w 0x3fe0c980910375 0x1de2093c0c9024d 0x11a2095c78d055e 0x32439c412f8a86) (w 0x7bc032811f0287 0x1c1c39b812f029f 0xa64074809a825f 0x111426681ef020e))) (q (q (w 0x1d0c0a780e98e86 0x1da40648218829f 0x7bc097814f0ede 0x3a607480230e86) (w 0x3be3a180ef0e51 0x3bc09cc0290271 0x1024083874110f6 0x4e2077c0650e86)) (q (w 0x1dc43b681398812 0x1d0c0f7810701de 0x4b439540ef81d2 0x1c92093c77b024e) (w 0x304619412d828a 0x49c0b782af025a 0x7bc097812b0896 0x83c22d41278c1a)))) (q (q (q (w 0x1dbc30683ed0726 0x2b1c37d412b8896 0x1da40b7812b038e 0x4bc093876d0ede) (w 0x1d0c07480ef03de 0x18c04d40238046 0x111401181070532 0x1c4a074c4cd0e86)) (q (w 0x1c5c0f780e90272 0x3a63a18023020e 0x1c540748bc50e1d 0x7bc01187170e1a) (w 0x2f43a18107025e 0x5043a183250e86 0x2fe432340238e86 0x16430d86210cca))) (q (q (w 0x117c39c405180a2 0x3a60928710817b 0x1ce03d8073001d 0x1ee3a180230185) (w 0x25c4d681570709 0x299412040ef80f6 0x19429086b5024b 0x1ec04b80fb0652)) (q (w 0x2f945e18b7e824f 0x65406286210c02 0x24b444681f90326 0x25c032812702de) (w 0x146a04bc07b01f6 0x1fc04b40fb8426 0xcc43ba409780f6 0x1d0c07780970f02)))))) (q (q (q (q (q (w 0x25c429873681df 0x1ce43a180ef0c12 0x1c1c03dc07b00fe 0x1d0c30680bc812f) (w 0xcc43864097812e 0x3a403f8096817b 0x2ea011c02300f6 0x223c10383a9007a)) (q (w 0x3243bc89f505ee 0x194446811d0166 0xf6011842b0412 0x4e1fc80130d3d) (w 0x1bb203dc0050e4d 0x25e08f805500ba 0x2ee28b82630a31 0x952074c1150249))) (q (q (w 0xcac3c340ef800e 0x68437b41158f3a 0x1744b981f902ce 0x47c08c804f00aa) (w 0x196c08e412588c6 0x1a9450083bc824f 0xf2409383ad0dc2 0x231c17b81470026)) (q (w 0x1cf409280c5016e 0x1cf2009c74107f6 0x1cec1a9801300c2 0xd5401784dc8027) (w 0x184401482b50aca 0x5fc2f283fb0882 0x14c39f40298e82 0x184405586110e72)))) (q (q (q (w 0x1cec009802906a6 0x4141b6878a8027 0x5c0098115018e 0xc2c09340138046) (w 0x2452014c693016e 0x6e444781910646 0x8bc175816705ee 0xa2017c0650ab2)) (q (w 0x223435a8bef02c2 0xa603284090866 0xa401881610ef5 0x4c01e802f06a6) (w 0x5843c240298e82 0x1d040098029005e 0x1cac30b810c8053 0x58430884cd00ca))) (q (q (w 0xa439d802f012a 0x1e62014c0130e82 0x454195802f02c2 0x1c9a017c0130052) (w 0x1e2c21c8605027a 0xa408a8013005e 0x1cea009c023002e 0x259c1794029820a)) (q (w 0xaa411984e7124e 0x1984314864f0cde 0x24447c402f8cca 0x91c052802e807b) (w 0x118c04b8973057e 0x17402a85fd0232 0xbe009803d023e 0x49c20e86930615))))) (q (q (q (q (w 0x9c16e8bf917de 0x31406482f505de 0x7ca029c03d016e 0x18841d6832d0142) (w 0x180402ec6650d26 0x3140648053057e 0x25ba029c03d016e 0x65c579851906b2)) (q (w 0x15602a82d90cae 0x169402a81490239 0xc6c17a81e504be 0x2dc0628053058a) (w 0xcb40f94053807a 0x107402ac6930c42 0xb7c16e8bf9004e 0x31406482ef05ea))) (q (q (w 0x1743344027816e 0x32401382bf007a 0x2a2013c0b7018a 0xd642f6839b0902) (w 0x2bcc09d851906ae 0x192408e837d169a 0x186c4b986c30cae 0x314064809f05b2)) (q (w 0x32a02ec0b70182 0x16942d3805d065a 0x7940f4825f0b42 0x75418d82f503d6) (w 0x14c01382c503a6 0x9e0148013005e 0xd32017c4f50045 0x168c1fb83b301f6)))) (q (q (q (w 0xca43d9891311d2 0xbc01340539672 0x152017c88d004f 0x1944af86691192) (w 0x15605b80c50192 0x2f3202ec2bf09e5 0x17402a8169045a 0xbc014806501fe)) (q (w 0xe02014c0270026 0x5ac1c68be103f6 0xbe1948883027e 0x223406281c901d1) (w 0x4fc1c6802f00a6 0xca40b580071106 0x8c00980270052 0x27fc0ec86a08027))) (q (q (w 0x1c1a013c3bf12f6 0xb0c13040138026 0xd408f4029848a 0x47c034802f8232) (w 0xcac3c240538232 0x27fc40a40558f32 0x266a02ec601100a 0x1fb407c81190166)) (q (w 0xdcc588843e80cb 0x104415e82f701ea 0x25cc12380a504c2 0xbc027801501f2) (w 0x1ce4064811f0232 0x1cdc19f80c700ca 0x1ca034c7410e76 0x1cf4224820511e6))))))))) (q (q (q (q (q (q (q (w 0x1cec39b833f018e 0x5c00980690e82 0x110c53c40178046 0xd94046406987f6) (w 0x110c0348633001e 0xc43b4406987f6 0xee01d81b4811b 0x2c72048c0130e6d)) (q (w 0x13545b784d3039a 0xbcc2d485c90bd6 0x2945c681b30d4e 0xd41c2824703f2) (w 0x1ad404a8119023e 0x10cc36086930756 0x27e09080d2812f 0x1940098143012d))) (q (q (w 0x25e3a08091002e 0x1bf4050c4490245 0x138a054c7250ef2 0x184449b808b0132) (w 0x1bd422483e90a72 0x1bda045c33f0e52 0x2c34045873d0142 0xec1c2408b812a)) (q (w 0x17c11888d1023a 0x22c06480b70152 0x2440328095012e 0x15201dc0170e82) (w 0x714435809f029a 0x1cc4183853905ee 0x47c07c804f012a 0x1e040648b0d0232)))) (q (q (q (w 0xcac08a877500ca 0x16e401d81ab083e 0x5e01180170026 0x5c16580870e75) (w 0x2240e140178046 0x3240b8403b8956 0x10a02ac2710b56 0x91c15484e713a6)) (q (w 0x1964029810100b2 0x18b4311869d0c9e 0x47c01786690cca 0xbe13685fd0232) (w 0xbc059899b0e6d 0x10e009841f007a 0x5a029c0690e6d 0x50c01740438086))) (q (q (w 0x5c021841f007a 0xb8400e40438026 0xbc12380a503f2 0x47c00a803512e6) (w 0x3743c080c90f4e 0x10c3ba80950e62 0x5c009841f0656 0x8c002873a803b)) (q (w 0x74021c225005f 0x1ec182878a803b 0x1660118095000a 0x16402fc01b0379) (w 0x14e009805280b3 0xb6c23381a70e7d 0x47c07c81b305e6 0x50c0b781670232))))) (q (q (q (q (w 0x4c0e58053011a 0x7400b85b90356 0x32441a40538046 0x15643bb82f700aa) (w 0x10b4047897f0a8a 0x72c3b5816702de 0x4c02980230076 0x16200ec01d002e)) (q (w 0x7600e8023020a 0x3240e881ed115d 0x83405281d68077 0x193432886150d26) (w 0x24aa01dc0c90076 0x14e06480390416 0x15bc0c982df0331 0x14403e811680ab))) (q (q (w 0x91c5fc809d0c46 0x206417785a10b4a 0xb1c1d3883d0052 0x40408c40298182) (w 0xcca000c0010006 0xe05d8af30ada 0x9b433486230001 0x26f4164851a8003)) (q (w 0x169412386210072 0x187c32680010552 0x62fe826d0cd2 0x195c334869d0005) (w 0x107c00040038cc2 0x1db413a878c80a3 0x14602880b303fe 0xe408d80371255)))) (q (q (q (w 0x9b4153800313e2 0x7fa01bc4e7083e 0x14401b873d0166 0xde0098017003a) (w 0xae4259869b0d91 0x16742e48517075e 0x15bc16f85f10bea 0xe15380028073)) (q (w 0x10c400084e700a6 0xe401b80c90003 0x5c009801d083e 0x115405c8216806f) (w 0x139c136800280a3 0x61c19d84748007 0x105c18686570d32 0x1e1400180b305b2))) (q (q (w 0x1cc007803300a2 0x1c9c22a83650436 0x10ac3b580290eee 0xf401181730046) (w 0x32401c80008007 0x8c01b8003000e 0x60098017003a 0x47c00a80350075)) (q (w 0x1d2001c0c90232 0xfec31987290826 0x1db43bc80950886 0x29c3b740158a1a) (w 0x109439c40298ed2 0xa42118b62806b 0x5600a80350ed2 0x1cf4308816d0e7d)))))) (q (q (q (q (q (w 0x7e43104029802a 0x5bc2738beb00a6 0x10c45c286690052 0x5602a80150192) (w 0x63a014c25b0ed5 0x540bb8023002a 0x742dc80010356 0x60098023002e)) (q (w 0x1dd43c984250f01 0xf6c26f40158656 0x1e2c30383e709b2 0x10ac014800508aa) (w 0x56011801500be 0x1b04373837b0ae5 0x19a433580bb041a 0x139c067805305c2))) (q (q (w 0x9b404a80030bfa 0x1c0a001c0150192 0x2c343ba87930142 0xc00d81bd0e62) (w 0x5420480c9012a 0x5c009801d0002 0x4fc26a40018046 0x438340038952)) (q (w 0x1d0439d80cd0003 0x1ce401180050027 0x1e0118013000e 0x409980bf026d) (w 0x1e28680068027 0x282a00ac3990721 0x67c45c8045156e 0xcac068873902ca)))) (q (q (q (w 0x28c024810b01e2 0x10c00084510102 0x1aaa00bc71d099a 0x2cc11a801700ee) (w 0x114404080a3026a 0x10c000810b01e2 0x36c27f806a802f 0x394173831f02ca)) (q (w 0x67412883c7082a 0x12c0c188fd009a 0x11c15d8a610512 0x111c1fd801304b2) (w 0xcac00384cd00c2 0x10c000810b01e2 0x1c07e806e8027 0x1e02180010216))) (q (q (w 0x236a00ec44d0e79 0x42c07881350166 0x1cf2011c0430002 0x8a01ac0170026) (w 0x1c05186ab058e 0x4c0218001006a 0x5c009801d002e 0xa7a003c0430002)) (q (w 0x4e00383c1058e 0x121c5d380b11019 0x18cc2e582bb0992 0xfec5088a610656) (w 0x1c7200bc0010216 0x9a420b80b30026 0xfec19580010992 0xfec508809b0066))))) (q (q (q (q (w 0x5c00082bb0216 0xe5c2e584168027 0x4e00083fb0026 0xedc03381f506ed) (w 0x284c1a083c7033e 0x42c195800900e2 0xb1402e40098002 0x1bdc4688b6f002f)) (q (w 0xbe200ec0070782 0x8e04987391812 0x3c03c8131003a 0x279423984870162) (w 0x291c50884a30992 0x24000810b0656 0x88c39f401d8026 0x234416e8085002e))) (q (q (w 0x1d0437b897d14f6 0x8c00383c10e72 0x100c1dc800f0262 0x2400e83ef0802) (w 0x2600980010216 0x19c17b84110e71 0x3c21d819f07de 0x406a80e1101a)) (q (w 0x1ce200bc0b30656 0x42c004801700ae 0x92004c0130002 0x2600480010656) (w 0x2400bc0310e71 0xaa004c73d0026 0x412009c0070452 0x114400b40098012)))) (q (q (q (w 0x1cf40048001088e 0x2e1400986ee8013 0x56c1c44013800e 0x40ae844d05e2) (w 0x77c1d1899c802f 0x10454d838903ba 0x5c041800d01b2 0x3600f815902aa)) (q (w 0x5e00482a50001 0xc0400382bd0019 0x574226810b0262 0x11b451f400d8002) (w 0x6ec16d873f0322 0x1c11882ed1752 0x7e1b486f6803b 0x13c00b800d003a))) (q (q (w 0x574226810b0262 0x52006c0010012 0x40ae844d099a 0xe24308839c802b) (w 0x113400982bd0602 0x36401980b302ba 0x38400781090012 0x54000800d01aa)) (q (w 0x3004003400d8012 0x1c4f9801e800f 0x4004844d0e3a 0x1e0178001801a) (w 0x600380010449 0xa6a003c34909f5 0x424c40098216 0x340028128801b))))))) (q (q (q (q (q (q (w 0x2b443a1400d8002 0x40108707001a 0x416789fa801b 0x407580088027) (w 0x25ec1e080068013 0xfc003c027077e 0x5e03f80c2802b 0x9da00ec00104e5)) (q (w 0x406b401f8002 0x9600080de8047 0x3ca013c00101cd 0x4125402b8002) (w 0xc600083d2805f 0xffa019c00107c9 0x422e40358002 0xe6000846a806f))) (q (q (w 0x262201dc001084d 0x4247403d8002 0x106000824e807f 0x1222021c0010949) (w 0x426340458002 0x126000846e808f 0x136a025c001096d 0x41c7404d8002)) (q (w 0x14600080ae809f 0x2a029c00102f1 0x419e400b8002 0x15e000849a80ab) (w 0xa3202cc0010515 0x446a405d8002 0x18600080e280bf 0x82032c0010309)))) (q (q (q (w 0x402d40218002 0x19e00080ec80b7 0x2b2034c00101ed 0x41a5406b8002) (w 0x1c6000839e80df 0xa3a039c0010359 0x408140758002 0x1e6000810e80ef)) (q (w 0x7c203dc0010491 0x40e7407d8002 0x52c05a81888003 0x1a4032802f0072) (w 0x3439c406580e2 0x12444b4803a80e3 0x20ec03b844d00de 0x4c017804500b2))) (q (q (w 0x1b40b240138c22 0x11440078491068a 0x11402c804700ee 0xee3838545005e) (w 0x1cf439b80150e39 0xec3838065008e 0x2e010800b0e82 0x2c006801b0e89)) (q (w 0x3403e879e801b 0x4c383400b8016 0x142005c00b0042 0x2a006c05900c2) (w 0x1c2005c73b0302 0x1c1a005c00b00fe 0x1ce401085e50012 0x94015800e8013))))) (q (q (q (q (w 0x26004873a8027 0x56436829109f5 0x22e44d081e70079 0xb6c17982ef13ca) (w 0x6e01780630502 0x7c159806b03c1 0x1d400780230082 0x1c1c000806f0072)) (q (w 0x1c1a007c06900f2 0x34383401f808e 0x164382400d80c6 0x15200dc01b1172) (w 0x1bc228831d04f2 0x5426b402380b2 0x1c5438284951836 0x6c25184ad0046))) (q (q (w 0x25f41e08063001a 0x23c40c6400d8016 0x14401c80270062 0x2c02c800100de) (w 0x1c14003870c8003 0x7c00d84ad0002 0x17940078063001a 0x1cec39e80090042)) (q (w 0x27640ba85568003 0xdcc17b80531356 0x196436b83d10646 0x1a9433983c30c9e) (w 0x2dbc26a802d0102 0xcbc00180290cf6 0x3c403f84ab09ce 0x14023843d0556)))) (q (q (q (w 0x20ea001c00b083e 0x15c141801d00ce 0xc165805b02fe 0x107c07780f1005e) (w 0x20ec02580388007 0x1c643bf807b00e6 0x84000807f0006 0x6416d8bc08007)) (q (w 0xe0f78002800b 0x1fc39c80110001 0x17c3fd40078002 0x2b4438640098c1a) (w 0xd4c00480bc801b 0x88401780048013 0x3456887150e2e 0x41c00084ab0012))) (q (q (w 0x632002c00b000e 0xd402480370222 0xbc089841f0bca 0xca004c00b00ba) (w 0xb6c0c682ef057a 0xac009803f0086 0x14005860d0012 0xe00380030002)) (q (w 0x420f80170e71 0x639e8003000e 0x4308806f009d 0xe010873b0e0e) (w 0x2262002c74309ea 0x14000805d049a 0x2687450006 0x0)))))) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1.H1 := by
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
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
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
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
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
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
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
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
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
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
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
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
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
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
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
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
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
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
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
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
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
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
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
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
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h15 h16 h28 h32 h33 h44 h52 h56 h58 h59 h62 h64 h79 h91 h110 h120 h122 h123 h126 h188
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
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
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3961 u15 15) u79 79)
  have u81 := (R (R Z3962 u15 15) u79 79)
  have u97 := (R (R Z3968 u15 15) u79 79)
  have u53 := (R (R Z3975 u15 15) u79 79)
  have u117 := (R (R Z3976 u15 15) u79 79)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2732114 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u85 Z1110 85),(R u121 Z2102 121),(R Z3263 u123 123)⟩,⟨Z187,(R (R u91 Z1390 91) u123 123),(R Z2299 u173 173),Z3603⟩,⟨(R (R Z538 u15 15) u27 27),Z1728,Z2586,Z3910⟩,⟨Z922,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2850,Z4123⟩⟩,⟨⟨(R u65 Z63 65),(R u85 Z1168 85),Z2181,Z3325⟩,⟨(R u1 Z417 1),(R u21 Z1452 21),(R Z2355 u62 62),Z3661⟩,⟨Z592,(R Z1763 u97 97),Z2636,Z3944⟩,⟨(R u91 Z970 91),(R u101 Z1938 101),(R u57 Z2925 57),(R u91 Z970 91)⟩⟩,⟨⟨(R u65 Z116 65),(R Z1229 u96 96),Z2250,Z3425⟩,⟨Z471,(R u32 Z1503 32),Z2416,Z3747⟩,⟨(R (R Z670 u69 69) u79 79),Z1800,Z2683,(R (R Z3974 u15 15) u79 79)⟩,⟨Z1020,(R u101 Z1999 101),(R (R Z3101 u122 122) u123 123),Z1020⟩⟩,⟨⟨Z159,(R (R (R Z1311 u28 28) u58 58) u154 154),Z2266,Z3517⟩,⟨Z496,(R (R Z1579 u15 15) u27 27),Z2486,Z3821⟩,⟨Z821,(R (R (R Z1843 u44 44) u52 52) u164 164),(R u126 (R u120 Z2794 120) 126),Z4042⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2050,(R u126 (R (R Z3209 u110 110) u122 122) 126),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),Z1129,Z2117,(R u120 Z3295 120)⟩,⟨Z284,(R u91 Z1422 91),(R u101 Z2320 101),Z3613⟩,⟨Z547,(R Z1735 u33 33),(R Z2592 u122 122),Z3922⟩,⟨Z929,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R u120 Z2896 120),Z4130⟩⟩,⟨⟨(R u65 Z68 65),(R u32 Z1187 32),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3351⟩,⟨(R u65 Z440 65),(R u21 Z1462 21),Z2387,Z3668⟩,⟨Z604,Z1773,(R Z2644 u123 123),Z3952⟩,⟨(R Z985 u81 81),(R u37 Z1959 37),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),(R Z985 u81 81)⟩⟩,⟨⟨(R u65 Z129 65),(R (R Z1256 u17 17) u27 27),Z2254,Z3445⟩,⟨Z475,(R u32 Z1514 32),(R Z2432 u79 79),Z3753⟩,⟨Z691,Z1810,Z2688,Z4022⟩,⟨Z1036,Z2022,(R u57 Z3117 57),Z1036⟩⟩,⟨⟨Z164,Z1326,Z2270,Z3524⟩,⟨Z500,(R u32 Z1608 32),(R (R (R Z2511 u17 17) u33 33) u53 53),Z3854⟩,⟨Z894,Z1855,(R u126 Z2799 126),Z4103⟩,⟨(R u21 Z1079 21),Z2055,Z3226,(R u21 Z1079 21)⟩⟩⟩,⟨⟨⟨Z35,(R u21 Z1140 21),(R (R (R Z2141 u44 44) u58 58) u170 170),(R u126 (R u120 Z3304 120) 126)⟩,⟨(R (R Z352 u69 69) u79 79),(R u91 Z1429 91),Z2336,Z3637⟩,⟨(R Z560 u79 79),Z1752,Z2607,Z3930⟩,⟨Z936,(R u37 Z1908 37),(R u120 Z2906 120),Z4138⟩⟩,⟨⟨Z87,(R u32 Z1199 32),Z2198,Z3372⟩,⟨Z455,(R u85 Z1482 85),Z2399,Z3691⟩,⟨Z613,Z1785,Z2675,Z3960⟩,⟨Z995,(R u37 Z1970 37),(R u121 Z2942 121),Z995⟩⟩,⟨⟨Z146,(R u121 (R u91 Z1274 91) 121),Z2258,Z3495⟩,⟨Z480,(R u126 Z1536 126),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3769⟩,⟨Z709,(R Z1817 u97 97),(R u120 Z2692 120),Z4026⟩,⟨Z1040,(R Z2035 u56 56),(R u126 (R u121 Z3137 121) 126),Z1040⟩⟩,⟨⟨Z176,(R Z1337 u122 122),Z2275,Z3547⟩,⟨Z504,(R (R (R u32 (R Z1630 u16 16) 32) u64 64) u160 160),Z2551,Z3871⟩,⟨Z899,Z1866,(R (R Z2829 u53 53) u56 56),Z4107⟩,⟨(R u21 Z1083 21),(R u57 Z2067 57),(R (R (R Z3233 u59 59) u64 64) u191 191),(R u21 Z1083 21)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u85 Z1156 85),(R Z2167 u122 122),Z3319⟩,⟨Z396,Z1440,Z2347,Z3644⟩,⟨(R (R (R (R Z588 u16 16) u28 28) u44 44) u140 140),Z1757,(R (R (R Z2616 u52 52) u59 59) u179 179),Z3937⟩,⟨(R (R Z962 u17 17) u27 27),(R u37 Z1913 37),(R u120 Z2910 120),Z4147⟩⟩,⟨⟨(R u1 Z92 1),(R u120 Z1218 120),(R Z2219 u123 123),Z3415⟩,⟨Z463,(R u85 Z1493 85),Z2409,Z3742⟩,⟨Z617,Z1796,(R u120 Z2679 120),(R (R Z3970 u15 15) u79 79)⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),(R u101 Z1987 101),Z3052,(R (R (R Z1013 u28 28) u52 52) u148 148)⟩⟩,⟨⟨Z152,Z1293,Z2262,Z3501⟩,⟨Z489,(R Z1547 u96 96),(R Z2482 u110 110),Z3811⟩,⟨(R Z723 u110 110),Z1825,(R u126 (R u120 Z2790 120) 126),Z4038⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z2046,(R u121 Z3150 121),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩⟩,⟨⟨Z182,(R u91 Z1369 91),(R u37 Z2284 37),Z3598⟩,⟨Z512,Z1723,(R (R (R Z2565 u52 52) u58 58) u178 178),Z3901⟩,⟨(R Z904 u17 17),Z1870,(R u120 Z2839 120),Z4115⟩,⟨(R u85 Z1106 85),(R u57 Z2080 57),(R Z3258 u123 123),(R u85 Z1106 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R u85 Z1111 85),(R u121 Z2106 121),(R u126 Z3291 126)⟩,⟨Z190,(R (R u91 Z1391 91) u123 123),(R u101 Z2313 101),Z3606⟩,⟨(R u91 Z541 91),Z1729,(R Z2588 u122 122),Z3917⟩,⟨Z923,(R u101 Z1889 101),(R Z2858 u117 117),Z4124⟩⟩,⟨⟨(R u65 Z64 65),(R u85 Z1169 85),Z2183,Z3326⟩,⟨(R u1 Z420 1),(R u21 Z1456 21),Z2382,Z3663⟩,⟨Z596,Z1765,Z2639,Z3949⟩,⟨(R u91 Z971 91),(R u101 Z1941 101),(R u57 Z2926 57),(R u91 Z971 91)⟩⟩,⟨⟨(R u65 Z118 65),Z1235,Z2251,Z3427⟩,⟨Z472,Z1506,Z2420,Z3749⟩,⟨Z671,Z1801,(R u120 Z2684 120),(R (R Z3978 u15 15) u79 79)⟩,⟨Z1026,Z2011,(R (R Z3102 u122 122) u123 123),Z1026⟩⟩,⟨⟨Z160,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2267,Z3519⟩,⟨Z497,(R u91 Z1592 91),(R Z2487 u110 110),Z3823⟩,⟨(R (R Z824 u79 79) u96 96),(R (R (R Z1844 u44 44) u52 52) u164 164),(R u120 Z2795 120),Z4043⟩,⟨Z1076,(R u120 Z2051 120),(R u126 (R (R Z3210 u110 110) u122 122) 126),Z1076⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u21 Z1130 21),Z2135,(R u120 Z3298 120)⟩,⟨Z287,(R u91 Z1423 91),(R Z2325 u110 110),Z3632⟩,⟨(R u91 Z548 91),(R Z1737 u33 33),(R Z2593 u122 122),Z3923⟩,⟨(R Z930 u81 81),Z1905,(R u120 Z2898 120),Z4132⟩⟩,⟨⟨(R u65 Z69 65),(R u32 Z1190 32),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3352⟩,⟨(R u65 Z441 65),(R u85 Z1475 85),Z2388,Z3670⟩,⟨Z609,Z1774,(R Z2645 u123 123),Z3953⟩,⟨Z989,(R u37 Z1960 37),(R u121 Z2939 121),Z989⟩⟩,⟨⟨(R u65 Z130 65),(R u121 (R u91 Z1265 91) 121),Z2255,Z3446⟩,⟨Z477,Z1517,(R Z2434 u79 79),Z3756⟩,⟨(R (R Z692 u16 16) u142 142),Z1811,Z2689,Z4023⟩,⟨Z1037,Z2026,(R u57 Z3118 57),Z1037⟩⟩,⟨⟨Z173,Z1328,Z2271,Z3525⟩,⟨Z501,(R (R u32 (R (R Z1627 u16 16) u28 28) 32) u160 160),(R u121 Z2516 121),Z3865⟩,⟨Z896,Z1858,Z2806,Z4104⟩,⟨(R u21 Z1080 21),(R u120 Z2056 120),Z3227,(R u21 Z1080 21)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u21 Z1142 21),(R (R (R Z2143 u44 44) u58 58) u170 170),(R u120 Z3307 120)⟩,⟨Z353,(R u91 Z1430 91),Z2340,Z3639⟩,⟨Z565,Z1753,Z2610,Z3931⟩,⟨Z943,(R u37 Z1909 37),(R u120 Z2907 120),Z4140⟩⟩,⟨⟨Z88,(R Z1205 u56 56),Z2201,Z3380⟩,⟨Z459,(R u85 Z1487 85),(R Z2404 u15 15),Z3692⟩,⟨Z614,(R Z1787 u33 33),Z2676,(R (R Z3963 u15 15) u79 79)⟩,⟨Z1001,(R u37 Z1972 37),(R u121 Z2943 121),Z1001⟩⟩,⟨⟨Z149,(R u121 (R u91 Z1277 91) 121),Z2259,Z3496⟩,⟨Z484,(R u126 Z1544 126),(R (R (R (R Z2458 u16 16) u44 44) u64 64) u176 176),Z3773⟩,⟨Z711,Z1818,Z2697,Z4027⟩,⟨(R u21 Z1044 21),Z2042,(R u126 (R u121 Z3138 121) 126),(R u21 Z1044 21)⟩⟩,⟨⟨Z177,(R Z1338 u122 122),Z2276,Z3555⟩,⟨Z505,(R (R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64) u160 160),Z2560,Z3895⟩,⟨Z901,Z1867,(R (R Z2830 u53 53) u56 56),Z4111⟩,⟨(R u21 Z1085 21),(R u57 Z2070 57),(R (R (R Z3234 u59 59) u64 64) u191 191),(R u21 Z1085 21)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u85 Z1157 85),(R (R Z2168 u110 110) u122 122),Z3321⟩,⟨Z402,(R Z1446 u96 96),(R Z2352 u62 62),Z3645⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),Z1758,(R (R (R Z2618 u52 52) u59 59) u179 179),Z3939⟩,⟨(R u91 Z967 91),(R Z1931 u166 166),(R u120 Z2911 120),Z4151⟩⟩,⟨⟨(R u1 Z102 1),(R u120 Z1221 120),(R Z2220 u123 123),Z3417⟩,⟨Z466,Z1496,Z2411,Z3743⟩,⟨(R (R Z639 u5 5) u15 15),Z1797,(R u120 Z2680 120),(R (R Z3971 u15 15) u79 79)⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),(R u101 Z1995 101),Z3097,(R (R (R Z1014 u28 28) u52 52) u148 148)⟩⟩,⟨⟨Z155,Z1296,Z2263,Z3503⟩,⟨Z491,Z1553,(R Z2483 u110 110),Z3816⟩,⟨Z814,Z1831,(R u120 Z2791 120),Z4039⟩,⟨(R u85 Z1060 85),(R u120 Z2047 120),(R u126 (R (R Z3205 u110 110) u122 122) 126),(R u85 Z1060 85)⟩⟩,⟨⟨Z183,(R u91 Z1372 91),(R u37 Z2287 37),Z3599⟩,⟨Z516,Z1724,(R (R (R Z2567 u52 52) u58 58) u178 178),Z3906⟩,⟨(R Z906 u17 17),(R u37 Z1873 37),(R u120 Z2840 120),Z4116⟩,⟨(R u85 Z1107 85),(R u121 Z2093 121),(R Z3259 u123 123),(R u85 Z1107 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u85 Z1112 85),(R u121 Z2109 121),(R u126 (R u120 Z3292 120) 126)⟩,⟨Z247,(R (R u91 Z1392 91) u123 123),(R u101 Z2316 101),Z3608⟩,⟨Z542,Z1732,(R Z2589 u122 122),Z3918⟩,⟨Z924,(R u101 Z1891 101),(R u120 Z2887 120),Z4125⟩⟩,⟨⟨(R u65 Z65 65),(R u85 Z1170 85),Z2185,Z3327⟩,⟨(R u1 Z421 1),(R u21 Z1458 21),Z2383,Z3665⟩,⟨Z598,Z1770,(R Z2641 u123 123),Z3950⟩,⟨(R u91 Z980 91),(R Z1957 u110 110),(R u57 Z2927 57),(R u91 Z980 91)⟩⟩,⟨⟨(R u65 Z126 65),(R u57 Z1242 57),Z2252,Z3428⟩,⟨Z473,(R u32 Z1511 32),Z2425,Z3750⟩,⟨Z681,Z1808,(R u120 Z2685 120),(R (R Z3980 u15 15) u79 79)⟩,⟨Z1029,Z2016,(R Z3104 u122 122),Z1029⟩⟩,⟨⟨Z161,(R (R (R Z1314 u28 28) u58 58) u154 154),Z2268,Z3521⟩,⟨Z498,(R u91 Z1597 91),Z2488,Z3824⟩,⟨(R (R Z827 u79 79) u96 96),Z1849,(R u126 Z2796 126),Z4047⟩,⟨(R u21 Z1077 21),Z2052,Z3211,(R u21 Z1077 21)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u21 Z1131 21),(R (R (R Z2138 u44 44) u58 58) u170 170),(R u126 (R u120 Z3301 120) 126)⟩,⟨Z288,(R u91 Z1424 91),Z2330,Z3633⟩,⟨(R u91 Z554 91),Z1749,Z2594,Z3928⟩,⟨(R Z932 u81 81),(R u37 Z1906 37),(R u120 Z2899 120),Z4133⟩⟩,⟨⟨(R u65 Z70 65),(R u32 Z1193 32),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3357⟩,⟨(R u65 Z447 65),(R u85 Z1478 85),Z2390,Z3689⟩,⟨Z610,Z1775,(R Z2646 u123 123),Z3954⟩,⟨Z990,(R u37 Z1961 37),(R u121 Z2940 121),Z990⟩⟩,⟨⟨Z139,(R u121 Z1268 121),Z2256,Z3488⟩,⟨Z478,(R Z1525 u62 62),Z2435,Z3757⟩,⟨(R (R Z693 u16 16) u142 142),(R Z1813 u97 97),(R u120 Z2690 120),Z4024⟩,⟨Z1038,Z2029,(R (R Z3129 u53 53) u62 62),Z1038⟩⟩,⟨⟨Z174,Z1331,Z2272,Z3545⟩,⟨Z502,(R (R (R u32 (R Z1628 u28 28) 32) u64 64) u160 160),(R (R (R Z2537 u81 81) u97 97) u117 117),Z3866⟩,⟨Z897,Z1859,Z2823,Z4105⟩,⟨(R u21 Z1081 21),(R u120 Z2057 120),Z3231,(R u21 Z1081 21)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u21 Z1143 21),(R (R Z2164 u110 110) u122 122),Z3317⟩,⟨Z372,Z1434,Z2342,Z3641⟩,⟨Z567,Z1754,Z2613,Z3932⟩,⟨Z946,(R u37 Z1910 37),(R u120 Z2908 120),Z4141⟩⟩,⟨⟨(R u1 Z90 1),Z1214,Z2205,Z3412⟩,⟨Z460,(R u85 Z1488 85),(R Z2406 u15 15),Z3694⟩,⟨Z615,(R Z1788 u33 33),Z2677,(R (R Z3964 u15 15) u79 79)⟩,⟨(R (R Z1010 u28 28) u148 148),(R u101 Z1985 101),(R u121 Z2944 121),(R (R Z1010 u28 28) u148 148)⟩⟩,⟨⟨Z150,(R u121 Z1280 121),Z2260,Z3498⟩,⟨Z486,(R u126 Z1545 126),(R (R (R (R Z2460 u16 16) u44 44) u64 64) u176 176),Z3774⟩,⟨(R Z720 u110 110),Z1819,Z2753,Z4031⟩,⟨(R u21 Z1046 21),(R u120 Z2043 120),(R u121 Z3143 121),(R u21 Z1046 21)⟩⟩,⟨⟨Z178,(R Z1339 u122 122),(R u37 Z2278 37),Z3557⟩,⟨Z506,(R (R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64) u160 160),(R (R (R Z2562 u52 52) u58 58) u178 178),Z3896⟩,⟨Z902,Z1868,(R u120 Z2837 120),Z4113⟩,⟨(R u85 Z1103 85),(R u57 Z2074 57),(R (R (R Z3236 u59 59) u64 64) u191 191),(R u85 Z1103 85)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u85 Z1166 85),(R (R Z2169 u110 110) u122 122),Z3322⟩,⟨(R u1 Z408 1),Z1447,(R Z2353 u62 62),Z3649⟩,⟨(R (R (R (R Z590 u16 16) u28 28) u44 44) u140 140),(R Z1760 u97 97),(R (R (R Z2619 u52 52) u59 59) u179 179),(R (R Z3940 u15 15) u79 79)⟩,⟨Z968,(R u101 Z1934 101),(R u57 Z2923 57),Z4153⟩⟩,⟨⟨(R u1 Z103 1),(R u120 Z1224 120),(R Z2221 u123 123),Z3422⟩,⟨Z469,Z1500,Z2413,Z3745⟩,⟨(R (R Z644 u5 5) u15 15),Z1798,Z2681,(R (R Z3972 u15 15) u79 79)⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),(R u101 Z1996 101),(R (R Z3099 u122 122) u123 123),(R (R (R Z1015 u28 28) u52 52) u148 148)⟩⟩,⟨⟨Z156,Z1305,Z2264,Z3505⟩,⟨Z492,(R u32 Z1557 32),(R Z2484 u110 110),Z3817⟩,⟨Z816,(R (R (R Z1839 u44 44) u52 52) u164 164),(R u120 Z2792 120),Z4040⟩,⟨(R u85 Z1062 85),Z2048,(R u126 (R Z3206 u122 122) 126),(R u85 Z1062 85)⟩⟩,⟨⟨Z184,(R u91 Z1375 91),(R u37 Z2290 37),Z3601⟩,⟨Z521,Z1726,Z2574,Z3907⟩,⟨(R Z908 u17 17),(R u37 Z1875 37),(R u120 Z2841 120),Z4117⟩,⟨(R u85 Z1108 85),(R u121 Z2096 121),(R Z3260 u123 123),(R u85 Z1108 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z1128,(R Z2112 u97 97),(R u126 Z3293 126)⟩,⟨(R Z270 u5 5),(R (R u91 Z1393 91) u123 123),(R u101 Z2317 101),Z3610⟩,⟨(R u91 Z546 91),(R Z1734 u33 33),(R Z2591 u122 122),(R (R Z3919 u15 15) u79 79)⟩,⟨Z927,(R u101 Z1895 101),(R u120 Z2894 120),Z4126⟩⟩,⟨⟨(R u65 Z67 65),Z1182,Z2188,Z3328⟩,⟨(R u65 Z434 65),(R u21 Z1461 21),Z2385,Z3666⟩,⟨Z603,Z1771,(R Z2642 u123 123),Z3951⟩,⟨(R u91 Z982 91),Z1958,(R u57 Z2928 57),(R u91 Z982 91)⟩⟩,⟨⟨(R u65 Z128 65),(R u57 Z1245 57),Z2253,Z3430⟩,⟨Z474,(R u32 Z1512 32),(R Z2430 u79 79),Z3752⟩,⟨Z690,Z1809,(R u120 Z2686 120),Z4017⟩,⟨Z1030,Z2020,Z3105,Z1030⟩⟩,⟨⟨Z163,Z1325,Z2269,Z3522⟩,⟨Z499,(R (R Z1603 u79 79) u96 96),(R u57 Z2490 57),Z3825⟩,⟨Z883,Z1853,(R u126 Z2797 126),Z4049⟩,⟨(R u21 Z1078 21),(R u120 Z2054 120),Z3225,(R u21 Z1078 21)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R u21 Z1133 21),(R (R (R Z2140 u44 44) u58 58) u170 170),(R u126 Z3302 126)⟩,⟨(R Z298 u69 69),(R u91 Z1428 91),Z2333,Z3635⟩,⟨(R u91 Z558 91),Z1750,Z2606,Z3929⟩,⟨(R Z934 u81 81),(R u37 Z1907 37),(R u120 Z2900 120),Z4134⟩⟩,⟨⟨(R u65 Z71 65),(R u32 Z1196 32),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3359⟩,⟨(R u65 Z450 65),(R u85 Z1481 85),Z2394,Z3690⟩,⟨Z612,Z1782,(R u120 Z2674 120),Z3958⟩,⟨Z992,(R u37 Z1969 37),(R u121 Z2941 121),Z992⟩⟩,⟨⟨Z141,(R u121 Z1271 121),Z2257,Z3491⟩,⟨Z479,(R u126 Z1533 126),Z2437,Z3765⟩,⟨Z700,(R Z1814 u97 97),(R u120 Z2691 120),Z4025⟩,⟨Z1039,(R Z2034 u56 56),(R u126 (R u121 Z3132 121) 126),Z1039⟩⟩,⟨⟨Z175,(R Z1336 u122 122),Z2274,Z3546⟩,⟨Z503,(R (R (R u32 (R (R Z1629 u16 16) u28 28) 32) u64 64) u160 160),Z2541,Z3868⟩,⟨Z898,Z1865,Z2824,Z4106⟩,⟨(R u21 Z1082 21),Z2064,(R (R (R Z3232 u59 59) u64 64) u191 191),(R u21 Z1082 21)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u21 Z1144 21),(R (R Z2166 u110 110) u122 122),Z3318⟩,⟨(R (R Z378 u16 16) u136 136),Z1436,Z2344,Z3642⟩,⟨(R (R (R Z586 u16 16) u28 28) u140 140),Z1755,(R (R (R Z2615 u52 52) u59 59) u179 179),Z3933⟩,⟨(R (R Z957 u17 17) u27 27),(R u37 Z1911 37),(R u120 Z2909 120),Z4145⟩⟩,⟨⟨(R u1 Z91 1),(R u120 Z1215 120),(R Z2217 u123 123),Z3413⟩,⟨Z462,(R u85 Z1490 85),(R Z2408 u15 15),Z3696⟩,⟨Z616,(R Z1791 u33 33),(R u120 Z2678 120),(R (R Z3969 u15 15) u79 79)⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),(R u101 Z1986 101),(R (R (R u121 Z2945 121) u122 122) u123 123),(R (R (R Z1011 u28 28) u52 52) u148 148)⟩⟩,⟨⟨Z151,Z1288,Z2261,Z3500⟩,⟨Z488,(R u126 Z1546 126),(R (R (R (R Z2461 u16 16) u44 44) u64 64) u176 176),Z3810⟩,⟨(R Z722 u110 110),Z1822,(R (R (R Z2777 u53 53) u56 56) u62 62),Z4033⟩,⟨(R u21 Z1050 21),(R u120 Z2045 120),(R u121 Z3144 121),(R u21 Z1050 21)⟩⟩,⟨⟨Z181,(R Z1340 u122 122),(R u37 Z2281 37),Z3560⟩,⟨Z507,Z1712,(R (R (R Z2563 u52 52) u58 58) u178 178),(R (R Z3897 u15 15) u79 79)⟩,⟨Z903,Z1869,(R u120 Z2838 120),Z4114⟩,⟨(R u85 Z1104 85),(R u57 Z2076 57),Z3257,(R u85 Z1104 85)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u85 Z1167 85),Z2170,Z3323⟩,⟨(R u1 Z414 1),(R u21 Z1449 21),(R Z2354 u62 62),Z3651⟩,⟨(R (R (R (R Z591 u16 16) u28 28) u44 44) u140 140),(R Z1761 u97 97),Z2630,Z3943⟩,⟨Z969,(R u101 Z1937 101),(R u57 Z2924 57),Z4166⟩⟩,⟨⟨(R u1 Z104 1),(R u120 Z1227 120),(R Z2222 u123 123),Z3424⟩,⟨Z470,(R u32 Z1501 32),Z2414,Z3746⟩,⟨(R (R Z665 u69 69) u79 79),Z1799,Z2682,(R (R Z3973 u15 15) u79 79)⟩,⟨Z1018,(R u101 Z1998 101),(R (R Z3100 u122 122) u123 123),Z1018⟩⟩,⟨⟨Z158,(R (R (R Z1310 u28 28) u58 58) u154 154),Z2265,Z3506⟩,⟨Z495,(R u32 Z1562 32),(R Z2485 u110 110),Z3820⟩,⟨Z818,(R (R (R Z1842 u44 44) u52 52) u164 164),(R u126 (R u120 Z2793 120) 126),Z4041⟩,⟨(R u85 Z1066 85),(R u120 Z2049 120),(R u126 (R (R Z3207 u110 110) u122 122) 126),(R u85 Z1066 85)⟩⟩,⟨⟨Z185,(R (R u91 Z1389 91) u123 123),(R u37 Z2291 37),Z3602⟩,⟨(R (R Z533 u15 15) u27 27),Z1727,Z2583,Z3908⟩,⟨Z920,(R u37 Z1879 37),(R u120 Z2842 120),Z4121⟩,⟨(R u85 Z1109 85),(R u121 Z2100 121),(R Z3262 u123 123),(R u85 Z1109 85)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
