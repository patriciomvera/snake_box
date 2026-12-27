import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1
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
private def s2596745 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3506545) (lf 57349) (lf 57349)) (lf 11342749829) (lf 8486466154191170060422) (lf 16712016103)) (node (node (lf 110512261111943) (lf 126454307012636) (lf 110512261111943) (lf 110512261111943)) (lf 15906250925) (lf 14966972559) (lf 2056403)) (node (node (lf 46731190542357) (lf 15436636262) (lf 46731190542357) (lf 46731190542357)) (lf 846776247694688404) (lf 9076798001593970114710) (lf 3391749)) (node (lf 1286173) (lf 17114325179) (lf 6510338127) (lf 3326269))) (node (node (node (lf 1409392645) (lf 3539325) (lf 1409392645) (lf 1409392645)) (lf 127005338443943) (lf 1044949476249731208) (lf 1941739)) (node (node (lf 24740957921293) (lf 14362001443) (lf 24740957921293) (lf 24740957921293)) (lf 11879702695) (lf 123709085556937) (lf 136905708339384)) (node (node (lf 99516339658901) (lf 138551887888456) (lf 99516339658901) (lf 99516339658901)) (lf 1116994424494424216) (lf 53332555817045) (lf 3277077)) (node (lf 8117414157133615890572) (lf 104465954111648) (lf 1008928926708973774) (lf 3260747))) (node (node (node (lf 7231862348606289805445) (lf 117657408552976) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 128104984289445) (lf 6241755205) (lf 7449927727)) (node (node (lf 96216999387271) (lf 13087604776) (lf 96216999387271) (lf 96216999387271)) (lf 3288703017) (lf 14698586323) (lf 68727731888189)) (node (node (lf 117657945956486) (lf 139652339056726) (lf 117657945956486) (lf 117657945956486)) (lf 33539064504349) (lf 105180088500219139439820828) (lf 3309861)) (node (lf 18143888220177) (lf 13758963909) (lf 1013431976714698912) (lf 3473751))) (node (node (node (lf 22541666164743) (lf 126454038577176) (lf 22541666164743) (lf 22541666164743)) (lf 1532079) (lf 5436465223) (lf 202317522370608)) (node (node (lf 12013707411) (lf 123157382692916) (lf 12013707411) (lf 12013707411)) (lf 12148170899) (lf 120960574963908) (lf 1720444884026638398)) (node (node (lf 828750302635278484) (lf 17046683755) (lf 828750302635278484) (lf 828750302635278484)) (lf 16980091061) (lf 139103053717661) (lf 3178801)) (node (lf 417827) (lf 56630687948871) (lf 129757942939812) (lf 3342691)))) (node (node (node (node (lf 1335429) (lf 3252619) (lf 1335429) (lf 1335429)) (lf 12148056197) (lf 1477224663142154308) (lf 136904835915945)) (node (node (lf 92919001325701) (lf 138548935098396) (lf 92919001325701) (lf 92919001325701)) (lf 12684992653) (lf 5436465225) (lf 1728691)) (node (node (lf 29139004465157) (lf 2031811) (lf 29139004465157) (lf 29139004465157)) (lf 20804157478) (lf 8255152219) (lf 3514795)) (node (lf 51129237020685) (lf 12819341489) (lf 8523604059) (lf 3227973))) (node (node (node (lf 4630814725) (lf 3441023) (lf 4630814725) (lf 4630814725)) (lf 1035923583082487970) (lf 1679555) (lf 1941613)) (node (node (lf 86321394720901) (lf 15435874339) (lf 86321394720901) (lf 86321394720901)) (lf 12819226791) (lf 1008921229322191048) (lf 8389615707)) (node (node (lf 117110136316053) (lf 126458065109076) (lf 117110136316053) (lf 117110136316053)) (lf 8254890043) (lf 51133398294557) (lf 3473689)) (node (lf 1288063580436119566) (lf 680003) (lf 53332690051153) (lf 3359055))) (node (node (node (lf 9597689991) (lf 138548129792016) (lf 9597689991) (lf 9597689991)) (lf 8560081976655523119240) (lf 14027432133) (lf 69826438291503)) (node (node (lf 1187857) (lf 123156577386536) (lf 1187857) (lf 1187857)) (lf 11879702673) (lf 14698569875) (lf 1711436586065559612)) (node (node (lf 1261025489527668744) (lf 16644833376) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 68723570810925) (lf 123709890977949) (lf 3408169)) (node (lf 88521223381137) (lf 14295867589) (lf 123709823778976) (lf 3178845))) (node (node (node (lf 40133852209157) (lf 138548666662936) (lf 40133852209157) (lf 40133852209157)) (lf 1053944579064430754) (lf 5302181903) (lf 1007715)) (node (node (lf 12013756563) (lf 16644472884) (lf 12013756563) (lf 12013756563)) (lf 1387141674136125476) (lf 120960574849172) (lf 1148555360443547838)) (node (node (lf 1269787) (lf 139654889193596) (lf 1269787) (lf 1269787)) (lf 139100905971885) (lf 9298167940976811344028) (lf 3473717)) (node (lf 1466531) (lf 118211393167559) (lf 1612349146651181126) (lf 3457383)))) (node (node (node (node (lf 1597575) (lf 3244411) (lf 1597575) (lf 1597575)) (lf 56628003282983) (lf 128106595147913) (lf 15638012073)) (node (node (lf 110511187435657) (lf 12080021539) (lf 110511187435657) (lf 110511187435657)) (lf 3288719399) (lf 6510223437) (lf 16712130775)) (node (node (lf 83418980840616371454885892) (lf 17047249022) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 12416622745) (lf 14967087323) (lf 3326221)) (node (lf 88521223348365) (lf 12819243169) (lf 8523604047) (lf 3408201))) (node (node (node (lf 11074084997) (lf 83572547584016) (lf 11074084997) (lf 11074084997)) (lf 26940786663433) (lf 1794255) (lf 16980484301)) (node (node (lf 112710479093893) (lf 2031651) (lf 112710479093893) (lf 112710479093893)) (lf 16040583343) (lf 1008921229187940496) (lf 114248139091603012690067514)) (node (node (lf 117110136283269) (lf 138552693194836) (lf 117110136283269) (lf 117110136283269)) (lf 12685107355) (lf 53332555767837) (lf 3326235)) (node (lf 1288081174635479054) (lf 1728707) (lf 12986944728738600452128) (lf 3391829))) (node (node (node (lf 10134610055) (lf 10939990040) (lf 10134610055) (lf 10134610055)) (lf 385069) (lf 14832738501) (lf 131407143362735)) (node (node (lf 7674566190327676371080) (lf 16644374568) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 797232803100295312) (lf 51132995510293) (lf 139105000063164)) (node (node (lf 153933775577096) (lf 15772467302) (lf 153933775577096) (lf 153933775577096)) (lf 11658900734477227884572) (lf 123709890928845) (lf 3522857)) (node (lf 123705863938193) (lf 7822338331541218279556) (lf 15906709701) (lf 3375457))) (node (node (node (lf 40134926016521) (lf 92369446043676) (lf 40134926016521) (lf 40134926016521)) (lf 7315267629) (lf 14027448519) (lf 811059)) (node (node (lf 15944596496403) (lf 13423370312) (lf 15944596496403) (lf 15944596496403)) (lf 1387141674136010772) (lf 188022327492678) (lf 3162371)) (node (lf 3959644179) (lf 1564735) (lf 1826911) (lf 3408183)) (node (lf 29139809902597) (lf 118210990497927) (lf 131407277777095) (lf 3211631)))) (node (node (node (node (lf 1089541) (lf 3416479) (lf 1089541) (lf 1089541)) (lf 6912598055) (lf 936859236700815496) (lf 893035)) (node (node (lf 7379382255801213173892) (lf 13422362659) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 3154436111) (lf 6510223377) (lf 136905775456441)) (node (node (lf 99516339626131) (lf 126457259802696) (lf 99516339626131) (lf 99516339626131)) (lf 12416524441) (lf 14698569883) (lf 3391763)) (node (lf 6936696433977169445004) (lf 855787295642878112) (lf 140202833862871) (lf 3539273))) (node (node (node (lf 13221601413) (lf 98965710602256) (lf 13221601413) (lf 13221601413)) (lf 1333088032240467976) (lf 1053962173398220994) (lf 1135037413930401964)) (node (node (lf 918828892453707908) (lf 17046683683) (lf 918828892453707908) (lf 918828892453707908)) (lf 26941189333009) (lf 5704933395) (lf 17114816731)) (node (node (lf 118207768879251) (lf 14362173526) (lf 118207768879251) (lf 118207768879251)) (lf 12550824091) (lf 68725718556749) (lf 3490079)) (node (lf 6509830173) (lf 46734143692805) (lf 1585320401323032608) (lf 3539285))) (node (node (node (lf 13355901063) (lf 109961363914776) (lf 13355901063) (lf 13355901063)) (lf 1417379) (lf 14832738445) (lf 1144045712696787118)) (node (node (lf 7674638256168252833928) (lf 13087703092) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 3557187603) (lf 12544200348022960848916) (lf 2089087)) (node (node (lf 88520954912905) (lf 2031723) (lf 88520954912905) (lf 88520954912905)) (lf 103916399665309) (lf 123709890863261) (lf 3260715)) (node (lf 15100813465) (lf 43435608825863) (lf 129757943185604) (lf 3490145))) (node (node (node (lf 92918464454791) (lf 109961632350236) (lf 92918464454791) (lf 92918464454791)) (lf 7315365933) (lf 14966972615) (lf 2023651)) (node (node (lf 46731190509587) (lf 14362894422) (lf 46731190509587) (lf 46731190509587)) (lf 101716973625493) (lf 999917328870719638) (lf 3260675)) (node (lf 120409073885339) (lf 516143) (lf 53332690001999) (lf 3522871)) (node (lf 99517413531813) (lf 127007486173319) (lf 8781695141208057757862) (lf 3408241))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3539313) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 99517413499013) (lf 8486466157489704943750) (lf 15638257865)) (node (node (lf 84122371432581) (lf 10469859356) (lf 84122371432581) (lf 84122371432581)) (lf 12684992677) (lf 16040714383) (lf 2056371)) (node (node (lf 29138736029701) (lf 1925187) (lf 29138736029701) (lf 29138736029701)) (lf 846777897163456660) (lf 1794139) (lf 3416479)) (node (lf 33537319477275) (lf 17114325167) (lf 8523620447) (lf 3350935))) (node (node (node (lf 2483134469) (lf 3359103) (lf 2483134469) (lf 2483134469)) (lf 127004935774343) (lf 745549) (lf 1958123)) (node (node (lf 42333143965709) (lf 14362632278) (lf 42333143965709) (lf 42333143965709)) (lf 12819243183) (lf 114912724066449) (lf 16712007864)) (node (node (lf 117108525703317) (lf 139651399532616) (lf 117108525703317) (lf 117108525703317)) (lf 1531963) (lf 68725987057755) (lf 3375385)) (node (lf 4228128795) (lf 103366442483872) (lf 1144037465621479630) (lf 3293515))) (node (node (node (lf 1105927) (lf 123154966773776) (lf 1105927) (lf 1105927)) (lf 128104447385737) (lf 7315497029) (lf 8523735119)) (node (node (lf 113809185431687) (lf 109962437656616) (lf 113809185431687) (lf 113809185431687)) (lf 3288670225) (lf 14295916691) (lf 68726792364093)) (node (node (lf 117657878806662) (lf 126458870415456) (lf 117657878806662) (lf 117657878806662)) (lf 68723570860085) (lf 105181121517887267174711324) (lf 3211559)) (node (lf 53328528777241) (lf 14295834821) (lf 123709958095008) (lf 3490135))) (node (node (node (lf 40133852209159) (lf 10201423896) (lf 40133852209159) (lf 40133852209159)) (lf 1925295) (lf 6376005711) (lf 1657385143260282928)) (node (node (lf 14161191059) (lf 126455917625396) (lf 14161191059) (lf 14161191059)) (lf 837768498751226002) (lf 120960574963860) (lf 14093884496544365527102)) (node (node (lf 828746454143238280) (lf 17047576702) (lf 828746454143238280) (lf 828746454143238280)) (lf 12684992669) (lf 139103053652125) (lf 3375413)) (node (lf 811043) (lf 56630151012359) (lf 1892455) (lf 3359079)))) (node (node (node (node (lf 1597573) (lf 3449251) (lf 1597573) (lf 1597573)) (lf 6641602578041397330052) (lf 1477224663142154248) (lf 128108608430249)) (node (node (lf 110511187370117) (lf 139648446742556) (lf 110511187370117) (lf 110511187370117)) (lf 15906349229) (lf 6510223439) (lf 1126035161941164210)) (node (node (lf 46732801187861) (lf 16912449603) (lf 46732801187861) (lf 46732801187861)) (lf 20804255782) (lf 6376087635) (lf 3547567)) (node (lf 85837127663781805736280084) (lf 12819341473) (lf 69825364418639) (lf 3342661))) (node (node (node (lf 78582687194285503361908741) (lf 3473791) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 1035923583015338118) (lf 1794253) (lf 8389501005)) (node (node (lf 95117487743109) (lf 15436374118) (lf 95117487743109) (lf 95117487743109)) (lf 11745419407) (lf 941365585509941392) (lf 8389615675)) (node (node (lf 99516339626117) (lf 14227955796) (lf 99516339626117) (lf 99516339626117)) (lf 94905178124558541550665754) (lf 68725718605853) (lf 3490073)) (node (lf 1288081172622163982) (lf 811075) (lf 53332690051105) (lf 3457359))) (node (node (node (lf 10134560903) (lf 139647641436176) (lf 10134560903) (lf 10134560903)) (lf 8560118005452542083208) (lf 14832771277) (lf 110621361574202983892762670)) (node (node (lf 26939175854089) (lf 126455112319016) (lf 26939175854089) (lf 26939175854089)) (lf 11879686313) (lf 8043744303020015894674) (lf 1711436585126035516)) (node (node (lf 1261025489527668744) (lf 138553498501216) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 68723570810909) (lf 139103053766869) (lf 3424553)) (node (lf 10805813401) (lf 117111747289221) (lf 1859683) (lf 3277149))) (node (node (node (lf 40134925950981) (lf 139648178307096) (lf 40134925950981) (lf 40134925950981)) (lf 1417261) (lf 7449862223) (lf 1007699)) (node (node (lf 14161240211) (lf 138550545711156) (lf 14161240211) (lf 14161240211)) (lf 1387141674136125460) (lf 1761367) (lf 1148555359906676926)) (node (lf 1946378259) (lf 139100905971869) (lf 9298167940976811278492) (lf 3506485)) (node (lf 1859747) (lf 127007486189767) (lf 1612349146651181094) (lf 3506535)))) (node (node (node (node (lf 1335443) (lf 3342715) (lf 1335443) (lf 1335443)) (lf 2751782919) (lf 128107132035269) (lf 136904835670185)) (node (node (lf 110512261177481) (lf 12080930868) (lf 110512261177481) (lf 110512261177481)) (lf 4228259887) (lf 6510223433) (lf 17114783975)) (node (node (lf 86321931657363) (lf 116561655005256) (lf 86321931657363) (lf 86321931657363)) (lf 16711622837) (lf 14832853147) (lf 3457297)) (node (lf 121506840682645) (lf 12685090993) (lf 123710025195735) (lf 3424585))) (node (node (node (lf 13221568645) (lf 85771570872336) (lf 13221568645) (lf 13221568645)) (lf 26940786647049) (lf 1925327) (lf 16980484269)) (node (node (lf 774704907479523460) (lf 2031779) (lf 774704907479523460) (lf 774704907479523460)) (lf 16040452239) (lf 1728595) (lf 17114833147)) (node (node (lf 6641530511650192507012) (lf 139652204838996) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 16845873339) (lf 68725987057741) (lf 3440925)) (node (lf 1318945) (lf 1859779) (lf 1585320401457348640) (lf 3424597))) (node (node (node (lf 11208351879) (lf 92369177608216) (lf 11208351879) (lf 11208351879)) (lf 483373) (lf 15906480325) (lf 140203773255855)) (node (node (lf 7674638247921714299016) (lf 138549740404776) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 1466419) (lf 1531274456545771588) (lf 139104999932092)) (node (node (lf 1261025489527668744) (lf 16644882534) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 12685107381) (lf 139103322218709) (lf 3162411)) (node (lf 15100813469) (lf 1630279) (lf 15906709669) (lf 3408225))) (node (node (node (lf 40134926082057) (lf 98966515908636) (lf 40134926082057) (lf 40134926082057)) (lf 4094009381) (lf 14966989007) (lf 679987)) (node (node (lf 29138736029715) (lf 14227767363) (lf 29138736029715) (lf 29138736029715)) (lf 101716973740197) (lf 188022797295686) (lf 3187075)) (node (lf 10404369013426366930962) (lf 516155) (lf 53332690034775) (lf 3424567)) (node (lf 10773132750418941878306) (lf 127007083520135) (lf 128108608413863) (lf 3285391)))) (node (node (node (node (lf 1409359877) (lf 3441021) (lf 1409359877) (lf 1409359877)) (lf 6912532487) (lf 8560226109437932765320) (lf 909419)) (node (node (lf 7379454313395251101828) (lf 13423108168) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 7449468967) (lf 123709085573321) (lf 16712122600)) (node (node (lf 117108525670547) (lf 13422649416) (lf 117108525670547) (lf 117108525670547)) (lf 16711622825) (lf 16846119067) (lf 3490067)) (node (lf 8117288054694580748428) (lf 104466222612656) (lf 140202833862863) (lf 3162443))) (node (node (node (lf 11074183301) (lf 13087408144) (lf 11074183301) (lf 11074183301)) (lf 1333091880732508168) (lf 1679437) (lf 1957999)) (node (node (lf 1171471) (lf 17046986878) (lf 1171471) (lf 1171471)) (lf 3288719401) (lf 6107619411) (lf 17114816699)) (node (node (lf 118207768879239) (lf 15772336214) (lf 118207768879239) (lf 118207768879239)) (lf 16845856923) (lf 51132995575837) (lf 3522847)) (node (lf 2214797329) (lf 11953832472922519257092) (lf 123710025212113) (lf 3359063))) (node (node (node (lf 13356032135) (lf 116558433779736) (lf 13356032135) (lf 13356032135)) (lf 1532077) (lf 15906480269) (lf 7449976913)) (node (node (lf 1204243) (lf 109963242962996) (lf 1204243) (lf 1204243)) (lf 483379) (lf 1531274456545656852) (lf 1720444884832075870)) (node (node (lf 101715094446217) (lf 2031851) (lf 101715094446217) (lf 101715094446217)) (lf 139100906021021) (lf 139103322218653) (lf 3309867)) (node (lf 15100813457) (lf 56630687899719) (lf 129757943185572) (lf 3514795))) (node (node (node (lf 110510650499207) (lf 116558702215196) (lf 110510650499207) (lf 110510650499207)) (lf 11879686309) (lf 16040714439) (lf 2023635)) (node (node (lf 46732801122323) (lf 15033172035) (lf 46732801122323) (lf 46732801122323)) (lf 846777897163571364) (lf 1108007568553951382) (lf 3293443)) (node (lf 119857237680274) (lf 8523341871) (lf 69825498701911) (lf 3359035)) (node (lf 11611218085) (lf 127008023044231) (lf 9076843046387410583718) (lf 3441009))))) (node (node (node (node (node (lf 1106053) (lf 3359091) (lf 1106053) (lf 1106053)) (lf 12148121765) (lf 1646665) (lf 15638257833)) (node (node (lf 92918464454789) (lf 15771861020) (lf 92918464454789) (lf 92918464454789)) (lf 11611185293) (lf 1712209) (lf 1859795)) (node (node (lf 46730922074117) (lf 1597547) (lf 46730922074117) (lf 46730922074117)) (lf 170428463464486) (lf 6376104027) (lf 3449251)) (node (lf 51131384569883) (lf 139650796044462) (lf 69825364451415) (lf 3547567))) (node (node (node (lf 2483200005) (lf 3383707) (lf 2483200005) (lf 2483200005)) (lf 127005338427527) (lf 12175328519692063703106) (lf 1925347)) (node (node (lf 9887797121270329483268) (lf 15033172003) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 11879702671) (lf 123709085556881) (lf 2056315)) (node (node (lf 99516071190661) (lf 117661971955796) (lf 99516071190661) (lf 99516071190661)) (lf 4228358203) (lf 53332555816989) (lf 3408153)) (node (lf 6375858209) (lf 565315) (lf 1144036915530088654) (lf 3342667))) (node (node (node (lf 4764803079) (lf 126453501706256) (lf 4764803079) (lf 4764803079)) (lf 6789194545579406164104) (lf 7315628109) (lf 8523735087)) (node (node (lf 113261375783055) (lf 116559507521576) (lf 113261375783055) (lf 113261375783055)) (lf 11215841098488869093392) (lf 14698602707) (lf 1711436586065690716)) (node (node (lf 1253401) (lf 15033262176) (lf 1253401) (lf 1253401)) (lf 68723570860061) (lf 123709890978005) (lf 3309863)) (node (lf 53328528777233) (lf 117111478853765) (lf 1013431976714698912) (lf 3539287))) (node (node (node (lf 40134925950983) (lf 15771828248) (lf 40134925950983) (lf 40134925950983)) (lf 1532067) (lf 7449747535) (lf 202317522141232)) (node (node (lf 10403111059) (lf 12080472116) (lf 10403111059) (lf 10403111059)) (lf 1482805) (lf 117112082825364) (lf 1148555360443678942)) (node (node (lf 828750302635278472) (lf 16913465468) (lf 828750302635278472) (lf 828750302635278472)) (lf 16980091053) (lf 9298167940976811344076) (lf 3391797)) (node (lf 1351843) (lf 56630687883271) (lf 61029808365639) (lf 3408231)))) (node (node (node (node (lf 1204359) (lf 3187075) (lf 1204359) (lf 1204359)) (lf 1368103) (lf 1477224663142137864) (lf 16712016073)) (node (node (lf 110512261111941) (lf 11274616867) (lf 110512261111941) (lf 110512261111941)) (lf 15906218125) (lf 53331750395977) (lf 17114800375)) (node (node (lf 46732801122309) (lf 16913031292) (lf 46732801122309) (lf 46732801122309)) (lf 170428463464486) (lf 6376087579) (lf 3383707)) (node (lf 85837127663781805736280076) (lf 12819308721) (lf 6376054863) (lf 3227975))) (node (node (node (lf 9463472261) (lf 3506559) (lf 9463472261) (lf 9463472261)) (lf 1384489) (lf 1925325) (lf 8389500973)) (node (node (lf 95118293082253) (lf 1335403) (lf 95118293082253) (lf 95118293082253)) (lf 16040452263) (lf 1008921229322190992) (lf 8523833435)) (node (node (lf 117108525670533) (lf 15772319828) (lf 117108525670533) (lf 117108525670533)) (lf 12819341499) (lf 53332555767885) (lf 3522841)) (node (lf 1288081174635479066) (lf 1614019) (lf 53332689952801) (lf 3490127))) (node (node (node (lf 11208302727) (lf 85772107743256) (lf 11208302727) (lf 11208302727)) (lf 8560118009301034123400) (lf 15906513101) (lf 140203773452495)) (node (node (lf 82209907429036952849055752) (lf 11275165736) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 11879686289) (lf 1744981) (lf 139104127525053)) (node (node (lf 153933775577108) (lf 139653010145376) (lf 153933775577108) (lf 153933775577108)) (lf 68723570745373) (lf 121510733455517) (lf 3457321)) (node (lf 123705863938201) (lf 13758931077) (lf 13060772241828601151522) (lf 3342685))) (node (node (node (lf 22541666230281) (lf 10469269532) (lf 22541666230281) (lf 22541666230281)) (lf 3288703013) (lf 7449731087) (lf 1007667)) (node (node (lf 7748434236364146507923) (lf 139650057355316) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1387137825643986964) (lf 1540282755446358086) (lf 1148553160883421374)) (node (lf 3959660571) (lf 139100905906333) (lf 9298154428528259072156) (lf 3522869)) (node (lf 1351717) (lf 113812943986823) (lf 1612345298024710182) (lf 3539303)))) (node (node (node (node (lf 1597587) (lf 3375485) (lf 1597587) (lf 1597587)) (lf 6912548903) (lf 128107132035209) (lf 1117020816129196200)) (node (node (lf 110512261243017) (lf 1335363) (lf 110512261243017) (lf 110512261243017)) (lf 7449485359) (lf 53331750363153) (lf 17114783959)) (node (node (lf 99516071190675) (lf 117661166649416) (lf 99516071190675) (lf 99516071190675)) (lf 136901614280873) (lf 14967070931) (lf 3522833)) (node (lf 121506840682637) (lf 12685090977) (lf 140202833862875) (lf 3457353))) (node (node (node (lf 10000375941) (lf 10939924496) (lf 10000375941) (lf 10000375941)) (lf 1333091880732508196) (lf 1794243) (lf 15906480301)) (node (node (lf 918828891648401540) (lf 16912449571) (lf 918828891648401540) (lf 918828891648401540)) (lf 8781505959783715618958) (lf 5839167571) (lf 16980599003)) (node (node (lf 7822122132367603810436) (lf 123159664394326) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 12819325083) (lf 53332555702301) (lf 3490077)) (node (lf 2214830105) (lf 1613893) (lf 12986944728738600452128) (lf 3473749))) (node (node (node (lf 13355835527) (lf 98966247473176) (lf 13355835527) (lf 13355835527)) (lf 10994736881380318609442) (lf 13758931085) (lf 1144045712696983758)) (node (node (lf 7674638256168252850316) (lf 139649252048936) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 434227) (lf 1531274456545771540) (lf 1139548160517701820)) (node (node (lf 101715094462613) (lf 138553901154406) (lf 101715094462613) (lf 101715094462613)) (lf 12685107357) (lf 123709890928797) (lf 3195179)) (node (lf 10805780625) (lf 47834058006599) (lf 15637979301) (lf 3440993))) (node (node (node (lf 79791760533807327459983364) (lf 10469531676) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 3020201997) (lf 16040730831) (lf 1666398938913718322)) (node (node (lf 46730922074131) (lf 14228676692) (lf 46730922074131) (lf 46730922074131)) (lf 101716973740181) (lf 1540282755446358086) (lf 3227907)) (node (lf 102814874558611) (lf 8523341883) (lf 69825498701915) (lf 3473719)) (node (lf 10773096719422698307588) (lf 127008023109831) (lf 9076870068535266394310) (lf 3342703)))) (node (node (node (node (lf 2483101701) (lf 3473789) (lf 2483101701) (lf 2483101701)) (lf 88859811084653856798556166) (lf 1044945627757707400) (lf 876643)) (node (node (lf 7379454317793297612932) (lf 14227767331) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 7449600047) (lf 114912858284177) (lf 136905708339384)) (node (node (lf 117110136283283) (lf 15772221512) (lf 117110136283283) (lf 117110136283283)) (lf 16711622809) (lf 9224371956933029675162) (lf 3522835)) (node (lf 8117414157133615939732) (lf 104466222612640) (lf 140202699612375) (lf 3195211))) (node (node (node (lf 13221666949) (lf 109960827043856) (lf 13221666949) (lf 13221666949)) (lf 1333091880732491784) (lf 6241787981) (lf 8523735143)) (node (node (lf 3154255887) (lf 98967321215016) (lf 3154255887) (lf 3154255887)) (lf 3288719377) (lf 5839151123) (lf 9372081034554964132026)) (node (node (lf 83573018345606) (lf 16644751446) (lf 83573018345606) (lf 83573018345606)) (lf 9224227824150620029082) (lf 68725718556701) (lf 3178789)) (node (lf 6509830169) (lf 11953868503918561476612) (lf 123710025212065) (lf 3408215))) (node (node (node (lf 7305658333200028598407) (lf 117657945423896) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1925293) (lf 8707854109071898083468) (lf 7315529777)) (node (node (lf 10109185075051814354963) (lf 116560312827956) (lf 10109185075051814354963) (lf 10109185075051814354963)) (lf 417811) (lf 121510330785941) (lf 1720444884832075838)) (node (node (lf 6789122479188201341064) (lf 16912449643) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 12685058221) (lf 139103053717709) (lf 3326251)) (node (lf 303139) (lf 47833655336967) (lf 127558517031076) (lf 3539297))) (node (node (node (lf 92919001325703) (lf 117658213859356) (lf 92919001325703) (lf 92919001325703)) (lf 12685025453) (lf 13893165199) (lf 2023603)) (node (node (lf 15944596496389) (lf 15033983072) (lf 15944596496389) (lf 15944596496389)) (lf 846777897163571348) (lf 1108003719927611542) (lf 3326211)) (node (lf 119859250954395) (lf 1040447) (lf 6510338135) (lf 3178813)) (node (lf 99517145063557) (lf 7896134315035445444742) (lf 9076870068535266164902) (lf 3457393))))) (node (node (node (node (node (lf 1204357) (lf 3391859) (lf 1204357) (lf 1204357)) (lf 11611185285) (lf 40136939708425) (lf 136904835915977)) (node (node (lf 110510650499205) (lf 16644276252) (lf 110510650499205) (lf 110510650499205)) (lf 15906218149) (lf 53331750412361) (lf 1859763)) (node (node (lf 46732801155093) (lf 2031683) (lf 46732801155093) (lf 46732801155093)) (lf 20804255794) (lf 6241869907) (lf 3482023)) (node (lf 51131384602653) (lf 12819341497) (lf 6376087639) (lf 3178821))) (node (node (node (lf 4630683653) (lf 3408255) (lf 4630683653) (lf 4630683653)) (lf 783718705347707014) (lf 1695949) (lf 2056427)) (node (node (lf 9887797121271134814221) (lf 15033720928) (lf 9887797121271134814221) (lf 9887797121271134814221)) (lf 16040468655) (lf 123709085524113) (lf 8523849851)) (node (node (lf 117108257235077) (lf 123159530176596) (lf 117108257235077) (lf 117108257235077)) (lf 4094124083) (lf 68725718605909) (lf 3424537)) (node (lf 6375858203) (lf 581699) (lf 1843297) (lf 3457357))) (node (node (node (lf 4765048839) (lf 16644177936) (lf 4765048839) (lf 4765048839)) (lf 8560118009301034123428) (lf 100344827939109294114897932) (lf 69826438291535)) (node (node (lf 113261375774854) (lf 117659019165736) (lf 113261375774854) (lf 113261375774854)) (lf 11879702697) (lf 14430134419) (lf 1711436586065690684)) (node (node (lf 18143619751945) (lf 15772418144) (lf 18143619751945) (lf 18143619751945)) (lf 33538661785629) (lf 139103322218715) (lf 3375401)) (node (lf 53328528744465) (lf 13490495621) (lf 123709957996704) (lf 3391835))) (node (node (node (lf 22541666164741) (lf 16644243480) (lf 22541666164741) (lf 22541666164741)) (lf 1925307) (lf 6375989319) (lf 202317387923504)) (node (node (lf 12013723795) (lf 15772057652) (lf 12013723795) (lf 12013723795)) (lf 33538661720085) (lf 990909030104334484) (lf 1148555360443678910)) (node (node (lf 828750302635262088) (lf 17047683198) (lf 828750302635262088) (lf 828750302635262088)) (lf 16980091037) (lf 8265136760400524181660) (lf 3424565)) (node (lf 1368227) (lf 98531217785703672605851654) (lf 61029808136231) (lf 3424615)))) (node (node (node (node (lf 1335431) (lf 3219847) (lf 1335431) (lf 1335431)) (lf 3154452519) (lf 128106595147973) (lf 16712016041)) (node (node (lf 92919001391241) (lf 11275624488) (lf 92919001391241) (lf 92919001391241)) (lf 1433647) (lf 5436448841) (lf 16712130791)) (node (node (lf 83417800140907063963435012) (lf 17046683715) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 12416622761) (lf 104576584825608357357961242) (lf 3178761)) (node (lf 85837127663781805736230924) (lf 12819308705) (lf 8523604055) (lf 3375433))) (node (node (node (lf 10000343173) (lf 3539327) (lf 10000343173) (lf 10000343173)) (lf 22542605918217) (lf 1695939) (lf 13429788191944845393964)) (node (node (lf 112710479126669) (lf 1925283) (lf 112710479126669) (lf 112710479126669)) (lf 12819226767) (lf 1008921229322158224) (lf 8523833403)) (node (node (lf 117110136348821) (lf 16644735060) (lf 117110136348821) (lf 117110136348821)) (lf 12685107379) (lf 68725987057749) (lf 3244315)) (node (lf 10551960982613844508686) (lf 1630403) (lf 1585320401457348688) (lf 3375445))) (node (node (node (lf 13355786375) (lf 10200834072) (lf 13355786375) (lf 13355786375)) (lf 8560118009301034107016) (lf 14027432077) (lf 140203773452463)) (node (node (lf 6493974569610265067656) (lf 15771959336) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 11879653521) (lf 51132995625029) (lf 139105000063196)) (node (node (lf 153933305774088) (lf 15435915366) (lf 153933305774088) (lf 153933305774088)) (lf 11658617006051033448476) (lf 139103053766813) (lf 3506473)) (node (lf 10805813393) (lf 14295801989) (lf 1892579) (lf 3318163))) (node (node (node (lf 40133852274697) (lf 10940022812) (lf 40133852274697) (lf 40133852274697)) (lf 4094042157) (lf 100949364644900102929432590) (lf 811091)) (node (node (lf 1220629) (lf 13422362691) (lf 1220629) (lf 1220629)) (lf 11363464594523139899412) (lf 188022797295698) (lf 9408965512754617893054)) (node (lf 6107144219) (lf 9298010295745849426076) (lf 9298167940976408625308) (lf 3359031)) (node (lf 29140078370853) (lf 127008023060679) (lf 1612349146650951718) (lf 3309933)))) (node (node (node (node (lf 873787397950718084) (lf 3391869) (lf 873787397950718084) (lf 873787397950718084)) (lf 56627600613383) (lf 1044949476249747652) (lf 1925227)) (node (node (lf 6198790635083801870468) (lf 1597603) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 4228243495) (lf 5436416017) (lf 16577781975)) (node (node (lf 117108257235091) (lf 123158724870216) (lf 117108257235091) (lf 117108257235091)) (lf 136901614280857) (lf 14967070875) (lf 3358995)) (node (lf 121506572181645) (lf 12685025441) (lf 123710025162959) (lf 3490121))) (node (node (node (lf 11074117765) (lf 92368640737296) (lf 11074117765) (lf 11074117765)) (lf 10920688686960707141640) (lf 1925339) (lf 139104127393965)) (node (node (lf 918828892453732493) (lf 16912769148) (lf 918828892453732493) (lf 918828892453732493)) (lf 1450033) (lf 6107603027) (lf 16980598971)) (node (node (lf 7822230220957683957892) (lf 126458199326806) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 16845889723) (lf 68725987057693) (lf 3522845)) (node (lf 2214830097) (lf 46734412161093) (lf 1585320401457250336) (lf 3490133))) (node (node (node (lf 11208417415) (lf 13087473688) (lf 11208417415) (lf 11208417415)) (lf 1433773) (lf 15906611405) (lf 1076488969238724782)) (node (node (lf 7674638256168252850312) (lf 12080144436) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 3959857203) (lf 1531270608053633044) (lf 139104060407996)) (node (node (lf 88520954929289) (lf 139653412798566) (lf 88520954929289) (lf 88520954929289)) (lf 16980091067) (lf 139103322218701) (lf 3244331)) (node (lf 123705863905425) (lf 56630151028807) (lf 15906414757) (lf 3473761))) (node (node (node (lf 84122371432583) (lf 13087506460) (lf 84122371432583) (lf 84122371432583)) (lf 7315234853) (lf 14027448463) (lf 2056439)) (node (node (lf 29139004465171) (lf 14362001475) (lf 29139004465171) (lf 29139004465171)) (lf 99517816152213) (lf 1108007568553951430) (lf 3252619)) (node (lf 120407060603027) (lf 8523341883) (lf 6510338139) (lf 3506487)) (node (lf 10773132750418740527108) (lf 118211393151111) (lf 9076870068535266394278) (lf 3375473)))) (node (node (node (node (lf 4630585349) (lf 3506557) (lf 4630585349) (lf 4630585349)) (lf 96218610196615) (lf 1044949476249747592) (lf 1007723)) (node (node (lf 15944059559941) (lf 14228414548) (lf 15944059559941) (lf 15944059559941)) (lf 91277957943850287122137102) (lf 123709085573265) (lf 16712122552)) (node (node (lf 86321931657349) (lf 16644636744) (lf 86321931657349) (lf 86321931657349)) (lf 136901614182553) (lf 1810525) (lf 3178773)) (node (lf 8117414157133615939724) (lf 104466222547104) (lf 140202699579599) (lf 3244363))) (node (node (node (lf 13221798021) (lf 116557896908816) (lf 13221798021) (lf 13221798021)) (lf 101716705222823) (lf 7315529805) (lf 7449927759)) (node (node (lf 5301739535) (lf 11274838056) (lf 5301739535) (lf 5301739535)) (lf 26941055115281) (lf 14430150867) (lf 2072701)) (node (node (lf 117657945956498) (lf 138552827412566) (lf 117657945956498) (lf 117657945956498)) (lf 1548349) (lf 68725718491165) (lf 3227941)) (node (lf 6509830161) (lf 117111747322053) (lf 123709958095056) (lf 3424599))) (node (node (node (lf 1122313) (lf 123155503644696) (lf 1122313) (lf 1122313)) (lf 1433763) (lf 1695823) (lf 202317522370640)) (node (node (lf 10134659219) (lf 117659824472116) (lf 10134659219) (lf 10134659219)) (lf 12550840499) (lf 121510330671253) (lf 1720444884831944766)) (node (node (lf 720660063086346376) (lf 16913358972) (lf 720660063086346376) (lf 720660063086346376)) (lf 12685058205) (lf 121510330736797) (lf 3440943)) (node (lf 319523) (lf 56629748359175) (lf 129757540286628) (lf 3228003))) (node (node (node (lf 110511187370119) (lf 123155772080156) (lf 110511187370119) (lf 110511187370119)) (lf 11879686285) (lf 16040845519) (lf 2056419)) (node (node (lf 29139004497941) (lf 15435874371) (lf 29139004497941) (lf 29139004497941)) (lf 828761849185206420) (lf 1108007568553853078) (lf 3350935)) (node (lf 119859250946194) (lf 8523341871) (lf 69825498701903) (lf 3277117)) (node (lf 12148088997) (lf 8486430125394151096454) (lf 9076870067985174806694) (lf 3482023))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x13b2358c61f0d61 0x202c3ea496b87b6 0x16cc393c72712db 0x25be083852f029a) (w 0x25c609581fd0605 0xdf44b9c6a70dbd 0x25de25a84ee92eb 0x25e6362866b09a5)) (q (w 0x25ee1c0838304d1 0x13ca4bec66b0dbd 0x25fe391870d0f76 0x260e2be898182a2) (w 0xbaa4c2c57d09e5 0xbf24c3c2d5020e 0x262e1af89898622 0x263634a859f09ed))) (q (q (w 0x1e3c4c7c8250f75 0xc224c9c4f31323 0x1fa43bb85ed0ce2 0x1f043e187070e12) (w 0x1c1e1ed821509e6 0x1c8c4cac8250edd 0x5344ccc307132f 0x2676083899b85aa)) (q (w 0x205a4cfc58312e9 0x268e3e989a19032 0x269e2d989a58d8a 0x9541bd820f0609) (w 0x1bdc39e875703ea 0xc37886f50de6 0x26ae31e86dc9353 0x26b633d86810dc9)))) (q (q (q (w 0x66c0d0833102fd 0x26be4c787228663 0x1bc0a889b189de 0x1b7c33683069367) (w 0x1c244148777136b 0x26de3df87c30e0a 0x138a4dcc67309dd 0x26f636789bb8d02)) (q (w 0x1b3a4dfc2d5060d 0x12d426a49c18d66 0x271634a84fa9387 0x20544e3c8251045) (w 0x163c36486df1393 0x12d427849cb8d4e 0x163c4db84ee939b 0x19ec27f49cf896a))) (q (q (w 0x165c1f484f989f2 0x4c41e284e489ff 0x274e4d087f893a3 0xbaa4eac65f0d8a) (w 0xaa411549d781fe 0x23ac4e088ec93b3 0x277633b86ce93b7 0x1eba4efc6b30da5)) (q (w 0x1cca4f0c7bb104a 0x23424f1c7671016 0x277a4f2c31d0632 0x20943e849e786c2) (w 0x16dc4f5c82313d3 0x27be4f084d693db 0x201638688050ce9 0x1724f8c80b0ecd))))) (q (q (q (q (w 0x1ffc3e049f387e2 0x26543b149f58fd2 0x27e630986a293ef 0x1f4c4fdc8190f61) (w 0x27fe30885d893fb 0x16c4500c9e90f75 0x281650084ec9407 0x1f62503c3ef0bf5)) (q (w 0x28262da87d98fb6 0x282e381876505d9 0x219a506c3ef09f9 0x283e4f288530636) (w 0x1b6a508c80b0f65 0x28562768a138cd6 0x1b4250bc3bf09c1 0xfc427c4a198d66))) (q (q (w 0x21ea50ec5991437 0xbf250fc8730252 0xb2c1344a218cfa 0x24b44bd89329447) (w 0xefc2744a25913e 0x28a616a82ec944f 0x28ae34686911281 0x28b6489812911b5)) (q (w 0x1f8c517c8250fed 0x23a4094892e9463 0x1cd638487349467 0x1e8a51ac8190ff1) (w 0x954212875b0f9e 0x28e6348869e946f 0xbf251dc91f122a 0x285251ec11d05c2)))) (q (q (q (w 0x5a234c46908da 0xd84369446d87e2 0x147c19f86d2942b 0x95437f875c947f) (w 0x290625f84e28ebb 0xd840fc897b0735 0x29161b586d29487 0x25d2523c6b704d1)) (q (w 0x2372524c5b513d6 0x287e50f81210246 0x107a525c56109c5 0x9a2526c41d0892) (w 0x20643b24a4f84f6 0x22cc484801694a3 0x294e3ed876a9213 0x135c1768a558f6e))) (q (q (w 0x29664fe85b894af 0xefc2af811b09d1 0x296652c84da94b7 0x1a7252ec7db0f6d) (w 0x14bc4344a5f8d1a 0x298e0ec88e094c3 0x249a236c3af08d9 0x76449a4a6583b2)) (q (w 0x29a62c98a1a94cf 0x1b7a535c8250fc5 0x1d6c12a4a6d8d5a 0x29be346869e8eb7) (w 0x208a538c55313bd 0x29ce3328a2f945e 0x29de31e8a758dc2 0x147253cc55b1489)))))) (q (q (q (q (q (w 0x13ba0bbc4c902ee 0x1eec41184c992fa 0x1dc253dc7d10e1a 0x29f63b283070e06) (w 0x4840b34a7f85aa 0xd9c1d14a818396 0x27c440d4a838396 0xd2c36482eb150b)) (q (w 0x1b22543c0ff0a6e 0x2a2e1788a89950a 0x289a546c5370d91 0xf0c2724a8f8abe) (w 0x2a4e0e285b49523 0x139254ac09102c9 0x265440a4a97879e 0x2a6e22685d89533))) (q (q (w 0x2a763b288190e91 0x177254fc11f02cd 0x19cc1754aa18786 0x2a960f685da9547) (w 0x20a43dfc80b0f7d 0x1e4a554c4ed154f 0x2ab63ea8aab9016 0x2ac62db8aaf8816)) (q (w 0x1dca559c6b30dc9 0x2ad641487739016 0x267a55bc6df060a 0x20c2411c70d1046) (w 0x202437a4ab980e2 0x2af600187571577 0x2afe0f3822d044d 0x17642ee82870c71)))) (q (q (q (w 0x2b0e405874a9583 0x2b1e11a8ac58ff6 0x10940018abb0f3d 0x1c0c40b86c89577) (w 0x2b2e4d186c89593 0x27a43b74acd8b72 0x1c343b7830893d3 0x2b4616a82e8959f)) (q (w 0x1e42569c57b09d9 0x16da56ac7b11032 0x18c42ec4ad78b06 0x2b6e31885da95b3) (w 0xbea56ec2d50609 0xdb41344adf840a 0xaac063435b86b6 0xdb64f586de8557))) (q (q (w 0x205237ec6ff0df9 0x79c11346ff9046 0x2b863ec85ae9047 0x267c2c18ae3905a) (w 0x2b9e3ed87c295cb 0x1e1c1dd4ae98eee 0x10943cd8aeb8de6 0x2bbe35a868a95db)) (q (w 0x2bc6298810b09a9 0x2bce16a837d0609 0x2ada57ac6a70d91 0x268c2dc4ab786fa) (w 0x2be6347869a95ef 0x28142d945f38be6 0x2bee18d86a2940b 0x1ecc382881b0d89))))) (q (q (q (q (w 0x124c2dc4afd89aa 0x2c0656585b295ff 0x89a581ca010b65 0x9a211fc2a1047e) (w 0x1eec4c24b058d76 0x2ba4184470d8e1a 0x260e0de8982960f 0x2c263a787db0f2d)) (q (w 0x54c396c70b0e59 0x2c3624c85b69617 0x206a587c10110e5 0x1b1426d8a119422) (w 0x176c2ee8629076a 0x1b2433584d49623 0x1c2440d87b71627 0x1c263b3876b0e0a))) (q (q (w 0x1bd637b86f50005 0x19cc38287b309a9 0x1c2436482eb1036 0xaa4150839e8def) (w 0x1d9e2c185b28e0b 0x1b123d9c06d02a1 0x25b43a544438886 0x1d4638587508e97)) (q (w 0x9a23dbc70b0ef1 0x124c20542218442 0x28a258ac07312db 0x1c2c3b64a29820e) (w 0x1db655e82548e17 0x16e237fc6ff0d91 0x1c241754abd955a 0x102258cc66d162f)))) (q (q (q (w 0x1d5c12a4b1b8926 0x2c7633883048eaf 0x109258fc66b0d89 0xd4c134479f8f3e) (w 0x134c33586c89643 0x1ec638187b1102e 0x1f5c3fec7ff0ff9 0x2c962dc86671647)) (q (w 0x2c9e3b288190e49 0xbf2594c10110f1 0x41c1764b2b8506 0x2cbe1be899c965b) (w 0x1ca43cac7ff0f29 0x2c3e0838b0e9663 0x2cba074c0e905c5 0x126441e4b33837a))) (q (q (w 0x2a40d04b358926 0x2b5e0de8ad6966f 0x2ce60a987270b71 0x1b7a59dc6330bb5) (w 0x265c0a84b3d8cda 0x1c925a0c30b167f 0x1bc40014b4393f6 0xdf418546f38de6)) (q (w 0x2d1e0de8152968b 0x1d8a5a4c35f1111 0x1ffc3a64b4b931e 0x1bc25a6c7290e9b) (w 0x13c2378c00315d6 0x12d40a68aeb935e 0x2d4658384f0969f 0x189c5824b5385aa))))))) (q (q (q (q (q (q (w 0x2d565a1814c960b 0x2d0c26a4b5789aa 0x7740f08b2c96b3 0x2d762b885b296b7) (w 0x8fa5afc6b30dcd 0x2c9c176423f83ce 0x1c3638687d096c3 0x138a5b1c2d50611)) (q (w 0x2d9e0778b658a3e 0x25025b4c49311b5 0xf3c2ee4b6b8afa 0x272e1be89ca96db) (w 0x1b125b7c67309e1 0x54a5b8c703102e 0x19b43644b738206 0x205c5bbc2eb16eb))) (q (q (w 0xbaa381c7030eca 0x16da3b2c72b14a6 0x542529c4f31402 0xf3c2744b799662) (w 0x2df61e184e096f7 0x2dda585cb0b0fb9 0x1a825bfc81f0ed6 0x124c5294b81863a)) (q (w 0x2e164c8896c9707 0x12a25c3c08301a1 0x2e2606b80cf089e 0x1dbc5c5c8250e8d) (w 0x273e1be89ce8edf 0x2c5e1a5810b162d 0x13ea5c6c31f0d41 0xce43454b8f897e)))) (q (q (q (w 0xd243634b918676 0x28042d74b938c5a 0x2e5e0548b86972b 0x13c25ccc09502cd) (w 0x2e6e1868ae995d2 0x2c825cec3170d41 0x82417f4b2186ba 0x1b6c5178660973f)) (q (w 0x2e8e4fb82ea9743 0x2e962ee84530bb5 0x13925d3cac50475 0x14f458b4ba9897e) (w 0xd2c29e86f6962f 0x2eb650886c89757 0xd2c085853d1386 0x2ec61be8b9a975f))) (q (q (w 0x2ece11d8b4d02a5 0x1cc11d4bb580e6 0x2ee630686a2976f 0x2eee2f486690dc5) (w 0x2ef6278866f0bd1 0xe841ce82c91641 0x2f0629e89c2977f 0x174c17d4bc38202)) (q (w 0x19dc33e8bc58da2 0x25ea5e3c6a30d3e 0xd84368839d0c66 0xb344bd4bc98d66) (w 0xbea5e5c39d0746 0xa04368868304f6 0x2f3e24b840a979b 0x14f45d6cbad09a9))))) (q (q (q (q (w 0x18f436d4bd18d4e 0x2f5629e84d497a7 0x5b60b6816f146d 0x20a2539ca730db5) (w 0x173c2fd4bd79016 0x6825ecc68f0c02 0x193c1344bdb815a 0xa9c13e82d097bb)) (q (w 0x10325efc3a1073a 0x165c27b4ad595aa 0x13142c984f697c3 0xe8c13d830297c7) (w 0x2f9e2c7896697cb 0x13523ddcb8b0f75 0x20f25c5c97713c2 0x1faa5f4c07300da))) (q (q (w 0x180434e4beb8fb6 0xd541b1826897db 0x2fc61da85de97df 0x1e5a5accb590295) (w 0x4045e8479797d6 0x2fb63478bec97d7 0x52a5f9c1d30745 0x16fa5fac40b1662)) (q (w 0x11ec32c4bf78ada 0x2fee14281a097f3 0x1fea5fec66f0bd9 0x1f9c3308bff9016) (w 0xdec2c28a369803 0x118c21f862d06ea 0x199433086dd0db6 0x209440587f71052)))) (q (q (q (w 0x8542f787e30fce 0x1992231c63d0d4e 0x30042f547e38fee 0x300e02681649803) (w 0xf6c4e189e109e1 0x163c4ba49e1896a 0xc3433984f4980b 0xc32603c7750f82)) (q (w 0x20a43ba86e30cda 0x1f9c3f4880b0ffe 0x1f6c3f585ec9813 0x13c45cd87c30ce2) (w 0xdf42c78c068f87 0x19c43bc830c9737 0x302441785eb0f0a 0xdf42c78c050ef3))) (q (q (w 0x302e25085c8980f 0x30242f54c0d8aae 0x303e1b08bc69813 0x1f9a608c60d1245) (w 0x1a9c5394bd797ae 0x1fa63ff87e894e7 0x304e2c985490b85 0x5b260ac08b153d)) (q (w 0x17542724c17817a 0x306e1e985fe9833 0x307649f858f12d1 0x307e0b2802f02c1) (w 0x1e4a610c1210605 0x1034333879397fe 0xe825ffc071092e 0x2a9c4bb4c238542)))))) (q (q (q (q (q (w 0xbc0188302954f 0x309e31485de984b 0x89e1548057044d 0x24da614c63d1251) (w 0x293a615c929096a 0x2a9c6024a4f8546 0x2f544434aa78b1e 0x17ea616c0ef0242)) (q (w 0xb7c5274c2f809e 0x30c61d182fd0606 0x29ca619c12909c9 0x1a1c17d4c358c7a) (w 0x30e624b840c986f 0x30ca61dc68705fd 0xa9c3734c3d897e 0x310622685c8987f))) (q (q (w 0x5b237ec6fd0005 0x6dc0c5818f0142 0x310e2cc84f882db 0x1032622c2810bbd) (w 0xdc41ce4c4780e2 0x18f46034c49867e 0x1f0e1ed87c2980f 0xbfa625c3f3083d)) (q (w 0x16644e24b2b9656 0x1c0028142989b 0x314631e8660989f 0x205e40b8a350cc1) (w 0x20c251ac0370341 0xb0c4244c538586 0x315e161883e98ab 0x31660268053019d)))) (q (q (q (w 0x20f262dc4b517a1 0x3409f4c5d8586 0x202c3f3413f8282 0x1f9e2a984e28283) (w 0x9a2405c5710b85 0x2f5262fc36506ae 0x9841b74c618216 0x12d45c5436f84ae)) (q (w 0x26464c8840a9717 0x59c631c03309c9 0x2f3a632c67b024e 0x1e1439d4c6780e2) (w 0x31a628f880a8e77 0x1b72635c5d10d9d 0xdc43744c6d8d4e 0x31be33686a5060e))) (q (q (w 0x177a638c62b15d9 0x31d63678c738cfe 0x30c434186210da1 0x30c61b0839d05fa) (w 0x1bae37586770dd9 0x25ca376c2e10285 0x14c1554c778b1e 0x89e0f3822680a7)) (q (w 0xb8a114c1e70451 0x189c35e42ab83d2 0x1956311865485c7 0x195a201c3af0805) (w 0xebc1ff46578c46 0xff61d783fc87ff 0xf42265c3b10995 0x79c11543d1875a))))) (q (q (q (q (w 0x10061d784008457 0x18e232cc6230cb1 0x79410546398c42 0x1af60f389d88417) (w 0x3a24ecc6910d35 0x1a4435040e98672 0x293e0f28a4e8673 0x262a5fcc62317f1)) (q (w 0x1864317498b8242 0x8760ef821c8c5f 0xeea1dec3a50779 0xe9c1f343bb874a) (w 0x192e30d864a87cf 0x7d22e6c61d0b99 0x7740fb41f583ba 0x7ce0ee81f283ef))) (q (q (w 0x2e5a540c3111501 0xda45e64b978392 0x2eae0858baa86d3 0x2ffa234c58b08d1) (w 0x18646384bcd8586 0x290e0f28a4297ff 0xa4d4c1dd1351 0x1be400146fb8df6)) (q (w 0xae380802a8007 0x37237cc71701b9 0x1c6c06e47018e32 0x37638e80dc8e2f) (w 0x95238cc75304a9 0x1d6412a471b8eaa 0xa7e3af829e84ab 0x1092195c77b0655)))) (q (q (q (w 0x1e74212471d8f36 0x1d563d084248ea7 0x10923acc7a30849 0x1e9c22344258f4a) (w 0x1d7e3d4846e888f 0x11ba3bdc7ad08dd 0x1f1c287446f8f56 0x1e6e3ef85cc8a1f)) (q (w 0x19d22e6c7e10b99 0x204c3584675900e 0x1ac640886b08f3b 0xcaa37cc8250df1) (w 0x20943af432b904a 0xae40c802a8ebf 0x143a380c8190e01 0x206433a450f9032))) (q (q (w 0x1c4e3ff87128ceb 0x11ba223c7ff088d 0x1f6c395446f8ffe 0x1ce63ed87388e57) (w 0x1dea38bc7db0e2d 0x1e1439b477b8fb6 0x1c563c287148e6f 0x1c6206ec78501b9)) (q (w 0x203438e4719901a 0x1c6e407871a8e3b 0x1cfa3a9c80f0ea5 0x20243c4473f9012) (w 0x1e26404878c8f0b 0xa3c6c8090f35 0x1fcc12a40038fe6 0x1d563f9875484ab)))))))) (q (q (q (q (q (q (q (w 0x1d6237dc7cf0df5 0x1e0c39847598f9e 0x1e063c187808e63 0x5a388c7830e21) (w 0xec400b442f885e 0xeb61d680168763 0x5a3c1c905002d 0xecc00b43af875e)) (q (w 0x10a621480168767 0x5a21ac435002d 0x23c400b479b9182 0x1e8e47a80168f43) (w 0x5a3d2c90d002d 0x23e400b47a79222 0x1eae48080168f53 0x5a3d6c857002d))) (q (q (w 0x236400b47c791fa 0x1f6e41d80168f9f 0x10e200bc877002d 0x225c21c4015802a) (w 0x2e00584388fbf 0x1f7a008c0110871 0x7a40744439915e 0x1e0e456878281d3)) (q (w 0x17321d9c1eb0765 0x78c3c645cd83c6 0x1e6e447879a8f1b 0x1e8a3d0c89b0f41) (w 0x22dc3d247a3913e 0x1e9e45d87a68f4b 0x1eaa3d4c8a30f51 0x21443d647ab9156)))) (q (q (q (w 0x1f1e45387c68f5b 0x1f6a3e7c8930f9d 0x21bc00b47db906a 0x1f7e1d28bfe802f) (w 0xec23f0c30f1485 0x138c27484c3078a 0xb5c3b647f38aa6 0xbac0f887ff85b2)) (q (w 0x54484480785e2 0x20264ad800b0022 0x20bc406c7b7060d 0xb541be8c05101f) (w 0x16542cd80109023 0x20661be89be9027 0x20960ff82e105fd 0x20d646d83db11c5))) (q (q (w 0x13cc25e83dd0de9 0x161c3ac483b89de 0x18f447148578b1a 0x225e26183ac90ef) (w 0x22be16c816b0df1 0x2fc0d68c170361 0x2e8c4df48c18362 0x26dc4bb48d985aa)) (q (w 0x23d61c183a091e3 0x23e615182af019d 0x23f625c84b71575 0x136a480c4930819) (w 0x24360a989059686 0x291a488cabd0819 0x290e36b86d30502 0x1db237bcb190ded))))) (q (q (q (q (w 0x1ba23b6c211042e 0xb241344a478d66 0x8542f54abb859a 0x29b62ba8a6c957b) (w 0x2c6624584910849 0x54a5d1c68109f9 0x15dc2d94bff81fa 0x31c601e8134982f)) (q (w 0x31e631d85710dc9 0x202263dc37d1369 0x1cb44014c7d8946 0x21c03d890898ff) (w 0x256c55d88469903 0x1fbc3174c839166 0x27ac2d9462f8eb2 0x1fbe290857514da))) (q (q (w 0x291a536c2dd060d 0x148460b4c858d2a 0x321e07a814c982f 0x27ec4e3897d09a9) (w 0x32262d987d30fa2 0x11fc645c59d1011 0x323634a8b5f190a 0x265426a8673060d)) (q (w 0x534392872313f6 0xe0018720991f 0x1b82390c2150bd9 0x138a648c37d0b06) (w 0x32562b08c93825e 0x323464bc4570da5 0x2632646c6b31432 0x152c4044c9987d2)))) (q (q (q (w 0x1acc50c86d308ae 0x32762ae8a169937 0xc2264fc13109c5 0x443d34ca18426) (w 0x17a2651c9630016 0x2b40674ca58c7a 0x32a624885b8994f 0x5421bbc3770dbd)) (q (w 0x186c32f4cab80c2 0x1cc0a84cad8c32 0x32c60bf819e995f 0x1f443db89c71369) (w 0x14bc2dc49b58fba 0xd3e3be834e9967 0x1b1430f83290e32 0x1aac364477d8d96))) (q (q (w 0x1b7265bc345196b 0x102a65cc293052a 0xdd41824cbb87a6 0x1a5c1f784f6997b) (w 0x32f616d8cbc997f 0xc2a660c6710bd9 0x442661c2930522 0x4140a940038006)) (q (w 0x11ac2f4411180ce 0xd845a44cc588ce 0x331e03982389693 0xd8418086830da5) (w 0x187c30d86da9993 0x33361f785f49997 0x324a667c4bf09cd 0x121c2054c93897e)))))) (q (q (q (q (q (w 0x334e01f83ac99a3 0xc2266ac4bf1419 0x4c43d24cd7845e 0x1ca43a6823a99b3) (w 0x54c5a6823c99b7 0x12fc09784e699bb 0x334e0f28cd299bf 0x15aa670c6af0db9)) (q (w 0xeba671c4e508a2 0x1c9c0a84ce5802a 0x2c00887a899cf 0x1032674c93b002a) (w 0xcfc57a4aad955a 0x33ae08e8a9095eb 0x134a557caaf0b71 0x153c4044ced896e))) (q (q (w 0x1e542064cef8ac6 0x85411c4cf18e52 0x32fe25f8cbe99e7 0x33d60a889971689) (w 0x267a67bc3710735 0x33e65a2899f956a 0x32ac64381110de9 0x321e3db87ec8223)) (q (w 0x33ee2bf85750eb1 0x33f62bf85750f3d 0x328e4b180151945 0x33fe3bb872b0291) (w 0x340611d8b4d02a1 0x12a2681c64b0cc1 0x1b944b14d0588e2 0x79417d4d078c4e)))) (q (q (q (w 0x188c6834d0983d2 0x342e34182fe9a0f 0x16da686c3d30a01 0x34460a98d0f8e4e) (w 0x5a556caad0b5d 0x3422689c12f0262 0x339268ac86f06be 0x16e2672c3e907e2)) (q (w 0x4741d74d179632 0x346e59185b49a33 0x12fc4e84d1d8cce 0x344e08e8d1293a3) (w 0xebc0f48aef0871 0xab44114d1f8766 0x105a690c5fb0bea 0x1392691c41f0066))) (q (q (w 0x27f426a4d25823a 0xac432b4d278b66 0x34ae6428ab31a53 0x106264bcc971431) (w 0x131c1d84d2d8946 0x16cc4f586da9a5f 0x34ce35386da9a63 0x8e269ac0af0341)) (q (w 0xf4c27b4d378ede 0x331666285b69a73 0x1bec69dc21b0611 0x11842f44d3d8eb6) (w 0x16da230ccc508ca 0x167427b44658b02 0x17d42f985f6998b 0xffa69fc68d0be7))))) (q (q (q (q (w 0x17c62f88d4188f6 0x16ba6a1c0e502fd 0x10ac2b44d458926 0x24446145698ade) (w 0x71c24a85b68adf 0x352624d85c69a8f 0x275631e86a713a9 0x2e8631e86a71741)) (q (w 0xd422c81970171 0x9fe06880d704fe 0x59a6a5cc4f026d 0x2f926a6c08b024a) (w 0x13a25f2c97b06ba 0x3404d4d4f8aa6 0x307c0b08165026e 0x354e3fe86649aa3))) (q (q (w 0x165c6aac04f07fd 0x30ba6abc4fb09fa 0xcc3cd4c2f809a 0x7b438582ee9ab3) (w 0x35764d185b49ab7 0x13ba6afc66b09dd 0x209a6b0c5b31402 0x358e4b986a71592)) (q (w 0x2c026b2c5370696 0x27ec630834b0cd6 0x359e29785b30fa6 0x199a6b4c7111631) (w 0x1fc1d84d6b8932 0x35be30686a09adb 0xffa6b8c3b5184d 0x17a26b9c4fb08f2)))) (q (q (q (w 0x1b826bac63f07ae 0x2c8c2dc4d778c7a 0x12c0b34d798cca 0x19ac6b04d7b82c2) (w 0x1b2a6bfcb011afb 0xd9c4384af795ee 0x360e33c85dc9b03 0x2e2a6c2c68f0d39)) (q (w 0x175c2734d878216 0xbf434186890daa 0x18042e785d89b13 0x363625f84fc9b17) (w 0x13ca6c7c3c309d1 0x15844ef4d9187b6 0xadc3304d9386ce 0xdb61b685b29b2b))) (q (q (w 0x1a3c30085cf0be5 0x365e41d879e8be7 0x190c1ea84690ebd 0x17a2234c9c7131e) (w 0x27d42f64d9993ea 0x28be517865e93eb 0x13826cdc63d17a6 0x29c0154d9d897e)) (q (w 0x29e3468a468057 0x30e256fc35d15bd 0x29ac5de4d9f80de 0xa9c3754bbd931e) (w 0x368e3c7840a9b43 0x6b26d2c5530dad 0x12ec6b04185830a 0x36a629185731b4f))))))) (q (q (q (q (q (q (w 0x18ac57f89a30d95 0x142c26a4dab8a66 0x173c345450b8a0a 0x36be16a82ea9b5b) (w 0x138a6d8c13d09f5 0x5326d9c4e1007a 0x51409e4905920a 0x36de0ec85c29b6b)) (q (w 0x334a6dcc1c30b71 0x334e18182fd05c2 0x92a6ddc0ff0299 0x14c426d4dbd8c1e) (w 0x183434d4dbf8202 0x370e31d85f29b83 0x37161d483a709e1 0x2c3252aca5505d5))) (q (q (w 0x6e46b04dc7837e 0xf142744dc98afa 0xfac2fa4dcb825a 0xcc26e6c6930c9a) (w 0x166c37540b18162 0x37460e581609b9f 0x82a6e9c69709f9 0xd9c36b4dd5850e)) (q (w 0x283634b8a0c9baf 0x37661d583a70e41 0xc0a6edc3670da5 0x1b426eec1ff061e) (w 0xc1a6efc6b306ca 0x18cc6ef4de186e2 0x203640687c49bbf 0x1a8a6f1c49f0b8d)))) (q (q (q (w 0x379e18d8de58c1e 0x37a627d847909f9 0x6826f5c69109f5 0x18c436b4ded8366) (w 0x37c618982fc9bdf 0x26fa6f9c31d1471 0x183c45f4df58f6e 0x37e63038af89bef)) (q (w 0x13926fdc9fb1b7d 0x138a6fec4e308a2 0xfd44c64ce399c6 0x38062cf8dea9bff) (w 0xcee19d83350dd1 0x16ca6e8c31d1ba1 0xc743514e03837a 0x381e18e8a6e9c0b))) (q (q (w 0x19d2704c3710741 0x36646e24e0b85aa 0x1a3c47b88ff0c7a 0xeac1d3869f1472) (w 0x38363008af89b8b 0x2062707c6010d35 0x74c2e24e118f6e 0x38562a884e89c27)) (q (w 0x23fa70bc68d0d35 0xc4c51c4e198c02 0x13dc02c84fa9c37 0x387e5c8817e9c3b) (w 0x1a7a1fbc3f709f1 0xc4c46b4e21863a 0x1a4425f8e1c9c47 0x389e39c87769c4b))))) (q (q (q (q (w 0x17d4112847f0cb1 0xfec5ec4e298bf6 0x11cc26280109c57 0x107c52684fd09f2) (w 0x38b602680570d22 0x170a717c05709f9 0x1edc1844e3183a6 0x1a6a71ac7ed1c67)) (q (w 0x26f46a7867b0ba2 0x1bc0a849bd8fce 0x1b9469486e89c6f 0x303a71cc68d1a53) (w 0x8545a94e3b8626 0x1f043ca8b1a96a7 0x1f418c824c9637 0x38fe25f8c9c9c7b))) (q (q (w 0x292a586c1c71619 0xbaa720c4bf0246 0xfcc20e4e438696 0x19dc3408e1c9c8b) (w 0x6b471383069c8f 0x310662086d6835b 0x1062713c2d51c85 0x39262508e438782)) (q (w 0x392e0e9835f0339 0x3b2726c1291b1d 0x4e408a82e1098e 0x13fc534801081db) (w 0x393e26184e294d3 0x29a21fbc13b07ed 0x1fc09d83f11c92 0x3926146863894d3)))) (q (q (q (w 0x1772728c4c31521 0x11d43754e538b9e 0xf0c20b4e5588e6 0x396634086ce9caf) (w 0x396e224844d09c2 0x171a72ec08b0831 0x183c34d4e5f83b2 0x2be657c89069cc3)) (q (w 0x23fc1d583a70bd1 0x8541844e6395f2 0x1edc18d88bf1ccb 0x1a8c16a8e630fda) (w 0x2be447f863d120e 0x2be648386a31c46 0x1a6c57c868d121d 0x38d46ec4af9920e))) (q (q (w 0xc4c46b82d5042a 0x243c6fb890714de 0x241a6ecc90715f2 0x2bca6fbcaf90c1e) (w 0x1edc6fb88bf042a 0x376431e85e90fda 0x241c71183ab074e 0x38644838dd91b8a)) (q (w 0x18e2579c90715f2 0x131470e4af98516 0x37661ca86d29b8b 0x34825d5c6a71755) (w 0x28326fbcbd91c5a 0x1a446fb4a0d898e 0x37de2e7860707de 0x33e2370c9ed0dc1)))))) (q (q (q (q (q (w 0x48c5204e19842a 0x38b65a1814e9c47 0x16da731c3130d39 0x12fc5484e678ae2) (w 0x39ae23984189cd3 0x39b609d84f900fe 0x13da737c57d0b65 0x4846ee4e7187fe)) (q (w 0x4a45204e7386be 0x39de1e18d9c9ceb 0x176273cc4c509f5 0x375634285dd1baa) (w 0x59273dc1171ca1 0x154c2704e7d80fe 0x3a0609482fe9cff 0x592741c42b0b45))) (q (q (w 0x16643724e85812a 0xeac1d38ca49d0f 0x3a26142820a994b 0x1062745c36b0601) (w 0x41c0a64e8d810e 0x3a464dc83089d1f 0x4400580150f45 0xfec6974e93925a)) (q (w 0x34be34b84f909f6 0x3a560ff82df05f5 0x3352511c2c71445 0xdec51b4cd58d2e) (w 0xfc1054e9786ea 0x3a6e3538d309d33 0x3a7607d810d0df9 0x1eb274fc52f0f61)))) (q (q (q (w 0x21940058011002a 0x126c25080109d43 0x26544dc83069d47 0xcb41344ea5931e) (w 0x3a9e36986cf0516 0x38607082f50555 0x91217ac1b51b75 0xbaa754c03b005e)) (q (w 0x131466247ff8ffe 0xd2c5464cc58d2a 0x6fc2db4a8d8d4e 0x154450b4eab892a) (w 0x1cfc65081f4942f 0x3ab63ad87570df6 0x195a757c2770d95 0xba2758c2b30906))) (q (q (w 0x268452883491d5e 0x3ace2bd84c89d5f 0x26fc3bb8ae712ed 0x3ade584840c9d6b) (w 0x260a75cc60d1131 0x34c275dc07307b6 0x1a9c31e8ebd8b06 0x2abe2498aae9d7f)) (q (w 0x64606b819101a5 0x78c0ef83db0bd9 0x3b0e31e85ea9d83 0x3b1674085d51865) (w 0x331e0ee81df198d 0x13ba763c1bd0299 0x1b40a94a139426 0x78c0ef8ec29d93))))) (q (q (q (q (w 0x3b2e34482fe9d87 0x25da583cb0709dd 0x1a145504ecd8afa 0x3b460948ddc9d9f) (w 0xce2666c5cf1999 0x2b143324ed38c1e 0x3b5618b8a38958b 0x1b7276bc5710dd5)) (q (w 0x114c1e84ed9956a 0x3b7656787469db7 0x2c4276fca6b0bd5 0xc4c34f4b1181de) (w 0x226471a8ec09dc3 0x77c300860d1152 0x22843518ee383c2 0x7641d04ee59c36))) (q (q (w 0x78425a86749dcf 0xc4c7724ee983c6 0x7840ef83089dcb 0x1a9c2bd8bd29dd7) (w 0x1b6c6e188a89ddb 0x1edc3f4882f1d82 0x1a8a760c57b0eea 0x15ec36d4eef8626)) (q (w 0x14bc4e14ef18d4e 0x3bd62978d449de7 0x3a52675c4c319d5 0x54a74ac30f06a6) (w 0x3b944584ef78382 0xbbc1a5886c9dcb 0x7740f080ef0246 0x226277ccee51122)))) (q (q (q (w 0x22745288ef91522 0xc2476088a49df7 0x29bc27188b90aaa 0x22c4760c1e103be) (w 0x3bf418e88b09dfb 0x3bec174834b10da 0x294444e81dd1df2 0x3b9444886750966)) (q (w 0x139a77cc1e103c6 0xc6c7604efb8786 0x2a4444c8cc7111a 0xc243ba874d1162) (w 0x3fc43681e103be 0x3be442782ed01de 0x7740f086750966 0x2274772889103c6))) (q (q (w 0x6f473741e394a2 0x22e2760c7d91cdf 0x331a77cc6a714de 0x18343ba88990e9a) (w 0x3be418e884f0612 0x7840ef860f111a 0x22c435388b91c2e 0x1dc477541e383c6)) (q (w 0x3b0c45441e383c6 0x1a9c70388b89d87 0x3bf6307869c9df3 0x1dc47748ef91161) (w 0x3812774c1e31dd6 0x27dc7754ef98c1e 0x3b9444881dd1452 0x3ba442781e31dff))))))))) (q (q (q (q (q (q (q (q (w 0x32a62968ca883c7 0x180445483db16a1 0x22c425a81e103be 0x22c435188b11d72) (w 0x22c477f884f063a 0x3ba62ad86d29153 0x3fc369856110d9 0x19dc17482ed067e)) (q (w 0x3b9444881dd03c2 0x78c45a88a9113a 0x3bac3b88a510d36 0x78e351831d109e) (w 0x1d22454c68109cd 0x3b8c0f148b59416 0x11cc2e441e39162 0x3bae21e85429dc7))) (q (q (w 0x2d6e7728b5b1121 0x124c0398eb7198d 0xed42aa88a51d72 0x3fc27284e310da) (w 0x12fc772889101de 0x276417681e31142 0x78c45081dd03c2 0x27620f0cee51122)) (q (w 0xfbc761486d8c1a 0xf0c70b841d1172 0x331c02f88990c1a 0x22840ee81df0472) (w 0x1d343b18a6b03c6 0xce20eec1e10ed2 0x22340f188a10636 0x774446860f03ba)))) (q (q (q (w 0x78c6f988a083bb 0x7760ee884f03bf 0x39820f0c52f0ded 0x78c45088918d22) (w 0x78c4ec88a09133 0x213c6638eb8914b 0x1d340f188a11be6 0x229444c888d0ed2)) (q (w 0x77c5ad884e83c7 0x7760f181dd113a 0x77e18c808902cd 0x8e20f1c1391419) (w 0x155c620484f80be 0x22660938ce2911b 0x227615b833f0745 0x22c2450cacf0ec5))) (q (q (w 0xeac3c641dd83ba 0xeae1d585cc8f1b 0x37aa2e6c45b1c91 0x1a3473148a5897e) (w 0x22e625f8e009163 0x1ba2506c44b1cb5 0x3dc4574b5b8d1a 0x31063598c96915f)) (q (w 0x18ba64bc3131861 0x1a54695462f8c32 0x11a62c58468998f 0x12be2588427095d) (w 0x12c62fc86790bf9 0x211a234c48908d1 0x24222fcc8d10126 0x10922fec8d10102))))) (q (q (q (q (w 0x2162695c5210a5a 0x134a55ccbe91572 0x18411c4ad595aa 0x7743784deb842e) (w 0x1ad42a78a448de3 0x380622986d6948b 0x1a7c33d867d1d89 0x263c7484e49862e)) (q (w 0x4744124e5b932a 0xf6c575814e904b 0x25da75bc07315d7 0x91a75cc14d135e) (w 0x28445ea4ec38c1e 0x284633686730d92 0x3b1619283270609 0xa4c58ecb1d0bd5))) (q (q (w 0xf6c2f44ee5852a 0x3400281369dff 0x3c0e1ed84f09e03 0x140268cc1311a31) (w 0x134a782c695098a 0x1bf437884250a4e 0xb741844f0783ba 0x14e422184d29e13)) (q (w 0x43a221c9a113f6 0x43e0ee86f30e3e 0x58238fc26d03ed 0x59a785c139022a) (w 0x17340204f0d83b2 0xd841e785df1e1f 0x2240fe83031876 0x139a0fec3110252)))) (q (q (q (w 0x10a421a83ad0ad6 0x2dae2c18b6a9e23 0x1322789c537110d 0x91278ac58f06fa) (w 0x1f45118269043e 0xb846718f11086e 0x7fc17f81e90d12 0xd741b0835306be)) (q (w 0x7f418881291da2 0x6e40df883283fb 0x17fc3118bdc9067 0x3b8c2e14bdd8d26) (w 0x16bc50089769da3 0xa6c3324a018a5e 0x166c2e242918522 0x9c43174ee38936))) (q (q (w 0x2f4a788c65f0cca 0x16c27c49ed93da 0x13c27c4f1780ae 0xfbc5f14f198096) (w 0xf147464f1b8d2e 0x1ab42c286da9d1b 0x3c762c384ee8d5b 0x7742c2858b146d)) (q (w 0x129424f800a9e3f 0x3c8e34284e69e43 0x3c962db843d0b65 0x118a0b6c1dd02d9) (w 0x774403446383ba 0x1db60ee876c900f 0x23f2379c1dd0de5 0x77437e48fd83ba)))))) (q (q (q (q (q (w 0x1bd60ee86f48dfb 0x1d6a37dc1dd0df5 0x774460475b83ba 0x1d760ee875c9183) (w 0x1c623abc1dd0ead 0x77438d471983ba 0x9560ee82548e37 0x1df241dc1dd1075)) (q (w 0x77451b477d83ba 0x4460ee8110946f 0x34f2001c1dd0005 0x7746cb4d3d83ba) (w 0x3a5e0ee8e969b2f 0x3a723ffc1dd0ffd 0x7747564e9d83ba 0x3ab628885a083bb))) (q (q (w 0x2422793c487146d 0x872794c113023e 0x1f2a3a2c6fb0e8a 0x1f2e77587558eaa) (w 0x1d6a666c6031999 0xf7c2f64eeb8df6 0x3cb630285f69e57 0x2df2797c08f0489)) (q (w 0x3a742124f318cf6 0x1bce379870e9e67 0x1c3e0fa86fb0e81 0x29d279ac68d1565) (w 0x124c3324f378926 0x1a3434789569e73 0x3cf60808eb89e77 0x5400580110f8d)))) (q (q (q (w 0x1bf42124f3f928e 0x2fce5f78bf29e83 0x291c288847f1d41 0x28644f3845716be) (w 0x19c42f54f4386c2 0x1edc7a2ca6b0612 0x3d0c34688669e8f 0x3d0c6ef897a9e87)) (q (w 0x26fa7a1c85110ca 0x3b6456e4f4986e2 0x192610c864906f6 0x21ea700c4511c01) (w 0x172276cc10701fe 0x19b458b4f4b83b2 0xa2c0d04f4d975e 0x79c1104f4f851a))) (q (q (w 0x1c743e485408443 0xbac012870e9ea3 0x2ac067470f85d2 0x35327a9c0831576) (w 0x15cc3cf4f558622 0x42c5bb4f578af2 0x2dde4d08a510a7a 0x3d027acc28d016d)) (q (w 0xf40b34f5b876e 0x10627aec3d10066 0x3d7e1e284e9005e 0x1b7411a8ac31051) (w 0x2b0e353863d042a 0x1ee260dc20d1835 0x6627b0c3711bea 0x189c3684f63816a))))) (q (q (q (q (w 0x16c2fa4f658c42 0x18943118f678bee 0x1e7c3c483e69ed3 0x10cc2d08d0687cf) (w 0x37c0b34789886e 0x1dbc11d4f6b82ca 0x29bc1c24f6d95ba 0xe344ad826704c6)) (q (w 0x3dbe10a8adc870b 0xc2a7b8c1bb02a5 0x1a9c4d54f73842a 0x18841e185d89eeb) (w 0x8545a04f778c4a 0x247430685da9ef3 0x188411a8bb703da 0x26547b94f7b8c4a))) (q (q (w 0x3dfe0dd81509efb 0x29ca7c0c107029d 0x1a446b74f838b06 0x389425f8e709f0b) (w 0x160c36d4f878d22 0x3dda7c4c63d0d4e 0x18b451b4f778c1a 0xb5476e8f7a9f17)) (q (w 0xc4c75088e7042a 0x10b451c8df31ef7 0x3dea7c6c4370866 0x10dc219842d063a) (w 0x24741ed84629ef7 0x3e3449d8f7b1772 0x233c4818617056e 0x19c477f461792b6)))) (q (q (q (w 0x1c2c53582eb1207 0x13543dc87af1ef7 0x24b448e84b50216 0x3d9419f85531772) (w 0x189c31086cf0a3e 0x124c57088009f1b 0x3ddc48e4f8f9e72 0x3cfc2b3857b1f1e)) (q (w 0x147c21b8433085a 0x1884367863d1f1a 0x33a27bbc8850c4e 0xe4c4738f771472) (w 0x257c7b2836706c2 0x10cc21682b70c2e 0x1b9a30bc95b086e 0x256c30b89630d1a))) (q (q (w 0xe161c286230c4e 0xbd230bc1271e19 0xc6c4ad4f778e56 0x37944ad4f8f870a) (w 0x1a8a1c2c3851f1e 0x2a74174423f847e 0x18044a84a9d847a 0x3da411f4f8f870a)) (q (w 0x18943118f8f0bee 0x8fe1c289510d1e 0x3c521c2c6930dcd 0x2d127b4c98f138e) (w 0x1b411d4f8f8f6e 0x3e4e01e83d09f23 0x176211fc23f12b5 0x188412e85db1d32))))))) (q (q (q (q (q (q (w 0x1a4c5af4f958c4a 0x208e02b88229f2f 0xeba601c0571805 0x7240af811f0226) (w 0x3e6e2aa85c49f33 0x36ca7cec4bf1cfd 0x3a1a7cfc553097e 0x3a1e31186270d2a)) (q (w 0x12a203ac6f300e9 0x1bce219842d0826 0x1b127d0c73f0ead 0xc127d1c6a90a4e) (w 0x19f417d4cc19982 0x13f46aa815e9f4b 0x38be02d8e2e9aab 0x28da7d3c75d0fe9))) (q (q (w 0xc6c7ca4fa98c82 0x18047cac6a30626 0x15ec2498ae09f57 0x3e342f789470fd6) (w 0x247410a863d07b6 0x3e54307860d119e 0x189c31086cf0a3e 0x1a3434889631276)) (q (w 0x239c7d589510d3e 0x3d941b38361110a 0x3e361b88f7495c3 0x301a7d5c1bd1681) (w 0x258c49d8fad842a 0x257c34f868d0d22 0x254430788cf15c2 0x3bfa570cf950c02)))) (q (q (q (w 0x1efc0a0896b0cde 0x3ebe2bd8ef11052 0x3ec62c181bd13d9 0x3ece249857b0b5d) (w 0xc127dac12302c1 0x7b411e4fb785a6 0x3eee4dc880e9f73 0x2aa45e94fbd936e)) (q (w 0x3efe24786669553 0x20a433781411dfd 0xf6c31e8bd31552 0x3f0603b81649dff) (w 0x1bcc06b840f0139 0x139406384fd016a 0x340738ce30332 0x3a415580e1000e))) (q (q (w 0x25bc49684bf0d16 0x9744a38789037a 0x10cc216826704c6 0x15c411f8625086e) (w 0x239c1c7831b1a0e 0x257c18e88650626 0x258c37383871eca 0x189c7ca8ae10d32)) (q (w 0x1c1c48e40b58c46 0x24ec300860d12a2 0xc6c46780b51d0e 0x1a644b18d070ae2) (w 0x2bfa05acf9515c2 0x70c07f80e19616 0x1b3c1b3851f110a 0x239c31086271eca))))) (q (q (q (q (w 0xc6c46780730626 0x183448e886515c2 0x2ad47ba40e79f2a 0x257a12ecf6f047f) (w 0x85405a80e719f2 0x233c7ca860112a2 0x3992073cae10636 0x24b44c38763132a)) (q (w 0x3d94367833f0aa6 0xc6c46786210c4e 0x2b8418988e705aa 0x99e08386f684c7) (w 0x98c4af837d04b9 0x18044a880e7128e 0xc4c18d88e7119e 0x219405a8f9515c2))) (q (q (w 0x39e02a83fe816b 0x2d6570831d0169 0xbaa12ec0f31a79 0x15ec2794263867e) (w 0x103e0798f408557 0x10b62bf86470db5 0x53a219c52719d9 0x11042dc443781ea)) (q (w 0x1e7a310c48d081a 0xb9419041118222 0x1896039840c8c47 0x189e3ab82130de9) (w 0x3a42323c6971999 0x148c58c46f3842a 0x1bd23c4c5b30b6e 0xd0c363486580ce)))) (q (q (q (w 0x233e51b88858d56 0x197a473c6a717a5 0x1d0a48ec66504e2 0x256a10ec21d0e36) (w 0x12d422140b5816a 0x1d0e01984e88e37 0x2dea496c55b1bad 0x19a42f5493b825a)) (q (w 0x254631e8bd3128f 0x17aa4adc29d0cc9 0x10624afc297053a 0x72c7da4963890a) (w 0x333628f85b895c3 0x53a676c10d0de9 0x1acc53c4d0780c2 0x3a1e036823c94f3))) (q (q (w 0x8ea7b2c20d0bf5 0x2bb238fc2390e3e 0x53c233801f080e 0x11044bb850b09e2) (w 0x142e25a84d509ae 0x9561a882550efd 0x1dfe0e9855b0b85 0x3d027cac2db0eb5)) (q (w 0xe8a7dac3b907aa 0x84451b4fc386c2 0x3d0c4354fc587c2 0x376a7a1c85510d2) (w 0x18744024fc78d66 0xae43ab4fc98c3e 0xc440ec8fc28573 0xdde35783769f97)))))) (q (q (q (q (q (w 0x26a616a81ef1351 0x1abe35783250dbd 0x3f3616082bb0ead 0x3f3e29c85270f3d) (w 0x1bc215cc2bf0571 0xafe26a84d70882 0x1e7628483290f39 0xc0a7e8c66d0d89)) (q (w 0xf747da4fd38622 0x15f44a54fb5876e 0x3a2601b8e889fab 0xd1c1784fd78bbe) (w 0x8542f74fd983de 0x3f761498adc9fb7 0x17627efc16b0e2d 0xd9c4394fe18cfe))) (q (q (w 0x7645f2839c9fc7 0x82a7f2c0b50622 0x2d44bd4fe78c66 0x9a605a826892f7) (w 0xd6a3f0c0b50fc1 0x2d4560435b816a 0x2c8605a8b209583 0x2f225f7c0b517dd)) (q (w 0x2d45274bc9816a 0x317e05a8c5e949f 0x2a5dfc0b5177d 0x2d45e5400b816a) (w 0x290e05a8a429797 0x4255dc0b51575 0x2d400a4011816a 0x204e05a8812802b)))) (q (q (q (w 0x33925f2c0b517c9 0x2d45344ce5816a 0x3a9e05a8ea694d3 0x37da511c0b51445) (w 0x2d47514df7816a 0x3c8605a8f209d47 0x3d4a5f9c0b517e5 0x2d41104f53816a)) (q (w 0x8c465e82b8816b 0x88657986f500ea 0x199a0fbc27703ed 0x8c632f864b0576) (w 0x3f941d082a71641 0x21fa15cc31103b2 0x1f3a65ec1cb03b2 0x1c641a74fe58016))) (q (q (w 0x3fa61b98a36869f 0x1eaa7f5c0150f49 0x3fb600580150022 0x3727f7c67f0dc9) (w 0xd744bd416b82d6 0x3fce1d083a31fe3 0xb2c590897b0739 0x3f927f9cff3058e)) (q (w 0x25ea7f2c0150022 0x3fd61ce83a30596 0x288a223c0a3088d 0xc0c17e87e105be) (w 0x1e6a3f0c3611a12 0xe827fbc00b002a 0xd5c7fcc97b1446 0x277a7fdcff506ca))))) (q (q (q (q (w 0x288a7fec3670ab6 0x1027ffcfc31d2a 0x19b417450018152 0x40163ae83aaa007) (w 0x3faa729c6051ca5 0x23827f5c00b0022 0x1b22803c85f020e 0x42c42a5003a006)) (q (w 0x1baa804cb0f109a 0x74c7f9500b8c76 0xd541b18ff8a01b 0x184420e4ff99fea) (w 0x11e423d86e4a01f 0x11fc2d050118806 0xafa809ca4716be 0x4400b42bf8052))) (q (q (w 0x106a80ac00b002a 0x1aa42875017889a 0x403e04a900e8a1f 0xbb20b5c2d902d5) (w 0x3fda15fc4d7057e 0x14c44454ff78022 0x406e3208664a033 0x3a543088a23049d)) (q (w 0x34247ff501d83fe 0x3d6e1dc8f5a9fff 0x407e07a81050df9 0x1b72576c3a515d9) (w 0x9dc17450218c8a 0x408e13981f484ef 0x59a812c43d0811 0x40443342438486)))) (q (q (q (w 0x2c8c3325027910e 0x40ae13c834ea053 0x2b9c3f4882d12a1 0x1f4c737502d8f82) (w 0x40be29784d513f6 0x238a6c2c6091b09 0x370e5e986db1b86 0x202259dc1fb1675)) (q (w 0x129440450318a92 0x2ef43fb5033893e 0x40de1678846a06b 0x2f524fac9f509e1) (w 0x6f46b04b5596aa 0x40ee43384b52073 0x142a81ecaa712cd 0x27ec395903f95ce))) (q (q (w 0x40f2820c7710eee 0x410e45981d91fe6 0x39cc822cdc9110d 0x12d482189490a5e) (w 0x8b42fe901c9ce7 0xc0c08c89711166 0x368a821c1ff06be 0x40f2823c46907aa)) (q (w 0x31c2806c8b3201a 0x30dc17d85df05c2 0x1b24314833f0606 0x247a638c4cd15fa) (w 0x211c02f806f203a 0x3fcc0d981db16b2 0x207c63886a712ce 0x409c29e8bd514ba)))))))) (q (q (q (q (q (q (q (w 0x22cc25a900d110e 0x40ea638c86703fe 0x31c44a4852f0afa 0x1a0c50a4c719ce6) (w 0x39ce2ad836b05f6 0x22cc74a8a231f95 0xaa4134500d92ca 0x1b4409a86331d52)) (q (w 0xbec1cd868305c2 0xd8474a8a230606 0x22cc2668e73201a 0x3082739c96503fe) (w 0x18cc1344c2186d6 0x221c2988dc8a01b 0x41260ff84b51842 0x351c1228079108d))) (q (q (w 0x9a448f8909043e 0x221c319904312e2 0x147c29887d10daa 0x219c4bb903b131e) (w 0x1a0c74a88b31446 0x7fc1b082fb05c2 0x39cc4a490490afa 0xe624b8cc7112ca)) (q (w 0x114c31c4399839e 0x2b6c1e8428b8516 0x31c63db8de095b7 0x17742ed803d1db5) (w 0x19e433e82ff007b 0x183c0ff86a11a8f 0x39ce4b884cd1bc3 0x15e424583e114a5)))) (q (q (q (w 0x40ee2978b569db7 0x410e2ed83c115f1 0x412632082190bd5 0x39ca7c5c62b1f15) (w 0xe8a4b8c97113f2 0x156400a4e738506 0x15f481c504b8a92 0x25c46f288e8a073)) (q (w 0x135c00e8e2c92e3 0xa6e14d86dc9c5b 0x135a826c4b112a5 0xc3c4b8504f803e) (w 0x33c66788150a0a3 0x23a2829c0631321 0x25c682889710636 0x414632686931565))) (q (q (w 0x2022818c5592061 0x378282ac5950b36 0x7045ab4de1862a 0x41660ff8fa4a0af) (w 0x1edc3f48903060d 0x240e78187c50f82 0x240a82dc3ed0021 0x29c55983710c76)) (q (w 0x18c0a7505d8d1a 0x10842388402a0bf 0x18ec2585061883a 0x419682089bea0c7) (w 0x184410083c70bc1 0x41a62508808a0cf 0x1fea835c9b905d5 0x3c3c83349f193e2))))) (q (q (q (q (w 0x142a787c201078e 0x1dac4c7872b14ba 0x41c4c3850b8ec6 0x41b6593814ca0cf) (w 0xc22115c2a10455 0x2ef46d1506f841a 0x28da6d1c63d07b6 0xddc1bf90718c86)) (q (w 0x20b45c98c770db6 0x2b9c29c85271342 0x163c4bb8b8b0f7a 0x3c3a36dc6a7020e) (w 0x11f420c4c77811a 0x1b6e36d89669e1f 0x41ce29c8527146d 0x1cf40fa80291c59))) (q (q (w 0x2e544b54e2d8e32 0x196c57e4b958926 0x14bc25a86a71de2 0x27ec4e387d30b5e) (w 0x14bc25a84d50f5e 0x25ac3348d988cb7 0x15ec6ccceff07b6 0x15ec32d50758c7a)) (q (w 0x41de24c85b88cb7 0x12d48175079838e 0x361c443507b820e 0xe2458286e89b0f) (w 0x30e442343898596 0x834122805f011e 0xe241d08371061a 0x15c42c386931f6a)))) (q (q (q (w 0x27840b58b8b12a6 0x1e5417781ed139a 0x1ed43db870b131e 0x318429e87b90f5e) (w 0x221c1b7833f0216 0x2a9c4b38ff91fea 0xb9425a81d905aa 0x8b450788b3120e)) (q (w 0xdbe4b8896510ce 0xe2626a89fd0b5d 0x2524249857d1401 0x352a1b7c96506de) (w 0x2e647b5903d1ff2 0x13344a481d91d0a 0x259445982e509d6 0x247c04a822d141e))) (q (q (w 0xabc1d049fd90ce 0x3fd416780d717de 0x121424c81b3108e 0x37245008d61110e) (w 0x27f4297903d0afa 0x219c1b7891f012a 0x25c411684b5141e 0x211a1b7c9651166)) (q (w 0x6d45ab49fd8376 0xcfc4c34a018a7a 0x74c5aa88869a97 0x241c36d4b558366) (w 0x6ec25288468db7 0x15c42ca8eb91012 0x3a162e485c31da2 0x2d5c3dc81a51be9)))))) (q (q (q (q (q (w 0x41c25a84d51716 0x3ed62ca88089beb 0x41c6fa851f1d09 0x12d45aa89650db6) (w 0x25c41b7810712ca 0x1b6c81789488db7 0x25c425a836f020e 0x283c6f2436f92ca)) (q (w 0x2d561b786db845a 0x26fc18482971c59 0x41041a183491452 0x2bcc16a90670a16) (w 0x2d54083822d096a 0x1a3477e4e2d92e2 0x3fd65f78ff49d0b 0xe8a7fcc53d1099))) (q (q (w 0x3fd2817c1cb17de 0xb1c1d04ff58396 0x2e527facff50706 0x33dc4df503d8afa) (w 0x41c8339041067e 0xdc40d9839c99ef 0x26fc7478987067e 0x1ee43db872d0e16)) (q (w 0x142c596507d8636 0x1a746c182d503da 0x41f426b83b50c1e 0x242c1b7831b096a) (w 0x25c45aa81071c5a 0x2d560e58ff486df 0x38b61f283e11e81 0x19927fac3d320c5)))) (q (q (q (w 0x27ec15f50638932 0x1e4c32f42bf94a2 0x41fe4e78966a0fb 0x2022406c80d12ed) (w 0x2022840c5470aae 0x170c2e3854708ea 0x420e4a4891f181a 0x283c0ec8ffb17cd)) (q (w 0x2f9e43388b3045a 0x421610d83e516a1 0x421e4a48c0d123d 0x2a0c1678dc7108d) (w 0x27ec3e88af1110e 0x12d44bb87bd131e 0x422e1638a42a113 0x612846ca8306ce))) (q (q (w 0x38b45dd4185830e 0xa472989530c7a 0xed40c282ef03da 0x2e2c26b84410a52) (w 0x4234443810b02d6 0x25c416a8907096a 0x1c2c39d896706fa 0x1fa43de89fb0f8a)) (q (w 0x25dc573882d0f82 0x22cc43381d91ff6 0x25245f3822d141e 0x156c6c3418586de) (w 0x25245f381850a3e 0x42220c2c36f12e2 0x22cc5aa89670af6 0x14c42be8b8a8a53))))) (q (q (q (q (w 0x283c29488870216 0x25c41168867030a 0x3f84367418586de 0x261a294c6310782) (w 0x38c44a44b55868e 0x1d6a5ddc51f0ae2 0xdcc1bc8a5116aa 0x14ec4ce872510ae)) (q (w 0x2eec44381b505ea 0x95229dc9071bea 0x2d56192899d84e6 0x261c5148297030e) (w 0x1f143db870b0612 0x3ae44bb8b8b101a 0xdbc35f82d50a76 0x61e4b88185020e))) (q (q (w 0x2eee29881c316ad 0x71c1b89037073d 0x15f475c880d0366 0xb545dd888706ce) (w 0x12d40c28107030e 0x17ca0c2c36f12e2 0x1fdc32f418797f2 0x2eee31e8d9886df)) (q (w 0xbaa5f3c7230299 0x2c8c2db4a3f947e 0x12d483a4b238cbe 0x17c0f68dbc97f3) (w 0xc240a78a29041a 0x1f143db872d0e16 0xb5408384b509de 0x1b4c3858d4a9b0f)))) (q (q (q (w 0x2e2c277851f0f8a 0x361a6ccc107096a 0x36f64b886db0b1e 0x27e64fc8a6f1245) (w 0x22ec67b833f2115 0x278482e90670a3e 0x25c408384b513f2 0x361c2b88dbd15e6)) (q (w 0x255a4fcc9710db6 0x37d42c7851f13be 0x2bcc4fc9067067e 0x36144b886db1b0e) (w 0x2ee446146db8636 0x26a60f889a893f3 0x85467bc58f160d 0xb5436d84b513f2))) (q (q (w 0x28fe51f89e093f3 0x28fc1ce810b1b01 0x2ef4481876306e2 0x76434f86770c7a) (w 0xb5425a88531192 0x19dc34f4a3f87b6 0x135419f851f0da6 0xa8c5214d8185d6)) (q (w 0x28fc10a8bb09b0f 0x12d44fc83db17f2 0x250a4fcc2d50db6 0x31a426a4a3f97da) (w 0x1dac4c78a5d09de 0xe725d8c4b50ec6 0x360419f87b918e2 0x12d40ec8bb105d6))))))) (q (q (q (q (q (q (w 0x2fb44304bb185aa 0x3ba25d8ca3f1762 0x1a3c4408bf986ce 0x42c51f869f0cee) (w 0xdf44064a3f9762 0xb5451f857b101b 0x383443049f993f2 0x171251fc9f9063a)) (q (w 0x25425d8c47908e2 0x29748274c69905e 0x8d411c876b0442 0x3dbc1ba89a905da) (w 0x2bcc15f87710e92 0x33da110c21505aa 0x28fc10a84b505aa 0xff215fc9f9141e))) (q (q (w 0x1c461c49f980aa 0x377c4bd9012947f 0x1acc774868d10a2 0x13ac1b389df0a9e) (w 0x25ea638c2e52012 0x36063748cf79bbe 0x11fc0ee828f0cad 0x291c19281ef03e2)) (q (w 0x3c2417682eb0dce 0x1edc3858f491ede 0x85416a86b315e6 0x183470b4dbd90c2) (w 0x383a7f0c8591dd3 0x1f142764e0f8d1a 0x383c4308dbd07b6 0x377c4bd8a470ae2)))) (q (q (q (w 0x3f843468851096a 0x1b6c429886b18e2 0x2ee44914c71857e 0x36f618e8e210d1a) (w 0x2d4a707c07112d9 0x1a3479d88d507b6 0x25aa6decdbd1c42 0x25ae3d7898f0afa)) (q (w 0x13b43e087e91fb5 0x12d46de8c709fc3 0x291a15fc2bf0db6 0x31c635986e708fe) (w 0x236a6dece3b10a9 0x3fee18e8bb9178e 0x3fec1b08bb911b5 0x36f615f8dbd063a))) (q (q (w 0x18f41ed858f1fc1 0x18047fdc8611fc3 0x404e18988530d3a 0x2154809868f1ff5) (w 0x3fee35f8f4310a6 0x2f12809c51f1485 0xda413486b705be 0x3f844714bc59a12)) (q (w 0x2f1c7f0c8bd11da 0x3884347831d096a 0x40dc1b08fe0a06f 0x36f47fd8e210d1e) (w 0x36f615f86db096a 0x1b643468e211e85 0xafe15f86bf1b7a 0x1eca6dec6f51f99))))) (q (q (q (q (w 0x6f475c47b3838e 0x3b260e38ec89fc3 0x53a7fdc10720c9 0x1f14514872d045e) (w 0xb544bb850b160e 0x2f62285c107096a 0x198a81bc3d3041a 0xe947ad504f8c76)) (q (w 0x3f0c1648bc49eb7 0x53a5e2c36103b6 0x246410a8c5d19b6 0x3ae266dc1451572) (w 0x20327e1c58f036a 0x15f47f0480d8b1e 0x201a82ec1071fc3 0x417415f48079fb2))) (q (q (w 0x23b41b08df0a0cb 0x2c3a833c6830d66 0x3f92844c36706c2 0x2c3c4bd854f18e2) (w 0xc0a845c8ed1126 0x422c1898e630ba6 0x1b4c36884570c66 0x419e84480ef20ce)) (q (w 0x3f925e3c313178d 0x25ec5238c710a22 0x224c62089df1bbe 0x3ae25e3cbc711da) (w 0xd8443981c30afa 0xafc8338bc706ce 0x3f825e3d065139e 0x23b41b08df101de)))) (q (q (q (w 0x2f1c33e868d20ba 0x2d3a5e3c9cf057e 0x255c5ec81a507a6 0xc24523820d042a) (w 0xdc428590410ae2 0x273c16a8af31ff6 0x255a285c2bf020e 0x18045f48cdb15d6)) (q (w 0xc4c7318bc51772 0x3cf25a7c94d11da 0x21cc52381b50ae2 0x23844498bf912f6) (w 0x2d3c6ef8e3b0d66 0x273c15f84b520ce 0xc22285c50b178e 0x248a5a7c2d52082))) (q (q (w 0x23b41898bb91d6e 0x2fe44458101169e 0x3cec487894d042a 0x12d428586770d1a) (w 0x142e5e389cf057e 0x135428f8d4b13bd 0x1c944fd8a51096a 0x21c408081b5029a)) (q (w 0x2f1646486b317f2 0x1a345e28ee11179 0x273c5e3850b11aa 0x2d3a15fc2bf0db6) (w 0x38ec472450b820e 0x53c66b8a288db7 0x19d439187630ee2 0xc6c46682d51f92)))))) (q (q (q (q (q (w 0x1a7c083861d0c3e 0x23947108863096a 0x13ba5e2c2bf1dc2 0x12d4705858f0f7a) (w 0x258436d861d0c3e 0xafe15f8bc50d1a 0x53a30fc9a905d9 0xa0c10546db964e)) (q (w 0x115c2888808978b 0x193c62f8a1913be 0x25ec5238f9718e2 0x41fc5e3c8b31bbe) (w 0x259a5fcc2bf12a6 0x84c5834cd7901a 0x2fe43498cd699b7 0x219c18888e905aa))) (q (q (w 0x2f1a5fcc2bf12a6 0xb544064bc78d26 0x254c5e3896719af 0x4846184eb7857e) (w 0x22cc8228f3d8396 0x23a479e88870a62 0x22cc43384b51d6e 0x25da75bc2bf17f2)) (q (w 0x3722501c4951406 0x404c5c54fc9896a 0x30c41ce80ef0546 0x335c47483611f96) (w 0x2f1c4b388b30b1e 0x3adc433894903b2 0x2fe65fc82bf12a6 0x3ade2ec8fe70bb9)))) (q (q (q (w 0x17727f0cbc712cd 0x17ea7f3c3c70412 0x193c7cb501380ae 0x91a7cbccf718be) (w 0x7fc59d8a23016a 0x420a59dc5cf1d2a 0x15f4375894903b2 0x3a564338b070ae2)) (q (w 0x8544e7896719ee 0xc44474904585aa 0x23444598867096a 0x4112832c959030a) (w 0x61446888b3096a 0x19c4604504592b2 0x854406858f06fa 0x18f44ac818511a2))) (q (q (w 0xb442888da0901b 0x7640ea839b0ace 0x115c5e48ddf19ee 0x2f264b38a1913be) (w 0x41144748f3d101a 0x2564266818520ca 0xafc5fc88b310ce 0x29ac4e38950901b)) (q (w 0x1d8c4ca8f0892a3 0xb5484282eb0442 0x234408584b5042a 0x3a52110c959030a) (w 0x25ec25a821505aa 0x614468822112ce 0x25641b2833f17f2 0x23a41b388871166))))) (q (q (q (q (w 0x88615f880d06c2 0x5b60c780a302d9 0x20361ed84b516a5 0x20345a9c18511a1) (w 0xafc4ac822117f2 0xe741b889029813 0x18f483a894903b2 0x8b45e48311096a)) (q (w 0xc444598f3d099a 0x240c4b888d09207 0x8845fc8c0911d2 0x23a2481c2bf10ce) (w 0x240c1b08b53101a 0xafc4ac822117f2 0x188e11686228443 0x3f8229dc57d0a75))) (q (q (w 0x203615f8953139e 0xd9c4438b0f1f85 0x854285490386c2 0x241c4ac822111d2) (w 0x3e3c3e2450b857e 0x409a587c21512ee 0x163c587477f8efe 0x8e402f8418961f)) (q (w 0xed40f683d3093a 0x134c18085ed108e 0xb4c33887e90f66 0x1f0439187470f5e) (w 0x8544bb8e5b160e 0x291453c88091292 0x51425a80ef204e 0x279c50c84570a3e)))) (q (q (q (w 0x29164f3851f1716 0x1dfc5e4c57d1291 0x3d1c3d7477f8ae2 0x5325fcc4d50f72) (w 0x1ddc0da8c098e56 0x18ec37583710616 0x252453c888717f2 0x29142b8877f0afa)) (q (w 0x279c28f8145096a 0x142c5878967042a 0x612285c221057e 0x142c46882bf12b2) (w 0x14ec6cc450b857e 0x142c406453b92b2 0x882285c2bf123e 0x14ea406c2bf1206))) (q (q (w 0x88440689670d66 0x142c15f836111d2 0x2c00887a08a17 0x408c4c3453b802a) (w 0x240e39e880d9452 0x1c1a522cb2705e1 0x2f1c4a98aeb0efe 0x2d4c0398145096a)) (q (w 0x88415f895912ce 0x2b62110c9cf0a16 0x153c36942bf8782 0x1dfe59e82ec8a17) (w 0x3fd253cc07f00b9 0x195c5af4ad9841a 0x2c3e35b900c95d7 0x2d4e31885630d9d)))))))))) (q (q (q (q (q (q (q (w 0x2d7e7b78ab51aed 0x1b5a5e3c3711edd 0x2c3e1ad86d3161e 0x3ada575cc7115d5) (w 0x2b6e00481e515b6 0x1f8a5fcc06512d9 0x11a624484690c86 0x3ea23f1cb091201)) (q (w 0x3ed42e14b098c7e 0x377e0f782e89b33 0x5fa59bc11f166d 0x14642654e958a2e) (w 0x1dc48440eb81d6 0x146622d8f588997 0x1e72782c59d1e09 0xc3c3f0479d8d82))) (q (q (w 0x23f61d488fc8fc3 0x43a78ec4bb1e39 0xe94378410f95e6 0x1d65798074874b) (w 0x4072378c4bd1fbd 0xc3c7f94f3d861e 0x3e3e1878ffe9eb3 0x371a0b5c0f702d5)) (q (w 0x14f45084fa98b06 0x3d4e0048f529423 0x3e2a1f3c3a707cd 0xe9c7164f8b8c32) (w 0x2cee3028b3a9c5b 0x3b92584c61b1611 0x12248234ee58432 0x3f0e1d38fc49f6b)))) (q (q (q (w 0x3c1a460c1b71181 0x15846c44f0791fa 0x36261b5812f0606 0x19ec27085d10d45) (w 0x1a7c33b85530d9e 0x3e3e1b08f8e9f8b 0x2dda7a9c1d51ea5 0xc3c59d4b778696)) (q (w 0x3f86039814e9677 0x3fce1b581211441 0x35da7facdc11185 0x2ee23bcc63d0ef2) (w 0x126c0054fff8626 0x321c2f6500d8942 0x101e203823a990f 0x192a567cacf0e45))) (q (q (w 0x29443bf4fa79f4e 0x40760f882ec8eff 0x1d243a389c70efd 0x36667688d988eff) (w 0x4204811c59b1a91 0x252448f90871b32 0x27d43388b509b33 0xc243b7823493eb)) (q (w 0x2144080886ea08b 0x18043268d3ea08f 0x2ca442c4d3f8b9e 0x419624f85c49653) (w 0x1f0a833c6770d35 0x1fa466047c3842a 0x33063e287c10f6e 0x319a83ac7fd0ee9))))) (q (q (q (q (w 0x251c4d54c678f2a 0x420e1f983ae9357 0xbb2843c9b10299 0x421a844c2d920da) (w 0x25fc0a65087897a 0x3adc01d8d4e92ff 0x173c30183c31542 0x40a42db508b923e)) (q (w 0x46c2618a4aa053 0x423628f8afe9497 0x16dc847c7270299 0x424e0de857d2123) (w 0x15846eb50958926 0x425e7cb89de9baf 0x344603984931a21 0x2a8475b803b1469))) (q (q (w 0x173c2b086030786 0x426601d84e8946b 0x426e1cf82c91485 0x17240dd84a7108d) (w 0x42760d989490aa6 0x2c2a84fc7271cdd 0x1bf458c4b0b80e6 0x428e0dc884ca143)) (q (w 0x4296054812d0341 0x429e2a385571d25 0x42a62e786031541 0xe8a855c47301ad) (w 0x5326c3c39d1b0e 0x3acc4b3509fa13e 0x152c2ae88089d67 0x42be1518268a15b)))) (q (q (q (w 0x39ba858c31b1b09 0x8045b650b38a3e 0xd1c3ad50b58b9e 0x12f43a250b78682) (w 0x396c56c8a12a173 0xdec85c4ad98556 0x263c7528e5b09de 0x271c56c50b995e6)) (q (w 0x1b7a56cc57b131e 0x26fc2c787b7105e 0x426c36983710d4a 0x88449785531166) (w 0xd9c17a88868dbf 0x5340d988470dbe 0x1b7e858814f00de 0x1b7c7b4cf690e45))) (q (q (w 0x42747b4814c8dbf 0x42c449786df123e 0x252236fc2210b4e 0x2b627b4c6df1d8e) (w 0x25247b487230c0a 0xdc44cd46df8dbe 0x42b44a48c710386 0x364c84b88870aa6)) (q (w 0x24bc36f89670d26 0x1b7e11090b11166 0x1b7e36f90b111d1 0x1ddc3958fe12115) (w 0x20644688221125e 0x24bc2a9909712ce 0x187a7b4c8b30442 0x15ec1ba84ef097a)))))) (q (q (q (q (q (w 0xb54184821315e6 0x425c63890ac8c3f 0xdc430f89670d26 0x29444ca898f137e) (w 0x22cc4ac87250e46 0x28d230fc221125e 0x70c48f888706ce 0x187c0a68fe10366)) (q (w 0x24bc4688f691292 0x187e70686df0442 0x187e30f8e0d11d1 0x13ca36fcc0d1d41) (w 0x187c4334a35808e 0x441fe461f9c1a 0xf242fd85f708f6 0x1adc35a84e7016a))) (q (q (w 0x18142e786770d02 0x2d62a9868116fa 0xeb27b4c4c10b49 0xf2421c8011002a) (w 0xea4276508b879e 0xf744c043a7874e 0x18cc05a509d80c6 0x361a05ac92d0da6)) (q (w 0x154c6c750b183a6 0x7760f781dca177 0x2d62b083670169 0x26dc3db882f1d65) (w 0xdf42bd86d9137e 0x13ac05a8eb39292 0x42c205ac221125e 0x158475990b186ce)))) (q (q (q (w 0xc8411088b3125e 0x3fc0778887016a 0x28d485c40b58c3e 0x23a2190c98f1cb6) (w 0x20bc78a40b5816a 0x383405a4a3595ce 0x2bcc16a81dc816b 0x3ace0bb801483bb)) (q (w 0x221a78ac0b512cd 0x3c546c990b981fe 0x3834110892f0c3e 0x343e68781508c3f) (w 0x6f42be80730926 0x109c21585a09e2b 0x42fe2ae8fe4a17b 0x425a860c685057d))) (q (q (w 0x187c47450c39126 0x42fe2a590bea18b 0x152c2ae8d3f1fc9 0x431405a88ed2186) (w 0x2d630f822111ba 0x13ba861c4bb09dd 0x2d443350c5897a 0x83c56e40b59c1a)) (q (w 0x120c02e50c786f6 0x210a864c3f90bfe 0x1c411d50cb8586 0x30406750cd8586) (w 0x112423a80108183 0x434607784e8a19f 0x42dc07b81090df5 0xe8c1548c5e81ef))))) (q (q (q (q (w 0x392435141098742 0x13042704e49862e 0x31c286ac54b21a7 0x85472d50d799ee) (w 0x854567814ca1b3 0x2c9c6d750db85aa 0x53286ec14d164f 0x70c07f87658eca)) (q (w 0x263c83550df85aa 0x41ae392872314a2 0x5324c8c99109e5 0x3ddc3bb506ba0d6) (w 0x70c86d4f77937e 0x1bc48f50db81fe 0xc3c82c50e1908e 0x438e260868aa0b3))) (q (q (w 0x22f2872c7270b61 0x4cc27350e79cc2 0x5400580110762 0x43a6318908b0872) (w 0x3dda875c31f0d3d 0x19cc5694f7786fa 0x1c8c4c789b895a7 0x29165228152a1db)) (q (w 0x2f9a6edc5611bb5 0x2de42054be79cb6 0xc243378c8696f3 0x27d43398c8796a2) (w 0x43be34084e093eb 0x373a4c4c1291311 0xd8482c50f18706 0x43ce10a89f4a0b3)))) (q (q (q (w 0x43d610a83db13e9 0x30621a80770181 0x43c287bc1d91da1 0xfe42ff50f18ca6) (w 0x16fa1fcc651044a 0x37c09946518936 0x43ee25085bea1f3 0x39fa5b0cb611fc1)) (q (w 0x154c4de50fd8d02 0x1ad463590d4937b 0x1b4c2e890fc98d7 0x39fa87ec5531b4a) (w 0x154c84590e91cb2 0x43a621c83b09cb3 0x24ec3408b530022 0x422c72c8e7f1496))) (q (q (w 0x43f4833493b8aa6 0x53a525c5530da6 0x166c8284e5981de 0x22040e18860a0a3) (w 0x14d629a85b8a1ff 0xdf44db8fbb0991 0x3eee0e1814c936f 0x21c27f1c3611fc5)) (q (w 0x2f1c37551018372 0x43be87786d2978f 0x2eee77f866b1775 0x254277fc3c321dd) (w 0x34244495103842a 0x44167a48c709a13 0x26da883c3ed0839 0x124429a49b78b1e))))))) (q (q (q (q (w 0x150e3aa85428a6b 0x25823aac06717fd 0x416c20c4bff9996 0x416e30184209997) (w 0x13a2884c0670475 0x173c30a510b8246 0x177a886c5df0bc2 0xbdc77d510f8d0a)) (q (w 0x149458c42f78d16 0x1ab2888c5b70b66 0xabc62f51138c7a 0x75406b83a30742) (w 0x445618c82cf011e 0xf0c04a86110841 0x79c79787daa22f 0x4c004800f03ca))) (q (q (w 0x102400f83bc9e5f 0x3cc37e51198816 0xf0c20d511b8206 0x1844550511d8c22) (w 0x448605a8860a23f 0x39ec1e190830839 0x42a40f290b5012a 0x29ee1b88a7aa107)) (q (w 0x100c00890c11939 0x445c86a841d08e2 0xec285ac3c3012a 0x163c5dd50c18016) (w 0x44960938dd4a247 0x13ca893c0f3210d 0x6d40a8512987ca 0x3a1e1618e86a257)))) (q (w 0x44b610483cf0bbd 0x3562897c7190ec1 0x15926acc1671af6 0x166427b51318a26) (w 0x32b62498caca267 0x13da54bc4bf152d 0x422c2705135897e 0x226f)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,207993875794555023565875363844),(5,119860593524869),(8,119860593524871),(10,119860593524883),(11,702641815212294172),(21,567635518703615654761033194116099912826885),(30,8560307180278673342613),(41,13825794191),(58,21761550277852453192908804),(83,1148557009912316094),(88,544759511306622050728527675525),(90,1139537711398584407),(96,36391186522030295863961056291794813060),(110,15975249690491451768851),(112,29319845655344686706098184),(115,1035941177416278159),(116,12081062043),(117,117661972979867),(118,968373436022988947),(123,262463237855265752723526688774),(132,9334881260396701040800),(135,15717068780756244143063044),(136,46525130010744942251767831227258896409),(159,14362542231),(160,3449191),(181,1950103722185170963),(182,386578382959305066761281567925472304726033),(187,9224371956933029240979),(194,1116985623434682453),(195,1144051210053542062),(200,62870636581021727692275848),(214,423372453188993050),(238,6287809437951726278513988089298948),(239,761196308224704645),(240,4612122914324513988628),(241,1040449724912705683),(249,1315079681447624741),(250,1315075283132653572),(251,1315111018065862660),(254,1008923426667438233),(261,810742502202318980),(270,262474118076930293647676858374),(272,16979255381),(275,105014636109975),(276,126455515512999),(277,126455716831366),(280,911234490275600572310266429481),(287,1400689311490039870),(289,70426718155570332015206548),(298,37480611392548597035008028),(302,3456759802610970293228242346074146392454111236),(305,1387212592636117012),(307,4612100396326377136153),(308,102266259734690),(315,11363685274753373192237),(319,66800826099900788803485832),(325,138554371514557),(328,202315508604967),(333,14093884496541143916583),(335,126941269622481847775969294),(341,1540300898059345990),(348,631421661655156530906915872916),(351,1139538264241840329),(369,1144052860663316666),(378,153935184896025),(379,5071211535724672348083226605428901),(400,124826276807624029391618052),(405,124826092160020613624643610),(408,66498963579883003948712076),(412,136904768676024),(413,1148553159809392795),(423,32038784983802034472189980),(429,1139514621251829917),(436,1139511872942645421),(438,38387896215219308503482400),(439,226506778181712),(443,210015244501051),(450,1148555359906750654),(452,29319919527918515348176916),(460,7010609525906457469073),(466,2804229396311381688324),(467,188022797295683),(469,27381252195),(470,887298196832829572),(471,896305396087570564),(472,950348591616016516),(473,124804368744580),(477,1459208065542299652),(478,1459212463857246212),(488,954875284611965060),(499,262474119257666047147497807878),(507,999917328669024391),(508,9076838540037728886919),(510,963883583378350214),(511,1035941177416278150),(512,1035945575462789254),(513,1035945575865442438),(515,89463204195910830438817830),(519,17614096554156082120614521895129235460),(530,15053020595190753755202),(532,923326993851793540),(534,14093884496543895789647),(535,932334193106534532),(537,1531292598890307652),(538,986377388634980484),(539,1261054626585796616),(540,119860593524899),(545,15385147574503101579341),(547,1052281677784264068520481103889),(560,108211847827261846859669536),(561,2576175536713918129828537909510185),(562,1585320400517718048),(564,572004986734059568),(566,7933005284632488460420),(567,128452427041132916653998094),(599,123159329702032),(600,1071984270166769830),(612,14094852773211955454014),(613,9150274191577006022788),(636,122060220711062),(639,1013428127551529110),(645,1139548159376588957),(647,126035128804232467466305562),(652,130302598054029),(660,1139538263839187145),(666,1585320400316006429),(669,981897982156275784),(673,2515281262251981731506388558430236),(692,1135030266232471708),(695,6198795139233184546856),(742,16913375373),(760,1076488417469587590),(761,16712057063),(764,1117003217700716560),(766,9150490364358582894632),(779,8301994201055266668677),(783,76473081297118850762317849),(784,106397573627091220791820296),(785,1116994422614433833),(786,12101424440460393652249),(787,2150098843603384418182525842767876),(791,37480722203628425615786028),(796,138554371571884),(803,130857387614409),(804,572024229797994543),(805,13503584176538181550126),(808,1013431976714690761),(810,139654017630414),(811,131407076245678),(812,139654017433774),(813,4686035998007800537108),(826,1878068121400131634),(854,1720444884026613847),(855,1720444882952626235),(856,14610388828108989612090),(862,126456656355462),(877,169876224376840),(879,626465669999464010162294161432),(880,38387453493361538668937248),(885,140203706269886),(886,963869838073323654),(888,15827698255900113534995),(889,12618969118932975935529),(890,1787965337157812228),(891,4612100396326377136148),(892,15237379927543069704211),(893,1823994134176776196),(894,1842008532686258180),(895,4686036011752367030332),(896,15384953880132746117139),(897,15385147558008749203476),(898,103365838430368),(899,463922444504735785),(900,11400650838089163833364),(901,3547445),(902,194070312575046),(903,6247145584145743035067464222392326),(904,3350797),(905,3481873),(906,3547409),(907,15827675737901775355923),(908,1751958533056086060),(909,15385147574503235821645),(910,14352044320389790793794),(911,89471283784231328468238340),(912,1612345298024710185),(915,2892057),(917,3514649),(918,3547417),(920,3350811),(922,3514653),(923,3547421),(924,3514655),(925,3547423),(927,3252517),(929,990909025943101573),(930,252559716987521837668862312452),(933,2892073),(934,3481897),(936,3547433),(937,14499618272979467206722),(938,10330361346456203501573),(939,1783483730447679532),(940,14942340130748496445506),(941,1819512527466643500),(942,1842030525603495980),(943,124825649582289029129879566),(946,2213848007115335213076),(947,1585336894333091872),(950,2150190453584585897409895756611588),(951,2548009),(953,3449143),(956,572013783833624614),(957,129661352860747545828704270),(958,940872212773663045762414903324),(959,89767428002753391838396436),(960,3350845),(961,80273342496875),(962,3252549),(964,1010265462141159845005571407904),(966,26643054691),(969,3023177),(970,3481929),(971,2941257),(973,756685010740740136),(974,1837537925454864445),(975,14610298737421724516418),(976,900800198816596040),(977,954843394345042004),(978,1134987379439861884),(979,1143994578694602878),(980,963850593599782998),(981,1035908187637710950),(982,684627416702812184),(984,15385147558010427047996),(985,1261061224729354257),(987,3547447),(989,2810153),(991,3449175),(993,3800421137436625059881),(995,1008886589873487968),(997,20605184100368234344513846969725632540),(999,810728206269186100),(1004,3514721),(1005,657604719426961424),(1007,37782953658532082641051652),(1008,1148557005348479124),(1009,1337622420542488584),(1011,1139534415078768788),(1012,3481959),(1015,4685909893919564873760),(1017,76472860084835697019748486),(1022,3481969),(1023,51177427936563469212387987540404125700),(1026,1860053722890649650),(1027,51177427936563469212387985891740778502),(1028,136354073264332),(1029,123709823385695),(1030,93098061391700600899706884),(1031,25703202866),(1032,69827377684533),(1033,1148541615004549255),(1035,209464347951152),(1036,20804788277),(1041,95668787273879),(1042,959367887847760019),(1049,85771571437601),(1050,8486403092793753395252),(1053,119998505593084561551015940),(1063,1333140808999944228),(1067,14942340133497879494722),(1074,119988322751631005075972102),(1078,16711868617),(1083,1035926878865449012),(1090,1711436585125765173),(1094,1139534414541717664),(1096,16711868585),(1099,7859263343234412232836),(1100,623989487689469876100127727749),(1102,101165807673393),(1104,20737048614),(1106,1121518367436087446),(1108,1130524467044843668),(1111,1860031729637761043),(1112,140204444549301),(1114,1337598229742911508),(1116,9408960992110882447510),(1120,5801031618345267205181845159518225),(1127,517249969098023311461261407400700556984364),(1132,34088887427092),(1139,1720444885033345118),(1144,572008835561726014),(1146,1148519071861825696),(1148,7047444454062500708488),(1150,32039670540121858879045636),(1152,1477234008990973960),(1153,117277168079803543099482116),(1154,3394583752916427022356),(1156,136349240836228),(1158,27808430103891370167140360),(1160,29319845686892426971840520),(1166,202317522141229),(1174,139104060448925),(1181,76472860107360295179419800),(1187,1612356293946564646),(1192,1860056472005361702),(1197,1657368647565705263),(1199,1612345298024652847),(1201,905332389907071057),(1205,12581143382363686453321),(1206,1477234008990990344),(1207,37782510954692559136620569),(1208,92914571714612),(1209,1720444885033271358),(1210,210015244755038),(1211,188022797295701),(1212,114860497212369227316109380),(1213,140200551743650),(1214,1720444882952806462),(1215,3468379737510031597588),(1216,3468379737510031597576),(1217,436896997308571656),(1218,188022998622278),(1219,1387155418501259289),(1220,959370086871089305),(1221,99517748977817),(1222,1148536116574019782),(1223,3383639),(1224,3468379743010341568520),(1225,180875971715142),(1226,3383607),(1227,2547993),(1228,18858098738),(1229,279252316102795284),(1230,37480611392548597034950684),(1231,170982581968993),(1232,3416445),(1233,3121505),(1234,1589839396126687324),(1235,37783433354953239219109920),(1236,51510160965148391581751650419803832326),(1237,115465624213971494951698470),(1238,140203706269907),(1239,2810137),(1240,154487692648530),(1241,28412966863747914834059281),(1242,194072325898302),(1243,1040471),(1244,188022797295667),(1245,138003474981012),(1246,1139547610023633044),(1247,20804255797),(1248,140204713017564),(1249,1531274456680013844),(1250,1148539965200285846),(1251,3383679),(1252,3137917),(1253,572025878327517244),(1254,188022327517254),(1255,8523538517),(1256,968391031363379333),(1257,3121521),(1258,4686036004056188289104),(1259,11363464594523139842073),(1260,16712007895),(1261,8707854093673433104436),(1262,139104798736604),(1263,140204712886460),(1264,3800443658184346378260),(1265,2531613),(1266,12416393256),(1267,140204712886453),(1268,2892087),(1269,3137889),(1270,38387896242242555669512224),(1271,1544781406935744532),(1272,3023157),(1273,64987179143083960426365063),(1274,56630687875110),(1275,2548021),(1276,963883583378350223),(1277,3416405),(1278,136349105791001),(1279,1062973770363863209),(1280,4612068869477637496852),(1281,240188780772717486580317814801),(1282,29319919527919614859722784),(1283,74357498236005668642955430),(1284,15827743316089871400992),(1285,1878030185027371028),(1286,139102516814029),(1287,12415467544),(1288,4612068857384486019092),(1289,14094852773213029253207),(1290,139104999932085),(1291,1013427028241260745),(1292,140204713017532),(1293,999917328266346631),(1294,9408852905719019782279),(1295,689132662241525788),(1296,1112492474403037332),(1297,102266461036706),(1298,954868135906754644),(1299,990909029768831124),(1300,1387155418031357977),(1301,136905774579798),(1302,7379386762146062336052),(1303,210563859578960),(1304,3023207),(1305,1116976830227316788),(1306,237523302342743),(1307,262470492037476332793191841836),(1308,16711868600),(1309,109963511513160),(1310,959370087072440467),(1311,1477220814515675153),(1312,120960709206164),(1313,9335043396581027332258),(1314,18135842811238431282331656),(1315,1148557009710989502),(1316,38388006895683750760939552),(1317,1139547610023633084),(1318,1044947826982305928),(1319,105015844151461),(1320,3416373),(1321,3579091736498750930976),(1322,1535760461839351828),(1323,25692699239112873404039188),(1324,29319845709414273399390228),(1325,959379434061930643),(1326,3514709),(1327,140204444549304),(1328,9297843613625530097688),(1329,810736453881167924),(1330,954851641957023828),(1331,963858841211764822),(1332,1013428127148482695),(1333,3383655),(1334,20804255763),(1335,17114800312),(1336,1148557008301629628),(1337,4686036005155095838768),(1338,4685968442363652587568),(1339,4685936917166260994096),(1340,60755828093969965861945479),(1341,1589875680345833559),(1342,20737146930),(1343,20737146933),(1344,99516339658888),(1345,1139511872606937241),(1346,3121461),(1347,37783433305389451108917273),(1348,1391681012522254396),(1349,37783433282875301464145940),(1350,14020097521897922011165),(1351,959379434061930644),(1352,117112082866324),(1353,106389051217826614903808017),(1354,7416419867933875028113),(1355,118211795386501),(1356,3121463),(1357,1044959372391325892),(1358,18135842874297623232413704),(1359,6789122481387425824901),(1360,1044959372659728548),(1361,1387154318989631508),(1362,129757943185445),(1363,69827377684565),(1364,38387896242240905932324934),(1365,3449161),(1366,29319919527915765965029384),(1367,3579082721602243395592),(1368,29319919473868721944264712),(1369,1148557009711120606),(1370,3137847),(1371,572024229193990182),(1372,900803498021822473),(1373,102266460979345),(1374,1612349146651181097),(1375,95668719894569),(1376,1135034664614461636),(1377,38388006922687753386008612),(1378,163284859355184),(1379,1661854653530554404),(1380,1878069772278267964),(1381,1589839396126556220),(1382,37783433305410893599178784),(1383,18858000422),(1384,169328817643556),(1385,12618144956902162350131),(1386,27808430166968156451012616),(1387,1585336894332993561),(1388,15238055566999756218455),(1389,626467785914823261992053440675),(1390,170428463489062),(1391,101167217918125),(1392,959367886237016214),(1393,1724931989905834064),(1394,572025878663102544),(1395,3514711),(1396,170979897262150),(1397,9408979023552962871470),(1398,32039854985043498058162180),(1399,9335160511064878760114),(1400,12544222866021097578525),(1401,67),(1402,1711471770773463132),(1403,37782916796576829731733536),(1404,138554371571901),(1405,16712007849),(1406,37783433354950489835978772),(1407,1585320401322975264),(1408,37783433305411993916112928),(1409,1544788004811014176),(1410,1148555905367113890),(1411,423386199231971366),(1412,33551491928950896100589612),(1413,13023730101353877544980),(1414,1585320401456799761),(1415,1139531663682060445),(1416,574472488588427835350440443989),(1417,114860497212360430753120276),(1418,12101501001654193168409),(1419,562996686222671901),(1420,15053020599039849799746),(1421,1544788003401547844),(1422,13209264933140576059430),(1423,1711436585126035539),(1424,103915996954786),(1425,4058770138308480204832),(1426,3984933619668022067232),(1427,154485410668564),(1428,7379400274594278998037),(1429,828761849185280148),(1430,11363577184513824161817),(1431,572003885477265433),(1432,2695449),(1433,572010484694687769),(1434,109960827248721),(1435,66497856775238581711151237),(1436,29319845686869884097691656),(1437,1139537711465832610),(1438,1720444882952634419),(1439,170976205807624),(1440,279244069765586952),(1441,2793753),(1442,20804788262),(1443,1261061223655571464),(1444,103915996545052),(1445,2810165),(1446,2433305),(1447,262469585601320995708802899988),(1448,391858252256002086),(1449,139104999809181),(1450,37480611401557445557133340),(1451,3394583760613008416788),(1452,27808430166941764950327304),(1453,1148555360644874430),(1454,1585389670891225120),(1455,4685936917165052960809),(1456,22064851788041319423877140),(1457,20804182054),(1458,117112082432093),(1459,117112081981461),(1460,900818888030822452),(1461,139652338819167),(1462,1044959372659425413),(1463,188022327394355),(1464,1878069772278399068),(1465,10330415389651463372805),(1466,1711436584052031539),(1467,1878069769794920477),(1468,2951807853051380965384),(1469,120960574455941),(1470,120960574963913),(1471,15790975927630359339028),(1472,136905708339353),(1473,3579091736498281168928),(1474,1544788003401547784),(1475,62870046267194771252543621),(1476,554659404659050867546205044872),(1477,423388948346871828),(1478,1121531562716111001),(1479,1108007568553975958),(1480,1108009767241474203),(1481,1711436586065240109),(1482,31133418946815949248544841),(1483,7674552683927042113669),(1484,7416419872882147139732),(1485,1909596066832498726),(1486,1121531562716209305),(1487,828761849185075333),(1488,4686036004056188305456),(1489,1130538760830238870),(1490,127558517104804),(1491,1661854653530554376),(1492,118211795779732),(1493,572025877857476637),(1494,37783433282889047305846804),(1495,4612235505416387600413),(1496,1013430876330582176),(1497,14508622639543973983715336),(1498,22064667280066536146149396),(1499,10920801280799883444249),(1500,16711753912),(1501,572013783833829449),(1502,1860047126156468294),(1503,7010591509857741045905),(1504,12544348967910376710164),(1505,12544348967910376710169),(1506,851279296895164548),(1507,93701159931590116928561193),(1508,136354475008087),(1509,9408686255487759679633),(1510,486428896494166033),(1511,1477220814649696264),(1512,38388006841633956014825492),(1513,1720444884832018526),(1514,12544348966810663755796),(1515,3137895),(1516,136904701427878),(1517,66497856833787026402869393),(1518,631419243840446821342454792354),(1519,8818399452328711422096),(1520,9076811512392852299974),(1521,1108009218089869510),(1522,77076068485430615047667860),(1523,3468379719917845553172),(1524,900799093062967305),(1525,38388006841633956014825497),(1526,16711999672),(1527,103915527094429),(1528,129757540024389),(1529,8301863592269435912349),(1530,24181209932196912868524040),(1531,623989790068521251448236376220),(1532,12101501001654193168391),(1533,66497856833789775383339156),(1534,1612345297018077222),(1535,210023767433310),(1536,4058770141607283261478),(1537,828754151395762311),(1538,210015244755031),(1539,572025879065714726),(1540,235847391846420),(1541,1013430876196380832),(1542,1139534414541824160),(1543,139104932528309),(1544,1144051210187161672),(1545,1013430327111319709),(1546,7416419867934143488133),(1547,1585320401255964704),(1548,1049455825259896980),(1549,9076870067985173766183),(1550,1144052858179518559),(1551,828750302635278469),(1552,9334881263145278742681),(1553,855785096015569056),(1554,846777897163235461),(1555,124257968619629),(1556,1035944471051493460),(1557,1035945576267300947),(1558,841874186793285181288087199826),(1559,9076843046387410083975),(1560,9334881263145144549524),(1561,959382182505652377),(1562,4686036001306805141552),(1563,1022420481855627428),(1564,1477220814515478536),(1565,1022418282630906004),(1566,968391031027835033),(1567,9408965512751396298927),(1568,140204712763580),(1569,1148541614467629206),(1570,1017921279804940452),(1571,12101424440460393652241),(1572,101165807689789),(1573,8560329696077853819015),(1574,1148541614467727510),(1575,14362534021),(1576,1657394489109307440),(1577,684626311486185496),(1578,1134986279256465449),(1579,954842291477291049),(1580,6494006103054195196039),(1581,38388006850642804537008148),(1582,900799095143538729),(1583,139100905914530),(1584,12544348966810663952413),(1585,959382179284066437),(1586,9113650940298956841093),(1587,1914069978504830993),(1588,15939599238177552580646),(1589,1139538813595115733),(1590,1720444885033402430),(1591,1396256088727994491),(1592,1148557009710866622),(1593,138004548583588),(1594,1139540462862368932),(1595,1135017618358567045),(1596,1148555360442638431),(1597,210027525693534),(1598,9150566960191495544977),(1599,3023129),(1600,1117003218305556617),(1601,136351925542928),(1602,1148557008100319422),(1603,463918595072999462),(1604,314466089898014508338383159316),(1605,9408956492909435797708),(1606,9408979024651467866300),(1607,3394583749617892139028),(1608,210015244632161),(1609,990910129817165981),(1610,1139527817807437981),(1611,9335173997120923631764),(1612,1148536116574019785),(1613,9408979024651333779644),(1614,1139527817807634633),(1615,990909030104211589),(1616,170427658084359),(1617,1144034165945630846),(1618,196821105041475),(1619,53199119357155448965939336),(1620,1585320400853245984),(1621,1261030437799796743),(1622,202317320953929),(1623,1261048030589878297),(1624,544759510679549847462585974924),(1625,12987070831176964505632),(1626,1711436584052031547),(1627,1711436584052023325),(1628,1720444884831576111),(1629,1477290084553793544),(1630,88520954478620),(1631,1040453574143418569),(1632,1544791301735039014),(1633,20804149295),(1634,140202431144134),(1635,9408979014756333183182),(1636,1139531664151838868),(1637,65894131933376791251583111),(1638,1585388571379499040),(1639,990910129817288852),(1640,12101501004952929615880),(1641,7268863942938726662278),(1642,1040449725718405270),(1643,69824827531317),(1644,76170185763930494244798588),(1645,3468379744108309454855),(1646,14508622630536774728974344),(1647,8117535783463230546077),(1648,1720444884026376251),(1649,76170591758968490734878868),(1650,65894390187793823386845316),(1651,194065949990920),(1652,981902380337037398),(1653,117111478722707),(1654,119989023840511190087385094),(1655,1139547059999326365),(1656,2951807851951869337608),(1657,1333122117302255624),(1658,571978045544669192),(1659,140204712648866),(1660,69827377766438),(1661,122408425186410819356295234),(1662,119688342092277903713206338),(1663,1400637077976154120),(1664,1771072099553707761672),(1665,911234490275600572310131965998),(1666,1008921229187940551),(1667,1261030437329993735),(1668,103366442377268),(1669,1130504673687797908),(1670,9076798001593969721415),(1671,3579091732647238639624),(1672,29319919442325929816432660),(1673,959366236432547868),(1674,101167217795100),(1675,1010265461440143035058914607136),(1676,7859209291242790887558),(1677,13614134027244725207072),(1678,32644576221334235246886944),(1679,5132058759699407531524040141357188),(1680,74357498236005667501834374),(1681,1044949476249747589),(1682,959382182505652371),(1683,29319919527918515347783700),(1684,9408965512754081022158),(1685,123314344747336099095494722),(1686,7564070402610823307400),(1687,8523395679379461947524),(1688,38387896273767753061204000),(1689,1720444885033402462),(1690,66498484090639526938181777),(1691,1400642026651025416),(1692,1108007568553951303),(1693,170431214927879),(1694,51509735027119074660946957828498800644),(1695,140204444541135),(1696,1076486768202145926),(1697,119859250946199),(1698,1585320401457348681),(1699,74659729605326637284892836),(1700,1013431975842226336),(1701,1387212594783625241),(1702,7416419879479216906373),(1703,1139534415078654100),(1704,35228598825837343283764946502390300816),(1705,233653603532848),(1706,40878426356972696075192227474720342164),(1707,609136020865038158979241525385),(1708,487803992264968770081652883496),(1709,15975623494759893843988),(1710,14056855885013754445856),(1711,188024743510103),(1712,3579091739247999860768),(1713,4686035996358868451388),(1714,38388006895683748747452445),(1715,37782510954692559136620573),(1716,9924825746548594450498),(1717,1657384043010195473),(1718,63778253305456582278062212),(1719,136905708085432),(1720,124255820685381),(1721,609136020496080754009288392838),(1722,1612345298024783945),(1723,1720444883556876350),(1724,4058720595962860273696),(1725,828750302635262087),(1726,4538335942979625869344),(1727,37782510954696409709248544),(1728,9408979025753060130978),(1729,135805256892580),(1730,136904701313193),(1731,9335043396581496996000),(1732,1139527816062607517),(1733,136905037242564),(1734,1108003720128938134),(1735,120960574890132),(1736,1540287703718486089),(1737,140204712829085),(1738,202322018680940),(1739,56826646987983072070380302455825514500),(1740,9408979024647776108616),(1741,4686022493257306194000),(1742,120960709206212),(1743,1477220814515544081),(1744,1148539963522293935),(1745,4685936913317970386952),(1746,1139540463198052540),(1747,3579091739248268337184),(1748,563003285842878496),(1749,4612122909927339950112),(1750,1126035162276708530),(1751,169328817643540),(1752,74357129229057800092663942),(1753,120960574963845),(1754,83022926888985),(1755,123709958095001),(1756,12986944727638283100185),(1757,1261037034869596185),(1758,262463237744567271133242507268),(1759,12544222866020157857817),(1760,16712122569),(1761,115461603062463553644249140),(1762,1108007568822427783),(1763,193520556818449),(1764,436899747228958749),(1765,990909029500035205),(1766,9408884439714182586569),(1767,1148548761964372158),(1768,1121482629146919060),(1769,1040449725517054102),(1770,8560239617486827618436),(1771,139104060350621),(1772,1139548159443673249),(1773,139104999874717),(1774,103366241099924),(1775,11363464594523139973161),(1776,1121512868871053481),(1777,1013431975841890449),(1778,16711614633),(1779,2039977),(1780,1108003719927685270),(1781,10920936384940078211079),(1782,8117414155483744403489),(1783,139102986543292),(1784,1121499673456427156),(1785,16711868569),(1786,414379000178581529),(1787,1121523315238314152),(1788,16711999689),(1789,15385021453371428806681),(1790,117112082899092),(1791,1148544913002610895),(1792,139101979844796),(1793,1585320401457348633),(1794,16712007833),(1795,17114800281),(1796,101166882226239),(1797,1878068121400131637),(1798,2040039),(1799,12101501001654193168401),(1800,29059178549),(1801,1013431976714698909),(1802,1013427027905642644),(1803,17114800360),(1804,572025879065796649),(1805,16711868597),(1806,1108007568553951367),(1807,9076816017641746686098),(1808,16712122521),(1809,990910129816969369),(1810,1121518367436087431),(1811,1387177408263856148),(1812,628947897455209185317934907527),(1813,1121523315238027399),(1814,262474421489161483201370275844),(1815,1108003719927357575),(1816,123709958095005),(1817,29058547750),(1818,24092491814),(1819,1261048029985841169),(1820,9408965514403348463822),(1821,16980582581),(1822,8560081976655523029127),(1823,1139528917520589001),(1824,1139528917520195737),(1825,936861435925414024),(1826,8560329692229227577479),(1827,138003609215111),(1828,136903493329049),(1829,8302025724603659403412),(1830,990909029500231833),(1831,120960574455955),(1832,117111478452371),(1833,127006747730084),(1834,140201759989950),(1835,1044952225498603718),(1836,153941627314184),(1837,227055460081702),(1838,7674750867053080682629),(1839,123709957996697),(1840,16712122537),(1841,136905708339381),(1842,170431214927913),(1843,1585389670891126816),(1844,118211795820692),(1845,8228180212511533465736),(1846,64987400661665223802036359),(1847,1585320401323089945),(1848,609136020754357694537387278470),(1849,828759100070600864),(1850,990910129817165977),(1851,120960709206217),(1852,1108007568822427798),(1853,117111478493331),(1854,7416419867933875028103),(1855,1139534415078768836),(1856,7859141737249454194841),(1857,1144037465621381325),(1858,140204444156073),(1859,1333088032106160145),(1860,98967322140813),(1861,9334867750697129189524),(1862,7859249834636969386117),(1863,1261054628464951321),(1864,1540401503171960870),(1865,981901280825409620),(1866,122608030015634),(1867,314468809833471633322033012780),(1868,887308094182588581),(1869,38388006954232195318513696),(1870,15089819494550180372486),(1871,15385147560759206117436),(1872,981897982155882520),(1873,1013429776953188487),(1874,227055460081726),(1875,9335178522162974015650),(1876,6789194545579406041221),(1877,1585320401457192977),(1878,1008928926910300366),(1879,15385147558008279416877),(1880,16040902799),(1881,75566055071188231870718099),(1882,423386199433396277),(1883,76473118397796776538341508),(1884,3468379745756368805908),(1885,3800466176181677662233),(1886,4686022494356415152160),(1887,4686036001307006566432),(1888,1932097572630618137),(1889,9187307307807158878372),(1890,170428396429350),(1891,153938137653268),(1892,10330613552982870097937),(1893,950360688592978068),(1894,188022998622293),(1895,1044952225699930276),(1896,123709823770784),(1897,136903627571369),(1898,136903627546777),(1899,140203706007647),(1900,954848886466486293),(1901,463924093772226592),(1902,19931742246),(1903,1860047126156558374),(1904,16712122549),(1905,9408852908468201922720),(1906,1612459097813557295),(1907,1013414382112473241),(1908,17114800329),(1909,262463237744553761983627837444),(1910,14093884498193163231319),(1911,16712007861),(1912,14093884498193632993367),(1913,12544348973408069525524),(1914,12987070831177568526409),(1915,10330307299411780313096),(1916,16711491737),(1917,990909030104375444),(1918,136905707946153),(1919,1139531666299625660),(1920,954862087519248519),(1921,1540287703248683081),(1922,1148538315932745878),(1923,462804790350056340991316879557594156417028),(1924,20804059155),(1925,7932928713543084351635),(1926,1013411081496985736),(1927,7674777890300112265352),(1928,911161349673136999998436245570),(1929,1116978477884252253),(1930,436896997510029337),(1931,122060220457095),(1932,122060220211335),(1933,1040455223679312073),(1934,22951977047),(1935,2576128491667288936085707345477676),(1936,1013429776952729733),(1937,1022438075987951764),(1938,1585320401457225760),(1939,17614238560735380151456110419145769004),(1940,1116979029519540358),(1941,13208332681418627137543),(1942,9076870067985174569126),(1943,6789194545579204747280),(1944,135804451725513),(1945,2150158272886700134584118252052486),(1946,1148557009912447198),(1947,38387453493361538199175216),(1948,1657385142522028080),(1949,136905774579814),(1950,905323042246508680),(1951,1008926177124515936),(1952,262470492037476332790507159556),(1953,684616420914790424),(1954,1860157077789138982),(1955,1950285695185379366),(1956,20805312565),(1957,123709823778969),(1958,562997787881807901),(1959,8744747577974843482260),(1960,2150173130585465956269840052797468),(1961,6862968002277859770501),(1962,905323041642455173),(1963,119687567288493311217205314),(1964,1148517422124515488),(1965,262470492295739760873408970758),(1966,64080595611985659475263641),(1967,8117526773515532419205),(1968,22885687349),(1969,4138077076589425978151056727736452),(1970,9076843046387410583591),(1971,9076870068535266394247),(1972,9371950409823395930318),(1973,828750302635253896),(1974,2287634982311265878024),(1975,1396172513494868009),(1976,1261021640901402632),(1977,170431215026217),(1978,1720444885033345086),(1979,69822545371161),(1980,3800308524903200661512),(1981,8783305930102883478211016738119700),(1982,227056063856681),(1983,153933305749512),(1984,1261054628464893960),(1985,4686036005155297165360),(1986,136903627710648),(1987,75264118773201901591314632),(1988,1720444885033345121),(1989,37782953658532082238308398),(1990,1720480069539831911),(1991,139100369002656),(1992,10920688686960707051537),(1993,954875284611965077),(1994,1819512526996881452),(1995,1148557008704086178),(1996,492749102924242514252317917318),(1997,8302034749398522790045),(1998,1139534415213011140),(1999,1139534415213011077),(2000,1319612968828518444),(2001,1711436585126027349),(2002,1112492474403037348),(2003,311994441502579288907440308268),(2004,193522570108945),(2005,436883251265740808),(2006,572025879065714729),(2007,38388006954235494054682697),(2008,4686022490508124356633),(2009,12987079838376689066057),(2010,572004986734059528),(2011,170436315299878),(2012,1333156202632519688),(2013,1261061223924047892),(2014,1724948482580209726),(2015,1657384041668223024),(2016,6789122479188201316487),(2017,17614360255194815450199064448174727207),(2018,1139547610023633080),(2019,140204712886429),(2020,436899747228983325),(2021,1139534412931006617),(2022,1783483730447704105),(2023,119688268305299409180672066),(2024,1711436585126035507),(2025,846776246755074196),(2026,1135030259721953367),(2027,8707881124070914588813),(2028,11363433064927097757716),(2029,1612349146650951721),(2030,1396145024831709222),(2031,15827675737901976682515),(2032,1261048030589820948),(2033,139100904914972),(2034,981897982156111924),(2035,1044959371854258309),(2036,262470492037476332793527386156),(2037,1135026966690889852),(2038,1035947774888738918),(2039,1148553160883462366),(2040,1148522921024987298),(2041,9335164991572211376281),(2042,1121531558420348968),(2043,981897982156013608),(2044,5756068766866458976280),(2045,32039744336098754963087385),(2046,140204712927389),(2047,16711753909),(2048,59243416400319521383055493),(2049,114859316620739711664037924),(2050,3911169165218134999084),(2051,8264952076524132671509),(2052,810733705034899477),(2053,140202632265839),(2054,1013429776953188485),(2055,905332389907341465),(2056,77078245480481431196590214),(2057,74357498236005667501695111),(2058,981897982155915292),(2059,71637415024765417651994760),(2060,9371648620262064889941),(2061,1657381293090275375),(2062,11363433067675876753413),(2063,15089819494548301324294),(2064,1720444884831682607),(2065,1148541613930782880),(2066,12101482989454908506180),(2067,1116978479696093205),(2068,4058720597062371901472),(2069,32947139568993738032529436),(2070,1544804498089426982),(2071,6789194548327916740761),(2072,1117016417478754461),(2073,1117016417277452433),(2074,1661888742552166470),(2075,136904700387367),(2076,436899747228958745),(2077,37782510914158511813500948),(2078,3800466178931396591689),(2079,8701995603821999145087872115351572),(2080,93997893576640946013151252),(2081,76170886942895869164757156),(2082,225206372399366180),(2083,734172511369601045),(2084,196819494387759),(2085,1013431426018943123),(2086,9150657044827889516646),(2087,1657456061760274480),(2088,1148557008704381135),(2089,12654826762671814287367),(2090,1148554259522642124),(2091,27808430166940115682885649),(2092,139104798285993),(2093,1040445876622360712),(2094,436896998315434009),(2095,1261048029516038151),(2096,70126184003803232857030790),(2097,1657385142521823249),(2098,8302034753246746378385),(2099,16846364904),(2100,9150598490336890831049),(2101,28412966764657727915630612),(2102,169876694179860),(2103,20805115954),(2104,2576140874392338474293128824471596),(2105,2535563671855448907461402672087084),(2106,3023159),(2107,1585320401322639377),(2108,1585320401322582033),(2109,4612122915425703338009),(2110,180877045629008),(2111,139654620438613),(2112,1139547060267884750),(2113,8560329698826633158809),(2114,463918595878305799),(2115,3468379716618840866835),(2116,1955517018993661739027),(2117,119861063303365),(2118,1585388571379441696),(2119,194065949990932),(2120,3579091732647238639636),(2121,436896997979660308),(2122,436896997509898260),(2123,1148557008704340130),(2124,990909029164556421),(2125,76472675513805021669228689),(2126,3468379739159299039239),(2127,3579082729296274595860),(2128,262472608100405034158728986628),(2129,702645111263338520),(2130,66498779238544706290983045),(2131,9335065932723455115348),(2132,127007888842916),(2133,67405252188283597323616392),(2134,1139547059999383758),(2135,860289795288826018),(2136,9335065932171819892893),(2137,1585388571379556377),(2138,626467786062406228929219469465),(2139,14905446626656480772125),(2140,1116978473051824149),(2141,1139534415078695060),(2142,123160269340877),(2143,9335047913926496256052),(2144,65894242622850079749456006),(2145,188022797328471),(2146,188022797295635),(2147,1396185707030372393),(2148,609136323133350497794323972231),(2149,1008885487811043369),(2150,1333105624627855377),(2151,1076480171736342663),(2152,120960574849045),(2153,120960977641668),(2154,139102919499972),(2155,1148557009710866594),(2156,1860043277261791273),(2157,3800466157487832408089),(2158,270245116848054292),(2159,436882152760778777),(2160,1117002668414541833),(2161,9224480046622621474994),(2162,10367507070271844122656),(2163,1121531559225491496),(2164,65894242622850078675615876),(2165,136905707823257),(2166,154487692648499),(2167,1139531666299584700),(2168,140202833731759),(2169,56630687875113),(2170,56630687899689),(2171,123709823770777),(2172,6641530511650326749316),(2173,1013431976714674377),(2174,1139538813930610876),(2175,8486204919017993150497),(2176,756690505815097377),(2177,1860056472005361705),(2178,11438129882709632868405),(2179,8560221605838170685575),(2180,10920688686960707051525),(2181,990909029164490905),(2182,9150648020036314529956),(2183,129756533653668),(2184,1010265461440143036156815343645),(2185,1720444883556851799),(2186,9334989342939131617425),(2187,959381083329470617),(2188,99143871076905710380458054),(2189,15089733919008555704326),(2190,7859249834636969582728),(2191,1017930627264356516),(2192,9334863232799689334808),(2193,69825901289545),(2194,574468561313719730156464185493),(2195,3468379728164182761491),(2196,1540287703718486023),(2197,153933574250504),(2198,1062973771169046661),(2199,1373656164356964396),(2200,9298167940976408625307),(2201,9408947486809692717254),(2202,1108007568553976006),(2203,990911779084845262)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2596745,get4 s2596745 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2596745 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2c0289ccaa309a9 0x16d289dc5370696 0x16d289ec75d1632 0x83c313513f8b02) (w 0x2c2476f87628c4f 0x7b44ab82e9042a 0x362e16a85e11b16 0x3b7e274912509c1)) (q (w 0x40c892c6270611 0x40fa8a0c2d501e6 0x318281fc72b14ba 0x295a52ac10b14aa) (w 0x308a52bc1f10772 0x19e456042a98552 0x10ac21884aa9847 0x13042a38b7d2287))) (q (q (w 0x76c2555145925e 0x16fc2e1842b0862 0xe545dc51478a8e 0x261a8a5c6d32293) (w 0x2854474881913ee 0x331c4b386d3067e 0x452c433893d1e36 0x170c35a8431228e)) (q (w 0x151c6db82210a8e 0x129c8a49144a297 0x170c35a85470da6 0x151c2df91472296) (w 0x7a40f5868aa28b 0x45261b286d6a28f 0x452e46e822111bd 0x244a5dac2c31769)))) (q (q (q (w 0x3d7a8a6c83f00de 0xfa427b514f88f2 0x3e7c09987e6a2a3 0x3b4421c5153897e) (w 0x154c1b381d31c02 0x228c44f8f9d22a6 0xe5436b51538026 0x165c32851558c62)) (q (w 0x4566036814ea2af 0x5b28a8c59722a1 0x456e19f8c5f051e 0x35228aec1b510f1) (w 0x1b47bf4d498b2e 0x458600a8136a2bf 0x458e4518221113d 0x459667482211d25))) (q (q (w 0x459e09b809b02cd 0x17fa8b4c2a91045 0x45ae34b84f70d0a 0x17746c1868509ed) (w 0x45be34a8ab2a2db 0x45c630a803b22d9 0x45c40b3803122d9 0x11d48b4916b0c2a)) (q (w 0x2c2cb85c708e2 0x354409d813922ce 0x155c0ec8a391eba 0xffa6a8c5470ab6) (w 0x211a8b3c4710022 0x1dd43a6891f219a 0x254c16a82150612 0x433618e88e913ca))))) (q (q (q (q (w 0x165c84051699aa2 0x354418e9080a2db 0xbac4f1915aa2e3 0x221c423810b036e) (w 0x23a419f82d512b2 0x1c47b649e395e6 0x20fc46e8c5706fa 0x278c4998913118a)) (q (w 0x45ac10688230e0a 0x41442e384f908ea 0x45c422f859707ea 0x156c6a8831d22d2) (w 0x2a72382c1d90a3e 0xcfc62b8c7503da 0x1134224807105aa 0x231441f88dd111a))) (q (q (w 0x3b447a589131d26 0x208e0ec85c30b26 0x1da463a874d1f71 0x221c161810b05d6) (w 0x1124038833f06ce 0x211c48f888d089a 0x37cc16a88d11012 0x170c2c98ed11e96)) (q (w 0x23a44f1c82303b2 0x1294382cdf30e0a 0x3b447a588931fca 0x2a760ec85c30b26) (w 0x164c54e903313c5 0x37cc0ec8f4b0b86 0x127c84049e3899a 0x7648b685c6953b)))) (q (q (q (w 0x45ac8664f6d9be6 0x79c21c847108ea 0x16ec54e87051aa2 0x151c2ab84cd1be6) (w 0x16ee4f18f6d13c6 0x227c2cb8de30e09 0x16ec0ec8553214e 0x10e41d68f9c8e0b)) (q (w 0x3c847498011002a 0x283425549e3894a 0x3b442c989e31046 0x16ec3828f4b0b86) (w 0x165c6f145bb83b2 0xa8c16890810e0b 0x34241b4839d1b0e 0xb947e5831106c2))) (q (q (w 0x16ee6f981d90b76 0x23e42528ea90171 0xd9462f91150212 0xe847978a8302ce) (w 0x324167808f0746 0x4582084c31903b2 0x12ac7a585530a8e 0x2a0c08481d91f1e)) (q (w 0xd962dd8319058e 0xac4154867f1e59 0x76418c82c70742 0x131c4ee8d570d9e) (w 0x113409b81391ed6 0xd942ab8f4b141a 0xc641638a831f1e 0x36ba1b2c1d90b76)))))) (q (q (q (q (q (w 0x151e3b8810b14a2 0x1f9c16a83070f46 0x4e41d880170f9e 0x3e3c1b281611af6) (w 0xe8c19f8a8304be 0xc6416383a106e2 0x77a1b2c1d90b76 0xb1c15483651d52)) (q (w 0xd962dd831903b2 0x31d2411c5932289 0x317c226844903ca 0x7642ab888d1e96) (w 0x208c6f983651012 0x1bec25c816a86cb 0x200c39b816d216e 0x86c36886290cc6))) (q (q (w 0x45ac4a9863d0432 0x5ae0db8959041a 0x254c314863d0cc5 0xc324f1ce530da2) (w 0xb540b589e320ea 0x24bc4238967110e 0x37cc474837115e6 0x147c22f81091f1e)) (q (w 0x3b442a98f5d0ab6 0xe7423a916f090a 0x16ec18c83a3056e 0x7642e38471084e) (w 0x3bc19b83650b2e 0x640ef803b1446 0x317c21783a3073a 0x4e409d85bb0632)))) (q (q (q (w 0x7642e3847109f2 0x912084c3650b2e 0x77c01d82c70552 0x22cc21781090112) (w 0x11c427c813b0272 0xc641b285970b8e 0x4266f981d90b76 0x20220b5c6952265)) (q (w 0x35244118c0d1be6 0x13f2084c1d90212 0x10bc4048691027a 0x77e4118ce50212) (w 0x456c40c87730e65 0x409c443884711d2 0xd84579892f12b2 0x259c2ad85530a3e))) (q (q (w 0x107c2e882a98da2 0x391c78c86910832 0x165c8a881b303b6 0x4422f91571a92) (w 0x42467281df1d46 0x4f427f41df9046 0xaa219bc00f0872 0x106420f85d10c1a)) (q (w 0x165c0d981db1e32 0x4422f91571a92 0x77c34083b11d46 0x208c084833719ca) (w 0x12840258e4283bf 0x19dc5d142a987e2 0x18c41b2c6cf066f 0xaa62ab83f10552))))) (q (q (q (q (w 0x2cb44c382731181 0x1dc43bb8a510e72 0x33243e782d51032 0x1f6c00b81e506fa) (w 0x1eb43c187a70f46 0x15c409a82a90852 0x12842df81db03a6 0x10ec2ab8e3f181a)) (q (w 0x77e0848af303be 0x4f2139c0150016 0x16ee0ef82a9800a 0x13e427e85150b45) (w 0x1ce61a590de8e67 0x1c3a3b9d0df141d 0x6c0a6470f8c5a 0xf944fa49e382a2))) (q (q (w 0x12040624a238436 0x1a542cc8a469507 0x2e8e18e88e8953b 0xb4612d826105a1) (w 0x422c606c55109c1 0x35461a48dde9993 0x355e33e868909ed 0x2eea6efc70b0f31)) (q (w 0x18042ee4de38af6 0x3aa63548f8a9c87 0x3c8629b8cb70d92 0x2e0a754c6ab1d51) (w 0x31e42794b8387b6 0xe7263cc98f177a 0x2152796c1d317de 0x16747f24f2f99ea)))) (q (q (q (w 0x28e48b14f5d8b3e 0x20bc4d54f6d9f8a 0x26ae3ba87b70fd2 0x1d127dcc2151ede) (w 0x61c5ec50cd804a 0x2baa0c3c25f03ce 0x11048124aeb8d1a 0x44562cc916ea04b)) (q (w 0x33b2899c4c50871 0xf7c2f74ced81f6 0x257c51b51578436 0x22b444a866f096e) (w 0x16bc2b884f692bf 0x37cc428515b87a6 0x1edc51a88a2a2c3 0x1e6c7b791610eee))) (q (q (w 0xdf400780090026 0x214418e8a6f1176 0x15c469c4a359bce 0x4c51a89089a73) (w 0xffa51ac00f0012 0x1544605516188e2 0x458e1be8f749817 0x45a644983611a11)) (q (w 0x3b5445d8c5b1145 0x3a0444f8d1514de 0x7a417f80ef116e 0x22cc684833f03ca) (w 0x28d4449831122d2 0xdf45af4a3590a2 0x45b62c085ae98b7 0x2e928b7c5990b8d))))))) (q (q (q (q (q (q (w 0x176c31c81eb03ca 0xfd48998d1e974b 0x22ac3d486970bfe 0x3cd445d863d0af6) (w 0x3c00480130c76 0x347e2b881eb03ce 0x13ca899d0f50f35 0x34fc1fe517187aa)) (q (w 0x79c007818717b2 0xb3c18d8ec2a2e7 0x71c87987db111e 0x1eac51a83db1706) (w 0x3c004801322e6 0x13ac20281e703ca 0x79412c8ba48fb7 0x1f6c4844ba583d6))) (q (q (w 0x1f6e00780090026 0x28d2761d12f0589 0x1eac3cd890100e6 0x177c300860f076a) (w 0x2aac3658629174a 0x16bc3e987d51342 0x342445b833f0a6e 0x224c18991691a2a)) (q (w 0x79400780090026 0x3426459849303d6 0x183c3d58e650f35 0x240098ba50c02) (w 0x2baa68ac2d5001e 0x440c7b788bb06e2 0x2c541e98bd90f56 0x79c00780090026)))) (q (q (q (w 0x398444741e784be 0x2aac68a81e715d7 0x1f743e887d50f6e 0x1ea434884930b5e) (w 0x3c00980090fb6 0x1eaa0f3c8b31a12 0x61c31486a51b36 0x277c36b86d31176)) (q (w 0x61e00780090026 0x24043cc87b71a29 0x12fc03984e1076a 0x14bc30787a30f36) (w 0x124c0c388b7174a 0x4c00487db0f52 0x147c4598d09001e 0xbac6ef8900830f))) (q (q (w 0x1cc27080ef076a 0x1e8c3cd84bf1482 0x22dc5d2852f0c1e 0x4c00487db0f52) (w 0x342445982d5001e 0x29043d14d158a3e 0xd9c00b81330a62 0x147c0c3833f1a2a)) (q (w 0x4c00487db0f52 0x51468482e5001e 0x2fb4455418783ce 0x79e4288a35063a) (w 0x38020c3c8b3030e 0x36d445247db86ce 0x2146007801303ce 0x2400987a91212))))) (q (q (q (q (w 0x15f40c38571001e 0x10c41714d09830e 0x9943488f87228e 0xdd46704d15897e) (w 0x1a440398aea99c3 0x18ac4bc4aeb83ce 0x4c4844d9b876e 0x1e6a6dac00f0012)) (q (w 0x2e9451a860f00e6 0x228c8b982210f56 0x240098db515d6 0x342444f8405001e) (w 0x1eac307913295d7 0x240099173174a 0x24242758405001e 0x3c00480130442))) (q (q (w 0x53a6efcd09113e 0x1cb45359157203e 0x347c32f88030fee 0x7942ef86290c62) (w 0x227c249889503d6 0x36d40f38aeb1a12 0x37ec00b512f830e 0xf4448087db0f22)) (q (w 0x342444f8405076a 0x246da81e715d6 0x10323edc00f0026 0x1fec2128aab076e) (w 0x22b444a865f225e 0x2bac684889f0926 0x347c31485810aee 0x1eac0c385df0c62)))) (q (q (q (w 0x7943ed85dd0c02 0x240098db503d6 0x4f428047db801e 0x22ec32b83ff135a) (w 0x18a431c89d5084e 0x22dc348825f04b2 0x3c00480130f56 0x9bc762895e84b3)) (q (w 0x29ac6ba8305176e 0x19bc3db87510f62 0x1e643c8878f0ce6 0xf444808ad50876) (w 0x85412c85df076a 0x183c300879b0f56 0x1f6c45b8ba50a5e 0x1ea46da81e7028a))) (q (q (w 0x342444f8aeb1bbe 0x2400981870ae2 0x10140f581e5001e 0x3a2c44941878926) (w 0x7a40778107208e 0x45a20f3c14503ca 0x2e9212cc8930622 0x27643d4425f8c1a)) (q (w 0x1f6e550889f0442 0x2256172831322d1 0x3c00480130fb5 0x97c30681eb03ca) (w 0x36d40c3889b04bf 0x1f6e5a584f0830f 0x2e3a44dc55509d1 0x164c17148ad8b32)))))) (q (q (q (q (q (w 0x12fc8a382651a2a 0x166442842658d22 0x994411915290a3 0x1ea451c831310a2) (w 0x5146f3879b21ea 0x133470687ab146a 0x97c3d08187114e 0x996009800f0012)) (q (w 0xcdc31885570d9d 0x165c09e83ff0872 0x4c3d58a35028a 0x10e6411800f0012) (w 0x1ee2428cdd90b85 0x147c26a895f9c66 0x36c434084b310a2 0xb5434c82150872))) (q (q (w 0x1f3c56d87a90f36 0x225411081e70636 0x61c45381eb1eda 0x97c3d58a35028a) (w 0x227c009800f0012 0x8544af41e784ca 0x38c443741eb85aa 0x7ac26a8bd50a3e)) (q (w 0x22dc0a28db10966 0x79c5d2860f0f36 0xc4c3e781070d22 0x227c0c388a71472) (w 0x4c3d58a3504ca 0x22ea0f5c00f0012 0x7ac2b8859918b6 0x229c51c83130f9e)))) (q (q (q (w 0x183c3cd87ab030e 0x3c00481e7174a 0x43d445141878026 0x2e94307879b030e) (w 0x97c3d087ab03ce 0x3834009800f0012 0x79e10a8bb6830f 0x7940f483111d01)) (q (w 0x7ae2aa8c9283d3 0x36c212fcbb107f9 0x2422132c5990d2a 0x3c0098009030e) (w 0xff634884f6830f 0x345a21cc5270d91 0x18ac3624699982e 0x214629c8d9a8f43))) (q (q (w 0x21be07a81050df5 0x17ec2fa82ad0cb1 0x1edc3f48c688beb 0x1cc7c048b78eea) (w 0x203e16a880e9177 0xebc27e8df30279 0x4f634881870762 0xe8a56ac6010be9)) (q (w 0x2b0256dc39d149e 0x177a575c3ad0766 0x4f44844b4b8c72 0x2e3e0de8e8e827b) (w 0x34825d2c59907f9 0x18346114bb18c02 0x324e3068ac098d3 0x1382684c3b31012))))) (q (q (q (q (w 0x1afc6494d158aaa 0x61c1d684290766 0x1e943068eb69a2f 0xb941d683b31a2e) (w 0x138268bc187045a 0x242268fc3b1075a 0x42cc77d4d179a2e 0x10d468b853a9b37)) (q (w 0x345e0c38429085e 0x12b268fc1871a3d 0x184420b841d0126 0x10d429d83af075a) (w 0x1e6c0c38429085e 0x403c0994db19a2e 0xeb42728db10aaa 0xb9429d83b1075e))) (q (q (w 0x10bc68f8d170f36 0x347e0c384350852 0x1e0c1d98c930309 0x345c3cd853b075a) (w 0x347c8b28ce90f46 0x10bc2148435027a 0xeb46844185830e 0x10a421784350a76)) (q (w 0x38e23c1c6bf030e 0x1e9c20b86b30c0e 0x16e42b8857b090a 0x3eec39687dd0b66) (w 0x147c3d68f3f0386 0x30cc73f80ef1a26 0x459440484e509c2 0xebc1d687830f4a)))) (q (q (q (w 0x14ec09e8ce90762 0x61c214842f086a 0x36120c2c1850f9e 0x10a4575453b862a) (w 0x38e2303c60f030e 0x1e9c5c186b30ae2 0x3cfc00b8de30386 0xc543038fc51b12)) (q (w 0x30cc3d6853b0f56 0xec417289710f46 0x4f46748185075a 0x61c21a8429085e) (w 0x1eac3478bb08a77 0x14ec1d783b32266 0x10bc09e8ce9030a 0x14ee0c384350852))) (q (q (w 0x1e0e25a852f2079 0x2d2a575d0f50f55 0xa0c5fd4b4b8416 0x31125d8cf4f0bbe) (w 0x61c8174bfb84f6 0x22ec7508257063a 0x27ec630901517f6 0x3c0c3e287bd0e5a)) (q (w 0x183c3d5879b1696 0xeb41d98ac10c02 0x61429d87cf096a 0x4f467482210f4a) (w 0x61c21a8429085e 0x2d43048b8c9697 0x39fc79f46098d1e 0x31160de8b82971b)))))))) (q (q (q (q (q (q (q (w 0x43ac71c87ad0ae2 0x378c3d3868d0d66 0x14ec30386090f56 0x10a4217813d19d2) (w 0x2e340c28187086a 0x10bc1d684350c0e 0x1e8c0c383b10852 0x381c09946079696)) (q (w 0x1e8c68a853b09ca 0x61c1d683b11696 0x20847bd88148c13 0x1e9c353863d0d92) (w 0x2b0430087ab0c12 0x147c07787a50696 0x13842728e7f002e 0xec41d683b31a2a))) (q (q (w 0x10a4217813d19d2 0x14ec3e78187086a 0x5e0c28b4b0f46 0x378c3d5868f15a9) (w 0x33a41d783b30f4e 0x10bc00b8f3f027a 0x6140c384350852 0x2b043008aea8c13)) (q (w 0x33a41d683b30d7e 0x181c3cd8185027a 0x61c21a842f0852 0x18042d08e38830b) (w 0x6143d286b31d6e 0x14ec30380170c12 0x10bc09e83ad0766 0x242400bc187086a)))) (q (q (q (w 0x6162cb8e1c827b 0x13c21d9c5931c39 0x1ae487144358cd6 0x181e4db89668a77) (w 0x2b02304c4a30835 0xc420d47a39536 0x1764143844d0416 0x190c69947a59582)) (q (w 0x1eb609384e48f57 0x2a6e04180770f51 0xa7e2f58141053d 0x3a8c00a800b002d) (w 0x3b442e485950942 0x1f6c4c340178b86 0x101460847db896a 0x28ac87a8f3a95ab))) (q (q (w 0x2d2e60c830295d7 0xbbc33686731759 0x268480147098e12 0xd2c52a4b8d94a2) (w 0x2eb6297896894ab 0x2dac3834c618442 0x34262ea86a099d3 0x16e2689c1ff11d9)) (q (w 0x12362468d158a66 0x248a68bc0731a1d 0x43d46084d1fa1ea 0x386c34f89411e76) (w 0x344c77788d50626 0x255a689c96711da 0x12fc4a090f50c02 0x2354575869b1832))))) (q (q (q (q (w 0x85445a82389b0b 0x3614077860112ae 0x7b416a8aeb0d36 0x2df245ac8d500e6) (w 0xec30683c31baa 0xb547324d859b1e 0x37e44ca89571b63 0x3fc1a582f10ec6)) (q (w 0x15542a9888b12d2 0x7b445a89231b0a 0x22d643588d505ca 0x1aa460883c31b15) (w 0x18a4315862d0cd2 0x208465b86cb0d92 0x3fc1a582f10e16 0x362e20288d5121e))) (q (q (w 0xfb43a6884f0839 0x85417687a70ed2 0x255c077803b0236 0x2b0434285cf1522) (w 0x23540f682d50786 0x157c56a8ca30d7e 0x7b46c5888b0a9a 0x255a01dc51f10d6)) (q (w 0x15846fc888b21b6 0x21ac46a803b12d2 0x25b201dc8b5129a 0x40dc4b6484fa2b6) (w 0x1cc3b887910612 0x25b687a895705aa 0x40c3138d370611 0x3abc176834301e6)))) (q (q (q (w 0x25a44b68a51171a 0x258487a8957016a 0x1cc17281ed121e 0xb5446a886b1246) (w 0xed43f1823892db 0x3cc08184e50c4e 0x3abc176834301de 0xb540398a51171a)) (q (w 0x1e443e9884e8fc7 0x12fc03984930fc6 0x3fc0e18b388fc7 0x1f8c4b485611116) (w 0x1cc28f890f12c2 0x2bac4b689410926 0x7b428f803b1246 0x22d44a6886b11aa))) (q (q (w 0xb545b0403b92ce 0xa0c1428dec8fc7 0x222c1da8e9919e2 0x1f8c07780ff09d2) (w 0x1cc01d82e503da 0x259c45a894d0926 0x4262142c86b11aa 0xf0c6ea403f807e)) (q (w 0x36141428922909f 0xee4b382e50076 0x33e06c8477019d 0xa0c3684285839e) (w 0x1394093820b0ba6 0x19dc33d8e050baa 0x2c2455e48b59c42 0x32dc33486a90c56)))))) (q (q (q (q (q (w 0x1c2c41086c90d96 0xd2c5c682f10fca 0x82c445826b0a6e 0x243c07781270246) (w 0x243e46a82e503da 0x25b625f8c190671 0x255c5488ce91245 0x2af64b6894117da)) (q (w 0x6cc28f8b6b1409 0x30446bd84e907b6 0x130c35087a70baa 0x235455e867b0966) (w 0x2fb44ab896d1282 0x2e0c60847a7863a 0x19ec0d986a116d6 0xf3c01884e502ce))) (q (q (w 0x243c4b689410f4e 0x25a418e8bed12ae 0x39ca3d3c2e5116a 0x1a7c632820b04f6) (w 0x253213dc31d03b2 0x9ee172827b0f4e 0x321a3d3c84f1521 0xea427c21507b6)) (q (w 0x2e0a01dc96704f6 0x10d4362427b8afa 0x15e42438a52916b 0x86c5678150921f) (w 0x1c2c568421b80c6 0x344c6f3803a92db 0x13e201dc93312ce 0xadc1d14abd9cd6)))) (q (q (q (w 0x15448b34ad18366 0x2b562e185c70a8a 0x2bae23d847f09f1 0x34825b0c07319e5) (w 0x15340054c19a026 0xfd45f04c658abe 0xd2c1784be18d2e 0x144c0bf4c8781fe)) (q (w 0x130c6924ca38342 0x33ce1a1862699d3 0x1b2a1f3c46707cd 0x24ea689c34d0c5a) (w 0x154c0e988231da2 0x12fc3f38f9f21f2 0x34962c98e789a43 0x1eb269bc5cf1c85))) (q (q (w 0x48c44d43c5878a 0x130c08e84e28f5b 0x362e1b08af89137 0x36d6137826d05e1) (w 0x14045905b0805 0x377e53789329bb3 0x29bc4a68fc512d1 0x2ff427a4ded9bbe)) (q (w 0x8545cd8cc10fd2 0x2e6e1ed858f11a6 0x2e6c5fecbb91241 0xcc44b4b9b86fa) (w 0x1eb46bd816709c6 0x2e6a019c1cd0aaa 0x24fc34789550c1e 0x37b46f98e050d3e))))) (q (q (q (q (w 0x225e2d384cd1f8a 0x15aa5cdc13909f9 0x395a660c4270862 0x35f46984ded8c1a) (w 0x33941f4800a9afb 0x37ee2258fe499cb 0x3852719c0df1cd1 0x3e341d04e158792)) (q (w 0x127c7f24e439056 0x1fa47214e57894a 0x20d42318fdb056e 0x37cc47688df10ee) (w 0x235c5318ba314de 0x383447185a711ca 0x20d63068ef9117a 0x2e8c6f988972295))) (q (q (w 0x20d6702883511d6 0x19e450b83c31925 0x15640584a638cf6 0x47c0af40b18856) (w 0x39ae15980c69c87 0x39ce11d821511c5 0x41ca5efcbdf0dcd 0x112c2104e8b8c86)) (q (w 0x3b167f785fe9d33 0x22c24e8f0f172d 0x2e8e5d18a6e972f 0x422c7f2855d09c1) (w 0x1a340538c710b3a 0x224c67b84bf11d6 0x2df446d4eef91d6 0x22f47f290f50a2a)))) (q (q (q (w 0x33dc73080a718e2 0x1b6444989db0c62 0x237c70688e30d1a 0x42fa28ac8eb1dde) (w 0x1a34449851521ae 0x124c872451591d6 0x40240538ec70ae2 0x224c6f98cf710aa)) (q (w 0x452c77488db11ba 0x1b644ed81810a3e 0x2152763c8eb0a2a 0x452c76381c31be6) (w 0x3cd2763c8eb0a2a 0x153c7f2859f0ca6 0x3b1c4398b5306b6 0x1b6444989db1432))) (q (q (w 0x23ac28a914b0d66 0x3d7467b80a686b7 0x14548a588930c62 0x2a721adc35b11d6) (w 0x224c1ad88e119ee 0xd6e47585152296 0x14561c784750b8d 0x3a42329c86d11b5)) (q (w 0x224e10a902d116e 0x23b432989b711bd 0x2fb447149db86b6 0xd6c4768de3153b) (w 0x378c4764ec793b6 0x2d2777c9db06b6 0x23ac77788e3063a 0x224446f4ec79d8e))))))) (q (q (q (q (q (q (w 0x14c407048919d8e 0x276c03981452012 0x21cc0e18891117a 0x13dc1e98b7881c3) (w 0x345a777c4bf0d22 0x1cc2498eef0ae2 0x237c44888bd13b6 0x140994f0f9d8e)) (q (w 0x38478788dc9e6b 0x2152070c8730386 0x237c34880e11c42 0x18044ec40e19d8e) (w 0x33f2787cec711be 0x235c4a8871f0e7e 0xee41db821511ca 0x1fec3a88aab0c4a))) (q (q (w 0x18a432f88030fee 0x37cc42a807311c6 0x224445e8ec711be 0xd6c476887711ba) (w 0x1fee4ed84931e1e 0x22463db81411639 0x1fec36886a51f61 0x238c1ad88ed0926)) (q (w 0x215407083671e1e 0x3b1c46f88eb1be6 0x17446eb47fb93b6 0x158427089d993b2) (w 0x237c47587fb097e 0x3cba070c0e11d8e 0xe542e147fb8366 0x3f145258bbb0ae2)))) (q (q (q (w 0x23b446f914b0aa6 0x238447589db06b6 0x34846f44b1d81c2 0x348641184bf1276) (w 0x22347f181b519e9 0x8543fd88231fca 0x21544ed88bd00e6 0x23ac348869b0c1e)) (q (w 0x3844708835163a 0x2ed26ebc35b11da 0x20e443990090382 0x375c76887050ab6) (w 0x1cc47682150ff6 0x237442a89db117a 0x1a4434d860f1a42 0x3844708835163a))) (q (q (w 0x238a070c8eb06b6 0x386070835b9c1a 0x39ca3fdce0d10ed 0x199440187511c1a) (w 0xff470683fe9007 0x171c72b84c50766 0xb0c41c81db0e0a 0x1cc34884051006)) (q (w 0x20e2401c83510aa 0x121424b85c703b6 0x22f43fd8802906b 0x37ea3fdc8350636) (w 0xe3c2e385c308e2 0x26b435c83fd0d3e 0xff62cc86eb0dca 0x200e24b81bb19e1))))) (q (q (q (q (w 0x1fec2b8837d0ef1 0x370451c88db042a 0x1fee45e88e30d22 0x1a0472385f11749) (w 0x171a41ac5990be3 0x14543744839871e 0x385c53788351a52 0x38342cc86911b82)) (q (w 0x1fea1fec69107fa 0x236a28ac6911cc2 0x145446f860d2246 0x3823fdcafb11c6) (w 0x238c45e8215180e 0x14563fd851511be 0x1fee3e889c71b85 0x384353852f0b5e))) (q (q (w 0x1a9c3fd48358926 0x1e5c2f747fb81c2 0x12146f64797962a 0x2c763fd85af13b7) (w 0x40e25d2ca6f11d1 0x16ba6ebc4b50a5e 0x3d1c40a4dfb9596 0x3ac5c84e579042)) (q (w 0x236c87a835a81d7 0x237c3468dc106b7 0x23a45d2831b117a 0x39ce16d8626974b) (w 0x23d60e588f5205d 0x23725d1cba311d1 0x15c43ee8eef1966 0x1cc6578d170e5a)))) (q (q (q (w 0x21540de865301c2 0x2e941fe88e11746 0x124c3294ba391d2 0x2e941fe88e11746) (w 0x23a434690e711d2 0x194e5858afe87fb 0x238a585c2c31f21 0xc6c45e8df91126)) (q (w 0x23a41fe88ed0af6 0xaac81b8e909747 0x2e962bd889311c6 0xc6c45e8ba306b5) (w 0xdec1a7435b91d2 0x854316830b06ea 0x1edc47186c50d92 0x20bc4138df71342))) (q (q (w 0x40441a8dc311b6 0x22f407086a711ca 0x23b418e88550636 0x23a41ad88df07fa) (w 0x1cc2498aac869f 0x2ea41da8e6911b6 0x22f4077834f11ba 0x237c18e88550636)) (q (w 0x23721a7c8e906b6 0xf4c3378b1d09aa 0x21dc10a8fdb0bd6 0x50446d8df711c6) (w 0x209c414849313f6 0xd3c3fd8dc30b5e 0xc6c45e80e10d4e 0xd6c46f83fd11da)))))) (q (q (q (q (q (w 0x38ac471434f91d2 0x46c3e78e2f1c32 0x21cc25f8a411b66 0x147c297853711ba) (w 0xd3a3e7c69101c2 0xd6c46f87cf0b06 0xff4476831b117a 0x2244414434f91d2)) (q (w 0x2da21adc6dd105e 0x15fc7c589d51f0a 0xdec1ba88d70aea 0x20d607086a706b6) (w 0x1fec7c28d4511b5 0x1f3e3e78215106a 0x15ec81688b71749 0xd3c47487cf11be))) (q (q (w 0x21dc10a83fd11da 0x2a741fe88ed0bc6 0x13823e7c34f11d2 0xf0c4ff8c2308ae) (w 0x3ebc4b888db11ba 0x19e433d869111be 0x2fb435088e310ee 0x23a407086bf0c1e)) (q (w 0x22f41a783fd11da 0x3ef44b9434f8f9e 0x1fee16086668f9f 0x145241ac57b0f9d) (w 0x23a41a788e11c1a 0xb8a1a7c3fd11da 0xb8e5c8868b0a36 0xff65e18b431fc1)))) (q (q (q (w 0x14567f08b431385 0x16e228dc1bf0b71 0x37141ff4855a11e 0x120c7354873998a) (w 0x1a403186f48907 0x19cc25c912490ef 0x22f62c18a489123 0x11c446bc9ad1319)) (q (w 0x383471c48dd88ea 0x238e348913491c3 0x2a441e186851925 0x10c4471856491cb) (w 0x12a622584a91a0a 0x159621885931f0d 0x2a4a474cb090bd1 0x1a5486b48ed8932))) (q (q (w 0x2a4e34a8d809493 0x17ea54ecce509f1 0xfbc2e78603055a 0x17ee32a86590d2e) (w 0x331a32ac07f0831 0x22c6b646598b32 0xcae16d832a955b 0x2e258ec4271d05)) (q (w 0xdf437042898512 0x2d0e7ad84d28dc3 0x3bea5b4c3fb1ba5 0x318a5c8c4c30236) (w 0x49c3a14ba3824e 0xf4c2b88ab08e87 0x28da558c4fd09f6 0x37c1d74ba58aee))))) (q (q (q (q (w 0x22964718e25114a 0x3cd2631c5831c05 0x71c71b4d05801a 0x360635c8d289adb) (w 0x1ba475382b11565 0x229452042b18d66 0x11926e1c4bf1b66 0xabc0634dc5890e)) (q (w 0x37de353913a9ba7 0x1c2c0858aa315e1 0x2a8e3e989fb0fba 0x734003811f0161) (w 0xe422a83d09bf3 0x21e409088588073 0x3940cd43d191b6 0xcb413e90ae9c07))) (q (q (w 0x38ae7eb845c865b 0x38de42e80ff10f9 0x11041d248df91be 0xeb271cc4d709aa) (w 0x4f2735c5dd16da 0x2bba735ce6b0412 0xf342ef4aef898a 0x157436a43cd8412)) (q (w 0x193429d80109d07 0x464095813c8a77 0x216c110885c9d23 0x231411088c69d4f) (w 0x2c5c0858a109d8f 0x2c5e84585d89423 0x24f2777c4b514a9 0x38aa787c92f0442)))) (q (q (q (w 0x116422d8455089e 0x13842a68d0488ab 0x10ba22dc4c109ca 0x3fda797c117024e) (w 0x40aa79ac5450aa2 0x76c3824f47864a 0x3bde07f8ef69e9f 0x4f231bc6372291)) (q (w 0xc0c10482fd05c2 0x3db60c3897a9ebb 0x3c9a456c6951159 0x3c942d985b70a46) (w 0x3dee1ff84fc9e4f 0x3e064b9829d1a65 0x3e362a285511011 0x2ba625a8ae90615))) (q (q (w 0x429a55bc2d5156d 0x16548a24f918aa6 0x225644a8c969f5f 0x2cea64bc25b1ea5) (w 0x72459b4b3b830e 0x3d4e2a890fa966f 0x45ba7d8c6112105 0x13141d94fbd83b2)) (q (w 0x13162638b9a8767 0x42c246ec59f11b9 0x152c6354b9b8ab6 0x2c600380b098d7) (w 0x284246bc59f11ad 0x18647a34a118696 0x3ec67d890b49e8f 0x20ea487c3d5121d))))))))) (q (q (q (q (q (q (q (q (w 0x3cc84443a7874e 0x1f2e21e87ca9077 0x295a6aacde91aa9 0x1bc4014a57821a) (w 0x5b60db816c9007 0x2242132c2650801 0xa9406343a98752 0x3cf2152c0d901a2)) (q (w 0x40843ad4401812a 0x41c47548918eb2 0x42c6d74de990d2 0x3f8e66b88ea9faf) (w 0x1b827f2c00b0279 0x166415846e18b06 0x20a43df84ee9fdf 0x275a801c57b17a6))) (q (q (w 0xf1c2ee49d78696 0xc94183500f8c06 0x180c5034325864e 0x3f4a193c6970b9e) (w 0x43d448b4a07824a 0x115c56050139286 0x40ae056819ea02b 0x244c60382211241)) (q (w 0x3be44618e49042a 0xc5c53789231476 0x1a7c347891911b6 0x387246dc8db062e) (w 0x393a51dc6950b32 0xa5c7f44e4f8236 0x26fc18484ef08ce 0xb544ca898f09e2)))) (q (q (q (w 0x149c10a83e6a05b 0xc2427884ef0a72 0x26544c784d51942 0x12d4392872313f6) (w 0x24621f3c10705aa 0x83410a83d317b2 0x26544c7830909e2 0x3c22278c2d5096a)) (q (w 0x28a471c822f2082 0x19c27887630f5e 0x41c1f38d07029e 0x248425a88ef1236) (w 0xd7c1ce43e78442 0xc4c5f644f18626 0x19c082814e97b3 0x13dc25083fe97db))) (q (q (w 0x19dc21385bf1c8e 0x11043d04e398d02 0xf3c79185dc8f43 0xa742f7502f8402) (w 0xc5c34f429d852e 0x31540f38954862f 0x23742e341e79c1a 0x20e646e8838a06f)) (q (w 0x40f62e1844b0b8d 0x27be25a89ef1e05 0x234c18d8de511a5 0x24c46f490409bcb) (w 0x30741be88f09bd3 0x24c47038969127e 0x23c618e8a39112e 0xd6a60ec08b1c85))))) (q (q (q (q (w 0x1dbc1854e438c7a 0x30347f5476f976e 0x3d3c2b284bf2116 0x1cac45d81e71262) (w 0xc243ba87770e9a 0x24fc70d88eb05aa 0x23c4434840521ea 0x79e6f282150bc6)) (q (w 0x15960f3886d1241 0x2482606cee101c1 0x382770c1e71b82 0x85418482d51ffe) (w 0x3860f389211bca 0x37a25fec1e717f9 0x2484485895d14c6 0x3b842b2893f03ce))) (q (q (w 0x21a45fe831301c2 0x38344aa40e191e2 0x26bc45d40e181c2 0x2df20f3c4b51e06) (w 0x21222b2c4c10a8a 0x179c5094849838e 0x23c607089648bcf 0x3f524d7c215169d)) (q (w 0x8bc5144b4f91e2 0x1f14396870b029e 0x12d40838977160e 0x2c6432f422f85aa) (w 0x27ec3fe84d71d3a 0x140c4bb87bd0f82 0xed431484531fd6 0x173c69b85db0c76)))) (q (q (q (w 0x7b469f86010be6 0x336c4b2890b12ba 0x252c46982d5096a 0x9e4331460191e2) (w 0x8d41dd86270926 0x1ac47e684d30846 0x382c31d83290f3a 0x242c4ae83ab0be6)) (q (w 0x1bd43c589fb12aa 0xbb474e810d01f6 0x1d4438587fd05d2 0x242c3e287bd0f82) (w 0xb5425a8cdb12ca 0x1804478894b11a6 0x2d3c4bb895512d2 0x1d213cc8eb1fc6))) (q (q (w 0x1d611c82350586 0x854194c57d160d 0x23c44a583ab85aa 0x23ac13c88d3096a) (w 0x25944aa8bd904f3 0x17ce2bd88928847 0x25a2300c3c10c11 0x252c13c85f31162)) (q (w 0x24844b2860d11e2 0x9e621188d321ea 0x2482211c1071d71 0x198e4aa86099bc6) (w 0x2592358c63b1e6d 0x25923cec2790c1e 0x9e63ce827915f6 0x25923cec31b1d09)))))) (q (q (q (q (q (w 0xf0c3d248939c92 0x1762475c5cf2152 0x4442478c3c1202e 0xc37a86fd1eae) (w 0x2e8c0188eca9217 0x12e47ad4afb8252 0x2d3e26d84d5096e 0x13f25ecc13b1cf9)) (q (w 0x25925fec5ff0d0a 0x24c413c893f1daa 0x2c6468a48939126 0x1e242bc8573084a) (w 0x336e09181668f13 0x2a5228dc4990a35 0x8442f54a9583aa 0xf546684d158c82))) (q (q (w 0x263c5b7830699a3 0xf2c2744b6f932a 0x26062b889808797 0x34de1f880911f31) (w 0x176269fc74b1d0d 0x36147674de5a02a 0x12d42694d8589c2 0x19ac56444d38a5e)) (q (w 0x14dc6dc4ac98fa6 0x37a64f18e2c9b73 0x14cc2d7843f0d89 0x26148628de8887f) (w 0x3bea6f4c57d037a 0x18b43fd4e7d8986 0x23ae30188ea8ff7 0x1982013c0270749)))) (q (q (q (w 0x3602137c6c704de 0x9c476146618862 0x3baa138c65f0cca 0x11f40734d8181f2) (w 0xb8408a8df081cf 0x35c22780b89d0b 0xd7419682af11f2 0x7b456140b99642)) (q (w 0x1a3c7d288c7126e 0x224c4a082b7059e 0x38ec53783a30d3e 0xc4445183710172) (w 0x2a6c0ea81250242 0x228c0ea8bbf022a 0xd841ce40b98622 0x23e60858e268d1f))) (q (q (w 0xd3a54dc5951b6d 0x22a46ed4ac39642 0xd861b0834e9153 0x2fbc1a788df1b5d) (w 0xcfc0a288a31642 0x2c8602d841c91bf 0x4266cc11d19b1 0xe7a0c2c3b3030a)) (q (w 0x1ba2713c35d059a 0x3b3e3498ec38d72 0x3b860de857d1a2d 0x24c27ccc5f312d1) (w 0xccc1344fd58a62 0x1b7423588908667 0x167c645446b92e6 0x224608b813c8dbb))))) (q (q (q (q (w 0x2da21e5c5510795 0xb7473949738276 0x2bc43358acc9917 0x16e43e989fb0696) (w 0x9e44984e738a5e 0x16743304fe3927e 0x3ffe4ca88189fd7 0x14bc26a50158ec6)) (q (w 0x411e54788e4a02f 0x416e096811b0279 0x16c2611c55f1845 0x41c0f045b19546) (w 0x1b8e2b886e283c3 0x275a4cfc99f1031 0x41b616a80ff20da 0x2324463907b1189))) (q (q (w 0x42264db8932a107 0x40ec39286731415 0x2a4a84cc1071d1e 0x429e35981870b32) (w 0x1ae42ce817708d9 0x42be1a18dae82ef 0x42c60e985550b85 0x2ad640c8ab512e9)) (q (w 0x78c1f786550279 0x57c03f813c8cab 0x167473c50b3983a 0x15146db4e798d2a) (w 0x289e2a88a26a16b 0x3c2c85fcbd90279 0x35ec09e4d4d9a9a 0x35361888d4ca1b7)))) (q (q (q (w 0x338a871ccd31751 0x328c0cc50e59cf2 0x224c4344ca386c6 0x80e1018a06a1cf) (w 0x281e297853710f5 0x103a875c02f085d 0x2b4c174440f8206 0x20bc414870b0f7e)) (q (w 0x3844a54ad39de2 0x3b3e2ca8ecea1f7 0x4f2581cb0309e5 0x44be6e591259c9e) (w 0x235e32683f511ad 0x21f2899c4a50b91 0x1e2289dc87b0442 0x158452051478dfa))) (q (q (w 0x345c69c8b78a293 0x452e2498d3980e6 0x13a25c3c1d5170d 0x158c7494d599ab2) (w 0x375c13c4e938a9e 0x149c8164dd78442 0x145439181ef0a72 0x12d457988bb0fc6)) (q (w 0x40b6083822104f2 0x3bce1108ef304f1 0xd3a0ccd1310331 0x1cac5bf51319c36) (w 0x47418051538292 0x15cc861515b85c2 0x365e8b88d96a187 0x13ca8b2c0ef2125))))))) (q (q (q (q (q (q (w 0x1aa46fd516987ba 0x433c20f4dfb8a46 0x233a867c41d0962 0x381442e48cf9726) (w 0x45c609d813ca2df 0x2bcc1838c8b0615 0x45ce3ca8a3e9917 0x3b126e7c64d1b9d)) (q (w 0x34ba762c64d08e2 0x438c1a75171a2e2 0x2bcc1a48cf2a1c7 0x45c409c8d2e99e7) (w 0x3c2c61290daa2e3 0x72c540812106be 0xdf40dc836ca1b7 0x3fc45df51758b06))) (q (q (w 0x4346794ff19796 0x30bc6254cf381f6 0x40368068d229897 0x45de29e810115f9) (w 0x43028bccaa71189 0x4306250849b1d46 0x45ee1f98c2f0839 0x12b2874c00b21d1)) (q (w 0x105c20e844b00f6 0x12c02b90cea2fb 0x3f845988624a19f 0x4c401f8eca9663) (w 0x447f2403f993e 0x15648258549193f 0x327e00a8c9e9fcb 0x327a825c1d12265)))) (q (q (q (w 0x7448258c130e0a 0xfd460c8aea8e0b 0xff608083fc95d7 0x44ce326859f1565) (w 0x15e41ea899319a1 0x334600890e89327 0x15ce2b985251b4d 0xc1c645862d1fa1)) (q (w 0x43a63218f8a9b4f 0x45fe07a81051e0d 0x31043698511193d 0x27ec5a751818d66) (w 0x153c2b18c9ea307 0x1ddc395814e8a9f 0x152c2ae8c9e8ac7 0x61c46b90970a97))) (q (q (w 0xdf44da8ad6a30b 0x384441751878b06 0x265e4cb88baa313 0x2bcc313918b8612) (w 0x265c40c518d85aa 0x463e2508c9e932f 0x464646287db118d 0x41e2659d08f1965)) (q (w 0x36ba847cec90e4e 0x21dc0a84a85950a 0x12f40d386f8a327 0x1f8c0f881dd074e) (w 0x263c57987572282 0x2654184820f137e 0x1b6c4eb41a785aa 0x165464f43a781fe))))) (q (q (q (q (w 0x412c2e18ed10db7 0x45061a588d88fc7 0x6d486e519581fe 0xd2413b86c6a32f) (w 0xb546a881a684ef 0x46661b888d8834f 0x5e00b90231fc9 0x1a3437485f10dd5)) (q (w 0x11d45fb45f18b32 0x198469486e5084e 0xc5618a834e97ef 0x28e448982211229) (w 0x7342b650239f8a 0x10c421385bf0b8e 0x434e2a290d2a337 0x1362593cb270291))) (q (q (w 0x2a244eb519d876a 0x8fa8cfc53d0696 0x3a5a11fc81906fa 0x130c86051a18c56) (w 0xf0c2b28b7d0842 0x1a9c25a9002a347 0x469670b88d4a007 0x2e7483080050f4d)) (q (w 0x3834272867b155a 0x1e9e73d83c30c1a 0x2e761108bc104f1 0x412a5e0c69117c5) (w 0x15846e5504b8ab2 0x232c11f834ea34f 0x19828d4ce0d0626 0xd7c1a751ab8d2a)))) (q (q (q (w 0x1dac38c8902a35b 0x27bc81f82190772 0x41c1a1834916a2 0x3b1c8c884b504f2) (w 0xb5446688bf118a 0xd3a481c8c707b6 0x267c1a749ef8626 0x46be79a9136a323)) (q (w 0x2b567068ad511c5 0x40625a810120ad 0x3d7a82bca0f1771 0x4cc6828f5fa022) (w 0x7640e9869f0626 0x1a0425f80e30b4a 0x3d4c6058a270cf6 0x3cd47fb84a1142e))) (q (q (w 0x11e46f645a59c1a 0x46a45dc4f358936 0x46a430691a4a353 0x3cd42df855311a6) (w 0x16543304f358936 0x1692330ce0d0d1a 0x234a2d2cf350aca 0x37cc1a78d21047e)) (q (w 0x26dc46386911c36 0x348670688cb11aa 0x41b279ad0d71275 0x12cc4d9506d836a) (w 0x46bc46390d78376 0x3b442b88599106e 0x74c2aa90b10fc6 0x3cd4469906d10e2)))))) (q (q (q (q (q (w 0xc745078313069e 0x34843468a6f0cc2 0x169644785a51186 0x171c2e188dd1fc9) (w 0x17c4836838f10e2 0xd3c48185991c2e 0x38344658a0f0626 0x1a3434f88c30b4a)) (q (w 0x32122f8c68d1b82 0x28e432c85991072 0x38342f888d31d8e 0x6ec0a645f18b4a) (w 0x38e241ccf4f106e 0x155c36986a50dc6 0x261c19f88391fee 0x1edc528872b105e))) (q (q (w 0x26fc08387710eee 0x208c429837d181a 0x234c76381090d22 0x235431e85a5118a) (w 0x1b8e70688cb0be2 0x2354706823f1195 0x386c1a786e30be2 0x23542d291789073)) (q (w 0x20e446386e30be2 0x17c657188e68b4b 0x2032371c62b2231 0x32ca41cc6fb0e82) (w 0x2322481c1070926 0x1e6a571c5a5037a 0x2a040908c251af6 0x16944648e852202)))) (q (q (q (w 0xd7c8804a818366 0xd7e2d288c91502 0x235441b82c911e9 0x4e44638aa7037e) (w 0x37444478bef0f36 0x3bc6bd8a1110e2 0xd7c1a7833f0dee 0x214c2d288c90a5e)) (q (w 0x1e6e5718a0f0366 0x2a0604181bf106d 0x1bdc07781670f36 0xd3c0d9852f067e) (w 0x2b8c4298a0f06be 0x59a3cdc5a51192 0x1694464811f1502 0x2e2c4634a818366))) (q (q (w 0x59c09e80ef17b2 0x16b446180911ed6 0x6cc2d288c90926 0x23542c185f08b5b) (w 0x6fc41b85ad1796 0x2844438879b1502 0x214c507835f069e 0x232c44781b315c6)) (q (w 0x1694464852f1c1a 0x29bc75f88d486bf 0x23242978e0d1196 0x32a22d6c35f0b4a) (w 0x21b4461479b8fb2 0xc4c1a789032106 0x13341af85ad141e 0x230a1afc5a51192))))) (q (q (q (q (w 0x1f642af8aff19ca 0x15c440f8dc311c6 0x16b644789a70d8a 0x3fdc481c55f1b39) (w 0x1b8c1e9898d2116 0x124c57f87d51556 0x3fac2d6860d1186 0x231434d8e0d097e)) (q (w 0x3e2c4d245ad8d1a 0x231c76d8da90f12 0x22fc3ae878b0b5a 0x16b670688cb119a) (w 0x1f7414987b715b9 0x230c2498aff1af2 0x16b432082190c1a 0x3834465868d0d36))) (q (q (w 0xd2c43883430692 0x86471a90488b5b 0x5344f1825c8f17 0x16e43ee87b70e5a) (w 0xb543c5875d1632 0x16b433486a904bb 0x233445f83490686 0xd3c50785a51192)) (q (w 0x232c1af8a6f0626 0x2d745ad45ad9c1a 0x9ac757897b0fa6 0x19a435486ab04ba) (w 0x223c46688bf0d4a 0x16944648e0d1196 0xc4c1a782d5141e 0x124c7fa425d94de)))) (q (q (q (w 0x23242d6825d159a 0x3d0212ec68d0b4a 0x29044638edb1446 0xbac01280ef01e6) (w 0x232c46688bf05d2 0x4372012c2d51c1a 0x201425984e301de 0x16b616a80250ec6)) (q (w 0x20842309049119d 0x30024d2c7dd0fda 0x231a540c2191fba 0x2c8c2b885791b86) (w 0x1edc5408a370916 0xd241a18b09134a 0x233445f85ad0d86 0x147c70688cb111e))) (q (q (w 0x231a2d6c5330a46 0x263c4d2cdc31e06 0x197c59187f70ae2 0x1b0c1a483431612) (w 0x3834465888f117e 0x124c29985230a3e 0x16dc2b889a49503 0x1d8c3b5898f0fb2)) (q (w 0x230c2498a81004a 0x232c447866f0c1a 0x14cc291851f1c1a 0xf4c6f688c2934b) (w 0x16dc2f484850926 0x2d6c37385710c76 0x118451b826b12f6 0x1dac53587d92092)))))))) (q (q (q (q (q (q (q (w 0x1aac36080250ec6 0x14cc4d285ad0d4a 0x22fc12e851f0a46 0x1694464888f119a) (w 0x232c346869b141e 0x29bc189834f1c1a 0x283c0de835f118a 0x962d288c914de)) (q (w 0x59a12ece49069d 0x17c409184930ade 0x214c5078871106e 0x6f40dc81bf0b06) (w 0x232470688cb0a3e 0x23541af88c50b4a 0x3562189c1b3004a 0x11864298a0f0246))) (q (q (w 0x231c6f190471185 0x383446586bf1482 0x6cc0de84608adf 0x169446483131c9e) (w 0x2324880835f118a 0x14dc75e43138b4a 0x232c31e88c910e2 0x118646a86a71c1a)) (q (w 0x18f4464851f1d79 0x23543538e0d1196 0x16b62d280250626 0x16b42b7812f2321) (w 0x9446a831308c2 0x1694464835f118a 0x29446a59180804b 0xdc439280a718e2)))) (q (q (q (w 0x1a440de899b1d1e 0xd3c08385a51192 0x234c6f988531c76 0x462464840a7804a) (w 0xd7e31e86e08627 0x152c230d08b1b39 0x29c52488c50adf 0x234c706888f1fd6)) (q (w 0x2d3a053c691004a 0xc4a2d6c66f1aea 0x29c46a86c18c7a 0x16944648e0d1196) (w 0x944698e3b069e 0x385c6f188d4814f 0x43541e18c6b1186 0x437a41bce0d1196))) (q (q (w 0x283c4388853867e 0x23245378d9313be 0x3b1c71d834f0b4a 0x223e01288d3014e) (w 0xd9c34f877310e1 0x3274877867b067e 0x23546f188c3077e 0x152c41b8ff7111e)) (q (w 0x16944648e0d1196 0x3b1c4638e3b069e 0x1a7e01288d3014e 0x38344658de31fe9) (w 0x232c6f188c31e62 0x19ac69847739c1a 0x15ec0e18d7c906f 0x15844389057111f))))) (q (q (q (q (w 0x378c46187730a3e 0x232c2d288c90c7a 0x29c4638ec71c1a 0x266a3b9c02511a6) (w 0x21c41b880ff0386 0x29bc6c98c71141e 0x1a7c3b988d50d1a 0x38ec1a780a71d8e)) (q (w 0x1694464802511a6 0x263423d8ab2804b 0x16ba053c6950b3e 0x23422d2c48b0af2) (w 0xf5c3af469f804a 0x21c67998b4e8ee7 0x256a45fc1231521 0x40c0a748c39986))) (q (q (w 0xfa473648c980d2 0x23361e18ede9197 0xd3a0f5c1eb069d 0x1c940a6412f825e) (w 0x157c1e484e891a7 0x486090834e91ab 0x256e248862b15ed 0x21ce218859d10e5)) (q (w 0x3b2a170c2e1069d 0x138c33d84e91a12 0x1aa42918b00931b 0x239c4e48a8c934b) (w 0xf2e09383ca9393 0x2a063228cb90cc9 0xd3a571cdef193d 0x123c20643118622)))) (q (q (q (w 0x23747de4b018f42 0x92417c824c96bb 0x1ee44108b128493 0x38c06f8c4c9627) (w 0x2c4c39b818e81c7 0x7e41a74c018a7a 0xbee17d834e83f3 0xd3a17fc2ff069d)) (q (w 0xd4c1a742fd85fa 0xd761ae834e86a7 0xd3a094c129069d 0xc0c1a743018602) (w 0x4ce17281328607 0x4da095c12b069d 0x4641a7413785ca 0x45608a834e8233))) (q (q (w 0xd3a08ec11d069d 0x4c41a74125824a 0xbe617c834e8263 0xd3a187c30f069d) (w 0xb7c1a742f385e6 0xd661ac834e85bf 0xd3a0ffc1ff069d 0x8241a74205840a)) (q (w 0x82e172820a8413 0x3a21b5c36b069d 0x30941a740e985ca 0x3096619834e981b) (w 0xd3a619cc3d069d 0x2cac1a7436986d2 0x30b6616834e9657 0xd3a5cfcb9f069d)))))) (q (q (q (q (q (w 0x30dc1a74bbf977e 0x30ee61d834e986f 0xd3a61ecc95069d 0x337c1a746ed8dda) (w 0x3256675834e98d7 0xd3a4f3c9e7069d 0x2f941a74b499692 0x3276726834e97cb)) (q (w 0xd3a65ccddd069d 0x392c1a74cc39be2 0x334e669834e99bf 0xd3a50aca15069d) (w 0x22541a740ed81da 0x33ae76a834e912b 0xd3a684ce63069d 0xb946ea4d219d02))) (q (q (w 0x27464e8834e9a97 0xd3a6acce75069d 0x3c2c1a741fd83fa 0x2096412834e9afb) (w 0xd3a68ccd19069d 0xb9478048b19162 0x37567aa834e9ba3 0xd3a6eecfa5069d)) (q (w 0xb948034ded9f96 0xae615c834e9bdf 0xd3a4c5c98b069d 0xb948044df19e7a) (w 0x38d67ac834e9c37 0xd3a724cf8f069d 0x28841a74c319862 0x1f863f0834e9443)))) (q (q (q (w 0xd3a6a3cd47069d 0x37841a74c219842 0x36266c4834e9bc3 0xd3a71dce3b069d) (w 0xb9475b4b3b9676 0x39367f9834e9c97 0xd3a727cfe7069d 0x41641a749899312)) (q (w 0x187e172861e9cc7 0xd3a736c2e52241 0xb9449d42f785ee 0x39d6896834e9277) (w 0x2d20f4c1e9069d 0xb9487c40b585ca 0x3a167e9834e9d03 0x1e9244dc89b069d))) (q (q (w 0x2d2c1a747a585ca 0x362e6c5834e9697 0xd3a5e2c2e51789 0x28f41a74ce999d2) (w 0x3a261728e88947b 0xd3a1e6c3cd069d 0xb9422a4e6b9cd6 0x38ae1728e2a88ab)) (q (w 0xd3a22dc2e508b5 0xb946824e8f9d22 0x3a467ae834e9a0b 0xd3a278c4f1069d) (w 0x342c1a748939126 0x23ae17288ea9a17 0xd3a6c2c2e51b09 0x2bec1a74eb79d96))))) (q (q (q (q (w 0x35366a6834e95f7 0xd3a75ed0e7069d 0x389c1a740b98172 0x1a3e347834e9c4f) (w 0xd3a75fd15b069d 0x33641a742038406 0x1006200834e99b3 0xd3a607cc0f069d)) (q (w 0x436c1a74317862e 0x3b2e7f8834e9d8f 0xd3a01fc03f069d 0xb944664adf95be) (w 0x23364c6834e85cb 0x24a2124c249069d 0x28921a7c92f1c1a 0x24f24c6c925136e))) (q (q (w 0x37446bd4ed5a0fe 0x392c2e7900e9ba3 0x392e72985cf0c06 0x1d6c20583d90df5) (w 0x1b2c3558ea90cba 0x306c205465d8d92 0x47c8004c1b8476 0x1be0378ef69ca7)) (q (w 0x327a76fc9d710f9 0x36ba77bc54d0abe 0x3c064c3892521a2 0x15742af8edf127d) (w 0x183432989149dbf 0x7b4366851f0bc2 0x24942a9893505e2 0x2402781c33f130e)))) (q (q (q (w 0x3c2e0a987290f2a 0xed41e1891500e6 0x154c49a81c31e06 0x21f419f8987124a) (w 0x231c4f781451c6e 0x70c7854f038636 0x24940da890c9e17 0x1cc78589350aa6)) (q (w 0xed428f831b118e 0xb544af84da921b 0x257e7068937042a 0x2492785c66f0bd5) (w 0x243448a83c312be 0x38dc43e851f076a 0xc6c46389ef028a 0x5240c18700921b))) (q (q (w 0x2edc8ab8fcd0dea 0x1774306891500e6 0x18f42f5866f0b96 0x23dc49c81ed03e2) (w 0xc6c463821505aa 0x27bc1a08e0d126e 0x1dd43f4874d0ee2 0xb5417687770e56)) (q (w 0x4604374418393de 0x28ac3598cf718e2 0x2d8a380c8a31282 0x383449b82150306) (w 0xc6c46389ef0e02 0x3c0c48682eb0307 0xb540a2887d1c6e 0x3c2c26a490d93de))))))) (q (q (q (q (w 0x1dd44fd87e912bf 0x1c0431e8b630ee2 0x147c2b08925020e 0xc6c463821513de) (w 0x3c0e1b38e0d126e 0xbac1768ce11339 0xb5449c87b7105e 0x2c3c14781810d7e)) (q (w 0x24dc4f7863d1146 0xd9c4ef89411c1a 0x41c4548924933b 0x3c0c5b1899d01de) (w 0xc6c463821513de 0x376a454ce0d126e 0x38dc49285611376 0x27bc0a280ef020e))) (q (q (w 0x1b4c2e89066933b 0x136c4924b0f8dae 0xd9c587851f0ac2 0x1dc44fd899d076a) (w 0x3c0c4868b0e9e07 0x2944131877114a2 0x27bc16a899d0ee2 0x24361ba89a884c7)) (q (w 0x27bc16a82630611 0x24dc18d88c7042a 0xcfc0c142639c1a 0x22a443e8e3705d6) (w 0xb540a2877114a2 0xb54184826313de 0xc6c463821513de 0x22820c1ce0d126e)))) (q (q (q (w 0x8544f7826385aa 0x383449b831b118e 0x197428f8f009143 0x240417382bb076a) (w 0x1d343ca8b610476 0x24e43b887751342 0xb546a8821511ee 0x40c0398e0d126e)) (q (w 0x158c18442e781e6 0x1cac173814e8ac7 0x85416a83090eee 0xb9e0398e0d126e) (w 0x1f8c2b888e71281 0xb9c49a85551c62 0x2edc1618841039e 0x24fc45089d710fa))) (q (q (w 0x20bc3ba874d0306 0x27bc16a83090f6e 0x24dc18d88c7042a 0x172c2f542e79c1a) (w 0x250476f863d1926 0x18341e18e171b0a 0x1dd43f482e7122a 0x8544f782d50612)) (q (w 0x383449b88a10306 0x462a173c31b118e 0x245232ec21505aa 0xb9c492865d1b82) (w 0xc6c4638e0d126e 0x2e793de 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,207993875794555023565875363844),(5,119860593524869),(8,119860593524871),(10,119860593524883),(11,9408960997607634895005),(18,16711483432),(19,2804229396311583113222),(21,567635518703615654761033194116099912826885),(25,68009936495049693761577108),(28,116561655931021),(29,139649050722388),(30,8560307180278673342613),(31,990909028358987828),(41,13825794191),(55,10330505473189151449105),(58,6003771518439443305990304754089988),(83,1148557007630516431),(88,8301958159064376705157),(90,1139537709519003701),(92,75263528166606880148996148),(96,36391186522030295863961056291794813060),(103,7637744768020833730696),(110,15975249690491451768851),(112,138555177050236),(113,1148541614467227795),(115,126457260597391),(116,12013756469),(117,9076816015442857910427),(118,968358592548855860),(123,262463237855265752723526688774),(128,3394592769461329272849),(132,139103322169497),(135,15717068780756244143063044),(136,46525130010744942251767831227258896409),(138,84122639949876),(140,86321663205428),(142,117107988783156),(144,86321931657268),(146,84122639835188),(148,117108257234996),(149,86321663090740),(151,117108525670452),(152,117107988668468),(153,5756068780064155664437),(155,7822122130718134927413),(158,9798992004),(159,14362542231),(160,3449191),(181,1148541614467727558),(182,47189744013587044282383003896950980625),(187,5172559208745083154613084496306308),(193,9335174015264408387609),(194,9076811512392852275335),(195,163),(200,62870636581021727692275848),(204,41875225674209645930340890209701494924),(211,68627642574071256218776735125933989913),(214,423372453188993050),(238,6287809437951726278513988089298948),(239,76776124611458376775385220),(240,4612122914324513988633),(241,1040449724912705683),(243,31133049971391630768676889),(244,117108928356404),(245,1013428127953821748),(249,1315079681447624741),(250,1315075283132653572),(251,1315111018065862660),(252,95119098552372),(254,1008923425862000692),(255,11342749748),(257,846771847970201652),(258,11611185204),(260,11074052148),(261,774711505958502453),(269,3800358069446904061959),(270,262474118076930293647676858374),(272,16979255381),(275,105014636109975),(276,126455515512999),(277,126455716831366),(279,3468379745757778223129),(280,911234490275600572310266429481),(287,69827377815605),(289,70426718155570332015206548),(292,70124191552762044386181172),(298,37480611392548597035008028),(300,139099160911924),(302,136903493099572),(303,68010194884595608055971974),(305,20737073190),(306,5172583969359073119696188846784646),(307,4612100396326377136153),(308,102266259734690),(311,114861530230045052840542253),(312,911157118285149348113598971920),(313,628950012817080541043446350025),(315,114859316620756203868667949),(316,138546787311701),(317,463924093772177440),(319,66800826099900788803485832),(322,7637744766371566289032),(324,918838238302544004),(325,138554371514557),(328,202315508604967),(333,14093884496541143916583),(334,1612345296145604655),(335,272377942098479825194458595342),(338,62871743399174749788635270),(340,83573018345605),(341,1540300898059345990),(344,9408979023552426246306),(348,631421661655156520460951388212),(351,1139538264241840329),(360,102816216842384),(367,12550823988),(368,12013690932),(369,76776087812551869449257115),(370,70125815064418157159718965),(371,9187586551875849863193),(377,101716839407668),(378,153935184896025),(379,5071211535724672348083226605297716),(380,101715899752500),(381,846777896962129972),(382,846777896961998900),(383,828760198978109492),(384,846774597487591476),(385,846777896022474804),(391,12416524340),(392,12416393268),(393,69826371133493),(394,136901614182452),(395,136905707692084),(400,124826276807624029391618052),(402,20804247611),(403,127008023060646),(404,436896998114082854),(405,15237560078127516311578),(406,105016045478050),(408,66498963579883003948712076),(409,1130507421997170850),(411,138003139313814),(412,136904768676024),(413,1148553159809392795),(423,14227914836),(425,12685107252),(428,103916399468596),(429,4686022494356817559590),(430,12684992564),(431,572013784035098656),(432,16980090932),(434,9335115471769801638038),(436,1139511872674177076),(437,139100905775156),(438,38387896215219308503482400),(439,226506778181712),(443,210015244501051),(450,1148555359906750654),(452,29319919527918515348176916),(460,7010609525906457469073),(466,2804229396311381688324),(467,4611924736697375596552),(468,767554864027475881299072589828),(469,3800466176182281740329),(470,887298196832829572),(471,896305396087570564),(472,950348591616016516),(473,1108009218089869447),(477,1459208065542299652),(478,1459212463857246212),(482,959382182840967301),(485,1013427027905290373),(486,1062973770631782452),(488,7379368705414207340568),(499,616554589065216422738263351321),(507,999917328669024391),(508,9076838540037728886919),(510,37782141979272090424156185),(511,1035941177416278150),(512,905316444706906164),(513,1035945575865442438),(515,89463204195910830438817830),(519,2150158270771006118239077379776518),(529,3468379745757778149401),(530,15053020595190753755202),(532,923326993851793540),(534,14093884496543895789647),(535,932334193106534532),(537,1531292598890307652),(538,188024743452742),(539,1261054626585796616),(540,14020088513048997437500),(543,114860939934234693262360653),(545,15385147574503101579341),(547,1052281677784264068520481103889),(554,1017926227003023413),(557,8080633278767754698805),(560,990911779219087566),(561,2576175536713918129828537909510185),(562,1585320400517718048),(564,572004986734059568),(565,519972560685230347577418159904106148741164),(566,7933005284632488460420),(567,128452427041132916653998094),(577,16040190086),(582,12987070831176427577376),(596,623997043697243934864904429768),(599,123159329702032),(600,1071984270166769830),(610,1108003719121936531),(612,14094852773211955454014),(613,9150274191577006022788),(617,12544348973408069525572),(632,1121500771558596660),(636,122060220711062),(639,1013428127551529110),(645,1139548159376588957),(647,126035128804232467466305562),(650,27808503967451399732797460),(652,130302598054029),(653,193520556802065),(660,1139538263839187145),(666,1585320400316006429),(669,5172623587672345500868573914349703),(673,2515281262251981731506388558430236),(675,1400666217383370781),(677,139103053717710),(679,139103053660317),(689,225200873767337992),(690,123709756711113),(692,1135030266232471708),(695,1139530566922313934),(697,436899197472735261),(722,1585320401323089999),(726,59489849093114648443328964158361337862),(728,1967626492090027840564525147619357),(733,628950012817067022544358531218),(742,16913375373),(755,945889557857544497984099115047),(760,38388006922706997926920272),(761,572013784035156009),(762,76775866388575340004491462),(764,1117003217700716560),(765,1144045711421718729),(766,9150490364358582894632),(768,8560212598639050236040),(771,17047683159),(772,76169705905376451137118295),(779,8301994201055266668677),(783,9335092916379678318617),(784,106397573627091220791820296),(785,1116994422614433833),(786,12101424440460393652249),(787,262463237744544753136515039236),(791,37480722203628425615786028),(795,139102986543277),(796,138554371571884),(803,130857387614409),(804,572024229797994543),(805,13503584176538181550126),(808,1013431976714690761),(809,29319845655349634978226196),(810,69823399119555766512722052),(811,131407076245678),(812,9408979014756534509774),(813,4686035998007800537108),(816,140204444491995),(817,76170813038785297184989271),(826,1878068121400131634),(839,1139515171678715956),(844,1010265461440143035058579062816),(847,1376296),(854,1720444884026613847),(855,1720444882952626235),(856,72238003631869661215703088),(862,126456656355462),(864,69825901371445),(877,1148541615004565708),(878,1148554259388358860),(879,626465669999464010162294161432),(880,572017632325795872),(881,812186593374775202268605653062),(885,140203706269886),(886,963868736682508340),(888,15827698255900113534995),(889,12618969118932975935529),(890,1787965337157812228),(891,4612100396326377136148),(892,15237379927543069704211),(893,1823994134176776196),(894,1842008532686258180),(895,4686036011752367030332),(896,9335174015264610041942),(897,15385147558008749203476),(898,1013430876867109009),(899,463922444504735785),(900,37782326446705681499455508),(901,3547445),(902,194070312575046),(903,51177813408810595619684113652467777542),(904,3350797),(905,3481873),(906,3547409),(907,15827675737901775355923),(908,1751958533056086060),(909,15385147574503235821645),(910,14352044320389790793794),(911,89471283784231328468238340),(912,1612345298024710185),(915,2892057),(917,3514649),(918,3547417),(920,3350811),(921,76775866352537745550262422),(922,3514653),(923,3547421),(924,563003283292266521),(925,3547423),(927,3252517),(929,990909026278645893),(930,252559716987521837668862312452),(933,2892073),(934,3481897),(936,3547433),(937,14499618272979467206722),(938,10330361346456203501573),(939,1783483730447679532),(940,14942340130748496445506),(941,1819512527466643500),(942,1842030525603495980),(943,124825649582289029129879566),(946,2213848007115335213076),(947,1585336894333091872),(950,2150190453584585897409895756611588),(951,2693503884329522348057),(953,1022571721710216170903888797710),(956,572013783833624614),(957,129661352860747545828704270),(958,940872212773663045762414903324),(959,89767428002753391838396436),(960,3350845),(961,4612149942521160179785),(962,3252549),(964,1010265462141159845005101645856),(965,56631425908783),(966,26643054691),(969,3023177),(970,3481929),(971,272377942061635888737165819929),(973,1932097572160774176),(974,17114800297),(975,14610298737421724516418),(976,1711436586065436741),(977,1135034664614502596),(978,5111741692610174654446929762885685),(979,616558824954687050855830724756),(980,963850593599782998),(981,1720444885033271375),(982,1013427027301343385),(984,15385147558010427047996),(985,1261061224729354257),(987,3547447),(989,2810153),(991,3449175),(993,3800421137436625059881),(995,1008886589873487968),(997,2515281262251981731508037960089628),(999,572025878461734974),(1004,3514721),(1005,3210116313280722411545),(1007,37782953658532082641051652),(1008,1148557004543000628),(1009,9408852908465047445649),(1011,1139534415078768788),(1012,3481959),(1015,4685909893919564873760),(1017,76472860084835697019748486),(1021,1657393387718156329),(1022,3481969),(1023,51177427936563469212387987540404125700),(1025,40136738021393),(1026,1860053722890649650),(1027,51177427936563469212387985891740778502),(1028,136354073264332),(1029,123709823385695),(1030,93098061391700600899706884),(1031,25703202869),(1032,69827377684533),(1033,1148541615004549255),(1035,209464347951152),(1036,20804788277),(1041,139103322202327),(1042,959367887042273332),(1049,85771571437601),(1050,572025878663061566),(1051,38387453493361539474415648),(1052,6247192627680624563893411040509956),(1053,238710573607624723),(1060,9297807599672186118169),(1063,463918595274326057),(1064,14021056788617746817097),(1065,851233659443978265),(1066,3579082725447983898644),(1067,14942340133497879494722),(1074,119988322751631005075972102),(1078,16711868617),(1079,14942245541958624911366),(1080,462801633149624998881082190203459379568646),(1081,9408947489558740263112),(1083,14647043593583743614985),(1090,1711436585125765173),(1094,1139534414541717664),(1095,38387453493360439626801177),(1096,959350843269759108),(1097,138548733771828),(1098,1139547605661024308),(1099,9187491975733852708988),(1100,623989487689469876100127727749),(1101,120960574447668),(1102,101165807673393),(1106,75263823593770421912248452),(1110,1148541614467752086),(1111,1860031729637761043),(1112,140204444549172),(1114,114860570999345522154332230),(1115,1400689310013571110),(1116,9408960992110882447510),(1117,10330559527381406916633),(1118,4686035998008136040480),(1119,959382182841000089),(1120,5801031618345267205181845159518225),(1121,1657495092543873071),(1124,1261048031395127301),(1125,7933032307332046069895),(1126,9187469457735715815476),(1127,517249969381982002508687944186045084901422),(1129,228700566265876),(1130,117111746961556),(1131,140203236450511),(1132,34088887427092),(1133,1121506268646277172),(1134,140202162659535),(1135,11364158223640867553305),(1136,1148555360644874446),(1137,1121518367436087494),(1138,9298280526568509481108),(1139,1720444885033345118),(1140,7261357683377394136913486696366124),(1141,76170849990860926656774197),(1142,12986944728738600034321),(1144,8560307176430450032776),(1146,9408668236691203661977),(1148,1387177410411536413),(1150,32039670540121858879045636),(1152,1477234008990973960),(1153,968391031631937693),(1154,3394583752916427022356),(1156,136349240836228),(1157,32154218092819401747196446038640175946032054583300),(1158,51510160965148391766219091156899348486),(1159,436896997912944672),(1160,29319845686892426971840520),(1166,202317522141229),(1174,139104060448925),(1181,76472860107360295179190325),(1187,1612356293946564646),(1192,1860056472005361702),(1197,4612122918173945593888),(1199,886467830881747137868582928404),(1201,905332389907071057),(1205,12581143382363686453321),(1206,238048294379556),(1207,37782510954692559136620569),(1208,92914571714612),(1209,1040449725516685447),(1210,210015244755038),(1211,188022797295701),(1212,114860497212369227316109380),(1213,140200551743650),(1214,1720444882952806462),(1215,3468379737510031597588),(1216,8227639708527095914504),(1217,436896997308571656),(1218,188022998622278),(1219,1387155418501259289),(1220,959370086669557812),(1221,97867072217140),(1222,963886881309032532),(1223,3383639),(1224,3468379743010341568520),(1225,436896997912944648),(1226,3383607),(1227,4685855840826284122137),(1228,18858098738),(1229,279252316102795284),(1231,69827377766453),(1232,3416445),(1233,3121505),(1234,4612122919274396745760),(1235,37783433354953239219109920),(1237,11474446831480069406758),(1238,140203706269907),(1239,2150190459932442673652468245798932),(1240,154487692648530),(1241,28412966863747914834059281),(1242,194072325898302),(1243,1040471),(1244,188022797295667),(1245,138003474981012),(1246,1139547610023633044),(1247,20804255797),(1248,140204713017564),(1249,1531274456680013844),(1250,1148539965200285846),(1251,3383679),(1252,38388006922706997926600733),(1253,572025878327517244),(1254,188022327517254),(1255,8523538517),(1256,968391031362986036),(1257,3121521),(1258,4686036004056188289104),(1259,11363757328498918924313),(1260,9335174015816044159133),(1261,1121513418694115409),(1262,139104798736604),(1263,140204712886460),(1264,3800443658184346378260),(1265,153933775577093),(1266,12416393256),(1267,140204712886324),(1268,2892087),(1269,3137889),(1270,38387896242242555669512224),(1271,16711622708),(1272,3023157),(1273,64987179143083960426365063),(1274,56630687875110),(1275,2548021),(1276,963883583378350223),(1277,3416405),(1278,136349105791001),(1279,1062973770363863209),(1280,4612068869477637496852),(1281,240188780772717486580317814801),(1282,29319919527919614859722784),(1283,954848891298914397),(1284,15827743316089871400992),(1285,1878030185027371028),(1286,139102516814029),(1287,12415467544),(1288,68725181423645),(1289,14094852773213029253207),(1290,139104999931956),(1291,1013427028241260745),(1292,140204713017532),(1293,999917328266346631),(1294,9408852905719019782279),(1295,689132662241525788),(1296,1112492474402766900),(1297,6912925703),(1298,954868135906754644),(1299,1013427027905683604),(1300,1387155418031357977),(1301,136905774579798),(1302,7379386762146062336052),(1303,210563859578960),(1304,3023207),(1305,1116976830227316788),(1306,10939588632),(1307,262470492037476332793191841836),(1308,16711868600),(1309,1148541614467727495),(1310,959370087072161844),(1311,1477220814515675153),(1312,120960709206164),(1313,9335043396581027332258),(1314,18135842811238431282331656),(1315,1148557009710989502),(1316,1148557007630491810),(1317,1139547610023633084),(1318,1044947826982305928),(1319,105015844151461),(1320,3416373),(1321,3579091736498750930976),(1322,4612068869479248314397),(1323,25692699261630871540932613),(1324,29319845709414273399390228),(1325,959379434061930643),(1326,3514709),(1327,140204444549304),(1328,9297843613625530097688),(1329,9298280545261616537801),(1330,954851641957023828),(1331,963858841211764822),(1332,1013428127148482695),(1333,3383655),(1334,20804255763),(1335,17114800312),(1336,1148557008301629628),(1337,4686036005155095838768),(1338,4685968442363652587568),(1339,4685936917166260994096),(1340,60755828093969965861945479),(1341,1589875680345833559),(1342,20737146930),(1343,20737146933),(1344,14094969866804146077743),(1345,122607224619151),(1346,209460992057364),(1347,37783433305389451108917273),(1348,1391681012522254396),(1349,37783433282875301464145940),(1350,14020097521897922011165),(1351,959379434061930644),(1352,117112082866324),(1353,9408979025751449460898),(1354,905324690440110225),(1355,118211795386501),(1356,3121463),(1357,1148541614803345561),(1358,67103426737414140121596054),(1359,6789122481387425824901),(1360,1044959372659728548),(1361,13023838211936069525533),(1362,129757943185445),(1363,69827377684565),(1364,38387896242240905932324934),(1365,3449161),(1366,7785431311701242953865),(1367,3579082721602243395592),(1368,4990005140189343627692524196593672),(1369,1148557009711120606),(1370,69827377741877),(1371,572024229194014758),(1372,900803498021822473),(1373,102266460979345),(1374,64987400661665223802011784),(1375,95668719894569),(1376,1135034664614461636),(1377,103915527094324),(1378,163284859355184),(1379,1661854653530554404),(1380,1589839394113216572),(1381,1589839396126556220),(1382,37783433305410893599178784),(1383,18858000422),(1384,103366441443361),(1385,2576175537922622588514282166984740),(1386,75263934305761164495749280),(1387,1585336894332993561),(1388,15238055566999756218455),(1389,846778996876419232),(1390,170428463489062),(1391,101167016550452),(1392,959367886237016214),(1393,1139531666635210940),(1394,572025878663102544),(1395,3514711),(1396,391859901523542054),(1397,609138741206458775317956386984),(1398,32039854985043498058162180),(1399,9335160511064878801074),(1400,12544222866021097578525),(1401,67),(1402,1711471770773463132),(1403,37782916796576829731733536),(1404,138554371571901),(1405,7859141721853539688500),(1406,37783433354950489835978772),(1407,1585320401322975264),(1408,114860054490519153861533704),(1409,3579091739247999762464),(1410,1148555905367113890),(1411,423386199231971366),(1412,33551491928950896100589612),(1413,1333088032240377873),(1414,1585320401456799761),(1416,574472488588427835350440443989),(1417,15938549880221713530900),(1418,12101501001654193168409),(1419,8707908162163903733966),(1420,15053020599039849799746),(1421,1544788003401547844),(1422,139653010940109),(1423,1711436585126035539),(1424,8560194581489681236103),(1425,4058770138308480204832),(1426,3984933619668022067232),(1427,2213847997219260760072),(1428,7379400274594278998037),(1429,828760199582089268),(1430,11363577184513824161817),(1431,572003885477265433),(1432,2951807851952473317396),(1433,572010484694687769),(1434,109960827248721),(1435,8117414155484079988869),(1436,29319845686869884097691656),(1437,139103724445748),(1438,1720444882952634419),(1439,170976205807624),(1440,279244069765586952),(1441,56494339984085082871243868794341441542),(1442,20804788262),(1443,1261061223655571464),(1444,103912170749980),(1445,70427788251386837885681716),(1446,2433305),(1447,841831266642862133021270769670),(1448,391858252256002086),(1449,139104999809181),(1450,37480611401557445557133340),(1451,3394583760613008416788),(1452,27808430166941764950327304),(1453,1148555360644874430),(1454,1148541614467702937),(1455,4685936917165052960809),(1456,10920936402532599889945),(1457,20804182054),(1458,117112082432093),(1459,117112081981461),(1460,1040449725516660871),(1461,139652338819167),(1462,1044959372659425413),(1463,227054990180414),(1464,1878069772278399068),(1465,10330415389651463372805),(1466,1711436584052031539),(1467,1878069769794920477),(1468,2951807853051380965384),(1469,120960574455941),(1470,120960574963913),(1471,15790975927630359339028),(1472,136905708339353),(1473,3800466180030908145696),(1474,1544788003401547784),(1475,7674534665130284777605),(1476,554659404659050867546205044872),(1477,423388948346871828),(1478,15385147558008749203492),(1479,1261061227682373657),(1480,990909029500035219),(1481,1711436586065240109),(1482,31133418946815949248544841),(1483,62569327638966539927036037),(1484,7416419872882147139732),(1485,1139534413132218525),(1486,1531271707766267924),(1487,828760197904244788),(1488,4686036004056188305456),(1489,959382179619610757),(1490,2150175607069564678944540112306220),(1491,1661854653530554376),(1492,118211795779732),(1493,572025877857476637),(1494,9372080965826292457557),(1495,4612235505416387600413),(1496,68312426258419626032734356),(1497,14508622639543973983715336),(1498,22064409012135406325628945),(1499,10920801280799883444249),(1500,16711753912),(1501,572013783833829449),(1502,1860047126156468294),(1503,7010591499412246241332),(1504,1121520016971980998),(1505,12544348967910376710169),(1506,851272699623800885),(1507,93701159931590116928561193),(1508,136354475008087),(1509,9408686255487759679633),(1510,486428896494166033),(1511,1477220814649696264),(1512,38388006841633956014825492),(1513,1720444884832018526),(1514,12544348966810663755796),(1515,3137895),(1516,7933005276386017091719),(1517,66497856833787026402869393),(1518,631419243840446821342454792354),(1519,631424986975923723882617634960),(1520,1040455223410835663),(1521,1108009218089869510),(1522,77076068485420169552887860),(1523,3468379719917845553172),(1524,900799093062967305),(1525,38388006841633956014825497),(1526,1261054627659587589),(1527,103915527094429),(1528,129757540024389),(1529,8301863592269435912349),(1530,24181209932196912868524040),(1531,5172638446277916349715311008317596),(1532,12101501001654193168391),(1533,124257968726189),(1534,74357719596928504702484630),(1535,210023767433310),(1536,37782068079683264107937804),(1537,828754151395762311),(1538,210015244755031),(1539,572025879065714726),(1540,235847391846420),(1541,1013427027905683616),(1542,846777894210412596),(1543,139104932528180),(1544,1144051210187161672),(1545,1013430327111319709),(1546,7416419867934143488133),(1547,1585320401255964704),(1548,74357498236005667501834391),(1549,446499651826177397732060062507843207897096),(1550,7416311779893550694533),(1551,828750302635278469),(1552,9334881253798960111668),(1553,76171440372250674405605533),(1554,959382182505422900),(1555,124257968619629),(1556,1035944471051493460),(1557,1035945576267300947),(1558,841874185760249485565018914868),(1559,9076843046387410083975),(1560,9334881252699649769524),(1561,968391031027605556),(1562,4686036001306805141552),(1563,1022420481855488052),(1564,1477220814515478536),(1565,1022418281489924148),(1566,1139527817807241268),(1567,9408965512751396298927),(1568,140204712763580),(1569,1148541614467629206),(1570,3800466180030908145689),(1571,12101424440460393652241),(1572,101165807689789),(1573,74357498236005668173193351),(1574,1148541614467727510),(1575,14362534021),(1576,1657394489109307440),(1577,684626311486185496),(1578,1134986279256465449),(1579,954842291477291049),(1580,6494006103054195196039),(1581,572013783833550889),(1582,900799095143538729),(1583,139100905914530),(1584,9371513496330056687701),(1585,1585336894333091865),(1586,995412629462950021),(1587,1914069978504830993),(1588,9298280545260207153348),(1589,8117535783463230349364),(1590,1720444885033402430),(1591,1396256088727994491),(1592,1148557009710866622),(1593,138004548583588),(1594,1139540462862368932),(1595,1135017618358567045),(1596,124830999840723207845503046),(1597,210027525693534),(1598,9150566960191495544977),(1599,3023129),(1600,1117003218305556617),(1601,136351925542928),(1602,1148557008100319422),(1603,11363757328497979400217),(1604,314466089898014508338383159316),(1605,11437458741348236861444),(1606,9408979024651467866300),(1607,3394583749617892139028),(1608,210015244632161),(1610,117111478444084),(1611,779206857906569349),(1612,1148536116574019785),(1613,9408979024651333779644),(1614,990909029500002356),(1615,14631420108),(1616,170427658084359),(1617,56221433906192022104064140),(1618,196821105041475),(1619,53199119357155448965939336),(1620,1585320400853245984),(1621,1261030437799796743),(1622,202317320953929),(1623,1261048030589878297),(1624,544759510679549847462585974924),(1625,37782510914157412301873172),(1626,1711436584052031547),(1627,1711436584052023325),(1628,103365435621428),(1629,1477290084553793544),(1630,88520954478620),(1631,1040453574143418569),(1632,1135030266232430748),(1633,1121499673254854708),(1634,140202431144134),(1635,9408979014756333183182),(1636,8302016735000147902669),(1637,65894131933376791251583111),(1638,1585388571379499040),(1639,990910129817288852),(1640,981900731069595794),(1641,7268863942936511954996),(1642,1040449725718405270),(1643,69824827531317),(1644,9298118361792853803060),(1645,7859141725703172726920),(1646,14508622630536774728974344),(1647,8302025711409318494260),(1648,210015244632123),(1649,76170591758968490734878868),(1650,8043748802220925706402),(1651,194065949990920),(1652,117111142899764),(1653,136903627317300),(1654,14647097636781151133702),(1655,1139547059999326365),(1656,2951807851951869337608),(1657,309517049491786097645614063637),(1658,571978045544669192),(1659,140204712648866),(1660,69827377766438),(1661,122408425186410819356295234),(1662,119688342092277903713206338),(1663,1400637077976154120),(1664,1771072099553707761672),(1665,911234490275600572310131965998),(1666,702645114753835061),(1667,1261030437329993735),(1668,136905708339252),(1669,1130504672546816052),(1670,9076798001593969721415),(1671,3579091732647238639624),(1672,29319919442325929816432660),(1673,1711436584051908637),(1674,1612345298024521769),(1675,29319919473868719998107673),(1676,7859209280796557885492),(1677,13614134027244725207072),(1678,32644576221334235246886944),(1679,9371846778646071795753),(1680,7859141735599247138868),(1681,1044949476249747589),(1682,1108009218089869462),(1683,29319919527918515347783700),(1684,9408965512754081022158),(1685,123314344747336099095494722),(1686,7564070402610823307400),(1687,8523395679379461947524),(1688,38387896273767753061204000),(1689,1720444885033402462),(1690,66498484090639526938181777),(1691,532374972757682964120619630737),(1692,4990005140187388196255666880643097),(1693,170431214927879),(1694,51509735027119074660946957828498800644),(1695,1589793210866278417),(1696,1076486768202145926),(1697,119859250946199),(1698,1585320401457348681),(1699,74659729605326637284753460),(1700,1013428127551529120),(1701,8560239617486022017077),(1702,968384431541919796),(1703,1139534415078654100),(1704,11363757328498919055401),(1705,233653603532848),(1706,4990042279903893536822650238845076),(1707,122060220711091),(1708,990910129816936500),(1709,15975623494759893843988),(1710,14056855885013754445856),(1711,188024743510103),(1712,3579091739247999860768),(1713,4686035996358868451388),(1714,38388006895683748747452445),(1715,37782510954692559136620573),(1716,9924825746548594450498),(1717,1657384043010195473),(1718,1261061226876837905),(1719,136905708085432),(1720,124255820685381),(1721,609136020496080754009288392838),(1722,1612345298024783945),(1723,1720444883556876350),(1724,4058720595962860273696),(1725,828750302635262087),(1726,7932928701997742448692),(1727,37782510954696409709248544),(1728,17613995112392062015314716584002502660),(1729,135805256892580),(1730,616564265379183795058802753589),(1731,9335043396581496996000),(1732,1139527816062410804),(1733,130305819648052),(1734,1108003720128938134),(1735,120960574890132),(1736,1540287703718486089),(1737,140204712829085),(1738,202322018680940),(1739,6936846556150277352340245801615364),(1740,9408979024647776108616),(1741,871574170705340008386020433945),(1742,120960709206212),(1743,1477220814515544081),(1744,1148539963522293935),(1745,4685936913317970386952),(1746,1139540463198052540),(1747,940928126220072593253959278596),(1748,563003285842878496),(1749,4612122909927339950112),(1750,1126035162276708530),(1751,169328817643540),(1752,170431214952489),(1753,120960574963845),(1754,1387137825576951828),(1755,123709958095001),(1756,12987070831176628543513),(1757,1261037034869596185),(1758,262463237744567271133242507268),(1759,12544222866020157857817),(1760,16712122569),(1761,9187478468785342161058),(1762,1585320400450560032),(1763,193520556818449),(1764,436899747228958749),(1765,990909029500035205),(1766,9408884439714182586569),(1767,1148544913673674942),(1768,64079857562056183929430069),(1769,113262516625542),(1770,905311496300437556),(1771,53332153114649),(1772,529901208557726609681908179077),(1773,139104999874717),(1774,1112492474402897972),(1775,1121512867796861012),(1776,1121512868870955060),(1777,572013784035156041),(1778,1135034664614600900),(1779,2039977),(1780,6937277362911205783909408464011289),(1781,10920936384940078211079),(1782,1139534412595273780),(1783,8264825944947502260245),(1784,905316444706766900),(1785,16711868569),(1786,414379000178581529),(1787,38388006895683748143300637),(1788,1013422626637553797),(1789,4612122919274396909628),(1790,117112082899092),(1791,1148544913002610895),(1792,139101979844796),(1793,66496823744056356223737996),(1794,16712007833),(1795,17114800281),(1796,101166882226239),(1797,1878068121400131637),(1798,2040039),(1799,12101501001654193168401),(1800,29059178549),(1801,1013431976714698909),(1802,123709353992340),(1803,17114800360),(1804,572025879065796649),(1805,702645110458195989),(1806,1108007568553951367),(1807,9076816017641746686098),(1808,16712122521),(1809,990910129816969369),(1810,1121518367436087431),(1811,855779047694802996),(1812,628947897455209185317934907527),(1813,584376010969011970168549867573),(1814,262474421489161483201370275844),(1815,1108003719927357575),(1816,123709958095005),(1817,968391031363133587),(1818,1148510824584970292),(1819,7895909108658213396501),(1820,75868581696523863821312205),(1821,16980582452),(1822,8560081976655523029127),(1823,1139528917520589001),(1824,1139528917520195737),(1825,572024229798068262),(1826,8560329692229227577479),(1827,138003609215111),(1828,139099563622452),(1829,9335092943325028974645),(1830,9335164991570600730676),(1831,1044959371853865012),(1832,117111478452371),(1833,59243416400322270162124933),(1834,140201759989950),(1835,209464347910182),(1836,153941627314184),(1837,227055460081702),(1838,7674750867053080682629),(1839,123709957996697),(1840,16712122537),(1841,139104798187572),(1842,170431214927913),(1843,1585389670891126816),(1844,118211795820692),(1845,70126036425325599721046068),(1846,9334737104521325355032),(1847,1585320401323089945),(1848,609136020754357694537387278470),(1849,37782510914157413711216669),(1850,1062973771168653364),(1851,120960709206217),(1852,140202431144086),(1853,117111478493331),(1854,990909029499961491),(1855,1139534415078768836),(1856,5756068781163868618805),(1857,9335178530960543686844),(1858,846766900167999540),(1859,1333088032106160145),(1860,92370050850869),(1861,21104030009140724628202379155176013868),(1862,7859249834636969386117),(1863,86321663098932),(1864,846777894948618292),(1865,9335047913376740253780),(1866,122608030015634),(1867,314468809833471633322033012780),(1868,8560284658432313163912),(1869,38388006954232195318513696),(1870,15089819494550180372486),(1871,15385147560759206117436),(1872,981897982155882520),(1873,1013429776953188487),(1874,227055460081726),(1875,1139528367697231896),(1876,4612240021110173220910),(1877,1585320401457192977),(1878,1008928926910300366),(1879,15385147558008279416877),(1880,16040902799),(1881,75566055071188231870718099),(1882,423386199433396277),(1883,950360687451996212),(1884,3468379745756368805908),(1885,3800466176181677662233),(1886,138546787024920),(1887,959370085729984564),(1888,1932097572630618137),(1889,1148553159809654974),(1890,77078097838970448727629990),(1891,968375085491757108),(1892,10330613552982870097937),(1893,9408668228994487951412),(1894,188022998622293),(1895,1148544913673773246),(1896,123709823770784),(1897,136903627571369),(1898,139654621478997),(1899,140203706007647),(1900,954848886466486293),(1901,463924093772226592),(1902,19931742246),(1904,3579060207452598640665),(1905,9408852908468201922720),(1906,1612459097813557295),(1907,1013414382112473241),(1908,17114800329),(1909,262463237744553761983627837444),(1910,14093884498193163231319),(1911,4612077878327770497053),(1912,14093884498193632993367),(1913,1531277205459083284),(1914,12987070831177568526409),(1915,121510330744989),(1916,16711491737),(1917,990909030104375444),(1918,136905707946153),(1919,1139531666299625660),(1922,1148538315932745878),(1923,462804790350056340991316879557594156417028),(1924,20804059155),(1926,1013411081496985736),(1927,139104865665236),(1928,911161349673136999998436245570),(1929,1116978477884252253),(1930,436896997510029337),(1931,122060220457095),(1932,122060220211335),(1933,1040455223679312073),(1934,22951977047),(1935,2576128491667288936085707345477676),(1936,7707625167344263710334683779022877),(1937,1022438075987951764),(1938,1585320401457225760),(1939,479138343962291102634094280808997119688736),(1940,1116979029519540358),(1941,13208332681418627137543),(1942,8301890618265246646429),(1943,7859245309593845407878),(1944,135804451725513),(1947,38387453493361538199175216),(1948,1657385142522028080),(1949,136905774579814),(1951,1008926177124515936),(1953,684616420914790424),(1954,1860157077789138982),(1955,4021673968383801278492),(1956,20805312565),(1957,123709823778969),(1958,562997787881807901),(1959,123709488226449),(1960,2150173130585465956269840052797468),(1961,1013431976244912329),(1963,119687567288493311217205314),(1965,262470492295739760873408970758),(1967,347129557624267792768868787417750376071301),(1968,22885687349),(1969,4138077076589425978151056727736452),(1970,9076843046387410583591),(1971,9076870068535266394247),(1972,9371950409823395930318),(1973,828750302635253896),(1974,17114325164),(1975,1396172513494868009),(1976,1261021640901402632),(1977,170431215026217),(1978,1720444885033345086),(1979,69822545371161),(1980,3800308524903200661512),(1981,609136020496080757307890385030),(1982,227056063856681),(1983,153933305749512),(1984,1720444885033271343),(1985,4686036005155297165360),(1986,136903627710648),(1987,75264118773201901591314632),(1988,1720444885033345121),(1989,37782953658532082238308398),(1990,1117016417478811854),(1992,1139534415615606868),(1993,954875284611965077),(1994,1819512526996881452),(1995,1148557008704086178),(1996,76776087263045087360901161),(1997,8302034749398522790045),(1998,1139534415213011140),(1999,1139534415213011077),(2000,1319612968828518444),(2001,1711436585126027349),(2003,311994441502579288907440308268),(2004,193522570108945),(2005,436883251265740808),(2006,572025879065714729),(2007,140204712927451),(2008,76473118343762928268026009),(2009,12987079838376689066057),(2010,572004986734059528),(2011,170436315299878),(2012,4685968447310246879273),(2013,1261061223924047892),(2014,1148541614467711129),(2015,1657384041668223024),(2016,6789122479188201316487),(2017,17614360255194815450199064448174727207),(2018,1139547610023633080),(2019,140204712886429),(2020,436899747228983325),(2022,1783483730447704105),(2023,119688268305299409180672066),(2024,1711436585126035507),(2026,9298113844446847803421),(2027,1387155418501259293),(2028,11363433064927097757716),(2029,1612349146650951721),(2031,15827675737901976682515),(2032,1261048030589820948),(2033,138552828133500),(2034,123709890871453),(2036,262470492037476332793527386156),(2037,1148553160346525911),(2038,1035947774888738918),(2039,77078356160943125077614754),(2044,5756068766866458976280),(2045,32039744336098754963087385),(2046,140204712927389),(2047,27717001269),(2049,4686036001307006525525),(2050,3911169165218134999084),(2053,140202632265839),(2054,8560302679977648242821),(2056,77078245480481431196590214),(2057,8486511190180530675753),(2058,20737679413),(2059,12544348973407935283220),(2060,9371648620262064889941),(2061,1657381293090275375),(2062,11363433067675876753413),(2063,15089819494548301324294),(2064,1720444884831682607),(2065,9335174021312729776200),(2066,1477231810236194886),(2067,1116978479696093205),(2068,4058720597062371901472),(2069,66497856833787026402918545),(2070,32039744336102602649706521),(2071,8560280159228584427653),(2072,1117016417478754461),(2073,1117016417277452433),(2074,1661888742552166470),(2075,9408852909568250470560),(2076,436899747228958745),(2077,37782510914158511813500948),(2078,123709957972128),(2079,129661205255272506666983444),(2080,93997893576640946013151252),(2081,76170886942895869164757156),(2082,225206372399366180),(2085,123708816728209),(2086,9150657044827889516646),(2087,1657456061760274480),(2088,1148557008704381135),(2089,12654826762671814287367),(2090,1148554259522642124),(2091,136902686867480),(2093,117108525670534),(2094,436896998315434009),(2095,1261048029516038151),(2096,70126184003803232857030790),(2097,1657385142521823249),(2098,8302034753246746378385),(2100,9150598490336890831049),(2101,28412966764657727915630612),(2102,68723033743385),(2103,20805115954),(2104,2576140874392338474293128824471596),(2105,2535563671855448907461402672087084),(2106,3023159),(2107,1585320401322639377),(2108,1585320401322582033),(2109,4612122915425703338009),(2110,180877045629008),(2111,139654620438613),(2112,1139547060267884750),(2114,463918595878305799),(2115,3468379716618840866835),(2116,139652204519508),(2117,119861063303365),(2118,1585388571379441696),(2119,3579082704007037354001),(2120,3579091732647238639636),(2121,436896997979660308),(2122,436896997509898260),(2123,1148557008704340130),(2124,37782510914142569163391001),(2125,76472675513805021669228689),(2126,3468379739159299039239),(2127,3579082729296274595860),(2128,262472608100405034158728986628),(2129,702645111263338520),(2130,66498779238544706290983045),(2131,140204712927447),(2132,127007888842916),(2133,67405252188283597323616392),(2134,1139547059999383758),(2135,1387177408666705940),(2136,123709958037661),(2137,60754426100887967289737362),(2138,1013431976647631001),(2139,14905446626656480772125),(2140,1116978473051824149),(2141,1139534415078695060),(2142,123160269340877),(2143,64987179224154252015452292),(2144,68010121084113462272213138),(2145,188022998655063),(2146,188022797295635),(2147,1396185707030372393),(2148,609136323133350497794323972231),(2149,1008885487811043369),(2150,2068969201561778894193766430818310),(2151,70126220915305778919956615),(2153,123709756711108),(2154,139102919499972),(2155,7784949385304058568721),(2156,1860043277261791273),(2158,270245116848054292),(2159,436882152760778777),(2160,1117002668414541833),(2161,64987621964039613358063668),(2162,5172638438418754747518206948327572),(2164,314474553006017673191443873838),(2165,7637681711578803675270),(2166,154487692648499),(2168,140202833731759),(2169,56630687875113),(2170,56630687899689),(2171,123709823770777),(2173,138555176222816),(2174,1139538813930610876),(2175,8486204919017993150497),(2177,1860056472005361705),(2178,11438129882709632868405),(2179,8560221605838170685575),(2180,10920688686960707051525),(2181,990909029164490905),(2182,9150648020036314529956),(2183,129756533653668),(2184,1010265461440143036156815343645),(2185,1720444883556851799),(2186,1148557009174143191),(2187,959381083329470617),(2189,15089733919008555704326),(2190,7859249834636969582728),(2191,1017930627264356516),(2193,69825901289545),(2194,990909026547056772),(2195,3468379728164182761491),(2196,1540287703718486023),(2197,153933574250504),(2199,990909029500035206),(2200,16711868468),(2201,9408979023553030185167),(2202,1108007568553976006),(2203,990911779084845262),(2204,102770058275970783923052564),(2205,1139528367697264668),(2206,479135186863251998781959667661245834952736),(2207,12986944727638283509792),(2208,562984041838780436),(2209,120410550632592),(2210,139103322226907),(2211,58488567378209362856227501089109360644),(2212,1139528917520195732),(2213,609131486839280781825302331417),(2214,7822320286348798533641),(2215,67405731970289092424966277),(2216,9076811512392852299977),(2217,309512817329044202415060058120),(2218,1139531665762623649),(2219,1612349146650976263),(2220,1261030437329993745),(2222,900805692213174297),(2223,153934379556881),(2224,1035942826683719814),(2225,210015244755047),(2226,671089676631277593),(2227,8486484173537817460935),(2228,1540282755446284295),(2229,8781690632659889864870),(2230,1585320401323032655),(2231,1121523864926076952),(2232,8523395679379461972100),(2233,1914069978370613265),(2234,572024229395660829),(2235,37783433354946641343520793),(2237,74357498236005667703390343),(2238,574471886228703599404045074567),(2239,462804790350056340991316879557594626301958),(2240,1148557008167354556),(2241,1032474032692810695355735900166),(2242,1148557008704299221),(2243,69825498578969),(2245,25692367130163902350147609),(2246,17613995129723222823564464061862264836),(2247,1013429776953229513),(2249,119996218102232281767944210),(2250,562984041838780441),(2251,270245116646727700),(2252,105007387418644),(2253,76170628670470486773850265),(2254,12544673229832326889492),(2255,37783433251346255580471321),(2256,2576175537620723188519148976594988),(2257,70125999563390690931261576),(2259,1139527817203261573),(2261,1148544363716632791),(2262,12684861492)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2596745 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x28aa32ec1032039 0x24fc17388a1847e 0x383449b89ef0306 0x383445089368307) (w 0xd9c71b82ea85cf 0xdc41ad48a1867e 0x383449b863d042a 0x22a46ca839a9153)) (q (w 0x19a445086d10c52 0x1dd43f487fd0bd6 0x18f4173893f16c6 0x60c0a286771456) (w 0x383449b821505aa 0xc240398b3e85cf 0x1a7430689151153 0x24dc10a82d50306))) (q (q (w 0x24fa4cec1b31c1a 0xe8c1b888a11eea 0x20bc5db82b70742 0x2d8c3ba87b70e9a) (w 0x24dc10a82d5028a 0x183448a899d1c1a 0x228617381830d3a 0xe841d1838311bd)) (q (w 0xadc76e8bb691bf 0x22844a082d511be 0x267434e860d122a 0x24dc10a818305ce) (w 0x26545b142e79c1a 0x85413182e68d3b 0x237e70688a1926e 0x1afc2af83c318d1)))) (q (q (q (w 0x2a1a4cec67b16fa 0x379c46349a98d4e 0x28bc6bb48df91be 0x170c2e48571090a) (w 0x2b1411d4a2f8c7a 0xb244208071092e 0xe741d08bef056e 0x231c10a835b06e2)) (q (w 0x2a1e0e9863d1146 0x378430788df22dd 0x1a9c5dc8915150e 0x228c43e8b9b127e) (w 0x2a1e49e8e0d126e 0x2b164468ed1193d 0x24da587cee910cd 0x3fba59fc34f0442))) (q (q (w 0x445434a864d2102 0x61c524865898d3 0x61c7878c691927 0x31a677489652176) (w 0x365603d8e8d1211 0x2caa746c0ff11b1 0xdc41c7897b232a 0x19ec58785c70dd2)) (q (w 0x394486086890d02 0x221c82a8565030e 0x23945488d8f0aaa 0x31a65138c690d7e) (w 0xc0276fc49b231d 0x5f21acc2df06b2 0x42c8a045138a26 0x3b7c78d91aa9e03))))) (q (q (q (q (w 0x1722781c5990b8e 0x35248188c1320d2 0x3cce73b892e9e17 0x180c20b83f31cd5) (w 0x2a4279acce90b9e 0x13c68c8e6b0d0a 0x3cf667484170842 0x10427285cd221d)) (q (w 0x33a448482090262 0x3d5661d85dc9e83 0x3d661c183970569 0x163c7aec9df12cd) (w 0x3e962bd89509f1f 0x19561f78e5d0ca9 0x22cc4b28f970dad 0x45ac11386ee9cbb))) (q (q (w 0x13e46e6864d0c16 0x1a5c27b86850d02 0x3e840fb422787de 0x14cc4ad41f78c5a) (w 0x147c2978f3292b7 0x17a423385ae9e67 0x19a4754848b0c7e 0x241c79986c90d96)) (q (w 0x20841848219123e 0x1c2c4ca8a6b0fb2 0xb546d787630ed6 0x41c734892e88cf) (w 0x247c49e846701de 0x24f4734891e88cf 0xfbc23389529e67 0x1cac0a4805f0832)))) (q (q (q (w 0xb541a589d70ed6 0x119e0e1893d123e 0x259c47691030fa1 0x33546c689530d2a) (w 0x17f46ca804b108e 0x274448483f10832 0x112c4b28467023a 0x15c449e891f1c7e)) (q (w 0x119e26f80ef0a3e 0x5244a98f7d0e45 0x10bc2fe804b19aa 0x2062217c05f1166) (w 0x10bc08e8cff99fe 0x10641be805f005e 0x2024672896708e6 0x3bc26f84670dba))) (q (q (w 0x144449e891f1166 0x221c799842f8386 0x1444225880888cf 0x14dc6ae8a8c89bf) (w 0x38fe0ec8dd49abb 0x30662e786931831 0x177a799c4bf1931 0x13a43428127178a)) (q (w 0x49c5bd4f7d89c2 0x372c08d842896f7 0x2a6654c86c89f43 0x151400a8e3309fd) (w 0x43aa00ace770aa2 0xf0c54884191e32 0x3b7c6728597097e 0x15442a28187193e)))))) (q (q (q (q (q (w 0x1c8200ac0151cee 0x3e444ef4e338ce2 0x26dc1b0893320a2 0x16ea7e5c929016a) (w 0x41445f084ff098e 0x303c49745bb8212 0x2bac2fa4fd38622 0x100430185cf0c8e)) (q (w 0x1b6444f83ef0d2e 0x23122fac9b7124a 0x24a453b82c30802 0x160c41f84990bea) (w 0x353453281d506fa 0x17d644f89b7124a 0xd7428c83cd016d 0x10461d81cb03aa))) (q (q (w 0x375404583c71d0a 0x9e205bc3110412 0x17ec32342798442 0x146633e82fe879b) (w 0x466a33ec599206d 0xc4476548c58936 0xddc7c0907094cb 0x6e43b34a779a66)) (q (w 0x2bae794815c8ecf 0x96c4238c83194d 0x328e12d8ca29877 0x329e52889fb2271) (w 0x109c218856d1da1 0x3ef42258db68adb 0xc7442e4dd58b32 0x7fc2f041838306)))) (q (q (q (w 0x6e42dc4fdd8c22 0x2d2c5c04fe78926 0x8543db8b629703 0xc7428c831696c7) (w 0x307e6278c1e9fdf 0x299e2d38a670306 0x854353837d06b5 0x383449b863d118e)) (q (w 0xbac44e823a989f 0x1dc43ba8a510e9a 0x3dac02f837d1ede 0x374416a810b0f52) (w 0x38ec5cd8925150e 0x854627893f112e 0x7640c18a6f1282 0x299c70689371146))) (q (q (w 0x45ba3d4c8c7127a 0x24f40a287a90c1e 0x225e0ff8c208f53 0x22762d789eb1921) (w 0x29d2533cde71279 0x2a1e31e84990586 0x299c46387a9126a 0x308649e8e0d126e)) (q (w 0xdf461081d51081 0x30863d489350b06 0x308449e8a2b1c41 0x313e58489469843) (w 0x14bc50f88cd1249 0x1ea449a851f0a6e 0xbf2466c93d063a 0x9a250fc36b0242))))) (q (q (q (q (w 0xe8c1b482a305a2 0x225434783610172 0x60c6108a671146 0x377418b42a3927a) (w 0x2e453382d1149e 0x24f40c183a3073a 0xb7c56d40b99842 0x2e46618e8505a3)) (q (w 0x2e649e81831842 0x2504347c6a70dfd 0x1bfe19f893f0706 0x3fbc018860d0135) (w 0x225635181671af6 0x18f436489d30cc9 0x126453789410d4e 0xe845df82b71082))) (q (q (w 0x24d470689370dfe 0x24f40c18c210f52 0xcfc151893f119a 0x2e605c88a31586) (w 0x18f4151c37d1f71 0x24dc53789410dff 0x60c53388c71c1a 0x3e2a05cc0b9127a)) (q (w 0x14645ef48c78aee 0x1b3431c48cd9a16 0x308617082fc94cf 0x1026e8c1c520ed) (w 0x10610385df051a 0x211c4b282c308c5 0x81e4ac893d12a6 0x177c744803b170e)))) (q (q (q (w 0x10457984cd0c72 0x1d2146c4bf0d0a 0x1d1c7848ca103ba 0x3e9445b837b06ea) (w 0x85416a857b1f72 0x254c4b389490c7a 0xa343f98959127a 0xf4c0a284050d3e)) (q (w 0x1a0425f90110032 0xfb479783af0cf6 0x180c213841908fa 0x2ab488b84210c1a) (w 0x1d60c383c31cf6 0x82473a8a670601 0xebc6c7804100ea 0x1a2421383ed1e5e))) (q (q (w 0x61c55684190d0a 0x58a020c3c31cf6 0x100c02c81290622 0x108430184bf0082) (w 0x61c55683c30832 0x81c01d40759cf6 0x1a7c1c78ead0dd6 0x57c25f8af3099a)) (q (w 0x195c06984dd02c6 0x177c105825717f6 0x18342ae855108ae 0x15402c8dd907a6) (w 0x108430184bf0806 0x61c55683c30832 0x104668807508aa 0x445c3428e7b0982))))))) (q (q (q (q (q (q (w 0x14dc54286ca840f 0x25941a58f4b1292 0x3bc3148631110e 0x81c6c78e2b2216) (w 0x18340208cd100ea 0x1a141e191170842 0x39ec0c38aad0982 0x1d6225856a8083)) (q (w 0x15f4103ca0916fd 0x14dc146c34b0372 0x18344b28949110e 0x12fc05c848505ca) (w 0x430403a8d8f01de 0x61c73d84c10082 0x7ec226863885cb 0x1a141e1911f13fe))) (q (q (w 0x85482243af8082 0x115646882c305aa 0x18a44ea86e512cd 0x254c22a81ed0bbe) (w 0x11c4239884711d6 0x33444b28475093a 0x442c54787a70a3e 0x19ec1e182e50246)) (q (w 0x10424286850d02 0x12fc73d84c1030e 0x11c400542e5875e 0x19c468a87fe8017) (w 0xbc417581ef03e2 0x115615d901a875f 0x118e1a585370e05 0x1074226847119a1)))) (q (q (q (w 0x1a141e1861113fe 0x39ec0c38aad0982 0xafc005447d8082 0x2e342841d1a96) (w 0x152c2268f7d1d05 0x1376260868119a2 0x19922aecf7d0da9 0xb0c31e857b1a36)) (q (w 0x254c4238887038a 0x1fce05c88d11292 0x147c2b08ab30076 0x19ec26685df0aba) (w 0x157625f86850d02 0x259a3ffc2151f49 0x1fdc3ff8a679566 0x254c42382c30cce))) (q (q (w 0x18a405c88d11292 0x11d424e84730aba 0x2c306860309ba 0x12fc33d83c305ca) (w 0x1048608485155a 0x11f473d84c1030e 0x15843f98a668017 0x262c03a42e58a3e)) (q (w 0x1074301848505ca 0x11d424e847108e6 0x4a422587a719a2 0x430423e800b193a) (w 0x130425f8aad0082 0xf0c0c3867b0d12 0x3a8c665400b9cf6 0x2df41e185650aa2))))) (q (q (q (q (w 0xf1473d813d00fe 0x15413f40418016 0x180c72242e58832 0x152c288807488fb) (w 0xfc446584f90832 0x2a5203ac07f0276 0x112c02c84ad0632 0x3ec488b841d1982)) (q (w 0x10403a807f0c22 0x2df41e28e7b027a 0xc661e1800b117e 0x2524443828d12c9) (w 0x2e4077831d051b 0x1642a584ad152a 0x147c5488c2508e2 0x39ec09e804100ea))) (q (q (w 0x12141e188bf078a 0x12b60058b7d0896 0x121428f854b0519 0x5b419f8a1889bb) (w 0x18a439b87fd08aa 0x16d468e87dd0fae 0x71416189590afa 0x330442387f312ce)) (q (w 0x234426e845f093a 0x18344a48953110e 0x2bcc24284ad083a 0x147c54880ef184a) (w 0x1d405c807f08fa 0xf1473d813d0082 0xf0c00588bf16fa 0x1f4c6e843198632)))) (q (q (q (w 0x211c0ea82e4895b 0x25242a5828d0932 0x108420c860d07da 0x10403a80b90632) (w 0x309473d813d00fe 0x3bc1e288bf0786 0x2c5be851f1522 0x1d62c18d5c8017)) (q (w 0x16e4146c7271f75 0x221c43389490386 0x212443442e58016 0x130c2608cd08633) (w 0xaac2f38320878b 0x271c4c7857b1cb6 0x13760408df08643 0x41322aec57d1279))) (q (q (w 0x2b3a2f3c20d042a 0x1722393c14d041a 0x159476f81b30aaa 0x6d444347a79292) (w 0x1e9e00588670f4e 0x284a3f9c11b1ca1 0x1e9a3ffc98f138e 0x1e9e0058867037a)) (q (w 0x21c03d87f30279 0x24f46738e6e9093 0x1e9c00588671cd2 0x22fe2aa89490a3e) (w 0x3bc096908f0bf9 0x15544a487f3117e 0x17c00588670a3e 0x126484948bf908e)))))) (q (q (q (q (q (w 0x232c76889489197 0x39dc49e884701de 0x2c4338849117e 0x21241e188bf09d2) (w 0x284e465893c917f 0x299e45f8ef71b1d 0xf0c15f87a51541 0x199c63f8ec8857f)) (q (w 0x25223d2c2c30932 0x38ac31487a50b92 0x219c1e182bf082a 0x2424040804f01de) (w 0x4b42fe8849108e 0x4bc45f8ef71722 0x327a15fc00b14ce 0x2c1e182bf08b6))) (q (q (w 0x299c0968909025e 0xafe45f8ef71722 0x3bdc15f868516f9 0x15f468742bf917e) (w 0x2c4338e69127a 0x211c24c805f0f4e 0xafc0e98949039e 0x64c73b8a12882b)) (q (w 0x2524423841501de 0x219c15f81d3039e 0x197471641938016 0x232c78e89b90bf2) (w 0x17c4ac857d1306 0x2944017813301b6 0x1f7429a8723131e 0x259430f89530e5a)))) (q (q (q (w 0x1e9c0a9872508c6 0x64c44380ff00be 0x39f215fc00b10ce 0x23483c813d0a3e) (w 0x219c34f85f90102 0x18bc33344158016 0x2c3416185250af2 0x211a22dc49920f2)) (q (w 0x3f64728845b1902 0x294448382bf082a 0x1f7429a87290ffa 0x54c39284630e5a) (w 0x221c07f805f0f4e 0xafe00588670326 0x626066818920f1 0x2c43384c31b35))) (q (q (w 0x12641618188882b 0x105409e8087108e 0x10c65587290e26 0x241c26685351216) (w 0xafc02f87a712b2 0x221c07e80f101de 0x21e00588670326 0x21a07eceed12cd)) (q (w 0x219c02f87a719ce 0xb043ae40878016 0x3404212829305b6 0x85476d8b410612) (w 0x30bc67489088313 0x2b6472789670d26 0x6244a985cf0c06 0x256448383c30ae6))))) (q (q (q (q (w 0x14d43918995057e 0x21c0a9872d0fba 0x221c005886700be 0x3d52043c7a70326) (w 0x7fc1878909023a 0x1a7c30884dd011a 0xf0c0c382bf010e 0x42b44d48964810f)) (q (w 0x13e44e283e912ce 0x12fc20282d5085e 0xf0c67480df127a 0x64c443800b10ce) (w 0x21c49e8e691cee 0x4f42338f1881bf 0x39a473b802f01be 0x219c2028087127a))) (q (q (w 0x2eca043c1930016 0x254c42382c3042a 0x17f409e8f3500f6 0x61c077802f0266) (w 0x1e9c00588670786 0x159476f819300be 0x1c0a017c0871292 0xc043fc80ff0696)) (q (w 0x177c3148af918a2 0x3dd435691a080f7 0x26844e38d130d8a 0x7b474387490e8e) (w 0x18f442382c300f6 0x10444a988d11b2a 0x1a9c56086030c22 0x147c344868508be)))) (q (q (q (w 0x2a4464f896512ce 0x38546a78c691b1e 0x219c48383c3005e 0x64c44389590016) (w 0x5449e85651dbe 0x171a017c0871292 0x1e9c8a9407ba0aa 0x2c43380ff00be)) (q (w 0x25941a584e10a3e 0x64c44384c31cfe 0x25241e1802f19d2 0x180c60c402f810e) (w 0x14d4078890a810f 0x1c8c3e88fbb0eaa 0x2c275813e81bf 0xdf42c1877881e3))) (q (q (w 0x13dc10a869512ce 0x4bc23389530313 0x39a473b84bf064e 0x16402b80f1127a) (w 0x23440058867080a 0x16601781871be2 0x39a44e8811d0279 0x173c3018de481e3)) (q (w 0x3c409f419392a6 0x362a02cc00b00b2 0x28f408e8efb08ae 0x3734856413f8986) (w 0x2b6406f429393ce 0xa4c6c48967110e 0x10c1f988f11582 0x393c2ec813f1212)))))))) (q (q (q (q (q (q (q (w 0xf0c26685cf0c06 0x1e9c4ac8867120e 0x61c6f888d10016 0x147c760413f805e) (w 0x1a2418482f70eee 0xc0c16986830d0e 0x4bc8d68a2105fa 0x234409f8953042a)) (q (w 0x219c01781871be2 0x15f486c42938016 0x288c149888701be 0x241c266813f12a6) (w 0x2c3d3895910ce 0xbc0c38df111a2 0x4bc2338a1a827f 0x24f47348e7701e2))) (q (q (w 0x219c2028059027e 0xfb47a040598016 0x3b7c20c85531f1a 0x4fe01783c30aca) (w 0x1edc3f48e330611 0x15c427a87c50f82 0xfb40088f530527 0x2df401f84b30762)) (q (w 0xf4c4a98215027e 0x33a449e84191e6a 0x25242b280151dbe 0x61c6f888d100b2) (w 0x242201fc02f0786 0x3afc12481311642 0x18e457c82810602 0x441c484405988ae)))) (q (q (q (w 0x42b41808ebf0262 0x1a1c02c81318d9a 0x18440ff8fdd223e 0xb9202cc02f0786) (w 0x3bc0978f3d090a 0x61c0988af90602 0x4fc28f802f0786 0x1cb43d9413188ae)) (q (w 0x12742dc88470fba 0x234428f87a7090a 0x2524005886700b2 0x43cc4a94249827e) (w 0x92420d83d307d6 0x18e473490ad127a 0xf0c098820505f2 0x164468803f005e))) (q (q (w 0xbcc550413188ae 0xf4c87942498d0e 0x16e469f8846857f 0xafc20d8485093a) (w 0xb964a4851f215a 0x127426f8d2901f9 0x1d444e38e87108e 0x12142dc87dd0fa2)) (q (w 0x25944a489530a3e 0x3f415f841a81fb 0x254c734893d05ca 0x19fc2e781ed05f2) (w 0x4c42ec85e10cf2 0x2c43383c30492 0x4fc01f802f0f4e 0x3a6a07ec05911a2))))) (q (q (q (q (w 0x1bca098c57b0c7a 0x1f743e887b7131e 0x25242be851f0b66 0x37c2be8e5a8493) (w 0x256448382151446 0x92206fc86711a2 0x254c02c88d10f4e 0xbe4734893d027e)) (q (w 0x92607e8603007e 0x2fec14287b3108d 0x1ddc31c85cd0e56 0xb4c34383090bbe) (w 0x364c77b855f0602 0x221c4b3812f235a 0x133406f82150be6 0x1e9c00588670786))) (q (q (w 0x234409f8949005e 0x3f4301895300b2 0x119c0c442498492 0x12fc07883f1025e) (w 0x254c124893d1cd2 0x16446880fd0c06 0x219c202813f1292 0xc3c06f40598016)) (q (w 0xbe444390a912a6 0xfc3d384cd025e 0x16473b893d0016 0x2c26680de807f) (w 0x16473b893d0f4e 0x21947e640df92a6 0x3c2411a823905b6 0x288c10a81ed0612)))) (q (q (q (w 0x26543a691ad0602 0x256448387230e52 0x3f6468895310ce 0x278c00182dd0651) (w 0x241c2668215029a 0x221c07e8cab0966 0x39dc49e895301be 0x234400588670f4e)) (q (w 0x16401f8efb0d12 0x23c423a83c48007 0x39ac1f98f670836 0x19ec1e181870c06) (w 0x7fc88f40df8986 0x3bec79180df0006 0x16401783c3007e 0x3d4c10a82928007))) (q (q (w 0xfb446883c512a6 0x12cc30883d31a32 0x363c8d184191e6a 0x25242b28edf16fa) (w 0x16473b893d0006 0xe01783c3030e 0x100c68281d30b91 0x11e42df403f884e)) (q (w 0x2df46c7803f078a 0x106400a80030016 0x159476f84210c06 0xfe1e1802f1292) (w 0x1c2c10b8211100d 0x1b243f288210bde 0xd2c31e86a70e06 0x259c8cc86ea80b3)))))) (q (q (q (q (q (w 0x11ec07f834b00b2 0x3e34443896508f2 0xfc28f85550aa6 0x18441e9895311a2) (w 0x3b7c21084190c06 0x241c1e189490aca 0xbc4ac800b10ce 0x118c469403f8006)) (q (w 0x2c433896501fe 0x16601f80030f4e 0x259406fc57d1afd 0x3ccc49e87a7007e) (w 0x147c02c88871dee 0x534655911a80b3 0x4fe25d903881fb 0x256448380fd084a))) (q (q (w 0x3c746f4418988be 0x2b042e78953042f 0xf0c0c488d10c22 0x1f74396800312b2) (w 0x24f473787d1131e 0x219c3d3803f1e66 0xa1442341898016 0x40e2124c2b70586)) (q (w 0xa4e31586c50cd6 0x39bc3e989a10312 0x3bdc2af8f33127a 0x219c02c834b110e) (w 0xc4b2803f0016 0xfac47540598a3e 0x9242428f828313 0x39a41f481970832)))) (q (q (q (w 0x254c31e8131127a 0x1e9c1e188d10312 0x259401f8003005e 0x3bdc02c89670a3e) (w 0x24f41f4841c8313 0x2b042e789530262 0xfc01787a70786 0x1644b3851f12ca)) (q (w 0x6220cbc55f1dee 0x64a0c4c1970c22 0x2a3440a89c71f12 0x1644b38189110e) (w 0x259401f80030786 0x269c3358a0480b3 0x6261e989650afa 0x260c52980612141))) (q (q (w 0x3f43c440618afa 0x234441d80608327 0x4f400c812d205e 0x14dc29188871722) (w 0x18a41e983f30312 0x2b042ec81ed11e2 0xf0c2e786032152 0xbc3d38959120e)) (q (w 0x39dc49e800312ca 0x2c433803f00b2 0x1f644f191468313 0x31dc46841978e56) (w 0xf944848061025a 0x256448380430002 0xfc4b28da912a6 0x24f40c4800b10ce))))) (q (q (q (q (w 0x1645c887a71cee 0x294c00d90a08003 0x1862be898312fe 0xbb2124c5330525) (w 0x38b408189e321da 0x65c40f80610492 0x241c64388870002 0x36a42be895312b2)) (q (w 0x219c01f883b0312 0x39dc49e89650016 0xa4e3d3800300b2 0x263c0cbd129032d) (w 0x20ec14987630ed6 0x25943d38959120e 0x219c0c489530006 0x24f401f857d0016))) (q (q (w 0x65a149c0591cee 0x3c4c581419795ce 0x25943d383e50002 0xfc2be818912a6) (w 0x602c8e77127a 0x424c46884852239 0x1bd41e9810303e2 0x9243cf800100c2)) (q (w 0x25644838197103e 0x36a42be8003005e 0x24f44b287a71db6 0x219c01f80591cee) (w 0xa4c0c489530016 0x219c00187a7224e 0x24f401f857d0016 0x922000c0591cee)))) (q (q (q (w 0x1662be8f251346 0x4242030c10312fd 0x1841e9911d090a 0xfc081802f0f4e) (w 0x18600588670006 0x9547e386af12cd 0x1c8c15d82c1138e 0x7c45228b7319ba)) (q (w 0x158403088d100ce 0x1afc3d389590302 0x219c00080030206 0x1d7488840618016) (w 0xd0415d87dd0313 0x291466e872d068e 0x234403381f10eaa 0x219c0818959120e))) (q (q (w 0x2f4c19f8f5c832f 0x13b4339866b05d6 0x147c242911d07a6 0x271c3ee85b30b6e) (w 0x1c8c3968a51131e 0xfc01787a70e4a 0x4001861f12a6 0x40c17a800b10ce)) (q (w 0x219c0308887032e 0x2c3d38003007e 0x2af2030c03f0afa 0x42b42b083e91d02) (w 0x18449e8e691cee 0xbc00583c30032 0x522030c0010006 0xb0c0cbc66518fe))))))) (q (q (q (q (q (q (w 0x2344423863d00da 0x1844242849d12a6 0x259c20e84190c06 0x3bc8568f3307d2) (w 0x219c1e18e691cee 0x401787a70016 0x221c07f909e805f 0xbc49e851f0ac2)) (q (w 0x1e9c001803f0002 0x150a124c00b10ce 0x2b9c792882d0d5a 0x1ffc2778d610fa2) (w 0x95676d857b0c7a 0x219c00187a71b75 0x952149c7230016 0x16dc24587cb0976))) (q (q (w 0x364c4b3857b0b66 0x13343e88293110e 0x1afc3d38959120e 0xc30f8953007e) (w 0x24f400588670002 0x18f43ff4255805e 0x459477d42938af6 0x13bc71684b30922)) (q (w 0x430c2be8985218a 0xfc03089590492 0x24f4000861f12a6 0xc12a898f005e) (w 0x1bf2017c00b10ce 0x160c1bb403f808a 0x48c25f8b64808b 0x9262af8d3480c3)))) (q (q (q (w 0x15ba12ac59f2115 0x3b7c2df40a7814e 0xac634682b0857f 0x4ae054812b0341) (w 0x572172c4890cbd 0x13ea179c0770276 0xecc1ff42f78d12 0x251a17cc6911782)) (q (w 0x38e48b342918522 0xca634084f70b7e 0xfae2c485910849 0xbe6706843105f1) (w 0x662201c043169d 0x6662b4803908a2 0xafa208c63d1921 0x327a15fc5991f5e))) (q (q (w 0x445464985570c9a 0x21b44b342bf857e 0x361215fc823057e 0x379c71d8c110786) (w 0x884499855312ce 0x105615f84051282 0x19ec2618f5f0761 0x28345138a171a0a)) (q (w 0x317c7d790f11012 0x29c46c989e7212e 0x1acc78788b30aa6 0xafc20a81451dd2) (w 0x7647038d98857f 0x105620285a7161e 0x2504110800b1265 0xafc20a886b0212))))) (q (q (q (q (w 0x764517834e857f 0x106e11087a8882b 0x1b3c314837d0829 0xafc2e48edf0d6a) (w 0x1056005841b03b2 0xdf42fa880f1aed 0x3e4424d85c70ae2 0xafc005834f082a)) (q (w 0x218220ac41b03b2 0x9471d842f8dfe 0x10544338e0d1bce 0x352436f4415857e) (w 0x3ee4012445b9046 0xdf431e88671bce 0x119e20a8109057e 0x424233913110cd))) (q (q (w 0x16f427b4467882a 0x1b4436b86770d02 0xd8453f8fd6893b 0x155c31886d7067e) (w 0x119c43085bb1d42 0x116c0e9884d06fa 0x54084885b1046 0x9ca20ac2bf082a)) (q (w 0x1c15442739046 0x107c02f8cfe8553 0x116e73186111db2 0x25c20c85d1083d) (w 0x34263915108b6 0x6cc0e982a903be 0x126c27f8d491e9e 0x1b64318827307d2)))) (q (q (q (w 0x5420a8145057e 0x261c1be8a7c812f 0xe5451c82d5125e 0x352424e833f06c2) (w 0x5420a82bf07d2 0x40546d741df812e 0x1b5c19f83611db2 0x24b40ef82730aae)) (q (w 0xafc36c8015012e 0x30a41514097882a 0x51415f82211f96 0x3c3c6f380251c1a) (w 0x105446f8415012e 0x3c3c71d80971e1e 0xd8477f4025812e 0x24ea04bc0250aa6))) (q (q (w 0x453c09941df8aca 0x130c86086511bb6 0x15946c781df0d02 0x154c04b818716fa) (w 0x9620a8145004a 0x25e0d9833f21b9 0xad416385e70d3d 0xdc44ca8309041a)) (q (w 0x9a40a6899b0e46 0x18cc35b81870267 0x369436990fd1496 0x120423f8479012e) (w 0x154c76881b305aa 0x18cc35b8132812f 0x369436990fd1496 0x4ce0c3855305aa)))))) (q (q (q (q (q (w 0xe5c62f87270569 0x6cc16a81330716 0x11dc23a8471030e 0x154c76880970b7e) (w 0x6cc86e409781de 0xcfc1ca8fc52172 0x25c27186810da6 0x25e2a98ed103a6)) (q (w 0x4ce48f8d911279 0x3f1476883951495 0x43dc04b88670aa6 0x3b7411d40978aa6) (w 0x3834430821518a6 0x283c0128f4f1572 0xb5475388671472 0xa8c34f41df812e))) (q (q (w 0x29bc499863d1bce 0x106c787834f063a 0x77e04b81df0212 0x43d434f879d2111) (w 0x9481188df0442 0x244a139c1df012e 0xc6c110869f21ea 0x9478782730306)) (q (w 0x3ffc3a34273812e 0x85462b8933176e 0x8547a782d52316 0x8ec34e87468547) (w 0x292410a82a318ba 0x3d3c0c3869f1572 0x51404b80250636 0x156c83242a383be)))) (q (q (q (w 0x6d40dd8887108e 0x24bc15acb2f0366 0x29244b3809703be 0xa8e2cb82a31166) (w 0xad652482b512cd 0xa8c51c892f1166 0x77c04b82730b2e 0x255c4cb869e84e7)) (q (w 0x24643488a491cc2 0x9470689371156 0xad2151c22103be 0xa8c78788b30b2e) (w 0x77c04b8273069e 0x77e411893a812f 0x9ce4048e0d1fd9 0x25fc3b2833f1f1d))) (q (q (w 0x2e6c44390b9036a 0x164c40442a39166 0x16644bd8c84856b 0x3b6470d885a857f) (w 0x24f40c18fc487d3 0x25c215893a882b 0x18ec81a865e883f 0x41542e286eb090a)) (q (w 0x10ac7bb89668857 0x247c1ed8395070e 0x254c1ed82a312a6 0x9448f8867110e) (w 0x376c20a80b505aa 0x1ad436986cf0c52 0x154c04b841f193e 0x41ac598915c8547))))) (q (q (q (q (w 0x21643838e6c8857 0x1a7c1da84850856 0xe5486985c90ae2 0x3f148a280ef0636) (w 0x1b4c19f82a3137a 0x107c64f86b51bb6 0x154c04b8025082a 0x259a0efc09703be)) (q (w 0x28e2151c92f165e 0xa8a1cac55722aa 0xafc1ca841f8366 0xafe0c385570c6e) (w 0xbe435a8a93083d 0x9415f8c9f0b26 0x327a15fc187012e 0xd9c31886d30d6a))) (q (q (w 0xa8c0da8887125a 0x77c04b9081214e 0xaa41ff83648547 0x112463a8bc5000a) (w 0x155c44686310b92 0x1a444118e61193e 0x25c01282a31c1a 0x2132151c1df057e)) (q (w 0xcfc1b38f6f0a8e 0x21ac1ca888d06fa 0x19644308a0f193e 0x216c7068a391046) (w 0x77c04b82a310ce 0x88446f893c8547 0xafe0ef82a31d4e 0x1c8c359868d18f1)))) (q (q (q (w 0x26dc17a8f0f1266 0xf6c75383672276 0x24940128913069e 0xd9615181df057e) (w 0x24941b289df2111 0x77c15182bf1f22 0x1ad456242a3812e 0x106c7c881d90da6)) (q (w 0xafe04b82a30212 0x12ac5178abb1c11 0x61c53789330c62 0x18a40ec85c9063a) (w 0x106c7c88e2113ba 0x941a78f0f0212 0xa8c084841b012e 0x3021b2c2bf06ae))) (q (q (w 0xf1455d87e7022e 0x28342558289193e 0x317c1b285c916f6 0x3e4415f835706ce) (w 0xa8c08481d90836 0x25e0128097030e 0xe741b481291319 0x9641888ded1862)) (q (w 0xd8408481d90836 0x3bc3f040c1812e 0x125c6d18bf51266 0x76c41f914d07b6) (w 0x43d434f8e490366 0x216c04b8925069e 0x96601289130182 0x25c12c9131125d))))))))) (q (q (q (q (q (q (q (q (w 0xa263188c9e84b3 0x29c420a8a4b0c0d 0xa8e12c809706c2 0x380444d81850759) (w 0x61c1518f9d1f3e 0x154c50a86770d02 0x61604b836104b2 0x19dc2cb8be10651)) (q (w 0xd8457142598d02 0x9450a8259012e 0x323a12cc823012e 0x259c81381b506fa) (w 0x3045248867110e 0x147c04b9131030a 0x208c64f81870ab6 0x3de212cc2590aae))) (q (q (w 0x1c0434f837d00e6 0x9448a83611bc2 0x44ec0da8e0d126e 0x27bc0608ea71736) (w 0x88445180971e1e 0x9612c8185099a 0x247a04bc3db1fb5 0x266a060c13b1436)) (q (w 0x2b72151c1bd06fa 0xdec4ca89c70536 0x21403c89088537 0x15f41c442bf8d3e) (w 0x176a1abc4b50a5e 0x10e21b2c5df0826 0x37145d243698d52 0x1db479543959e4e)))) (q (q (q (w 0xb5c16c81f1075e 0xb5e17582f10ce2 0x1034204801b007d 0x20c462990628037) (w 0xb66298884c807f 0x38344b2852f069d 0x3f5444442f18bc6 0x8844a043af940e)) (q (w 0x273c49e440d9266 0x6660cc81a08827 0x10564fd89a112f1 0x254a0b5c3ef02d5) (w 0x106e49e89671776 0x291220fc67316ad 0x1a7a033c10300ce 0x10c42b3442b83fe))) (q (q (w 0x237c71d4439884e 0x349a22dc0b910ba 0x41c3b24467906e 0x164405f81ae88e3) (w 0xd4c28980ec835f 0x7a466983ad235a 0x4a41888c331ab2 0x28841b0856a875b)) (q (w 0x13c78c8d8d0a22 0x35ec0b18ae103b2 0x114409483110276 0xeb223fcd591866) (w 0x2e4619847f079e 0x93e127869e875b 0x2e7a24ecceb1291 0x82474244dd8d06))))) (q (q (q (q (w 0x127405c44df824a 0x16645f286e8893b 0xc1c1698b9e89db 0x1a9c1be853d1532) (w 0xcfc8988967110e 0x14642768c0d235a 0x24bc00480311a16 0x76461881671126)) (q (w 0x24092849d2262 0x261d680b90622 0xc440ec8d7d0279 0x13ee8d6830289db) (w 0x1f1a27fc36105f9 0x2427683111afa 0x1a5476145118172 0x2841958a368a27))) (q (q (w 0x1cdc0d7818d0146 0x1b2441088150e76 0x144c4a686a706fa 0x5f414785030a2e) (w 0xcfc1a98ac30716 0x6cc0b48945114e 0x32f4421853d05fa 0x2bcc28881cb03aa)) (q (w 0x13fc44980ed124e 0x13b43e3811505c2 0xc4400480b9075a 0x279c22b8a188013) (w 0x113420c40a386c2 0xacc02e418d88a6 0x2b0c1c586e7055a 0xc4475b82fb02b2)))) (q (q (q (w 0x1a7a007c689001e 0x1a1486441599972 0xcae34382fc835f 0x43242ff82b30189) (w 0xfec5fe40c580ba 0x18f44a9813b0d2e 0xb0c24b8a750c76 0x259c1be891f0d3e)) (q (w 0x1dc6019131108e 0x1f478c85710b32 0x7645ec813b02ca 0x2e4004849d0622) (w 0xe2e1888ec68013 0x3a121d6ca351155 0xbfa22bc121235a 0x80a24ec11505c2))) (q (q (w 0xbcc748420386ba 0x45417084fe85e7 0x11fc87144ed8622 0x5ea23fc3110252) (w 0x1a2456f417b8b3a 0x2540c38df08a07 0x244c29888788a23 0x221c35391748a33)) (q (w 0x7fc22b8ed312ce 0x149605c80090622 0x115c44381b906bd 0x124c59d81ff12a6) (w 0x224c6f98967123e 0x2e400485110a4a 0x14c444b888683ff 0x7f41888df3125e)))))) (q (q (q (q (q (w 0x3b1c1d745118b4e 0x2e418881ff0a22 0x7fe00485a703fa 0x2d0a288c53122e9) (w 0x190c64489fb01f2 0x1b843f7866b0fa6 0x14c40dc85110ece 0xdf4249858312b2)) (q (w 0x2c7474a8f6281f3 0x1a2416f804f0a02 0x287c179815d040a 0x221c09084571c9a) (w 0xc446a6891f01f2 0x242409d80430b4e 0x11fc49784df09da 0x180c71442f392ce))) (q (q (w 0x11b44a986970b9e 0xdf448f80c1150e 0x754443884701f2 0x22cc2c182f30396) (w 0x137c27689090086 0x244b3847f125e 0x3e605c81ff0d3e 0x72c22b82d11315)) (q (w 0x144449741ff8622 0x7fc44386a708fe 0x2422168c89312ce 0x3082179cbd91afa) (w 0x3e41684457822a 0x1a3a07cc0090172 0x224c8d688870a6e 0xb464b3833f06c2)))) (q (q (q (w 0x3e2276c53722e9 0x13f207cc00905a2 0x4ec459891f08da 0x4ec48442d19212) (w 0xb7c19e45018272 0x2e467580f8867b 0x355c6a086ee81f3 0xc4405b8b9f0d06)) (q (w 0x25ec09280050d2a 0x2de675835d1166 0x14044e286810dd1 0xd744bd8695016e) (w 0x247a05bcceb1166 0x1d7c6ba83d314f2 0x1b2c3348f21017e 0x1f444d08a6b0d92))) (q (q (w 0x2bcc24c88ed0fa6 0xe840ea88470a6e 0x18ec15382ad0566 0x3d640b242b3851e) (w 0x38bc23680e7009e 0xacc3738681066e 0x1a5418885010852 0xd844498ac3067e)) (q (w 0x22cc1ae897b110e 0x33ac36e857112a6 0xd4c8d6817d01da 0x3dea027c0b70b3a) (w 0x58c018808b1d6e 0x2f7a159c125000a 0xc404181571a16 0xd744bd83110112))))) (q (q (q (q (w 0xb0c6a94031824a 0x1264476869f0fae 0x1b9c31d82ad048a 0x211c10485371a16) (w 0xc40b381d5072e 0x167c02781250566 0x1a5418880b70ae2 0x221c1b088931586)) (q (w 0x22cc1ae897b235a 0x13741c2403199d6 0x193c1ae897b0622 0x33ac4598ac30062) (w 0x1a041c2404f824a 0x13c280842916d2 0x167436e817d01da 0xd744bd8353235a))) (q (q (w 0x22cc56180310c9e 0xc432786eb19d6 0x22cc1ae897b1586 0x2e407c800919d6) (w 0x3bc0dc8a588063 0x30b2027c121110e 0x2de4fd89a1163e 0x224a076cfe7110d)) (q (w 0x55e28f852f13ce 0x25ec663820322e1 0x28c64684390dba 0x33ac459889313ce) (w 0x13a051c38b08fe 0x18d41818c3717e2 0x11fc4978493040a 0x140c168417d8622)))) (q (q (q (w 0x1a54156c6dd02fa 0x2423f892f02ae 0x33ac459897b0406 0xc422b80b901f2) (w 0x5f440442b38622 0xacc0bec3f70182 0x80c28089091cf2 0x24bc0ab88b312f6)) (q (w 0x2407c8ceb08fe 0xc4401884570172 0x80c0be89088567 0x39e4156831108ae) (w 0x55c34a82030a02 0x3e4675847f125e 0xc422b80090172 0x7c11b417d8622))) (q (q (w 0x1a7c1dd82150586 0x11f44ff878712a6 0x32dc68983b50e32 0x1d444fd89a109b2) (w 0x9a43ee87d3051e 0xcf40f680ef11da 0x1a140078163108e 0x11b40c686810966)) (q (w 0xb44179807f152a 0x22cc4ac8695123e 0x15c42d380a3110e 0xe2c188845702f6) (w 0xc423f892f02ae 0x33ac36e843b0012 0x2e409d800501f2 0x7e0ea8fc0801f))))))) (q (q (q (q (q (q (w 0x124c0278a3f02b1 0x17c3448ab0809f 0x18a405b816305fa 0x2cc02783b508ba) (w 0x2aac00f8847095e 0x124c07687d30faa 0x1409d800f080a 0x1afc2b486950622)) (q (w 0x5f415985a70146 0xe2c44381b90dba 0xc423f892f02ae 0x2e407c8ceb0012) (w 0x3c26f8428801f 0x3e467588b30dba 0xc4401884570172 0x1f4c4fd8c2c801f))) (q (q (w 0x3c6425980ed02c6 0x3c48489c50182 0x14041c5831108ae 0x55c2d380a309be) (w 0x24018847f125e 0x2605c80f919d6 0x22007c4d304f1 0x8942ff40318afa)) (q (w 0x344c65b8d80809f 0x2ce34182fc8147 0x2b6a05bc31105f9 0x2dc16f8e850622) (w 0x221c2978dc881db 0x3e625a82791292 0x25ec1348c3f0735 0x288405b82df040a)))) (q (q (q (w 0x3a140f283110166 0x55e2be8926816f 0x18ec1e9804f04d1 0x1b8452982051d22) (w 0x28846f1849312a6 0x13e2bd81e50656 0x13c0acc00b123d 0x38844a488870372)) (q (w 0x13fc16f8a211fa6 0x3a1405b803b0622 0x13e449800904f2 0x1a241888a211701) (w 0x14dc50388871312 0x25d441687d91f66 0x24620bdc0090af6 0x4c20bece0d1ade))) (q (q (w 0x35bc43c81b90a6e 0x241888a2102fa 0x3e40ac892e8263 0x4c6004817b0262) (w 0x8540accefd0d3d 0xb4c41787b7061a 0x163c4ba837d1286 0x4c44a48e0d1986)) (q (w 0x4c61888a210012 0x25344458c611f91 0x3a1400481310076 0x13e0ff804f016e) (w 0x13e02781d901d9 0x221a05bc9b70011 0x255a076c6a709da 0x4c601d84b50f86))))) (q (q (q (q (w 0x1a9c5b583af06d9 0x244db894c82f7 0x8545ba830882fb 0x13d41e9808712a6) (w 0x1d1c4d08995131e 0x15c40f6823d0e92 0xe0c15c86eb119a 0x14f416189cb12ce)) (q (w 0x221c4978847096a 0x224c8d6833f0012 0x24402f869f06c2 0x32540c38ac302ce) (w 0x38fc0278161027a 0xc440ec8b991af6 0x2e640b38091112a 0x4c20f2c1d90622))) (q (q (w 0xea098ce0d154e 0xdc409889291f5a 0xeb47f78895177e 0x383446d8a6f04ba) (w 0x224c0048311028a 0x7940ec804f06c2 0x348451241318d3e 0x244db83110076)) (q (w 0x29945df8ed506ba 0x13ac0a186ed0026 0x35ec098804f0012 0x4e0ec831102c2) (w 0x26a01dc131125d 0xc447868afb1af6 0x1eec4bb41ff83b2 0x7b415b8571047a)))) (q (q (q (w 0x233403883a10dd6 0x211c56183830572 0xec459891f1daa 0x1a7c0ec804f0622) (w 0x7fc00484eb0262 0x24ba009c1e50026 0x90c7f7403ba0fe 0x4c60ec83111c0a)) (q (w 0xc440a188250075 0x35ec0b0800909d6 0x4c09881d90622 0xec0c38e348077) (w 0x3722009c1d90026 0x133448b88790a32 0xc44537403b896a 0x4c48d680f88263))) (q (q (w 0x50e009804f0012 0x35fa0f2c1e9113d 0x244938157140e 0xd8444991ad067e) (w 0x4cc487864a83d3 0x1d7448f87f51af2 0x18ac46083730016 0x26844c786cb1a26)) (q (w 0x1f743e987d10e76 0x15f424c82c311da 0x256444388470a6e 0x7f412e869f1292) (w 0xe840d981d503d2 0x24275831115e6 0xd8444991ad067e 0xd744bd86d90026)))))) (q (q (q (q (q (w 0x50c0f28ac3051e 0x14dc6bf41ff809e 0xcfc4a488871066 0x241b08893235a) (w 0x21fc0db88428407 0x97410142259066 0x4c8d6822503d2 0x1bac2b883531576)) (q (w 0x25ec56181ff054e 0x13c1ae814303ca 0x15ec56588ec8287 0x24cc41f8a070d4e) (w 0x22f44b341e590f6 0x224c29b8499038a 0x974443884706c2 0x46b419f800903ca))) (q (q (w 0x25220f2c3611126 0x7960f2892704ba 0x253443f853d1395 0x46b419f800903d3) (w 0x224c009814303ca 0x35820ffc04f06c2 0x2b3457b8ea90af2 0x222c4258499038a)) (q (w 0x12d40ff852f154e 0xcfc0048af303ca 0x4c1b08893235a 0x61c561828f0286) (w 0x372444541c5809e 0x13ac2978b6b1ac6 0x24ca0f2c1e9096a 0x383412e89291f5a)))) (q (q (q (w 0x259a0f4c69f0012 0x224c8d681e901da 0x6e40bd40ed86c2 0x3b40fe887b1266) (w 0x2efc1b881e502fa 0xc440c381c503aa 0x46b419f800909d6 0x4c02783611126)) (q (w 0xbc49740138286 0x13ac1be817a809f 0x24cc501884a81db 0x13ac5b58a0701da) (w 0x50e2c684ee81db 0x5ee0948ddf1465 0x177c1b283c100f5 0xe8c1c08a4f186e))) (q (q (w 0x1b1419f8629073a 0x31240b6417d8d92 0x1cdc320863f0616 0x5b64108e570f6e) (w 0x8d468a80291dd5 0x1d343f48fdf09b2 0x1dc43ba877713f6 0x5f433686690612)) (q (w 0x8544ac8cb71a26 0x278448f816d0a7a 0x211c10a853d0586 0x2bcc537888712b2) (w 0x9e425a80ef0622 0x49408a813d0086 0x28d471a869f14ca 0x4c09081d9028a))))) (q (q (q (q (w 0x2784491416d8012 0x259c445853d1772 0x9e409080ef02da 0x24188801302f6) (w 0x5b436c907e82db 0x5ee0098a330012 0x163c0b68bbb0011 0x5ec46d800902da)) (q (w 0x5b6188817b1772 0x24cc4458a071f91 0x303c4498fad129a 0x48418880090262) (w 0x4c6009816d0252 0x2409080f91465 0x1a7c009813102da 0x3e60a28a350802))) (q (q (w 0x28b2098ca330025 0x5b449380f91bc6 0x377c00981290012 0x4c09483110262) (w 0x9e424983568263 0x1ed4633884282f7 0x25c45ce8a650d3e 0xf6c0bd887f129a)) (q (w 0x51451a812101de 0x4c0b680090262 0x27ec256883c82f7 0x245c28c8bd514ca) (w 0x3bc0bd83d11246 0x28d400981290242 0x4c425a8279028a 0x5ee0b6800901f2)))) (q (q (q (w 0xe744e3837108d5 0xd143d785850c56 0x2eec57e833f069a 0x245c29e8bd1173a) (w 0x1a9c32d894510fe 0x3bc1888af302f6 0x9e425a80130242 0x5b400480f90262)) (q (w 0x271c14e846a82f7 0x16143158f1f14d6 0x2bf41a683450f5e 0x2f445ce83db1776) (w 0x251443f89170a7a 0x9e425a86a70cb6 0x29bc01d80ed129a 0x2bcc0bd81b303aa))) (q (q (w 0x4a409080ef0622 0x9e407c816d0026 0xee00481310442 0x247a076c96b1de5) (w 0x3b207cc03b01f2 0x4c425a801301de 0xec4a480f90012 0x1f434f403b82da)) (q (w 0x221c29e8fc880fb 0x2413c80130242 0x3e683f800881db 0x443460d8629209d) (w 0xed411e81ed0b9e 0xb0c24b8a3f00e2 0x3e43498a65108e 0x1ff4076894903b2)))))))) (q (q (q (q (w 0x1ee43da87510f2a 0x1a7c077891f173a 0x48444388b312e2 0xec00489530026) (w 0x764043816481db 0xfcc03f831112e2 0x454092890901da 0xec00489530026)) (q (w 0xc44c784ee810f 0x21c4a48ef30f5e 0x2400984b501de 0x11f44fd919c8063) (w 0xc44b38c05104e 0x254c29e80ed00fe 0x9e425a8909110e 0x48409280ef0012))) (q (q (w 0x2601d8013022a 0x4a4004803b069d 0x3cec18b40098026 0x2601d8009016e) (w 0x4e16a884f0d3d 0x250a018c79d0d3d 0x1fe706803ba246 0x38146088de70025)) (q (w 0x381c706800912ae 0x21c66b8008810f 0x2de6f980b8810f 0x2f5c7ed4087810e) (w 0x146a076c63d11ce 0x3e611d874f0fb2 0x325c06c8477018d 0x20c0ea8257059a)))) (q (q (w 0x48610a8ab6822b 0x2482092ced30d3d 0x38344aa8de30016 0xc747f18a6f12d2) (w 0x4a687d8df30172 0x4c634f86ff0011 0x4c40b6c0131245 0x2e4710868d0012)) (w 0x26dc4ab41319be6 0x2e4706813102f7 0x379c710868d1be6 0x1318016)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,138555109843145),(1,136353737678900),(4,1253428),(5,14295834777),(7,1531277205459083332),(8,119860593524871),(9,756661368086143029),(10,123709488275657),(11,9408960997607634895005),(13,1012734087004457316413960527890),(15,828746454143213703),(18,2072801),(19,2804229396311583113222),(21,567635518703615654761033194116099912826885),(23,16644743369),(24,17114800168),(25,68009936495049693761577108),(28,116561655931021),(29,8486511150048356261961),(30,8560307180278673342613),(31,111226783863323117767434264),(32,123709353959577),(34,210015244525627),(39,16644644948),(41,13825794191),(44,4612122915425166295065),(48,968391028410359901),(51,18135842833758628912242693),(55,10330505473189151449105),(58,38388006895676051561906205),(61,9408956494008477647008),(62,84121834545192),(63,9187487424849319223369),(67,16711360597),(75,13208364209365737611305),(81,517249969057423828421257944400721447272452),(83,9408979008158793638098),(88,8301958159064376705157),(89,1130506872912248884),(90,1139537709519003701),(91,16711360598),(92,14362550358),(96,9150584977884982599752),(98,4990044759108075236537775745466503),(103,7637744768020833730696),(110,15975249690491451768851),(111,4612122918174616682528),(112,138555177050236),(113,1148541614467227795),(115,126457260597391),(116,12013756469),(117,9076816015442857910427),(118,4686036001306805059625),(120,968391031362994228),(123,262463237855265752723526688774),(124,29319845542759644696551432),(126,123622995529543825678925849),(128,3394592769461329272849),(132,139103322169497),(135,15717068780756244143063044),(136,46525130010744942251767831227258896409),(138,6383262579970481897605),(140,86321663205428),(142,117107988783156),(144,4686022490507922808873),(146,136903627571240),(148,138555176460412),(149,66497856775238581174181940),(151,117108525670452),(152,16711852185),(153,12618689956786087977054),(155,7822122130718134927413),(158,9798992004),(159,436899747497435161),(160,3449191),(161,188022327492687),(171,1008922871139590228),(172,136905707946024),(181,9408879932815282159817),(182,76774168999832449958207541),(187,5172559208745083154613084496306308),(189,139653412601943),(193,136903560470614),(194,16980385876),(195,163),(196,58488181990143065298188617976775966749),(198,1067465825119158408),(200,62870636581021727692275848),(201,479164098140097501676431540513022643798041),(203,33248411734644471810392072),(204,41875225651923098187490784342059417740),(211,68627642574071256218776735125933989913),(214,423372453188993050),(215,609136322579948175583037423751),(238,6287809437951726278513988089298948),(239,1139534415078293557),(240,4612122914324513988633),(241,1040449724912705683),(243,31133049971391630768676889),(245,1013428127953821748),(249,1315079681447624741),(250,1315075283132653572),(251,309517956960900548364993863684),(252,95119098552372),(258,11611185204),(259,2535541389237231488941044099448852),(260,11074052148),(261,774711505958502453),(267,846835615589746799793427546137),(269,3800358069446904061959),(270,262474118076930293647676858374),(275,9408879931166014693577),(276,126455515512999),(277,126455716831366),(279,3468379745757778223129),(280,911234490275600572310266429481),(287,69827377815605),(292,64382863906313925882445969),(295,8560118009300698333224),(298,9408843900169972523205),(300,16980386007),(303,68010194884595608055971974),(305,20737073190),(306,5172583969359073119696188846784646),(307,4612100396326377136153),(308,102266259734690),(311,114861530230045052840542253),(312,911157118285149348113598971920),(313,119860593524838),(315,114859316620756203868667949),(316,8322211925),(317,463924093772177440),(319,66800826099900788803485832),(322,7637744766371566289032),(324,139104127500494),(325,138554371514557),(326,1589823996722094100),(328,111234383827305894330892335),(329,1860056472005386327),(333,1860056473280094255),(335,272377942098479825194458595342),(337,572010482546974740),(338,62871743399174749788635270),(340,10201784453),(341,1540300898059345990),(344,9408979025201693687970),(346,9150598493086072553676),(351,1116972981668618280),(363,487335526858812054641160536118980480671764),(364,5756068751473296187416),(367,12550823988),(368,12013690932),(369,76776087812551869449257115),(370,1657385143260274761),(371,93096475552692756623466521),(376,1135034113918247005),(378,153935184896025),(379,1108007568553697430),(380,1121520016971981000),(381,846777896962129972),(383,828760198978109492),(384,846774597487591476),(385,846777896022474804),(391,12416524340),(393,69826371133493),(394,136901614182452),(396,9297843639466133823521),(400,15237582615368918433796),(402,20804247611),(403,127008023060646),(404,5091493946537434346100435472539848),(406,105016045478050),(408,66498963579883003948712076),(409,1130507421997170850),(411,138003139313814),(412,136904768676024),(413,1148553159809392795),(423,14227914836),(428,842263300809064500),(429,4686022494356817559590),(431,572013784035098656),(432,16980090932),(436,1711436583985127484),(437,139100905775156),(439,226506778181712),(443,210015244501051),(452,29319919527918515348176916),(458,479138343962291097193928092543165833510944),(460,7010609525906457469073),(466,2804229396311381688324),(467,4611924736697375596552),(468,767554864027475881299072589828),(469,3800466176182281740329),(471,1135023664799686749),(472,950348591616016516),(473,1108009218089869447),(478,1459212463857246212),(482,117112150016204),(485,1013427027905290373),(486,1144041313375207625),(499,616554589065216422738263351321),(500,954848893110493205),(501,15053115179580162408514),(507,999917328669024391),(508,9076838540037728886919),(510,37782141979272090424156185),(511,1035941177416278150),(513,841840031871594702192673103892),(515,89463204195910830438817830),(518,1144053407936053374),(519,2150158270771006118239077379776518),(520,210015244574817),(521,136353804181589),(522,15385147566806989971524),(525,9372063008610239365193),(527,3394583743570578186260),(529,3468379745757778149401),(530,15053020595190753755202),(533,11073388584),(534,14093884496543895789647),(535,8486186890872299528216),(537,1531292598890307652),(538,188024743452742),(539,1261054626585796616),(540,1008927826794635420),(543,114860939934234693262360653),(545,15385147574503101579341),(547,1052281677784264068520481103889),(554,1657381293090267177),(557,139104932773974),(560,990911779219087566),(561,15385147560757058314260),(562,1585320400517718048),(563,314470019017617731374547206164),(564,572004986734059568),(566,7933005284632488460420),(567,128452427041132916653998094),(568,3136216737648679845913),(577,16040190086),(582,12987070831176427577376),(590,828752501658509364),(596,623997043697243934864904429768),(598,1873550777474326545),(600,1071984270166769830),(610,1108003719121936531),(612,14094852773211955454014),(613,9150274191577006022788),(632,1121500771558596660),(636,122060220711062),(637,828752501926953012),(640,1117010915356762244),(645,1139548159376588957),(647,126035128804232467466305562),(649,1148539965468762302),(650,27808503967451399732797460),(660,1139538263839187145),(666,1585320400316006429),(669,5172623587672345500868573914349703),(677,139103053717710),(679,139103053660317),(686,136353803935839),(689,225200873767337992),(692,1135030266232471708),(694,9298172439627897766044),(697,436899197472735261),(722,1585320401323089999),(726,59489849093114648443328964158361337862),(728,1967626492090027840564525147619357),(760,38388006922706997926920272),(761,572013784035156009),(764,1117003217700716560),(765,1144045711421718729),(766,9150490364358582894632),(768,8560212598639050236040),(771,17047683159),(772,76169705905376451137118295),(779,8301994201055266668677),(784,106397573627091220791820296),(785,1116994422614433833),(786,12101424440460393652249),(787,262463237744544753136515039236),(796,138554371571884),(803,130857387614409),(804,572024229797994543),(809,29319845655349634978226196),(810,8523364150336397279385),(811,131407076245678),(813,4686035998007800537108),(814,11363433067675876794373),(816,140204444491995),(817,76170813038785297184989271),(826,1878068121400131634),(830,1148541614467702944),(844,1010265461440143035058579062816),(847,1376296),(856,72238003631869661215703088),(862,126456656355462),(864,69825901371445),(877,1148541615004565708),(878,1148554259388358860),(880,572017632325795872),(881,812186593374775202268605653062),(885,140203706269886),(888,15827698255900113534995),(890,1787965337157812228),(891,4612100396326377136148),(892,15237379927543069704211),(893,1823994134176776196),(894,1842008532686258180),(895,69825901010985),(897,15385147558008749203476),(898,1013430876867109009),(899,463922444504735785),(900,37782326446705681499455508),(901,3547445),(902,194070312575046),(903,51177813408810595619684113652467777542),(904,3350797),(906,3547409),(907,15827675737901775355923),(908,1751958533056086060),(909,15385147574503235821645),(910,14352044320389790793794),(911,89471283784231328468238340),(912,1612345298024710185),(917,3514649),(918,3547417),(920,3350811),(921,76775866352537745550262422),(922,3514653),(923,3547421),(924,563003283292266521),(925,3547423),(927,3252517),(929,990909026278645893),(930,252559716987521837668862312452),(933,2892073),(934,3481897),(936,3547433),(937,14499618272979467206722),(939,1783483730447679532),(940,14942340130748496445506),(941,1819512527466643500),(942,1842030525603495980),(946,2213848007115335213076),(947,1585336894333091869),(950,2150190453584585897409895756611588),(951,2693503884329522348057),(953,1022571721710216170903888797710),(957,129661352860747545828704270),(958,940872212773663045762414903324),(959,89767428002753391838396436),(960,3350845),(961,4612149942521160179785),(962,3252549),(965,56631425908783),(966,26643054691),(969,3023177),(970,3481929),(971,272377942061635888737165819929),(973,1932097572160774176),(975,14610298737421724516418),(976,1711436586065436741),(977,1135034664614502596),(981,1720444885033271375),(982,1013427027301343385),(984,15385147558010427047996),(985,1261061224729354257),(987,3547447),(991,3449175),(999,572025878461734974),(1004,3514721),(1005,3210116313280722411545),(1007,37782953658532082641051652),(1009,9408852908465047445649),(1011,1139534415078768788),(1012,3481959),(1015,4685909893919564873760),(1017,117111478526099),(1021,1657393387718156329),(1022,3481969),(1023,1860056472475123799),(1025,40136738021393),(1026,1860053722890649650),(1028,136354073264332),(1029,123709823385695),(1030,93098061391700600899706884),(1032,69827377684533),(1033,1148541615004549255),(1035,209464347951152),(1036,20804788277),(1050,572025878663061566),(1052,6247192627680624563893411040509956),(1063,463918595274326057),(1064,14021056788617746817097),(1065,851233659443978265),(1066,3579082725447983898644),(1067,14942340133497879494722),(1078,16711868617),(1079,14942245541958624911366),(1080,462801633149624998881082190203459379568646),(1081,9408947489558740263112),(1083,14647043593583743614985),(1090,1711436585125765173),(1095,38387453493360439626801177),(1096,959350843269759108),(1100,623989487689469876100127727749),(1102,4685968444013859799120),(1104,75264118737102175333589017),(1106,75263823593770421912248452),(1108,2693449837285501829145),(1110,1148541614467752086),(1111,1860031729637761043),(1112,140204444549172),(1114,114860570999345522154332230),(1115,1400689310013571110),(1116,9408960992110882447510),(1117,10330559527381406916633),(1120,5801031618345267205181845159518225),(1121,1657495092543873071),(1122,76170628670470486706692249),(1123,309517956629025802519428153390),(1124,1261048031395127301),(1127,517249969381982002508687944186045084901422),(1130,117111746961556),(1131,140203236450511),(1132,34088887427092),(1133,1121506268646277172),(1134,140202162659535),(1136,1148555360644874446),(1137,1121518367436087494),(1138,9298280526568509481108),(1139,1720444885033345118),(1140,7261357683377394136913486696366124),(1142,12986944728738600034321),(1146,9408668236691203661977),(1148,1387177410411536413),(1150,32039670540121858879045636),(1152,1477234008990973960),(1153,968391031631937693),(1154,3394583752916427022356),(1156,136349240836228),(1158,51510160965148391766219091156899348486),(1159,436896997912944672),(1160,29319845686892426971840520),(1166,202317522141229),(1192,1860056472005361702),(1197,563003284903133216),(1199,886467830881747137868582928404),(1201,905332389907071057),(1206,238048294379556),(1207,37782510954692559136620569),(1209,1040449725516685447),(1210,210015244755038),(1211,188022797295701),(1213,140200551743650),(1214,1720444882952806462),(1216,8227639708527095914504),(1219,1387155418501259289),(1223,3383639),(1224,3468379743010341568520),(1225,436896997912944648),(1226,3383607),(1227,4685855840826284122137),(1228,18858098738),(1229,279252316102795284),(1230,9187591054926795743357),(1231,69827377766453),(1232,3416445),(1233,3121505),(1234,4612122919274396745760),(1235,37783433354953239219109920),(1236,38388006895661207953580057),(1237,11474446831480069406758),(1238,140203706269907),(1239,2150190459932442673652468245798932),(1240,154487692648530),(1241,28412966863747914834059281),(1242,194072325898302),(1243,1040471),(1244,188022797295667),(1245,138003474981012),(1247,20804255797),(1248,140204713017564),(1249,1531274456680013844),(1250,1148539965200285846),(1251,3383679),(1252,38388006922706997926600733),(1253,572025878327517244),(1254,188022327517254),(1255,8523538517),(1257,3121521),(1258,4686036004056188289104),(1259,11363757328498918924313),(1260,9335174015816044159133),(1261,1121513418694115409),(1263,140204712886460),(1264,3800443658184346378260),(1266,12416393256),(1267,140204712886324),(1268,2892087),(1269,3137889),(1270,38387896242242555669512224),(1271,16711622708),(1272,3023157),(1273,64987179143083960426365063),(1274,56630687875110),(1275,2548021),(1276,963883583378350223),(1277,3416405),(1278,136349105791001),(1280,4612068869477637496852),(1284,15827743316089871400992),(1285,1878030185027371028),(1287,12415467544),(1288,68725181423645),(1290,139104999931956),(1292,140204713017532),(1294,9408852905719019782279),(1297,6912925703),(1300,1387155418031357977),(1301,136905774579798),(1304,3023207),(1307,262470492037476332793191841836),(1308,16711868600),(1309,1148541614467727495),(1310,959370087072161844),(1312,120960709206164),(1313,9335043396581027332258),(1315,1148557009710989502),(1316,1148557007630491810),(1318,1044947826982305928),(1319,105015844151461),(1320,3416373),(1321,3579091736498750930976),(1322,4612068869479248314397),(1323,25692699261630871540932613),(1325,959379434061930643),(1326,3514709),(1327,140204444549304),(1328,9297843613625530097688),(1329,9298280545261616537801),(1332,1013428127148482695),(1333,3383655),(1334,20804255763),(1335,17114800312),(1337,4686036005155095838768),(1338,4685968442363652587568),(1339,7748194943147759584626310600212524),(1341,1589875680345833559),(1344,14094969866804146077743),(1345,122607224619151),(1348,1391681012522254396),(1349,37783433282875301464145940),(1350,14020097521897922011165),(1351,959379434061930644),(1353,9408979025751449460898),(1354,905324690440110225),(1355,118211795386501),(1357,1148541614803345561),(1358,67103426737414140121596054),(1359,6789122481387425824901),(1361,13023838211936069525533),(1362,129757943185445),(1364,38387896242240905932324934),(1365,3449161),(1367,3579082721602243395592),(1370,69827377741877),(1371,572024229194014758),(1372,900803498021822473),(1373,102266460979345),(1375,95668719894569),(1376,1135034664614461636),(1379,1661854653530554404),(1380,1589839394113216572),(1382,37783433305410893599178784),(1383,18858000422),(1384,103366441443361),(1385,2576175537922622588514282166984740),(1386,75263934305761164495749280),(1387,1585336894332993561),(1390,170428463489062),(1392,959367886237016214),(1394,572025878663102544),(1395,3514711),(1396,391859901523542054),(1397,614073875976916142143262752902),(1398,32039854985043498058162180),(1399,9335160511064878801074),(1400,12544222866021097578525),(1401,67),(1402,1711471770773463132),(1403,37782916796576829731733536),(1404,138554371571901),(1406,37783433354950489835978772),(1407,1585320401322975264),(1408,114860054490519153861533704),(1410,1148555905367113890),(1411,423386199231971366),(1412,33551491928950896100589612),(1413,1333088032240377873),(1416,574472488588427835350440443989),(1417,15938549880221713530900),(1418,12101501001654193168409),(1419,8707908162163903733966),(1420,15053020599039849799746),(1421,1544788003401547844),(1425,4058770138308480204832),(1426,3984933619668022067232),(1427,2213847997219260760072),(1428,7379400274594278998037),(1429,828760199582089268),(1430,11363577184513824161817),(1433,572010484694687769),(1434,109960827248721),(1435,8117414155484079988869),(1436,29319845686869884097691656),(1438,1720444882952634419),(1439,1139537163924963430),(1440,279244069765586952),(1442,20804788262),(1443,1261061223655571464),(1444,103912170749980),(1445,70427788251386837885681716),(1446,2433305),(1447,841831266642862133021270769670),(1448,391858252256002086),(1449,139104999809181),(1450,37480611401557445557133340),(1451,3394583760613008416788),(1452,27808430166941764950327304),(1453,1148555360644874430),(1454,1148541614467702937),(1455,4685936917165052960809),(1456,10920936402532599889945),(1457,238051180060713),(1459,117112081981461),(1461,139652338819167),(1462,1044959372659425413),(1463,227054990180414),(1464,1878069772278399068),(1467,1878069769794920477),(1468,2951807853051380965384),(1471,15790975927630359339028),(1473,3800466180030908145696),(1474,1544788003401547784),(1476,554659404659050867546205044872),(1477,423388948346871828),(1478,15385147558008749203492),(1479,1261061227682373657),(1481,1711436586065240109),(1482,31133418946815949248544841),(1483,62569327638966539927036037),(1488,4686036004056188305456),(1489,959382179619610757),(1491,1661854653530554376),(1492,118211795779732),(1493,572025877857476637),(1494,9372080965826292457557),(1495,4612235505416387600413),(1496,68312426258419626032734356),(1498,22064409012135406325628945),(1500,16711753912),(1502,1860047126156468294),(1505,12544348967910376710169),(1507,93701159931590116928561193),(1508,136354475008087),(1509,9408686255487759679633),(1510,486428896494166033),(1511,1477220814649696264),(1514,12544348966810663755796),(1516,7933005276386017091719),(1517,66497856833787026402869393),(1518,631419243840446821342454792354),(1520,1040455223410835663),(1521,1108009218089869510),(1523,3468379719917845553172),(1524,900799093062967305),(1525,38388006841633956014825497),(1526,1261054627659587589),(1527,103915527094429),(1529,8301863592269435912349),(1530,24181209932196912868524040),(1531,5172638446277916349715311008317596),(1532,12101501001654193168391),(1535,210023767433310),(1536,37782068079683264107937804),(1537,828754151395762311),(1538,210015244755031),(1539,572025879065714726),(1540,235847391846420),(1541,1013427027905683616),(1544,1144051210187161672),(1545,1013430327111319709),(1546,7416419867934143488133),(1547,1585320401255964704),(1549,446499651826177397732060062507843207897096),(1550,7416311779893550694533),(1551,963871486065713285),(1553,76171440372250674405605533),(1555,124257968619629),(1556,1035944471051493460),(1557,1035945576267300947),(1559,9076843046387410083975),(1562,4686036001306805141552),(1563,1022420481855488052),(1564,1477220814515478536),(1565,74959784110218773909274640),(1566,1139527817807241268),(1568,140204712763580),(1569,1148541614467629206),(1570,3800466180030908145689),(1571,12101424440460393652241),(1573,74357498236005668173193351),(1574,1148541614467727510),(1575,7261407202490122826640569569476646),(1576,1657394489109307440),(1577,684626311486185496),(1578,1134986279256465449),(1579,954842291477291049),(1580,6494006103054195196039),(1581,572013783833550889),(1582,900799095143538729),(1585,1585336894333091865),(1586,995412629462950021),(1588,9408852904619508170900),(1589,8117535783463230349364),(1590,1720444885033402430),(1591,1396256088727994491),(1592,1148557009710866622),(1593,138004548583588),(1596,124830999840723207845503046),(1597,210027525693534),(1598,9150566960191495544977),(1601,136351925542928),(1604,314466089898014508338383159316),(1605,11437458741348236861444),(1607,3394583749617892139028),(1608,210015244632161),(1609,1148557008637272279),(1612,1148536116574019785),(1613,9408979024651333779644),(1615,14631420108),(1616,170427658084359),(1617,6383294111765480226956),(1618,196821105041475),(1619,15384998935372755279892),(1620,1585320400853245984),(1622,202317320953929),(1623,1261048030589878297),(1624,544759510679549847462585974924),(1625,37782510914157412301873172),(1626,1711436584052031547),(1627,1711436584052023325),(1629,1477290084553793544),(1631,1040453574143418569),(1632,1135030266232430748),(1634,140202431144134),(1635,9408979014756333183182),(1636,8302016735000147902669),(1638,1585388571379499040),(1639,990910129817288852),(1642,1040449725718405270),(1644,9298118361792853803060),(1645,7859141725703172726920),(1647,8302025711409318494260),(1648,210015244632123),(1649,76170591758968490734878868),(1650,8043748802220925706402),(1654,14647097636781151133702),(1655,1139547059999326365),(1656,2951807851951869337608),(1657,309517049491786097645614063637),(1658,571978045544669192),(1659,140204712648866),(1660,69827377766438),(1661,122408425186410819356295234),(1662,119688342092277903713206338),(1664,1771072099553707761672),(1665,911234490275600572310131965998),(1666,702645114753835061),(1667,1261030437329993735),(1668,136905708339252),(1669,1130504672546816052),(1670,9076798001593969721415),(1672,29319919442325929816432660),(1673,1711436584051908637),(1675,29319919473868719998107673),(1676,7859209280796557885492),(1679,9371846778646071795753),(1681,1044949476249747589),(1682,1108009218089869462),(1683,29319919527918515347783700),(1685,123314344747336099095494722),(1686,7564070402610823307400),(1687,8523395679379461947524),(1688,38387896273767753061204000),(1689,1720444885033402462),(1690,66498484090639526938181777),(1691,532374972757682964120619630737),(1692,4990005140187388196255666880643097),(1693,170431214927879),(1694,51509735027119074660946957828498800644),(1696,1076486768202145926),(1697,119859250946199),(1698,1585320401457348681),(1699,74659729605326637284753460),(1704,11363757328498919055401),(1706,4990042279903893536822650238845076),(1709,15975623494759893843988),(1710,314474552489441279634735104029),(1711,188024743510103),(1712,3579091739247999860768),(1714,38388006895683748747452445),(1715,37782510954692559136620573),(1716,9924825746548594450498),(1717,1657384043010195473),(1718,1261061226876837905),(1719,136905708085432),(1720,124255820685381),(1721,609136020496080754009288392838),(1722,1612345298024783945),(1723,1720444883556876350),(1724,4058720595962860273696),(1727,37782510954696409709248544),(1729,135805256892580),(1731,9335043396581496996000),(1733,130305819648052),(1734,1108003720128938134),(1737,140204712829085),(1739,6936846556150277352340245801615364),(1740,9408979024647776108616),(1742,120960709206212),(1743,1477220814515544081),(1744,1148539963522293935),(1747,940928126220072593253959278596),(1748,563003285842878496),(1749,4612122909927339950112),(1750,1126035162276708530),(1751,169328817643540),(1752,170431214952489),(1753,120960574963845),(1754,1387137825576951828),(1755,123709958095001),(1756,12987070831176628543513),(1757,1261037034869596185),(1758,262463237744567271133242507268),(1759,12544222866020157857817),(1760,16712122569),(1761,9187478468785342161058),(1763,193520556818449),(1765,990909029500035205),(1766,9408884439714182586569),(1767,1148544913673674942),(1769,113262516625542),(1770,1148541614467686553),(1771,53332153114649),(1774,1112492474402897972),(1775,1121512867796861012),(1777,572013784035156041),(1779,2039977),(1781,10920936384940078211079),(1783,8264825944947502260245),(1785,16711868569),(1786,414379000178581529),(1787,38388006895683748143300637),(1788,1013422626637553797),(1789,4612122919274396909628),(1790,117112082899092),(1791,1148544913002610895),(1792,139101979844796),(1793,66496823744056356223737996),(1797,1878068121400131637),(1798,2040039),(1799,12101501001654193168401),(1800,29059178549),(1801,1013431976714698909),(1802,123709353992340),(1803,17114800360),(1804,572025879065796649),(1806,1108007568553951367),(1807,9076816017641746686098),(1808,16712122521),(1809,990910129816969369),(1810,1121518367436087431),(1811,855779047694802996),(1814,262474421489161483201370275844),(1816,123709958095005),(1819,7895909108658213396501),(1821,16980582452),(1822,8560081976655523029127),(1824,1139528917520195737),(1825,572024229798068262),(1827,138003609215111),(1829,9335092943325028974645),(1831,1044959371853865012),(1833,59243416400322270162124933),(1834,140201759989950),(1836,153941627314184),(1837,227055460081702),(1838,9408956500057335234684),(1839,123709957996697),(1842,170431214927913),(1843,1585389670891126816),(1845,70126036425325599721046068),(1846,9334737104521325355032),(1848,609136020754357694537387278470),(1849,37782510914157413711216669),(1851,120960709206217),(1852,140202431144086),(1856,5756068781163868618805),(1861,21104030009140724628202379155176013868),(1862,279256165802811417),(1863,86321663098932),(1864,846777894948618292),(1865,9335047913376740253780),(1866,122608030015634),(1867,314468809833471633322033012780),(1868,8560284658432313163912),(1870,15089819494550180372486),(1871,15385147560759206117436),(1874,227055460081726),(1876,4612240021110173220910),(1877,1585320401457192977),(1879,15385147558008279416877),(1880,16040902799),(1881,75566055071188231870718099),(1882,423386199433396277),(1884,3468379745756368805908),(1885,3800466176181677662233),(1886,138546787024920),(1887,959370085729984564),(1890,77078097838970448727629990),(1893,9408668228994487951412),(1894,188022998622293),(1895,1148544913673773246),(1896,123709823770784),(1899,140203706007647),(1900,954848886466486293),(1901,463924093772226592),(1903,123709689569481),(1904,3579060207452598640665),(1905,9408852908468201922720),(1906,1612459097813557295),(1907,1013414382112473241),(1908,17114800329),(1910,14093884498193163231319),(1911,4612077878327770497053),(1912,14093884498193632993367),(1914,12987070831177568526409),(1915,121510330744989),(1916,16711491737),(1920,562996686826676253),(1921,1148541614467653792),(1922,1148538315932745878),(1923,462804790350056340991316879557594156417028),(1924,20804059155),(1925,9150598488687086141597),(1926,1013411081496985736),(1927,139104865665236),(1928,911161349673136999998436245570),(1930,436896997510029337),(1931,122060220457095),(1933,1040455223679312073),(1934,22951977047),(1935,2576128491667288936085707345477676),(1938,1585320401457225760),(1940,1116979029519540358),(1942,8301890618265246646429),(1944,135804451725513),(1945,1148536116775346377),(1947,38387453493361538199175216),(1948,1657385142522028080),(1949,136905774579814),(1950,70125556787483128968265780),(1951,1008926177124515936),(1953,684616420914790424),(1954,1860157077789138982),(1955,4021673968383801278492),(1956,20805312565),(1957,123709823778969),(1958,562997787881807901),(1959,123709488226449),(1960,2150173130585465956269840052797468),(1961,1013431976244912329),(1963,119687567288493311217205314),(1965,262470492295739760873408970758),(1968,22885687349),(1970,9076843046387410583591),(1972,9371950409823395930318),(1973,828750302635253896),(1974,17114325164),(1975,1396172513494868009),(1976,1261021640901402632),(1977,170431215026217),(1978,1720444885033345086),(1983,153933305749512),(1984,1720444885033271343),(1986,136903627710648),(1987,75264118773201901591314632),(1989,37782953658532082238308398),(1990,1117016417478811854),(1993,954875284611965077),(1994,1819512526996881452),(1995,1148557008704086178),(1996,76776087263045087360901161),(1997,8302034749398522790045),(1999,1139534415213011077),(2000,544758000149532182776164556934),(2001,1711436585126027349),(2003,311994441502579288907440308268),(2004,193522570108945),(2005,436883251265740808),(2006,572025879065714729),(2010,572004986734059528),(2011,170436315299878),(2012,4685968447310246879273),(2013,1261061223924047892),(2014,1148541614467711129),(2015,1657384041668223024),(2017,17614360255194815450199064448174727207),(2019,140204712886429),(2022,1783483730447704105),(2023,119688268305299409180672066),(2024,1711436585126035507),(2027,1387155418501259293),(2029,1612349146650951721),(2032,1261048030589820948),(2033,138552828133500),(2034,123709890871453),(2036,262470492037476332793527386156),(2037,1148553160346525911),(2044,5756068766866458976280),(2045,32039744336098754963087385),(2046,140204712927389),(2049,4686036001307006525525),(2050,3911169165218134999084),(2053,140202632265839),(2054,8560302679977648242821),(2057,8486511190180530675753),(2059,12544348973407935283220),(2060,9371648620262064889941),(2063,15089819494548301324294),(2064,1720444884831682607),(2066,1477231810236194886),(2067,1116978479696093205),(2068,4058720597062371901472),(2069,66497856833787026402918545),(2070,32039744336102602649706521),(2072,1117016417478754461),(2073,1117016417277452433),(2077,37782510914158511813500948),(2078,123709957972128),(2079,129661205255272506666983444),(2080,93997893576640946013151252),(2081,76170886942895869164757156),(2085,123708816728209),(2089,12654826762671814287367),(2090,1148554259522642124),(2091,136902686867480),(2093,117108525670534),(2094,436896998315434009),(2095,1261048029516038151),(2096,70126184003803232857030790),(2102,68723033743385),(2103,20805115954),(2105,2535563671855448907461402672087084),(2106,3023159),(2108,1585320401322582033),(2109,4612122915425703338009),(2110,180877045629008),(2111,139654620438613),(2114,463918595878305799),(2115,3468379716618840866835),(2117,119861063303365),(2118,1585388571379441696),(2119,3579082704007037354001),(2120,3579091732647238639636),(2122,436896997509898260),(2123,1148557008704340130),(2124,37782510914142569163391001),(2125,76472675513805021669228689),(2126,3468379739159299039239),(2129,702645111263338520),(2130,66498779238544706290983045),(2133,67405252188283597323616392),(2134,1139547059999383758),(2135,1387177408666705940),(2136,123709958037661),(2137,60754426100887967289737362),(2138,1013431976647631001),(2139,14905446626656480772125),(2142,123160269340877),(2143,64987179224154252015452292),(2145,188022998655063),(2146,188022797295635),(2147,1396185707030372393),(2148,609136323133350497794323972231),(2149,1008885487811043369),(2150,2068969201561778894193766430818310),(2151,70126220915305778919956615),(2154,139102919499972),(2155,7784949385304058568721),(2158,270245116848054292),(2159,436882152760778777),(2160,1117002668414541833),(2162,5172638438418754747518206948327572),(2164,314474553006017673191443873838),(2168,140202833731759),(2169,56630687875113),(2170,56630687899689),(2173,138555176222816),(2175,8486204919017993150497),(2177,1860056472005361705),(2178,11438129882709632868405),(2180,10920688686960707051525),(2185,1720444883556851799),(2189,15089733919008555704326),(2193,69825901289545),(2194,990909026547056772),(2195,3468379728164182761491),(2196,1540287703718486023),(2197,153933574250504),(2199,990909029500035206),(2200,16711868468),(2201,9408979023553030185167),(2202,1108007568553976006),(2203,990911779084845262),(2205,1139528367697264668),(2206,479135186863251998781959667661245834952736),(2207,12986944727638283509792),(2209,120410550632592),(2212,1139528917520195732),(2213,609131486839280781825302331417),(2216,9076811512392852299977),(2217,309512817329044202415060058120),(2219,1612349146650976263),(2220,1261030437329993745),(2223,153934379556881),(2224,1035942826683719814),(2225,210015244755047),(2228,1540282755446284295),(2230,1585320401323032655),(2232,8523395679379461972100),(2233,1914069978370613265),(2235,37783433354946641343520793),(2237,74357498236005667703390343),(2238,574471886228703599404045074567),(2239,462804790350056340991316879557594626301958),(2240,1148557008167354556),(2241,1032474032692810695355735900166),(2242,1148557008704299221),(2243,69825498578969),(2246,17613995129723222823564464061862264836),(2249,119996218102232281767944210),(2251,270245116646727700),(2252,105007387418644),(2255,37783433251346255580471321),(2256,2576175537620723188519148976594988),(2259,1139527817203261573),(2262,12684861492)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2596745 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc746f18bb91225 0x249c1a78df30172 0x21c0988129030a 0x4c4043831d1bbe) (w 0x3be400980088253 0x21c5dc8913069e 0x4e18e8a390172 0x21e3648b6705dd)) (q (w 0x9ca098c9c722c5 0x204405c417d9992 0x4a418e80091472 0xce09180328253) (w 0x5b20c2c60f0d3d 0x4a44ab80090016 0xc740098a6f1c1a 0x118c3e940139bce))) (q (q (w 0x4e00980b68253 0x1b240b7866911d1 0x29ac0c58d13196e 0x1f4c3e887371342) (w 0x10ec29b88ed0fba 0xd2c6ae89670dba 0x3bc0d9800915e6 0x254c570888702c6)) (q (w 0x252448f849512e6 0x4c423816503b2 0xf4c2b8813b003e 0x9142ea8e3c816f) (w 0x18f434f8a75056e 0x16744b3837d16be 0x252448f84950012 0x4c423816503b2)))) (q (q (q (w 0x58e2b8813b003e 0x168c00884531381 0x259485684e102c6 0x76423c805b016e) (w 0x25cc4a9813b02ca 0x58c86a40118026 0x259402e84810b46 0x363434a89671aba)) (q (w 0x247c24a8ae1110e 0x7c42381d91292 0x5940d980090ae2 0xdba02ec0130276) (w 0x1b3c314863d12a2 0x27ac47640b792ce 0x83405b851f1aee 0xdf46ae896500ba))) (q (q (w 0x363419b869512ce 0x6cc00485710022 0x25cc4a98ae1110e 0x7644a4891f092a) (w 0x7c009884702ca 0x92c34f40118276 0x17442eb821500bb 0x42b427086cf016e)) (q (w 0xdf42c18d6512ca 0x391c78b83f712ce 0x247c24a8011138a 0x221c4a988471292) (w 0x2b844b980130012 0x4ec0b281d9003e 0x78c09e40118016 0x72c5ec8f28816f))))) (q (q (q (q (w 0x70c56641638026 0x14cc4ea416d8a6e 0x383449b41c58c56 0x16742cf8c9e83cb) (w 0x7f663986d483d3 0x44d20ffc5611d25 0x1446e9420384ca 0x8865e1827880a3)) (q (w 0x13c2112ce0d1f0d 0x1a547f5423783a6 0x92e34991328487 0x89a12ec69510e5) (w 0x20c72942278b3e 0xa765d7827884cb 0x2a4a156c71b04f1 0x11cc76242b38d66))) (q (q (w 0xb4600a8ad48573 0x3e9a177c18722e1 0x1408a42f38c36 0xbf60c38e6a822b) (w 0x9e2188c1d10fc5 0x191487443179e02 0x7de30c81f6863b 0x14ea195c97b0a25)) (q (w 0xff413c43378d26 0x1660de8058867b 0xca20eec1f103b9 0xccc05943298cee) (w 0x1a7a059c6831656 0xb2c34f431f863e 0x7e60fc869e8597 0x1a7a163c2c70d3d)))) (q (q (q (w 0x184c34f42cf859e 0xd16302869e8667 0x1a7a1a6c6110d3d 0xc6c34f43538c16) (w 0xc3e187869e8637 0x1a7a120c2410d3d 0x24c34f408f811e 0x25604a869e8127)) (q (w 0x1a7a044c0890d3d 0x1e434f4085810a 0x206040869e80f3 0x1a7a10fc21f0d3d) (w 0x7ec34f42238446 0x806100869e83f7 0x1a7a046c08d0d3d 0x91c34f4315862a))) (q (q (w 0x916122869e848f 0x8a2126c24d0d3d 0x8b41054229845a 0xd5e11686148417) (w 0x27204dc22d0135 0x10ac2ee409d845a 0x1764143820a845b 0x25420e435d8bba)) (q (w 0xdb64f288f486cb 0x80a14fc219053d 0x5425f86950b32 0xf6c46487448407) (w 0x741764047808e 0x91200ec103029e 0xd9c28541fb83f6 0x2a0451b436f8d6a)))))) (q (q (q (q (q (w 0x1a9c299857f0b52 0x38340098860870b 0x22cc54e891e8717 0x44fa1d6c431084e) (w 0x165c15a43bb8916 0xf4616780d8856b 0x247c42390e1179d 0xb9631f82e487e7)) (q (w 0x3521fbc98f1e39 0x82a024c0d90092 0x4bc27d4037806e 0xb143158fbe81ab) (w 0x1c643e687610a82 0x2a9404343fd8eba 0x1b1c31485cf068a 0x14ac7c540878d4e))) (q (q (w 0x10a604486168803 0x4222bc54509c5 0x348c09e401180fa 0x173c2fd84751896) (w 0xfbc34b86470c06 0x11ae0f186d908bb 0x5da23bcc651b95 0x3ccc23b8cc50a9a)) (q (w 0x95c10585de82ef 0x2a0a114c2290782 0x177c251820b04ae 0x82e0c683c10832) (w 0x95e6ff8ef709c5 0x11e604680810279 0x167c79f855f226d 0x4b4452447d897e)))) (q (q (q (w 0x1dbc06b90ca88ff 0xe3c1c6809d042a 0x28e4375831b06e2 0x245c42f8943079e) (w 0x4584112847b01ce 0x238c34684bf1c3a 0x11f423f8ba91c1a 0x2524706825d114e)) (q (w 0x29e25f80a6879f 0x614346831f0d41 0x11f66b98d8c863f 0xd142e7820116d9) (w 0xfc40258d8c88ff 0x37f468283fe8097 0x36cc74043ff884e 0x128e4f78a6e892b))) (q (q (w 0x35bc79e86790f45 0x1a82257c3c30c1a 0x250a269c3330636 0x117226cce0d047e) (w 0x279400841e383c6 0x6bc3994011897e 0x6be34b897307f6 0x29021aec68506b9)) (q (w 0x35c0698191032a 0x64625f847c81a7 0x656127822b00b9 0x452115c2c704d1) (w 0x4c4a440ab8156 0x1fec179865e822b 0x137619986a088fb 0x18341e1835d09c1))))) (q (q (q (q (w 0x9a40fc824e86bb 0x2702026c21f009a 0xacc2a5859d0512 0x28ec73841f99492) (w 0x9a210fc6950b32 0xe7c35d864f0596 0x3b2a144c6e90dd6 0x2ac19544df83b6)) (q (w 0x37541778c9f0956 0x16640c38b5d1f7a 0x26604c81fa8157 0x346487880b30dc9) (w 0x44d410f8a3b08f6 0x2ce2cc8695097e 0x87a0fdc38f0dd5 0x12fc89a86eb08f6))) (q (q (w 0xb3c1d0432b8b32 0x431402384f289db 0x27940ec83a2808f 0x373c7678c9e89e3) (w 0x13fe4f28ee689f7 0x37545ae825d193d 0x13602682468a07 0x25e430809710b1)) (q (w 0x171c2e185451dbd 0x142c2cd86da8a17 0x22409e450b9816 0xa1c127451180fa) (w 0x32b448d42878502 0x3ec268801a8a27 0x146631f877289a3 0x1a047238d4109ed)))) (q (q (q (w 0x13de34a86e90dd6 0x136c19f80ef0331 0x27ec1da80391d3e 0x121c8b641998a5e) (w 0xf8e1f185e8890f 0x35c05780c3193d 0x127c64f40498092 0x35e02480c3894a)) (q (w 0x8aa28dc1870565 0x1ba41cf86bb0596 0x14960e58a9e8457 0x14ee60a8f6b217d) (w 0x5ca232c48b08c9 0x6a60d881a90aee 0x16e02e805b0329 0x29241218b53193d))) (q (q (w 0x327a02ec1870d66 0x61c52482431882 0xe9431f83e28a87 0x1b2431587df0cd2) (w 0x14bc74f83690d96 0xb3c1cc43a59342 0xf8e1b085428733 0x24e1678093049d)) (q (w 0x3cb22a3cdd7126d 0x15360e983a1058e 0x55c0de8f25042d 0x217a0abc9271256) (w 0xf1c05b4115822a 0x88c1f7835306ca 0x293464f40b7864e 0xd4c04a8cc5044e))))))) (q (q (q (q (q (q (w 0x433c1d8421787de 0x5ac621900d098e 0x159a0b5cf1b07de 0x425c620859d0a9e) (w 0x92c0c38f970566 0x12d40df8d608497 0xd4c0b542b38afa 0x18a41da841482d7)) (q (w 0x114c6c5830286cb 0x10ac2ed85dd007a 0x153e18785cf068a 0x1d122abd0791081) (w 0x156e1bc9169218a 0x4da2b2c57d1b8d 0x4de7b58167183e 0x21c22b3c3df17f1))) (q (q (w 0x21442b384870aee 0x15ae2978af31dea 0x102a0e4c1c91a69 0xf66244806507b2) (w 0x3acc78283fb0279 0x15be64f86b9193e 0x2ae0ec8f030155 0x32a42328c170221)) (q (w 0x442232c1bd0223 0x161639685798fb2 0x27ec2198d711f45 0xde43ab44339342) (w 0x327a2d1cc8b06e6 0xf22ddd03d0cfa 0x3a3c74845bd986e 0x12e440245cda35a)))) (q (q (q (w 0x12243fd45d185ba 0x7de0fb8fd08bab 0xe522ebc215189d 0xcfc2a14395891a) (w 0x17661258542891b 0x173c8bd864f157d 0xf0432383270c06 0x1947ad43278d2a)) (q (w 0x179e16a8d5080cb 0x4f22f4c3431969 0x2922042c079010a 0x61c05945ef830e) (w 0x17d60e78b888167 0x33922fdc0e91b59 0x11dc0bb846d14b6 0x331a302c1871e66))) (q (q (w 0x49c54b460b8bde 0x184609181c88c1f 0x3a02309c1270279 0x23422584e31f42) (w 0x335420e8417219e 0x61c1df84bf07de 0x105e80c8932811b 0xf4216cc2d910b5)) (q (w 0xdc0fe43d1815e 0x68433f80391762 0x19420540378daa 0x7bc1a840398812) (w 0x3ce2032c2eb05da 0xbb20fec6450576 0x28da1a8c2eb16aa 0x18562c180450f56))))) (q (q (q (q (w 0x2704158863103d1 0x18660c389330c2f 0x246230fc4932121 0x30a4189462f8d82) (w 0x18d6017891e8c67 0x12fc08b89730279 0x341473b81908c6f 0xd142ed463f9d02)) (q (w 0x29046d9863e8c83 0x18fe3488e0d097e 0x3b7c46e832911c1 0xca633085990b7e) (w 0x2e8453984891f15 0x383419445bf8c7a 0x14ee04a853a8653 0x33c06b80a90279))) (q (q (w 0x327a067c08503a2 0x40cc06780d9015e 0x138a042c08503a2 0x12fc45680cf892a) (w 0x18fa06bc53d125e 0x147c0e8cd9d13b2 0x160c0de8d10892b 0x192e4f88f108c8f)) (q (w 0x12545998e0d0c65 0x194618d81588c67 0xb040f78ac718a1 0x18f410a8fb91d2e) (w 0x327c22f86510cb3 0x38344308af30c62 0x1b5c314836f10c6 0x14b4298884d06ce)))) (q (q (q (w 0x147c319885b0a42 0x245a1b7c4950d22 0x217c493886d132e 0x1a4424a836f0ca2) (w 0x12564cf892086df 0x3bc28f8e770c8e 0x482319c51f1482 0x218443481218d4e)) (q (w 0x370c2b88e0d0c66 0x18ce1b781870a3e 0x18cc332c4d921f5 0x18ce348865106de) (w 0x19de4aa852f1251 0x14cc7c5892b0cb1 0x3ee41bd83750a5e 0x161441646598c7a))) (q (q (w 0x41c1a84585905e 0x192a33fc93112ba 0x1964498867f0a5a 0x316c2ba85a90afe) (w 0x2bcc16a8fb906f6 0x19dc31e83af0302 0x298442d464b9c1a 0x49618d81248cb3)) (q (w 0x1af233fc70b06a1 0xe64123824f00f2 0x261c514833f03da 0xd2451b4079859e) (w 0xe12123cdaf215e 0x271c3fe8ce1123a 0x446c12387630ed2 0x16a416a863d0436)))))) (q (q (q (q (q (w 0x109435386490b56 0xe162bf85750a66 0x16a632c864b0249 0x11bc16280cb0815) (w 0x28dc3b0848907ae 0x20ac31e85bf0e32 0x32e47388291556 0x18b45c98db5102d)) (q (w 0xb1485780ca858b 0x18f4473882f0e16 0x16a433240cb8d4e 0x185a1b7c36f0c66) (w 0xdc47d5446f830e 0xd9c42581cf2136 0x71c5da45a9830e 0x255a2d4c0730b52))) (q (q (w 0x105c49185a9042a 0x383428f886d08de 0x147c0e88619020e 0xb620e8c6910ca2) (w 0x7444358fc70c7e 0x167412a41d18a3e 0x187a12acdc31b3a 0xf240f48923037a)) (q (w 0x36746e185711cee 0xb660c38a4101de 0x2eb4499446f8a3e 0x15c40de8d168b3b) (w 0xf5c1ef840e8b53 0x18ec3db8bc6881f 0x103c58a87970f32 0x1cc24985630b52)))) (q (q (q (w 0x24ac48985330a46 0x85416a859d1262 0x1cc2b1459d8cee 0x41c29789210b53) (w 0x19dc10a82d50b3a 0x38342378af310da 0x167619986a288df 0x21aa237c46f0249)) (q (w 0x744237865904aa 0x7460c3836f0a3e 0x95631f8ee9079d 0x85443685a9122d) (w 0x41c706894305aa 0x954493865110be 0x1a441b781d1129a 0x3fc15141d18a3e))) (q (q (w 0x461a151c88704ab 0x11be48f836f8926 0xef22d4c949005e 0x16a443345bf8052) (w 0x7e44b345a983a2 0x61c0e885a90c2f 0x24bc59988668b53 0x18660e889490b52)) (q (w 0x259a30fc2990439 0x221c30c86339f8e 0x147c2d4892f0a62 0x29da2d4c1d11292) (w 0x1f444d089c71726 0x259230cc6a70fa6 0x25242d4864b933e 0x73c815465983a2))))) (q (q (q (q (w 0x3a540cd466586c6 0x73c85280a906aa 0x42aa096c12d000e 0x40c176419b8902) (w 0x2944240c3bd0b7e 0x2324034872519e2 0x1c940fa8a0a80d3 0x446c86e814d0692)) (q (w 0x1a41de8cf100c6 0x6f44b2890705aa 0x1c743a087871292 0x25642c08759084a) (w 0x1a64a48493120e 0x147405d81690355 0x1b7440485f50d72 0x333c21283c908be))) (q (q (w 0x18c07782cf2236 0x5440a6884700be 0x1f74396873b1ada 0x241c4ac80690b6e) (w 0x6f449784bf110e 0x1a64a48493080a 0x1a41dec001123d 0x219c29185330a3e)) (q (w 0x24bc29b865912ce 0x25242d489650a5e 0xde451b406983a2 0x446c86e899b0686) (w 0xd2486e451d884a 0x1476212851d2236 0x1c7452887870901 0x32bc67885810e4a)))) (q (q (q (w 0x6f403982d51a2e 0xef448389590926 0x14bc2918533125e 0x219c2d4806912ca) (w 0x254a034c1d11292 0x33c69781d1847e 0x24bc25f851f1b66 0x944b288870a7a)) (q (w 0x11821dec18700d2 0x147c230c5930b2e 0x944b2853d125e 0xef60348887077a) (w 0x416c70e869703a1 0x147c0e8c4bf09c6 0x147c230802512ca 0x164e39f880c8903))) (q (q (w 0x29444179021048d 0xdf42c887710f6e 0x91e3538ab51032 0x149c083890712b2) (w 0x259c240892f0a72 0x259c1de802512ca 0x221a1dec06910ce 0x944b2851f01ae)) (q (w 0xf5c28e40d780d2 0xb540dd821b17ea 0x166471880d68437 0x35e034851f077a) (w 0xb0c24b81bb032d 0x1e5460d419780e6 0x191474543bd8e9a 0x54c1de87288903)))))))) (q (q (q (q (q (q (q (w 0x125c0cb81bb0c76 0x35a0cbc0730586 0x8fc1a745a9824a 0x220c12345bf9266) (w 0x14f429385391116 0x91e5798ed90b7e 0x18fc1238ff910b5 0x147c01280e10652)) (q (w 0x29ca123c06901ae 0x18fe4998c2918ae 0x2584491821b1095 0x149c0838ab512ae) (w 0x314c61a421b95e6 0x18fc10d886110d6 0x112421d8ab91b3a 0x15c464f84851dbe))) (q (q (w 0x1c1476885c91826 0x38412381d31c62 0x35c1948e0d004a 0x1a603485a90a3e) (w 0x138c6d980111121 0x3ea206bc92f097e 0x86e1be8583136a 0x9340ae82231e51)) (q (w 0x2cdc04782cf0a02 0x2ec5c442238396 0x3c4422f83d70ef6 0xadc42387fd011e) (w 0x3cdc0df882b105a 0x2bcc1be835f1922 0x25242c1863d0926 0x247c296852112a6)))) (q (q (q (w 0x259c0e589e50a76 0x35c29888871f8e 0x252428f896500d2 0x17dc106830c8177) (w 0x1f7437087b70c76 0x211c1be8fa9037e 0x1a5c1a285cf0446 0xd9c7e389670176)) (q (w 0x14ec48f849305aa 0x14c444381cb13ca 0x147c034896501ae 0x160c62d40bb9292) (w 0x18dc4a9861701af 0x24bc25f84e31b66 0x61c4b280690a3e 0x17fc16186b08447))) (q (q (w 0x1459b8abf108e 0x19437c8762848f 0x4f40218e9d0dfa 0x5fc1308323048e) (w 0x147c25984c714ae 0x14c4443836715e6 0xdf416a858312ca 0x1a406b89530d2e)) (q (w 0x8d20bfc78102d2 0x28dc10681ef0efe 0x18ec32286430bfe 0xadc6418f370646) (w 0x27dc032424792b2 0x8343c0832315ba 0xfe48648d2b04d2 0x61c16a853108be))))) (q (q (q (q (w 0x91c3998c59015a 0x86c1fd81af108e 0x3bc794815502b6 0x14b4290895915e6) (w 0x1a5c1be85830396 0x1a406b89530b9e 0x14c44438fc712ce 0x2524111851f12ca)) (q (w 0x5fc70f40658176 0x117c1fa8d2b098a 0x3a43188aef193e 0x1014032819d006e) (w 0xd9c266895915e6 0x254c2e786970396 0x3f1c4b3806901ae 0x25941118531110e))) (q (q (w 0xde4a480bb0a3e 0x86c280801f108d 0x14c4443811f1e52 0xb4280401f80d2) (w 0x7c0b081a102ce 0x254c0f1891f006e 0x147c7e3896701ae 0x221c0e5896506ce)) (q (w 0x252405d82230a62 0x4e4288401f80d2 0x1a44f2816702c2 0x24bc7118886805b) (w 0x252400f852f0a6e 0x224200fc0690a3e 0x592008c0110852 0x47c794850100fa)))) (q (q (q (w 0x44497853d110e 0x25940ec89e5005a 0x46034801f0212 0xdd4363831d1fb5) (w 0x208427c8f6f07a6 0x1c2c230899514d6 0x259c3538daf0ec6 0x18dc280850312a6)) (q (w 0x2bcc28f80ef024e 0x54295834b0022 0x4244b2853d125e 0x12fc271801f00d2) (w 0x259428f853d125e 0xb600f80690212 0x1a40168061110d 0x18637f8966806f))) (q (q (w 0x1a400f850312a6 0x42bc80240658022 0x1c2c705820f0bce 0x1a9c4178827156e) (w 0x12cc2b8896712ea 0x178c4b982ef0156 0x25944ac8a6900ca 0x3bc00f80110212)) (q (w 0x221c0348f29023e 0x3c2c032407d805a 0x7c016888703b2 0x34198406580d2) (w 0x37e422780bb8136 0x3d2c3828ed10956 0x440ec815f1a4a 0x78c28f869700fa)))))) (q (q (q (q (q (w 0xb444380650156 0x109203ec069003e 0x12042c890af09a2 0x179c4ba8c6d090a) (w 0x29443ca882f0b82 0x1dc43ba87b7056a 0x1f428083071bf2 0x256457981e3123e)) (q (w 0x149c16a801103b2 0x259401b892f0a72 0x259c28f837d0212 0xb444380650156) (w 0x1a40098069003e 0x7e15188668023 0x7c0c3909712cd 0x3fc146401f9292))) (q (q (w 0x2bfc73b891e805b 0x118c0f087d3125e 0x4400f89650696 0x221c07f89490386) (w 0x1bc138401f90ce 0x1fac772872d19c2 0x1f743bb8801105a 0xde57f8c091af2)) (q (w 0x254c49786c10c2d 0xa45144065830e 0xd1c52889951a7a 0x241439287230972) (w 0xde41b98b5708e2 0x194034cc8f05ea 0x241c4ac801105aa 0x219c4a980ff0386)))) (q (q (q (w 0x19600f88871292 0x35d45848291146d 0x1aac3168a6b0ffa 0x1f443eb86690d52) (w 0x2bfc6d58acd15ee 0x241c4ac891f0926 0x444978e7700df 0x1f61a589530386)) (q (w 0x62c052850d1ad1 0x124424c82750046 0x30046b387090e6e 0xd2c03e8b131ce6) (w 0x4400f806512ca 0x25240e1890712b2 0x7e433888701fe 0x3fc0e1863d006d))) (q (q (w 0x167c30540238926 0x2564011891e806f 0x4401b8967005e 0x8e443854b12a6) (w 0x256400882d500d1 0x254c07f81c3120e 0x25244338023125e 0x259a011c01f110e)) (q (w 0x247a01bd18504aa 0x1b640168aff079a 0x44f2016c1c30022 0x12dc1a387dd0ae2) (w 0x2d5c238872d148e 0x2e3c1b8837906e6 0xb540168967191e 0x70c48389590022))))) (q (q (q (q (w 0x24bc21c869701fe 0x221c4a48023006e 0x18d2011c01f10ce 0x70c38187d315fe) (w 0x15a44b2834b01fe 0x44443801f0046 0x254a00fc94910ce 0x25246c989670d82)) (q (w 0x2bfc70887dc8047 0x247c6c989670022 0x12c431d8312805b 0xd4c1f7912f00ae) (w 0x8c0de802d19aa 0x25246c989670ac2 0x8c599892e8047 0x7c319802d9292))) (q (q (w 0xb4433403790ce 0x6f44cd402d803e 0x259c34a8c7106e2 0x252401b8cef005a) (w 0x7c011892f020e 0xd444be402390ce 0x1f4414d870b138e 0xe242d7866b0fba)) (q (w 0x8c325402d85aa 0x86418440379292 0x40c07987b71a7a 0xd0c1a488550fba) (w 0x247c037849315fe 0x15e16a890712b2 0x3bc2fe896310a9 0x202454783bf14b6)))) (q (q (q (w 0x3264302817708ee 0x61c25f801100ae 0x34f202bc953037a 0xde425c8029132a) (w 0x2d5c48290990e46 0x25640088b8f191e 0x41c4a982d5120e 0x24bc0f083490686)) (q (w 0x259400f81bd00ae 0x259c43389490046 0xa640d44057806e 0x1cbc3ab83790616) (w 0x3abc0a885e910ee 0x1edc396873b1342 0x21543ee87d301e6 0x19616a849315fe))) (q (q (w 0xd4c0bb808d0db9 0x44032891f197e 0x219c0c0890712b2 0x124451b4065830e) (w 0x32cc1bc84b70b02 0xd246478b5712de 0x24bc08381e10686 0x241c4ac801100ca)) (q (w 0x15c0de896710ce 0x259400f8867006e 0x36ba00fc9490046 0xd243ab40239512) (w 0x194c48f40378686 0x1f743968cae80af 0x247c008806595fe 0x7c4a48867037a))))))) (q (q (q (q (q (q (w 0x1e6c5764069805e 0x119c2f5857f0fd6 0x392c4a9863d0eda 0xed4596865d03da) (w 0x19cc33784b9096e 0x29444fd84d509b6 0x28444b2890712b2 0x41c0e18057080a)) (q (w 0x2a8c1a08347125e 0x24bc00887670fa6 0x2a8c392846480df 0x44203ec107194e) (w 0x1762046c7250fa6 0x1bc4b3807d067e 0x25640088a1112ca 0x1be4978949120e))) (q (q (w 0x1f741bf86730cfd 0x160c6318c891a4e 0x44497810712b2 0x7c034806f1292) (w 0x22ea03ec6bf10ce 0x6f403e40a58e4a 0x3c1a03ec8671292 0x160c4b7411193f6)) (q (w 0x259c03e8965037a 0x219c0348949125e 0x47e1b385d880fb 0x7c00881bd00ad) (w 0x219c49781071292 0x1f7c245885480af 0x19ac25b865d0d8a 0x268426a84db0ce6)))) (q (q (q (w 0x6f40838a5113f6 0x10140de808d024f 0x1f408f896500ae 0x1a4497806f110e) (w 0x219c48389590022 0x2d0200fc01f1292 0x17a41ca862706f2 0x1cb44d08eaf0fba)) (q (w 0x40c16a8caf0e4a 0x15e0de807301e6 0x259c034c6a70045 0xd2c43380ff0022) (w 0x1be00f802512ca 0xe3c35e80070131 0xcac101839112f6 0x3e3446b867d1e9e))) (q (q (w 0x1a544568a3b019e 0x7c25f888700de 0x3fc593406f830e 0x2844443407d8696) (w 0x24bc00f802512ca 0x11840e8406f80de 0x155401289650133 0x42c2067c06f003e)) (q (w 0x7c06789670b32 0xee42c940cf80de 0x27ec14d84db006e 0x8c392872314a2) (w 0x1dc208fc6a7020e 0x2ad440c85912306 0x41c4ac811f20be 0x24bc00f802512ca))))) (q (q (q (q (w 0x47e008891f10ce 0x5de42390e11ee1 0x47e067811f12cd 0x31c12180050add) (w 0x40cc25280512062 0x17c06c8c3b050a 0x211c0568999029e 0xe0c1658c8f0376)) (q (w 0xcfc115837112f6 0x1a542cc82d50dee 0x33c4978107023e 0x944b288670022) (w 0x61c00f806f03a6 0x1cac0da8148800b 0x219c008834b16fe 0x221c2aa809880a3))) (q (q (w 0x944b2805100df 0x3fc0374051803e 0x1cc012896500a2 0x14600f891f10ce) (w 0x6d407f834b22a5 0x259c2cc90b1110e 0x944b2801100a2 0x7c433891f00e6)) (q (w 0x135425c918c80a3 0x1c9452889fb0cba 0xd0c45d82d5020e 0x1be08386f70692) (w 0xe7445d83711331 0x74c433862305aa 0x284437b8887067e 0x7c01289650022)))) (q (q (q (w 0x1444978107123e 0x9a2002c00510ce 0x61c5824051830e 0x31e0c38bee8133) (w 0x290a067c1871795 0x61c55d411f830e 0x5fe0c383b08293 0x34620c5c18717b9)) (q (w 0x61c5f941a9830e 0x7460c38f96835f 0x425a101c18719ed 0x61c6c3421b830e) (w 0x8ae0c388f48447 0xcb2123c1871149 0x61c6e14255830e 0x9a60c38d3684c3))) (q (q (w 0x3cf2138c1871d95 0x61c0194275830e 0xa160c382b08067 0x7e2146c18708d9) (w 0x61c2a641f9830e 0xa660c38f2c8523 0xdb2144c1870511 0x61c25742a3830e)) (q (w 0x1360c3804c8563 0x5aa189c18709bd 0x1664637416b830e 0x1dc435389670d2a) (w 0x25944338b77233e 0x61e16a801f004a 0x221c191c1d31e15 0x7c00a892f030e)))))) (q (q (q (q (q (w 0x61e508892e803f 0x16d2002c01f0009 0x160c1be81b9136a 0x252448f84930022) (w 0x431c83a81fc803f 0x15c419f85b083fb 0x7e4497851b0bb2 0x4400f89670372)) (q (w 0x252448f8493110e 0x97444c8500803f 0x64634a84bf0322 0xca6280863721c9) (w 0x259403ac1b900e9 0x221c4a4891f0926 0x3bc2b882068657 0x9740c88ce31c3a))) (q (q (w 0x1a544b2834b0022 0x252400281b9097e 0x183c1944191910e 0x124c00284bf0322) (w 0xcac4b3891f1292 0x221c00f8965030e 0x2dc2088952803f 0x442da87d1138e)) (q (w 0x140205bc0050b06 0x2a5406c8167006a 0x126442381d5059e 0x14a201ac095090a) (w 0x17bc64f83c11d32 0x259c10b8243069a 0x2540dc8035016e 0x7c4a4888713ca)))) (q (q (q (w 0x98c17540b7800a 0x8542ec833f01b3 0x254c06b896705aa 0x2dc027810b099a) (w 0x13e4438949003e 0x2de002801f08d6 0x1954226844b1cb9 0x74466288091c02)) (q (w 0xfbc05b8967044e 0x1400f86bf009e 0x4f426389c4809f 0x3040ca82010a02) (w 0x2de1a68095080a 0x29343ee8d5b00b5 0x2dc2b886dd0b6a 0x254008834d05aa))) (q (q (w 0x24bc0858005006a 0x6e403a8967005e 0xd2c00289e5006a 0xda431585d680b7) (w 0x344c2f486c90d96 0x2ddc38587e51042 0x24bc1a589071fae 0x444a9805b0016)) (q (w 0x259a02dc005110e 0x279410b803500ea 0x78c0024035800a 0x3314193880880eb) (w 0xd403ac075044e 0x13c4b2805b07de 0x7e4a48887003e 0x205201ac59f0759))))) (q (q (q (q (w 0x259c35386c90262 0x259400889530a06 0x912027c0050212 0xad4177405b859e) (w 0x24bc077860f1c2a 0xd2c00288f91b5e 0x1a9c36488210e16 0xd2c02780ab12ce)) (q (w 0x14008810912ca 0x259a027c887003e 0x7644b28f031756 0x5449780050212) (w 0x56443801f009e 0x34ec2f683d711f9 0x2bc41dc83b70cde 0x1f943b58a5d09b6))) (q (q (w 0xb546538fd70ee2 0x27c313401f8216 0x160c44e404f8142 0x247c2498011013f) (w 0x254c4b3863d1292 0x3bc2018f288143 0x2fc28c40b792b2 0x144205fc4930b02)) (q (w 0x4c60b281610226 0x4e428085110a49 0x72c0a28a0f0262 0x3e2098c005002a) (w 0x259207cc0710586 0x15aa09cc01500ba 0x1dd44fd89a10f2a 0x16e40d28f6f0ee2)))) (q (q (q (w 0x1f720b0c4931dea 0x4e40b0c16116c6 0x2a5c2804165925e 0x1a5409184bf1aaa) (w 0x59400280150396 0x25244ac80110262 0x286050891f12a6 0x25244b380d70261)) (q (w 0x82c11489f282cb 0x3040c684fd0d0a 0x44c794815b051a 0x3074098869502c6) (w 0x39e440480150396 0x10144a98165006a 0x2822060c0050142 0x8ec4e2874f0ae2))) (q (q (w 0x57c859805f098e 0x6fc16184990182 0x5410a81cb0022 0x2840b28131000a) (w 0x34b2060c9531292 0x304423809104d2 0xd473c88090782 0x5940028405002a)) (q (w 0x16d201ac9530142 0x35ac1dd8455118e 0x3060df82c30932 0x2e5c152824318f9) (w 0x17a406088470152 0x1ddc4d087fd0fb2 0x22c1e387710eea 0xd409d85011b62))))))))) (q (q (q (q (q (q (q (q (w 0x4e40e589070022 0x25240988005002a 0xd64a980a102ca 0x1401a850300c1) (w 0x182045c9530262 0x7344a981311e06 0x1400a80350116 0x1863278050806b)) (q (w 0xdf42c189b50b5d 0x92c01a408b8926 0x15c468680388143 0x1e543ec8ef5090e) (w 0x189c18287750eee 0x7c425984b70972 0x294424982ed09aa 0x17a416a8eaf13f6))) (q (q (w 0x101c00d40a99342 0x28dc21280390576 0x1f6477a84870aee 0x1dd43bb874d0f2a) (w 0x189c56e801b8926 0x2a4086803981f6 0x268475785e910a2 0x3e2a054c2d513f6)) (q (w 0x1dc418341398686 0x3e4423413b85aa 0x12e40f6862704ca 0x256448384d505da) (w 0x6401c801905aa 0x2a42f488510a02 0x27ec4d08eaf0332 0x241c008813b14a2)))) (q (q (q (w 0x1a5c00a800512b2 0x24bc4a4891f006a 0x664b2813105aa 0x28dc1d489e9090d) (w 0x135417684b703e2 0x6c650403985aa 0x43407d8ced0c4e 0x3abc42887570072)) (q (w 0xb5452889fb1342 0x3bd40d285b88037 0xdcc1bc801b0fa6 0x256448380110032) (w 0x247c4a484930262 0x259a00cc965125e 0x12fc4b28ae504ae 0xd40088e410246))) (q (q (w 0x5448f89490926 0x2844b3401b800a 0x4400d808b0032 0x540e58949123e) (w 0x18ec1de4019800a 0x408401b401b8fae 0x382c41786c90f1a 0xc1c3b887b71342)) (q (w 0x1a9c2f18be10966 0x202c55a403985aa 0x259c1be80392062 0x4408480ab12ca) (w 0x640e6803512b2 0x1d2002c005002a 0x4c401a800507de 0x160c0de8466800b))))) (q (q (q (q (w 0x18c5fa40158c7a 0x1147e6401987be 0x1f441ef89c70dea 0x1cc57f8d79155e) (w 0x6f408180f30926 0x24ac47989290c8e 0xd64898e0d1852 0x115415d8211174d)) (q (w 0xd601a885a8073 0xcfc5238c712301 0xb544cd876506e2 0xb5410a88a8808b) (w 0x329a031c929037a 0x2d1c7068725091a 0x38340398063020e 0xcfc00f884c80c7))) (q (q (w 0x2184431854300ba 0x6f4329401f842a 0x1a440de804480bb 0x1c945c74045820e) (w 0x8542b14075824e 0x38344a1808b85aa 0x12054cdef0143 0x6f469c40ab824a)) (q (w 0x3e625f84930d22 0xd445a789991a0d 0x2942bf8a5113f6 0x24a40fe82d5005a) (w 0x2ce40e1894f12ae 0x22a016c49300e6 0x1afc706802d00e6 0xd601a8932805b)))) (q (q (q (w 0x3e401a81070059 0x9740538062805b 0x29a016ce0d005a 0x24ac02b403584ba) (w 0x2bcc02e81071262 0x2182016c0f9005a 0x21aa02bce0d01ae 0xb47068057006a)) (q (w 0xb402b886a806b 0x36742af83fe80bb 0x363445c908b193e 0x383412e84bf0d22) (w 0x33041c680d280c7 0x12a427b80e7013a 0x9844718e25044a 0x3a0204eca6f1c1a))) (q (q (w 0x7a46fe83c91206 0xaa40608831013a 0x26843fe87d90bd2 0x36c43b887750eee) (w 0x12fc4308af30b4e 0x1740318e0d10d2 0x15a01ac02d006a 0x7c4304057805a)) (q (w 0x216c706805710d6 0x58200fc02d006a 0x21a4706886110c6 0xb401a885b003e) (w 0x7e00280110156 0x7c0028e0d0c5d 0x29c0228912805b 0x3834016892304ba)))))) (q (q (q (q (q (w 0xb600f8859000a 0x27201ac4951245 0x3042af883d03d2 0x1f644eb85e910f2) (w 0x1ddc52889a10ffa 0xb546d887710eea 0x246447785a70552 0x216416c89211c1a)) (q (w 0xd601a80630db2 0x248401a80751225 0x7c42c80ab005a 0x21fa00fc0050022) (w 0x28407780ff2292 0x154c2308246805b 0x12fc01687e71f3e 0x43ec26c894c805b))) (q (q (w 0x1f201ac073005a 0x42c416888810366 0x12fc706817d0b2e 0x154464f4045800a) (w 0x222a02bc59708c2 0xb440d9807d047e 0x15c1308555008a 0xb5a022c073000a)) (q (w 0x20840f78ca50e16 0x1c0c3648a8b0fca 0xbe4022405d8d4e 0x7c01690fb006a) (w 0xb60558073000a 0x1a9c3648b631041 0x154c42690fb0696 0x217c02b82610aaa)))) (q (q (q (w 0x21ac17c8e0d10c2 0x7c008802d10be 0x257a016c0050156 0x2d8c10a87b90fda) (w 0x2534493863d1bde 0xb412c8e0d1286 0x14008801f0156 0x253c0378928806b)) (q (w 0x24cc083808a808b 0x1cc7068045047e 0x7c008803521f6 0x4601680050156) (w 0x140558e0d085d 0x2482008c01110d6 0x383448c8259047e 0x7c00889171246))) (q (q (w 0x2a44934011800a 0x21fc07f80a0805b 0x4442f8073079e 0xb4002801f0156) (w 0x7c002885f00e6 0xe3c2dd402d8156 0x9742cc84f71472 0xb448b40359c1a)) (q (w 0x1400f8011006a 0x2032008c0050026 0xc6c2ce401f8052 0x4443680048053) (w 0x136c3d08cfa800b 0x29744108d330eb6 0x1dac38589c70536 0x463538af30ec6))))) (q (q (q (q (w 0x24f2016c4c702fd 0x259c01ac005136e 0x10f483e9024808b 0x22140d34057888a) (w 0x1e443c7870b1342 0x110421e86250f32 0x1e3401b4063888a 0x25940178f0e80df)) (q (w 0xb1451b4075800a 0x233c410870b215e 0xf842c58aa8813b 0x29635f80008143) (w 0x221c28f885313bd 0x25240028f0f1b26 0x1c3457f40a7804a 0x25241ed81c3014e))) (q (q (w 0x364c0128953110e 0x24f44b280b51e1e 0x219c002891f008a 0x21dc1ee8b78814f) (w 0x437421280f32236 0x124c2d5890f1eae 0x1bac32780c68153 0x1a4c0e982890157)) (q (w 0x256448380a88183 0x2a6002893d123e 0x3b3c374868102f9 0xdc405489491b9e) (w 0x15c44a98693137e 0x241c2c68f508153 0x464c7ab40d392b2 0x275c07980d30b56)))) (q (q (q (w 0x1ddc528872b1b5e 0x256448380a90ee2 0x24f416a84cd123e 0x43847bf40a9800a) (w 0x68439580ad108e 0x23641b1877701de 0x34e1b88f6d137e 0x252444380c103a6)) (q (w 0x2a4299853f00c6 0x254c48f89590ae2 0x18e002893d0a3e 0x1ff439588c3008d) (w 0x1dac4ca898f1cb6 0x36bc46c87630ed2 0xf7458d9168808f 0x243c0a389928153))) (q (q (w 0xed4054911b084a 0x124c02380ef09d2 0x147c48f8959120e 0x35e002893d10ce) (w 0x446a073c0ff232d 0x1f34279804720a6 0x3d442a083d50912 0x24f44ac890701ce)) (q (w 0x247c06b8047800a 0x264206bc867099a 0x3c547a883d50912 0x241c06b8073074e) (w 0x1334053891f12b2 0x1449e886705aa 0x1b1c5738d5e81af 0x3a944df88150eee))))))) (q (q (q (q (q (q (w 0x14cc4a484fb06e2 0x18c06b843b088a 0x219c4a980a7008a 0xff2031c005127a) (w 0x200c32f8667052a 0x221c858894881af 0x1449e857d0ae2 0x3e605380630696)) (q (w 0x1cac573801d1b2d 0x4263b8877714a2 0x6f484e8ee10439 0x42418489bf06f2) (w 0xd0c16a84930a66 0xde438c41278692 0x150408487c9137e 0x4154858410985aa))) (q (q (w 0x49c4a481090876 0xd0c1a4888701f2 0x256448380630696 0x1448f8045127a) (w 0x18e26680a710ce 0x1bc6d780ef11a9 0x26fc1b8829709f6 0x1ef43db870b0cea)) (q (w 0xb5458384ef0f8a 0x254c002893d12b2 0x14142838949110e 0x18c291852b0d52) (w 0x52a031c045014e 0x43842b881bb1362 0x74c18885c3108e 0x12d429e8949110e)))) (q (q (q (w 0x18c49782f1020e 0x1afc4338005127a 0x147c0228953014e 0x171476780c280c7) (w 0x236487081b306e2 0xb5407f83a721ba 0x1bc858888680df 0x3e60778e1480df)) (q (w 0x35fa084c0050ab9 0x29c4a48109037a 0x1449e886700c6 0x221c1b88e8c824f) (w 0x4c67c685551b9e 0x1c0c01187bd1abd 0x1bc2b8905501f2 0x29c02281270262))) (q (q (w 0x24f4433806312a6 0x99c497406f800a 0x219c03180a700de 0x145e4893c80df) (w 0x1ae426085fa81f3 0x6ec42380c30cca 0x3041b88f6d1336 0x3062aa8e130d26)) (q (w 0x1c943918a51034d 0x24f44ac80c11fc2 0x1cac7bf40c1800a 0x2b43bb884721c2) (w 0x13ec1b88f6d137e 0x30407781a1089e 0x3e42aa81d31c26 0x219c48f80450ae2))))) (q (q (q (q (w 0xd2c4438343067e 0x69c2ad40f9814e 0x263c7528e5b1192 0x1f743e8872d0e16) (w 0xf5428e41278686 0x26cc84e89810976 0x241c42390e10376 0x1449e891f12b2)) (q (w 0x212098d0550876 0x92408d8623059e 0x165482a8131019e 0x2160e9804510ce) (w 0x3db405689fd0359 0x5a422784fb06e2 0x384c077819d0342 0x15540e980850182))) (q (q (w 0x3e40938d451292 0x247c0228959120e 0x219c16a806312a6 0xd0c19f8005127a) (w 0x29c037834b110e 0x2e2c0d28b5680df 0x24bc08384b51ff6 0x24f44ac890700de)) (q (w 0x18e0318867000a 0x15a037cae71169 0x3d440e980d32016 0x256448380e7110e) (w 0x15e28f8949123e 0x10f4812879301ad 0xd243618f510882 0x163402b834b0686)))) (q (q (q (w 0xf6c4ac89070a0a 0x1449e891f21ea 0x29c03181090ae2 0x1b2a02bc867008a) (w 0x2ef440a85e91f16 0x74c06986eb0c76 0x163407388870aaa 0x27d410c89070b0e)) (q (w 0x247c002893d07b6 0x18c08489490ae2 0x15c0228867014e 0xb3c2554085899a) (w 0x1ba060ce55073e 0x26fc5b78777102a 0x3e2c21d80c106e2 0x3e6c2c3858d10ae))) (q (q (w 0xd24443875b03a6 0x21419f834b0686 0x15c4084894900ae 0x29c0228959120e) (w 0xf6c4fa821921ea 0x18c48f8005127a 0x14240234057899a 0x1c3c36586c7204a)) (q (w 0xe7c19f8daf01e6 0x221c16781cf188a 0x26fc4eb83f306e2 0x1edc38589a10f2a) (w 0x4cc3e287bd0f82 0xf6c053890700ae 0x24f451190f505aa 0x247c0318867000a)))))) (q (q (q (q (q (w 0xb948394047899a 0x20041a183490d86 0x41c81f87db13c2 0x27d410c8047125e) (w 0x29c4338959120e 0x18c002893d07b6 0x44974047923e 0x1449e896520f6)) (q (w 0x13ec1a591988003 0x42c47a980ef110e 0x2d44b2804718d2 0x15e0228005127a) (w 0x259452a8e31110d 0x24bc25a82d5016a 0x18e002893d00ae 0x3f9426a8f611b9d))) (q (q (w 0x295444380630a3e 0x15c4978107096a 0x1449e80b512ca 0x15e022886705aa) (w 0x17c03683530841 0x76c443884700fa 0x142c1df81b303a6 0x211c2fc83d080c7)) (q (w 0x3ae444381b30376 0x41c25a822f14aa 0x415476f8063125e 0x252402b85710b2a) (w 0x11443382d50002 0x254c05a8965008e 0x932000c005127a 0x29403a4057859e)))) (q (q (q (w 0x69428e4063808e 0x7441c406d8b1a 0x1f1406e872d0e16 0x1b475c89770346) (w 0x25644838ffb135e 0xb5425a9085020e 0x14e42938005127a 0x403a8063125e)) (q (w 0x24ba000c867008e 0x219c00080631bea 0x1902000c005127a 0x2b9c89440478b9e) (w 0x1d6c69e86fb0eee 0xc8440a876304ee 0x1a9c16a810301e6 0x20d41ba837b0af6))) (q (q (w 0x12f48668e5a80c7 0x13bc32282eb05d2 0x1c2c4c787ff1372 0x16dc1ee87dd0fa2) (w 0x259c6f1857b14a6 0x124c002893d120e 0x4414856406d923e 0x1f7410d86930f6e)) (q (w 0x15f413d85b712a6 0x24f44b28f0f00da 0x1b648f8493000a 0x132417484bd1219) (w 0x263c4e389b909de 0x1f743e887b70e16 0x15ec52985b707ba 0x24f44ac890712ce))))) (q (q (q (q (w 0x1be48f8493000a 0x42b403ac20318e1 0x2e0c4a9821b0d26 0x3c3c036806f0212) (w 0x247c002893d12ca 0x364c0dc888680db 0x221c6c9860680df 0x3c3c49e806d0372)) (q (w 0x47a036c00512ca 0x1b203ec2c7072e 0x144b28f0f005e 0x2a344d18d4480db) (w 0xd1402b40858a6e 0x3ea41868847041a 0x14cc41786190f6e 0x241c572897506fa))) (q (q (w 0x378c4a98dfb12b2 0xb542bd891f0926 0x31a02bc005127a 0x27ac75540a5858e) (w 0x15c047884712ea 0x24f42bd891f0002 0x11cc0244057800a 0x1304261817f078a)) (q (w 0x263c6af86c88093 0x35143e987d11342 0xe84052839c814f 0x29c29b88870396) (w 0x2960008005127a 0x2947b682cb0545 0x24f40538537110e 0x259c48f8001000a)))) (q (q (q (w 0x2794036810900ae 0x16943ef40578002 0x1ec43e883690d96 0x4343de898f1342) (w 0x15f42978ecd1716 0xbc4978005127a 0x1b402b80a5880a 0x2e4c4e987fa80af)) (q (w 0x11a41198ad2816b 0x3a5c32183d51f6a 0x29c6fd8533016a 0x124c2bd86a70f9e) (w 0x371c00d90288183 0x124c03882c3037e 0x34e32686ea8037 0x7240ce80e9066d))) (q (q (w 0x17fc3278483018e 0x34c5c4805313f2 0x34e09181cb0d26 0x5241c9833b0339) (w 0x48c0e5869301a6 0x674197818a81a7 0x14c4fc8dad0cca 0x16845c486b90a2e)) (q (w 0x1a4c2e780490336 0x2422024c12d217a 0x1b9c0748175066e 0x5241c98099033a) (w 0x4b402482c9059a 0x173c00280d3217a 0x409181cb0d26 0x3db41c38bda8093)))))))) (q (q (q (q (q (w 0x1d0c03b912480a7 0x6c42380530092 0x14dc44381cb0246 0x15f4053851f05e2) (w 0x173c06089670d26 0x241c16a884f12a6 0x24f435f800112b2 0x12648f85a7000a)) (q (w 0x247c4ac89070181 0x306002893d12ce 0x247c1ed8b850265 0x1240b340d3927a) (w 0x72c297892f0246 0x15f40538537110e 0x4002893d123e 0x1e640f8896c8093))) (q (q (w 0xed405489010dea 0x4f406d84c309ce 0x6c42380770106 0x15f400089070b9e) (w 0x1a4c02f8005127a 0x264c069879f12a6 0x221c091804900be 0x14cc2978537125e)) (q (w 0x15f46fd80a70a3e 0x241c48f84930182 0x15c036800112b2 0x1b40528005127a) (w 0x16bc5648b948093 0x72c57540578926 0x1de5c6879080db 0x350c15784310be9)))) (q (q (q (w 0x2b40ae833500a2 0x72c04782cf0732 0x2c8c15d82f2811f 0x15f40dc8707164a) (w 0xc3430f81b0814b 0x1edc39d8c7106e2 0xf744a987dd0d26 0x15f45298b830b6a)) (q (w 0x124c4b2895900de 0x147c48f8493014a 0x24f450c862913be 0x221c1a3834108be) (w 0x1b6464d82d51b26 0x147878049067e 0x6aa037c04512ca 0x1f7451b873b017a))) (q (q (w 0x211c0df8565121e 0x6740d08169011e 0x148c299892f0246 0x2564483851f0a5e) (w 0x15f40e585a7123e 0x173c7b2830c811f 0x3e2c052c379068a 0xf4c1ea86930d8a)) (q (w 0x13bc27989530cd6 0x26844c781332186 0x1f743e987d10f6e 0x241c16a808f1a8a) (w 0xd0c022891f067e 0x1bc1a588870692 0x15f400089e50092 0x772047c005127a))))) (q (q (q (q (w 0xb0c11e823b041e 0x173c00d40a780e2 0x15f438389530d26 0x23c48f8005127a) (w 0xa3c04c401b808a 0x117c3268a370dde 0x18437740a98d26 0x2a440486b902f2)) (q (w 0x1863498959120e 0x83c1188e5b0fed 0x117c3a98a370fe2 0x2b403085171012) (w 0x1844029819d0342 0x14cc36182f10246 0x2564483851f0a46 0x72c35f86d9067e))) (q (q (w 0x11f2030c9530afa 0x13cc10783d51f16 0x263c72d87fd2186 0x1846a287d10fae) (w 0x15f4383801b108e 0x11436c8001120e 0xd2c44383490686 0x1449e804900de)) (q (w 0x6e48f808f0926 0x1d444c790c5014d 0x15943ee87d10f6e 0xcfc0e580ce80c3) (w 0x44ac8061108e 0xd2c4438343008a 0x1449e804900de 0x42400d891f011e)))) (q (q (q (w 0x3c3c017c02f0037 0xe62030c00512ca 0x1f1442387b71e92 0x24f419f8ecd0566) (w 0x336c497852f000a 0x72c00d89e5012a 0x4024834b110e 0x33cc583401b80c2)) (q (w 0x24bc25a852f1716 0x24f44ac82d5005e 0x1840848049000a 0x45c309401b8036) (w 0x12604184ca805f 0x170c7688f69010d 0x209c28f870b1342 0x30144e5841b105e))) (w 0x1449e89670b1e 0x944b281d905aa 0x186000801b1292 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,16644243509),(1,136353737678900),(2,1761333),(4,1253428),(5,14295834777),(7,1531277205459083332),(8,3445638017386795873775028239503387161826525204),(9,2039961),(10,38387195238943407558828052),(11,9408960997607634895005),(12,31132791662908861438918663),(13,16643792949),(14,11364455386441161318405),(15,762659318920883387312269205529),(17,4612235508163488948244),(18,2072801),(19,2804229396311583113222),(20,16711753768),(21,567635518703615654761033194116099912826885),(22,118211661054084),(23,117108257235078),(24,17114800168),(25,1013427026496037017),(26,16644038709),(27,14610384314609596538926),(28,463914745238724616),(29,8486511150048356261961),(30,8560307180278673342613),(31,111226783863323117767434264),(32,123709353959577),(34,17047683125),(35,129757875568680),(36,1116976830026489993),(37,9076766475296462413959),(38,574460400068223070638363279400),(39,2150098843603199928217192131338253),(40,12483674284),(41,631415918003112234862741979281),(43,309516143240291884674029527100),(44,563003285574361113),(45,6789149506832943874088),(46,21104029996760417504036330792485724180),(48,76775940089896369362739240),(49,172884213733461341704739432225991085465621),(50,3579082721600297238553),(51,18135842833758628912242693),(52,4686035995257209266196),(54,74960189925075398150914182),(58,140204713099471),(59,12138520601035868119076),(60,51179983926255342746242834802294456345),(61,9408956494008477647008),(62,1139531663883378728),(63,9187487424849319223369),(64,110510113611816),(66,38388006895683749485649949),(68,84121834528808),(69,3800267992506084524040),(70,1029998152798707368943816015897),(73,8560194574892410216488),(74,110511187370024),(75,886434588742342355111477846040),(76,140204578291884),(77,7379346223155702169641),(78,1393962650982297069066432189158415471860891668),(79,572017632325894224),(80,4686022490507453284431),(81,517249969057423828421257944400721447272452),(82,93700827858658395068686376),(83,6288279869674502482206741101690897),(85,9408879931164336824477),(88,8301958159064376705157),(89,631418941572175005576693481524),(90,4612235501565949354025),(91,6896633330957037287406093350846537),(92,14362550358),(93,299484708410189095804010994475101127213097),(95,15237474528977324941329),(97,123709689569425),(98,4990044759108075236537775745466503),(99,12685000861),(101,11602063187185789368881088565024489938038848552980),(103,1148521271421829265),(106,959367886706810932),(108,270245118056120340),(111,4612122918174616682528),(112,138555177050236),(113,1148541614467227795),(117,9076816015442857910427),(118,4686036001306805059625),(120,968391031362994228),(123,262463237855265752723526688774),(126,123622995529543825678925849),(128,3394592769461329272849),(135,15717068780756244143063044),(136,567611759361705387738036258646578765545476),(138,15033171992),(140,86321663205428),(142,117107988783156),(144,4686036001306804920361),(146,16711868456),(148,13023964319322235707412),(149,66497856775238581174181940),(151,117108525670452),(153,12618689956786087977054),(155,529902416671704813840754606133),(156,309517956370694817696423780398),(158,9798992004),(159,436899747497435161),(160,3449191),(161,188022327492687),(171,7140255016105331658526279252738073),(172,136905707946024),(181,9408879932815282085928),(182,37783433305404295186980889),(187,10331293683945763446804),(189,139653412601943),(190,8302016735000147902566),(193,136903560470614),(194,16712015912),(196,58488181990143065298188617976775966749),(197,77077544414117043620905126),(201,479164098140097501676431540513022643798041),(202,70126183868674899044253736),(203,609136323132746946716390031377),(212,959376132037197876),(214,423372453188993050),(215,1013411083040702621),(226,4686036001307006468173),(238,767554863031216586732664561682),(239,1139534415078293557),(240,4612122914324513988633),(242,136903559790678),(243,31133049971391630768676889),(245,1013428127953821748),(249,1315079681447624741),(250,1315075283132653572),(251,7707625162204890013832922853056516),(252,140204712845525),(253,1148548761762865313),(255,1139532215585316948),(258,11611185204),(260,11074052148),(271,77077507516134644034158792),(272,1531271707766267929),(273,1139531664621764768),(275,1148544913002586313),(277,1148519071861678233),(278,1044959371517657128),(279,3468379745757778223129),(283,1121520015025348660),(288,128104984256552),(290,6789194543930004275240),(292,64382863906313925882445969),(295,8560118009300698333224),(298,12819341489),(303,68010194884595608055971974),(311,114861530230045052840542253),(312,1148519070787838004),(313,119860593524838),(314,8560248631284561641524),(316,8322211925),(317,463924093772177440),(319,66800826099900788803485832),(322,1148557009912316124),(323,8744801627218558124072),(325,138554371514557),(326,968384434159108228),(328,1013414382112317480),(329,1860056472005386327),(332,1013414382112456861),(334,549486988999696413),(335,33249260510068338036432910),(337,1148514672540065832),(338,62871743399174749788635270),(340,10201784453),(341,1540300898059345990),(342,1878068120661958733),(344,9298280526568308015156),(348,9408947490107824922790),(351,1116972981668618280),(355,11879702568),(357,11879686184),(359,11879456808),(367,12550823988),(368,12013690932),(369,76776087812551869449257115),(370,1657384043413102665),(371,93096475552692756623466521),(378,153935184896025),(379,1108007568553697430),(381,846777896962129972),(382,8560307180824805031988),(383,828760198978109492),(384,846774597487591476),(385,846777896022474804),(391,12415565864),(392,1148541614802837649),(393,1148541612386820148),(394,136901613223976),(395,391859900986597405),(396,9297843639466133823521),(397,16711622696),(398,38388006958742391747002426),(399,140204443901992),(401,1117016417076060317),(402,20804247611),(403,9408879927317052858409),(408,66498963579883003948712076),(409,136904835670056),(412,136904768676024),(414,3210116314928714588185),(418,15638257704),(422,15638011944),(423,14227914836),(427,1117020816129196073),(428,842263300809064500),(429,4686022494356817559590),(430,75263749797780328735481897),(431,572013784035098656),(432,16980090932),(434,15385652018895737552981),(436,1711436583985127484),(437,139100905775156),(439,69825498521625),(443,210015244501051),(450,172884213733461341705034701739357238632473),(453,16710942744),(460,7010609525905182302248),(466,69293270692442990413374057413527879684),(469,3800466176182281740329),(471,1135023664799686749),(473,1108009218089869447),(478,70620227338165436563151446210335023112),(485,1013427027905290373),(486,1144041313375207625),(492,1477224113386102791),(497,1148557008637190196),(499,616554589065216422738263351321),(500,954848893110493205),(501,15053115179580162408514),(505,12102181115021880770585),(507,27716706391),(512,309517956481375282138479706141),(518,1144053407936053374),(519,17614360255191490793514664174337335317),(521,136353804181589),(522,15385147566806989971524),(523,9371900838335818244189),(527,3394583743570578186260),(529,3468379745757778149401),(530,15053020595190753755202),(533,11073388584),(534,14093884496543895789647),(537,15385602461157894611029),(538,188024743452742),(539,1261054626585796616),(543,114860939934234693262360653),(545,15385147574503101579341),(547,1052281677784264068520481103889),(554,1657381293090267177),(555,1013430326977511572),(557,139104932773974),(558,1144041313375166610),(567,1117002667274280985),(572,110510717607976),(574,61147043699233844846019327730840354857),(575,127007888285736),(590,828752501658509364),(593,17114800180),(598,1873550777474326545),(617,136905708085288),(622,1121531560635858984),(630,855785095008755752),(632,1013413282063786024),(637,1148544913673650366),(639,1013414381575413800),(645,1148541614333436064),(647,126035128804232467466305562),(648,84122438541352),(649,202323562160225),(650,27808503967451399732797460),(654,20771337592410081520240224394729955334),(666,1585320400316006429),(675,8486466100308254302233),(679,1040448075577327656),(683,106393367981122593892253721),(691,12101528036446298251271),(694,9298172439627897766044),(697,436899197472735261),(700,8701846998428679695807542055927833),(706,948294110205872270800473817113),(721,14611217480539519131652),(726,59489849093114648443328964158361337862),(734,574468258676400430279296196660),(735,1144030861973946421),(742,101165606944820),(744,1860053722890674195),(746,13577366631639259914281),(748,9408979011457328513212),(756,1711436584052023349),(760,38388006922706997926920272),(761,572013784035156009),(768,8560212598639050236040),(772,76169705905376451137118295),(778,63473212974266446627939200879198322732),(784,106397573627091220791820296),(787,262463237744544753136515039236),(796,138554371571884),(804,572024229797994543),(808,16712122408),(811,131407076245678),(813,4686035998007800537108),(816,140204444491995),(817,76170813038785297184989271),(844,1010265461440143035058579062816),(881,812186593374775202268605653062),(885,140203706269886),(888,15827698255900113534995),(890,1787965337157812228),(893,1823994134176776196),(901,3547445),(904,3350797),(906,3547409),(907,15827675737901775355923),(910,14352044320389790793794),(911,89471283784231328468238340),(912,1612345298024710185),(917,3514649),(918,3547417),(920,3350811),(922,3514653),(924,563003283292266521),(925,3547423),(927,3252517),(929,990909026278645893),(933,2892073),(934,3481897),(937,14499618272979467206722),(940,14942340130748496445506),(941,1819512527466643500),(942,1842030525603495980),(951,2693503884329522348057),(958,940872212773663045762414903324),(961,4612149942521160179785),(962,3252549),(965,56631425908783),(970,3481929),(975,14610298737421724516418),(976,1711436586065436741),(977,1135034664614502596),(982,1013427027301343385),(985,1261061224729354257),(987,3547447),(991,3449175),(1004,3514721),(1005,3210116313280722411545),(1012,3481959),(1015,4685909893919564873760),(1017,117111478526099),(1021,1657393387718156329),(1022,3481969),(1025,40136738021393),(1032,69827377684533),(1033,1148541615004549255),(1050,572025878663061566),(1063,463918595274326057),(1064,14021056788617746817097),(1066,3579082725447983898644),(1078,16711868617),(1079,14942245541958624911366),(1083,14647043593583743614985),(1095,38387453493360439626801177),(1104,75264118737102175333589017),(1111,1860031729637761043),(1112,140204444549172),(1115,1400689310013571110),(1120,5801031618345267205181845159518225),(1122,76170628670470486706692249),(1132,34088887427092),(1133,1121506268646277172),(1138,9298280526568509481108),(1139,1720444885033345118),(1148,1387177410411536413),(1150,32039670540121858879045636),(1154,3394583752916427022356),(1160,29319845686892426971840520),(1197,563003284903133216),(1210,210015244755038),(1211,188022797295701),(1223,3383639),(1226,3383607),(1229,279252316102795284),(1230,9187591054926795743357),(1232,3416445),(1234,4612122919274396745760),(1235,37783433354953239219109920),(1236,38388006895661207953580057),(1237,11474446831480069406758),(1238,140203706269907),(1239,2150190459932442673652468245798932),(1243,1040471),(1245,138003474981012),(1247,20804255797),(1249,1531274456680013844),(1251,3383679),(1252,38388006922706997926600733),(1254,188022327517254),(1255,8523538517),(1258,4686036004056188289104),(1261,1121513418694115409),(1264,3800443658184346378260),(1266,12416393256),(1267,140204712886324),(1270,38387896242242555669512224),(1271,16711622708),(1274,56630687875110),(1277,3416405),(1280,4612068869477637496852),(1287,12415467544),(1290,139104999931956),(1294,9408852905719019782279),(1297,6912925703),(1301,136905774579798),(1304,3023207),(1307,262470492037476332793191841836),(1309,1148541614467727495),(1310,959370087072161844),(1319,105015844151461),(1320,3416373),(1326,3514709),(1327,140204444549304),(1329,9298280545261616537801),(1332,1013428127148482695),(1333,3383655),(1334,20804255763),(1335,17114800312),(1341,1589875680345833559),(1357,1148541614803345561),(1364,38387896242240905932324934),(1365,3449161),(1367,3579082721602243395592),(1372,900803498021822473),(1376,1135034664614461636),(1382,37783433305410893599178784),(1383,18858000422),(1384,103366441443361),(1387,1585336894332993561),(1394,572025878663102544),(1395,3514711),(1396,391859901523542054),(1401,67),(1402,1711471770773463132),(1404,138554371571901),(1406,37783433354950489835978772),(1407,1585320401322975264),(1408,114860054490519153861533704),(1411,423386199231971366),(1412,33551491928950896100589612),(1413,1333088032240377873),(1416,574472488588427835350440443989),(1417,15938549880221713530900),(1418,12101501001654193168409),(1419,8707908162163903733966),(1420,15053020599039849799746),(1428,7379400274594278998037),(1430,11363577184513824161817),(1434,109960827248721),(1436,29319845686869884097691656),(1438,1720444882952634419),(1439,1139537163924963430),(1440,279244069765586952),(1442,20804788262),(1444,103912170749980),(1445,70427788251386837885681716),(1446,2433305),(1447,841831266642862133021270769670),(1448,391858252256002086),(1451,3394583760613008416788),(1452,27808430166941764950327304),(1453,1148555360644874430),(1455,4685936917165052960809),(1456,10920936402532599889945),(1461,139652338819167),(1463,227054990180414),(1464,1878069772278399068),(1473,3800466180030908145696),(1477,423388948346871828),(1481,1711436586065240109),(1489,959382179619610757),(1493,572025877857476637),(1500,16711753912),(1502,1860047126156468294),(1510,486428896494166033),(1514,12544348966810663755796),(1520,1040455223410835663),(1521,1108009218089869510),(1523,3468379719917845553172),(1524,900799093062967305),(1525,38388006841633956014825497),(1526,1261054627659587589),(1531,5172638446277916349715311008317596),(1535,210023767433310),(1537,828754151395762311),(1539,572025879065714726),(1544,1144051210187161672),(1553,76171440372250674405605533),(1555,124257968619629),(1556,1035944471051493460),(1557,1035945576267300947),(1559,9076843046387410083975),(1563,1022420481855488052),(1564,1477220814515478536),(1566,1139527817807241268),(1570,3800466180030908145689),(1571,12101424440460393652241),(1574,1148541614467727510),(1577,684626311486185496),(1578,1134986279256465449),(1579,954842291477291049),(1582,900799095143538729),(1589,8117535783463230349364),(1590,1720444885033402430),(1596,124830999840723207845503046),(1597,210027525693534),(1601,136351925542928),(1605,11437458741348236861444),(1607,3394583749617892139028),(1608,210015244632161),(1609,1148557008637272279),(1616,170427658084359),(1617,6383294111765480226956),(1623,1261048030589878297),(1624,544759510679549847462585974924),(1625,37782510914157412301873172),(1627,1711436584052023325),(1629,1477290084553793544),(1632,1135030266232430748),(1634,140202431144134),(1638,1585388571379499040),(1644,9298118361792853803060),(1647,8302025711409318494260),(1648,210015244632123),(1656,2951807851951869337608),(1658,571978045544669192),(1660,69827377766438),(1661,122408425186410819356295234),(1662,119688342092277903713206338),(1664,1771072099553707761672),(1665,911234490275600572310131965998),(1668,136905708339252),(1669,1130504672546816052),(1673,1711436584051908637),(1679,9371846778646071795753),(1688,38387896273767753061204000),(1699,74659729605326637284753460),(1719,136905708085432),(1720,124255820685381),(1722,1612345298024783945),(1729,135805256892580),(1737,140204712829085),(1740,9408979024647776108616),(1743,1477220814515544081),(1744,1148539963522293935),(1747,940928126220072593253959278596),(1748,563003285842878496),(1751,169328817643540),(1752,170431214952489),(1755,123709958095001),(1756,12987070831176628543513),(1757,1261037034869596185),(1758,262463237744567271133242507268),(1759,12544222866020157857817),(1760,16712122569),(1765,990909029500035205),(1766,9408884439714182586569),(1767,1148544913673674942),(1771,53332153114649),(1774,1112492474402897972),(1777,572013784035156041),(1781,10920936384940078211079),(1783,8264825944947502260245),(1787,38388006895683748143300637),(1793,66496823744056356223737996),(1798,2040039),(1799,12101501001654193168401),(1801,1013431976714698909),(1802,123709353992340),(1803,17114800360),(1804,572025879065796649),(1808,16712122521),(1811,855779047694802996),(1814,262474421489161483201370275844),(1816,123709958095005),(1819,7895909108658213396501),(1821,16980582452),(1825,572024229798068262),(1827,138003609215111),(1831,1044959371853865012),(1834,140201759989950),(1836,153941627314184),(1837,227055460081702),(1839,123709957996697),(1842,170431214927913),(1843,1585389670891126816),(1846,9334737104521325355032),(1863,86321663098932),(1866,122608030015634),(1876,4612240021110173220910),(1880,16040902799),(1882,423386199433396277),(1885,3800466176181677662233),(1886,138546787024920),(1887,959370085729984564),(1896,123709823770784),(1899,140203706007647),(1901,463924093772226592),(1903,123709689569481),(1905,9408852908468201922720),(1908,17114800329),(1910,14093884498193163231319),(1911,4612077878327770497053),(1912,14093884498193632993367),(1915,121510330744989),(1921,1148541614467653792),(1923,462804790350056340991316879557594156417028),(1924,20804059155),(1926,1013411081496985736),(1927,139104865665236),(1930,436896997510029337),(1935,2576128491667288936085707345477676),(1940,1116979029519540358),(1944,135804451725513),(1949,136905774579814),(1953,684616420914790424),(1954,1860157077789138982),(1955,4021673968383801278492),(1957,123709823778969),(1958,562997787881807901),(1965,262470492295739760873408970758),(1974,17114325164),(1977,170431215026217),(1978,1720444885033345086),(1984,1720444885033271343),(1986,136903627710648),(1989,37782953658532082238308398),(1990,1117016417478811854),(1993,954875284611965077),(1994,1819512526996881452),(1996,76776087263045087360901161),(2006,572025879065714729),(2011,170436315299878),(2013,1261061223924047892),(2017,17614360255194815450199064448174727207),(2019,140204712886429),(2023,119688268305299409180672066),(2033,138552828133500),(2034,123709890871453),(2036,262470492037476332793527386156),(2046,140204712927389),(2049,4686036001307006525525),(2057,8486511190180530675753),(2059,12544348973407935283220),(2063,15089819494548301324294),(2064,1720444884831682607),(2067,1116978479696093205),(2070,32039744336102602649706521),(2072,1117016417478754461),(2073,1117016417277452433),(2077,37782510914158511813500948),(2079,129661205255272506666983444),(2080,93997893576640946013151252),(2081,76170886942895869164757156),(2085,123708816728209),(2090,1148554259522642124),(2091,136902686867480),(2094,436896998315434009),(2096,70126184003803232857030790),(2102,68723033743385),(2103,20805115954),(2105,2535563671855448907461402672087084),(2108,1585320401322582033),(2109,4612122915425703338009),(2111,139654620438613),(2114,463918595878305799),(2115,3468379716618840866835),(2118,1585388571379441696),(2119,3579082704007037354001),(2122,436896997509898260),(2129,702645111263338520),(2136,123709958037661),(2138,1013431976647631001),(2139,14905446626656480772125),(2145,188022998655063),(2146,188022797295635),(2155,7784949385304058568721),(2158,270245116848054292),(2159,436882152760778777),(2160,1117002668414541833),(2169,56630687875113),(2170,56630687899689),(2173,138555176222816),(2175,8486204919017993150497),(2177,1860056472005361705),(2180,10920688686960707051525),(2185,1720444883556851799),(2189,15089733919008555704326),(2193,69825901289545),(2195,3468379728164182761491),(2197,153933574250504),(2200,16711868468),(2202,1108007568553976006),(2205,1139528367697264668),(2209,120410550632592),(2213,609131486839280781825302331417),(2216,9076811512392852299977),(2219,1612349146650976263),(2220,1261030437329993745),(2223,153934379556881),(2224,1035942826683719814),(2225,210015244755047),(2233,1914069978370613265),(2235,37783433354946641343520793),(2238,574471886228703599404045074567),(2239,462804790350056340991316879557594626301958),(2243,69825498578969),(2256,2576175537620723188519148976594988),(2259,1139527817203261573),(2262,12684861492)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2596745 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0xbc2888c030489 0x2c2414f402f822e 0x2f415e869312a6 0x19a43158f8b0dca) (w 0x32dc36486cb0d4a 0x2aac61c406f920e 0x17c1da806f1036 0xa0c0178f0d09ca)) (q (w 0x3db413582cb09e2 0x39544d6884706e2 0x15147c684752066 0x16346db8e5f0a3e) (w 0x7644f285710b0e 0x247c0028061127a 0x944b2834b0002 0x2c5a041c01b1292))) (q (q (w 0x138434285df0482 0xbc1418f6c810f 0xbe0ec84ff09e2 0x112422684e9010e) (w 0x170c54d8ed120aa 0x25240ec89e50b92 0x1ba043c0010036 0x111a037c6c90d52)) (q (w 0x207439d88c10c56 0x13941da806f1042 0x3db413582cb005e 0x39544d6884706e2) (w 0x1ec24284752066 0x3e342a8845f0b36 0x20c043851f0a8a 0x2564483891f00c2)))) (q (q (q (w 0x25941a581d913ca 0x400d8949004a 0x6c4a480010082 0x945d58964805f) (w 0x292020c01b1292 0xf4c4a98f8b0d26 0x1b2c4e689e10286 0x29743db898f103e)) (q (w 0x2c4c35486ab0f5e 0xb54483829d1386 0x14f408584b50696 0x4da030c005127a) (w 0x259c030891f012a 0x221c017892f0082 0x40ec89e5000a 0x6c4a4802512ca))) (q (q (w 0x25244f28032805f 0x1061658f6c8067 0x24bc83f82a30522 0xbc01989e5127a) (w 0x400d8949000a 0x161c0b7850e805f 0x172422490548067 0x12947a540618b86)) (q (w 0x373c27d8f8d00df 0x36c40538953108e 0x1dac4ca874d0de2 0xdc41b987630ed2) (w 0xb544ac88d91b5e 0xd2c002893d0002 0x2524017802512ca 0x26b45d140838036))))) (q (q (q (q (w 0x1ec82a8f8d08ea 0x32404d83cb0e86 0x252400081d9005e 0x11d47c640878036) (w 0x7646db85c70dd6 0x1be2a8806e811f 0x1bc03d84570185 0x1260ec80490986)) (q (w 0x13943ba83b522e5 0x11d41b889ad137e 0x1ec40984ab011e 0x12442380871c2a) (w 0x247c04180ef02be 0x2524022802f03b2 0x1eb2024c0010036 0x186443855500c2))) (q (q (w 0x252402281d90092 0x312024c0010036 0x1f0410687951976 0x21e25a8977160e) (w 0x2dc23a83bd0f69 0x36dc2e3851f1fca 0x125c04385710b1a 0x73406480710586)) (q (w 0x213c4a986931e52 0x3f9424f807a810f 0x211c04ac3112096 0x254c2e78087014b) (w 0x21e0e6815b109e 0xdc41de8775137d 0x29e3498dcf0c9a 0x113c0d083870155)))) (q (q (q (w 0x2a67f28e130956 0x40e6808702bd 0x11413c8eef110e 0x24bc00d894905aa) (w 0x1449e891f0092 0x2c405d40ab805e 0x2a6c7a59055089e 0x125c0538fe50152)) (q (w 0x254c0e680c90586 0x6c4a482d5109e 0xbc48f8005127a 0x2ac052800100be) (w 0x21c42789530b9e 0x3bbc44381cd008a 0x9e416a802f123e 0x1449e8049125e))) (q (q (w 0x21e000801b1292 0x32c2052cda10531 0x113c052838104aa 0x3f9470991430956) (w 0xa6415383bc814b 0x3ad44bb83710f82 0x125c05380a50ae2 0x1a4c15b80c900e2)) (q (w 0x320c1aa80ce814b 0x26c03640ab908e 0x3240528007001a 0x213c4a985cf0156) (w 0x221c0e680450456 0xb54017891f1dde 0x24f4024892f04f2 0x400d8949000a)))))) (q (q (q (q (q (w 0x1e546234007810e 0x13944df83b50eea 0x11d404789ad06e2 0x385403d90550956) (w 0x7640178847092e 0x2524000808301de 0x30a024c91f0036 0x1bc03d9055216a)) (q (w 0x124030406d83b2 0x252400081d900da 0x29411540498036 0x40ec811302aa) (w 0x254c2e78eef110e 0x1449e82d5109e 0xd44b38049125e 0x944b2891f000e))) (q (q (w 0x186017801b1292 0x41542278e030661 0x7640548a9b0b92 0xa840c5406f9fca) (w 0x6741aa80c706c6 0x29400680e504be 0x29c7f2806f0456 0x1c4161849700c2)) (q (w 0x254c2e781d9108e 0xbc7778887109e 0x24bc002893d05aa 0x259c01289650092) (w 0x2524003891f006a 0x221c04a80010036 0x259c024892f1dde 0x7640128965006a)))) (q (q (q (w 0x25240008005127a 0x63a003c2d50036 0x22bc39a8309009e 0x1d8c3b58373132a) (w 0x42c29e88f9062e 0x142c1a5892f096a 0xb540ec802512ca 0x1449e8959120e)) (q (w 0x6c4a4802f0002 0x211c0db8045000e 0x15420c402f910e 0x116422882a501a2) (w 0x1b47a5807b0ada 0x36640eb8091094e 0x2524000802f03ae 0x11400384050036))) (q (q (w 0x36dc4628fe4805f 0x3d2a01ac1cd0a16 0xd482a84a10ab2 0x73402284051b32) (w 0x400d8949005e 0xb2c31c4001800e 0x2b32003c24f0bb6 0xbb200dc34b0a6e)) (q (w 0xe2a017c2e901ee 0x378c43c40359b76 0x2452022c8811116 0x1264a0887d010a) (w 0xbd2027c0ff2129 0xec4a640558e46 0x15c491403b922e 0xd2c29b8df712ae))))) (q (q (q (q (w 0x38340028049008a 0x124c00d40578002 0x15ec353887d122a 0x6e4a0893f0092) (w 0x38342bd80570cc5 0x126002801b0002 0x124435873912d1 0x3834002801b008a)) (q (w 0x13c73640498002 0x4002845b1bc6 0x3834002845b008a 0x1c8c6dd404f8002) (w 0x246442c81c30526 0x116c022804f1c1a 0x13e0008e0d000a 0x70c02bcb6b1705))) (q (q (w 0x13c43589571246 0x1422d8e0d008a 0x1422d803b0002 0x6a01dc0011c1a) (w 0x6e43e885d0386 0x21aa024c03b0091 0x70c87f88591bc6 0x1400d80450092)) (q (w 0x6e01d80011c1a 0x245c4a6807f1269 0x6e00080050036 0x6c01dc0130001) (w 0x1f747338b5a8037 0x3fc4cd872d06e2 0x9ec3598e6d006a 0x14000845b0926)))) (q (q (q (w 0xa1201ac1b90036 0x31e42b887d1211a 0xf6c359868d1706 0x1422d8e0d1102) (w 0xd442681bd0002 0x42dc86f40358036 0xc2429a82190eb2 0x15cc76d89950fba)) (q (w 0xb546dd87230e5a 0x246442c88790386 0x383401a88ef1236 0x4c000800508b6) (w 0x31e402a40358002 0x250c1ed86b30d1a 0x45448b887f1c1a 0x4002845b006a))) (q (q (w 0x4a46dc40358036 0x38dc42e893f0926 0x2552022c0050172 0x1942024c8610e72) (w 0x12416a868d109e 0x6c00080131c1a 0xc2022c035008a 0x21f4706888121ea)) (q (w 0x6c0228001000a 0x21640e180de8037 0x14dc1a58005122a 0x6c49088790076) (w 0xc6c276401b806a 0x6cc0e083711086 0x250c87a90dd11b2 0x43ec1a580ff1c1a))))))) (q (q (q (q (q (q (w 0x245c49a887f006a 0x6c0008005022a 0x28ac0c18d6e8037 0x2e442e82d51352) (w 0x4002845b127e 0x36c401440358036 0x36ec01dc723132a 0x21aa022ce0d12ae)) (q (w 0x15ec49980450016 0x2ffc0c4404584f2 0x1cb414b89c70fba 0xd1c5f3899b0e46) (w 0x3fc86f8dbb0682 0x13e0f880668093 0x1560a682930e45 0x122030cf310d35))) (q (q (w 0x2c736404995e6 0x47068005167e 0x19e82b80008017 0x21aa036c01310c5) (w 0x22dc184406f8026 0x19c10a82d500de 0x21a2005c0010016 0x11400580678026)) (q (w 0x402280490002 0xba005c01b006a 0xdd46508f0903ba 0x2d7c45b876306f6) (w 0x415c16a82152206 0xe2c036806f0af6 0x2bcc00d800b0386 0x47748001006a)))) (q (q (q (w 0x15ec4e4400b8036 0xbe39c838b00de 0xba022c01310b5 0x2c00d80011dd2) (w 0x3ba4445400b806a 0xa470688810be6 0xd63ec8192805f 0x21f400d802f0001)) (q (w 0x250a005c00b000a 0x21fc17a8e0d0076 0x400d800b022a 0x6e0c286a28017) (w 0x43ea017ca2b0ca1 0x2c01dc5a7004a 0xc6c00d40498002 0x1fe836804880e3))) (q (q (w 0x2172041c03b0001 0x283c00d40858172 0x26ec372401b8002 0x1b2427a851f0ae2) (w 0x3bc31d86690cde 0x2b9c6d780970e42 0x1ddc52889a10fd2 0x1a346d887710eea)) (q (w 0xd2c00d8fad00de 0x4c42c83db1c1a 0x41c58005010a 0x6c777885a8037) (w 0x214000801305aa 0x2c03f8083000a 0x1fe31e8bbc8037 0x3384363858b1f15))))) (q (q (q (q (w 0x271c41088e72226 0x192417587630e16 0x20e353863d05aa 0x2043c31f00dd) (w 0x60c5dc408f8052 0x3702048c001000a 0x25e35f809594c6 0x26e16a821501b1)) (q (w 0x3fc04d8f4d1251 0x26e04b8e0d0696 0x2eac052cee900dd 0x24404b809b008a) (w 0x2c00d8001011e 0x77c89d401b8092 0x43d404a88788093 0x23e706888100e2))) (q (q (w 0x86440082e5146d 0x149c36183430692 0x1f6c5a8903f0a72 0xf6c25a82d513c2) (w 0x21d40148879012b 0x213470688811106 0x21ec1f489af0026 0x21340248889011e)) (q (w 0x2204002887d0026 0x220c43a80011c1a 0x24fa005c01b0016 0x29ec1cd401b88b6) (w 0x88c2bd807d15ae 0x15846c9831b12ae 0x25541c5849306ce 0x6c70689431232)))) (q (q (q (w 0x1f6891801a8093 0x73c3528b3513d9 0x158411186d30366 0x245c490857b06ce) (w 0x15a03ec01b00fa 0xd9c2b082230366 0x1f44a689691246 0xc4024801b0636)) (q (w 0x12600280010016 0x38344aa856100c1 0x4014804880af 0x297c4db840c8053) (w 0x6f413d89130666 0x2cfc49380450636 0x9e470680291262 0xa600280010036))) (q (q (w 0x250c48c8f150715 0xa4002801b1c1a 0x17cc49140498002 0x1866c990f5122e) (w 0x18487d8ebb1241 0xa4002801b0016 0x1ba030c0490002 0x21640338de31b26)) (q (w 0x4c0248061022a 0x14000801b0016 0x2c30680568093 0x469c1ae40578002) (w 0x186000800b0ac2 0x1847748f9921f5 0x6c014804900ae 0x2cfa024c0050002)))))) (q (q (q (q (q (w 0x7fa02bce0d0be6 0x10343468fc700ea 0x124498892700ae 0x6c13c800b0052) (w 0x1e8a014c0050002 0xf0c21084e10d0a 0x15e6e5835c8093 0xa6000803b0051)) (q (w 0xe1404e81390045 0x71431e85750afe 0x8e35386490926 0x8c2f885230195) (w 0x1a9c3248493038a 0x1b8c1a180768047 0x1e143168f8b03ea 0x33f420789d50e82))) (q (q (w 0x15d42bf838519f6 0x1a9c3248493038a 0x103c205403b8206 0x20a429181471556) (w 0xec47385f113da 0x124c35381c50046 0xa449c88f7005e 0x24540008e0d126e)) (q (w 0x138201dc4cd000a 0x18633d86bf1846 0xec19984dd0786 0x2c00289350306) (w 0x185201dc0010052 0x26844e38b931f02 0x2b5c6d487d30fa2 0x15ec35381bd00b2)))) (q (q (q (w 0x253c4a189190926 0xec0008e0d11fe 0x430c71640678052 0x431416a82ab003a) (w 0x1efc3ec843f0af6 0x20b4396870b1342 0x246c41788271052 0x1a9c2bd8de31de2)) (q (w 0x448c48b401d8c7a 0xa401d8067003a 0x744ce84d2803b 0x7600080290016) (w 0x31a033cf3b0ca1 0x15f401d40758706 0xec00e8067188a 0xc4491403b8002))) (q (q (w 0xee000801d0076 0x3bda033c0750741 0x12420e906107da 0x38341e187f308f2) (w 0x1401d80498666 0x400580290d7e 0xec018894c8077 0x103a00ec001003a)) (q (w 0x18840a98aff0a46 0x1e5439587d9162a 0xb9c03987690ed6 0x24e47068937122a) (w 0x14000802911ee 0x103c5558b148077 0xd0c2f4805d1036 0x16ac2ba857f146e))))) (q (q (q (q (w 0x2d40e280730072 0xea01cc4930d4e 0x1846b7403b837a 0x2c1e181830c1a) (w 0xec00280010052 0x383478a89188077 0x449c716405d8002 0x6f4027895b134a)) (q (w 0x15f478a90f31236 0x1d348848e2c809f 0x446c15d8729210e 0x109451b8fc301fa) (w 0x4fa030c3e107ca 0x246c02c80610a46 0x6f41a4834311de 0x43cc027857d1e2a))) (q (q (w 0x7401d802900ba 0x15ec79d8dc0809f 0x255c077806880b3 0x147c2af8e1711ca) (w 0x1afc70680570c1a 0x1f441fb831c80bb 0x147c4d385b31a62 0xd0c02c88ff00ae)) (q (w 0x1663538e0d00ba 0x183402c8e1712ad 0xd202cc1bd1c1a 0x1ddc6d840358e56) (w 0x6f45798059006a 0xa400e803b009e 0x258201ac0010016 0x16401a8ee90be6)))) (q (q (q (w 0xa400e803b009e 0x404a01ac0010016 0x3ba44a6403b9c1a 0x16601d858f009f) (w 0x16470681211285 0xd449a803b009e 0x740008029000a 0x378c018886a803b)) (q (w 0x378c0438e0d10c2 0x4c42c40358716 0x21400080350077 0x124002801d022a) (w 0xa435f800b0002 0xb544274035800a 0x216470688610093 0xd4002801d010a))) (q (q (w 0x4e00080130002 0x276a027c57b0149 0x147c07685f107a6 0xe2c774805700de) (w 0x21401a8013009e 0xa400e8005022a 0x42c4009c0010016 0xc6c148401d8016)) (q (w 0x13e0388000806b 0x470680051141 0x13c014881100b3 0x5f486b884480bb) (w 0x1744ab86610622 0x383448c81d31da2 0x742b8800b0aaa 0x4009804f00b2)))))))) (q (q (q (q (q (q (q (w 0x2ae462e823a80bb 0x20bc47389230622 0x43d43ba87b70e9a 0x16402e82151b62) (w 0x1554014801d0ae2 0x51402780130016 0x16668f8956803b 0x19bc27a85711c61)) (q (w 0x1ddc3f48ae70e42 0x15541ed8db10eea 0x74042803b0716 0x4c0008005009e) (w 0x15c027401d8016 0x4c2aa8001003a 0x8c51540138016 0x2454083818302b2))) (q (q (w 0x23dc49c8937124a 0xa40008e0d126a 0x24a200ec013000a 0x38344a18023a0ba) (w 0x249c083809480af 0x15c6f188fb128a 0x245c801891280bb 0x253202ec05700ba)) (q (w 0x186018893320ba 0x4c014800100ba 0x1e0c1c5401d803a 0x454042803b008a) (w 0x4002801d00bb 0x17c200ec0130052 0x2ce453789410072 0x14bc08380730306)))) (q (q (q (w 0x24dc49289150926 0x383449a88f71272 0x1400e80290002 0x417448940398026) (w 0xe402b90f5122e 0x17400e80130002 0x4c0148001000a 0x1f4c03c8556803b)) (q (w 0x38343dc89fb0e16 0xe600080050306 0xdc596873f003d 0xbc31e86490022) (w 0x470689371272 0xb542978107000a 0x19ac0f083490686 0x2c01c901709b6))) (q (q (w 0x4c492852f020e 0x419980050052 0x33c00a89408023 0x784420833f039e) (w 0x14bc0c18011211e 0x24d449b8925020e 0x2c0008e0d000a 0x4600e80130052)) (q (w 0x20fa00ace0d0045 0xcfc1b881c70732 0x23cc041883500aa 0x7e18d801500c2) (w 0x5400f806300c1 0x46eb88f31256 0x4401480130016 0x2b9c3ec8156802b))))) (q (q (q (q (w 0x24a46d887770e56 0x400a907b1c1a 0x5600880130052 0x41cc78f83e11551) (w 0x7e35384b50a72 0x2e2c57e862b1e3d 0x19241a18349003e 0x7e25a86a70106)) (q (w 0x14e4211858d0a39 0x19c06740238a4e 0x6cc0dd8843059e 0x2d5a017c31b129a) (w 0x421400f802f0046 0x37bc4a288fb05aa 0x12d47068943028a 0x25144938def135e))) (q (q (w 0x4400a894311f6 0x2c0008e0d028a 0x442008c0130052 0x2aa4413849107ca) (w 0x3bc407d810d0be2 0x18f432d857b0142 0x5629784b50d4e 0xe2c00a803100dd)) (q (w 0x214009804500da 0xa42028af3000a 0x12d41d540158002 0x21402280150716) (w 0x40028011022a 0x6ba008c01d0026 0x16fc7b683830596 0xa4005831b006a)))) (q (q (q (w 0x5600880010026 0x7670690f51251 0x7448980170b7d 0x1449281d3002a) (w 0x4c014800b0002 0x22c49b40138022 0x400280731c1a 0x41c0278005122a)) (q (w 0x40b448c40158026 0x13a00ece0d129e 0x741f3801303ce 0x4009804f002a) (w 0xec024838a802b 0x40028015010a 0x560488005809e 0x170c2e385491dbd))) (q (q (w 0x2c0e9822f0ae2 0x44002804f0026 0x301c0374013802a 0xe2c0e98017042a) (w 0x13c00280150026 0x44014800b0002 0x166de82348003 0xf3422e84c722a1)) (q (w 0x4004400b8d2e 0x28f4617813c8023 0x8b42298af9000e 0x173c1a2804708fe) (w 0x4187842b0d2e 0x92402984fa800f 0xb1c02840138aaa 0x30f43448300802b)))))) (q (q (q (q (q (w 0x5e000812f06d6 0xfc4306804b0839 0x434883c301e2 0x2d240978b4a803b) (w 0xce48a581c31112 0x4443484bf13de 0x194400e892121f6 0x7600089650d22)) (q (w 0x944a4800308dd 0x400e801110ce 0x7c0fc8966803f 0x760009131003a) (w 0x279c2db857b12cd 0x2154396851f0fba 0x3bc24981c31f76 0xc3c00b8303110e))) (q (q (w 0xd84001891f0856 0x3c5400080251292 0x247c49e80251292 0x4443389650006) (w 0x25a200bc001003a 0xc5401882b10c12 0x255487d801d0036 0x7e00080171c1a)) (q (w 0x4bc66c8cc122f9 0x43cc27284e107a6 0x183413a87a30d0a 0x6c07089210786) (w 0x5c7068955003a 0x6c75d8001003e 0x43ec0088869003a 0x7c00b8e0d12aa)))) (q (q (q (w 0x7471d8016803b 0x377468440178002 0x176a00ec00106c2 0x24433401f986e) (w 0xa2c2ee40098002 0x5c35f8345008e 0x11f2011c0010856 0x4a014c6670576)) (q (w 0xc4c0ed812f235a 0x161c7f440138002 0x13cc1bc87a10b1a 0x2bcc5b78409086a) (w 0x32dc014402f931e 0x3e52014c62b0a7e 0xd61858307041e 0xd41b983790eb9))) (q (q (w 0xd657984250eb2 0xce25d852b0065 0xbc1ea80290069 0x18b468140298ff6) (w 0xd43f882510582 0xa424784890ea6 0xa64d08af30066 0xbe170811d05fd)) (q (w 0xce000830f01a9 0x96c140830f0099 0x114c75f863905fa 0xd140238023045a) (w 0x10ac00b86bf0b9e 0x15d48d040238002 0x27b42168f750cbe 0xd657986a70c7a))))) (q (q (q (q (w 0xbfc12282d320dd 0x17c87080ef059e 0x1edc3968151029a 0x221c0e18db90fba) (w 0x2524249830f0066 0x247c2158009002e 0x1b1a01bc0010006 0x35d419f86c90802)) (q (w 0xb4c33882db05f6 0x1edc4d08141060e 0x20bc41388290432 0x18f41be8f7506b6) (w 0x254c05989670d4e 0x7ac443830f000e 0x5c35f893d006e 0xc48f842b15e6))) (q (q (w 0x401740078002 0xfcc02f805a805f 0xc3c391878f02a2 0x3b5c4b340378002) (w 0x1fc09983710c76 0xdc4c78b6f177a 0x254c1ed89f5041a 0x91201bc4eb123e)) (q (w 0x211c10682cf057e 0xdc1ed81c113ea 0xbc443802312a6 0x247c003830f0066) (w 0x4004842b0006 0x1f746668c6a800f 0x544678872d076a 0x25242498001037a)))) (q (q (q (w 0x247c039888703d6 0x400480070006 0x1f74396912a8047 0x5c0e1853715fe) (w 0x1c001891f00e6 0x449e80230012 0xbe1be8e428047 0xde10a80338d4e)) (q (w 0x11ec05981fb00f5 0x87c89a9161084e 0x259c34a85991476 0x1c00b85e3006e) (w 0x8c4a484bf0006 0x2f8a01bc001127a 0x5f427183b30352 0x254c34b8be11f1a))) (q (q (w 0x12fc0118949006e 0x3c54011c001127a 0xc48f80070012 0x26dc01140378002) (w 0xb0c106876e8073 0x211c25582b906e2 0x41540098e1309f6 0x385401c89670d26)) (q (w 0x4bc01b89490aaa 0x2401190f512a6 0x4001891f000e 0x26544ac80288027) (w 0x1c8c39487950ffa 0x43d403981510e4a 0x4c4438007002e 0x240018023123e))))))) (q (q (q (q (q (q (w 0x221c0da80010072 0xc4a001c0090026 0xf2457c40078002 0x377433c8d830bb6) (w 0x10ac18a81850ca2 0x400180170d7e 0x8e00091308027 0xa014c215005d)) (q (w 0x128c4ab402f8046 0x128c0198940806f 0x383449b8215002e 0x4c01780010006) (w 0xce4ca8f44805f 0xc00b86bf0561 0x3eb449140398002 0x43d44f7803914de))) (q (q (w 0x4c0178003002e 0x29bc0bd40138002 0xc706801313de 0x652001c001005e) (w 0x9ca009c13d0112 0x89c19383ef198a 0xa1c00f401792a6 0x4215824f04fa)) (q (w 0x20416f824f002a 0x10ac8d685cd05f6 0x56000830f069a 0x41818c371621) (w 0xbe80f8b4e803f 0xe60a6841f159d 0xcfc1b086cb12c9 0x8b42f08c370c52)))) (q (q (q (w 0x27ec4d08dbf076a 0x14c442390790fa6 0x5418788870126 0xd342158003125e) (w 0xb434540478002 0x22016c0011c9e 0x265463d4047808e 0x160c0a685850e46)) (q (w 0xc4978049837a 0x5cc0d6404b92b2 0x2c641bb8b3d0e62 0x461c2c185850fde) (w 0x12c07a81bd06fa 0x2564001892f15e6 0x12e0c08009008e 0x259449e836b0bb1))) (q (q (w 0xc49785a704f2 0x136000804b12ce 0x12dc2458f8b16e1 0xde41b987250cd6) (w 0x323c0a6903b1966 0x232027c1bd0a5e 0xd942ed4051837a 0x1cac2bc40558bba)) (q (w 0x39944a94057837a 0xb4c34380550c06 0x4001892f0602 0x105431685a280b7) (w 0x17c3008ac1076a 0x1cb43d98151108e 0x407c37a86990fba 0x1afc09e828d0086))))) (q (q (q (q (w 0x3d408281bd0a5e 0x15c3bb8051009e 0x10e001892f12b2 0xa3c3168f471915) (w 0x1a9404c86c50d92 0x10c00682e1005a 0x268402781050a5e 0x256402b877700a2)) (q (w 0x434a8003125e 0xe941928004801b 0x24f2002c2151bd6 0x173c301800d1bae) (w 0x814104800512a6 0x1d3c3f5805b03da 0x3d402880570eee 0x46b402780ef020a))) (q (q (w 0x11c202895915e6 0x12c4b381810012 0xc497804d0a5e 0x176449e400d8002) (w 0x259c13c896506c2 0x24bc2d38049009e 0x2bcc00089590006 0xc497800d204e)) (q (w 0x360048145008e 0xd842ec918712cd 0x247c24985a70012 0x9e449e8965001a) (w 0x10e0008003125e 0x13a023c1bd06bd 0xc3c8d6830301de 0x409c02740498002)))) (q (q (q (w 0x24bc0a2842b0092 0x192024c0010006 0x14bc024804b837a 0x10c48f8003125e) (w 0x365798009001a 0x15418087711f6d 0xf6001803d0002 0x168a021c5bd0605)) (q (w 0x2d8438f826d0e7e 0x1ca408289950e9a 0x32bc01c8d010e46 0x6f4000821500e6) (w 0x10ac0c2801e8093 0xc022401f8002 0xc0214045801a 0x10ac18a81850002))) (q (q (w 0x431401340438002 0x110c3df83e5001e 0x209c4148aa913f6 0x1a9c776857b0cb6) (w 0x2144358279096a 0x10143068f851162 0x3d0a007c00113de 0x3c01d849306be)) (q (w 0x21aa013c0010716 0x136018804315ea 0x3aa401085d1021d 0x2fc06685e5169e) (w 0x20c455c803f1c1e 0x1f7438a87d118a6 0x2aac2b387d313f6 0x1f5c3fe84550faa)))))) (q (q (q (q (q (w 0x4249852f0b72 0x40e782708043 0x6043be8021007f 0x11543e989a113de) (w 0x1ff43fd803500de 0x16e43e889c70fae 0x124c036838b0a5e 0x2d3a010c0010076)) (q (w 0x24441eb83b90146 0x1f4c4d089fb155e 0xd6249852f0b72 0x1bec05184b917a9) (w 0x32dc3ad803500d6 0x11543fd8021109a 0x2aac3fe804d0ace 0x1f543eb89fb1342))) (q (q (w 0x9c29785b90fa6 0x3c01d849300da 0x147c04f40218716 0x3d0c1b0863d0446) (w 0x44f7838b1d7a 0x20c4067806e804f 0x6cc4f781bf15ca 0x9c29791ad0002)) (q (w 0x3c01d84930366 0x8485180010716 0x3457980450022 0x41e43a58b0a801f) (w 0x6e13c801a8043 0x249443d83af111d 0x10ac00e8f85002a 0x24cc614818513de)))) (q (q (q (w 0x470680030062 0x46b40b6887a804f 0x244c0218493067e 0x24cc49886a7004e) (w 0x10ac0c28031003a 0x7600089ef0006 0x22c449285f31265 0xc1a7860d1f0a)) (q (w 0x9e000801d13de 0x38341f180471265 0x244c87a89250926 0xc00e834f004e) (w 0x6f468040358002 0xee499803f18ae 0x386401d83af0095 0x244c03980351262))) (q (q (w 0x27bc00e8215004e 0x760008003069e 0x21f4420849902d9 0x7c00a8093067e) (w 0x61421590030d4e 0xc547c2801b0a5e 0x27ec25640278002 0x222c04982211096)) (q (w 0x10ac00a80311282 0x3e1400d852f030a 0x34007801d062a 0x2fac44040318002) (w 0x7c615833f235a 0x14bc01886a7004e 0x38340018f850036 0x3418a800f003a))))) (q (q (q (q (w 0x48d6401f8002 0x7c6a38650804f 0xc2158315030a 0x324200fc001001a) (w 0x3e12018c1bd0b0a 0x400e801b13de 0x151a01ac21519f2 0x383401a89ef1f0a)) (q (w 0x6a01ac001003a 0xdcc0fb403b90da 0x369c184800506f2 0x26843bb874f0fd6) (w 0x14402b810501ea 0x410a852f009e 0x183420288b112c2 0x400e80350076))) (q (q (w 0x479d8d08800b 0x163068035000a 0x18742898a310bd5 0x85431e8031006b) (w 0x2462018c005003a 0x3834002803106de 0x30441f189208063 0x340201dc0011c1a)) (q (w 0x25a401f831918aa 0x174c17d4045828a 0x11450a86d70d06 0x28ac684803b00e6) (w 0x147c29782790036 0xee00091ad13de 0x248c01f80211079 0xd2010c00113de)))) (q (q (q (w 0xec01080490c36 0x8540188005003a 0x105c4f383ae8043 0xe201ac0010a3e) (w 0x51443c8b290386 0xd40258003006a 0x7400182150042 0xc401b8031000a)) (q (w 0x347068af3003e 0xbea002c001001e 0x44f7400d8002 0x760008300801f) (w 0xb8200fc0010605 0x40f940218002 0xd600082048063 0x30da01bc00106c1))) (q (q (w 0x466f403b8002 0x1160008ddc807f 0x351a023c0010e3d 0x472740498002) (w 0x13600082368097 0x342a027c00111b5 0x471340518002 0x15e000811880ab)) (q (w 0x4aa02dc0011d1d 0x41ac405d8002 0x18e000842a80c3 0x1272032c001061d) (w 0x42a740678002 0xd3453480128003 0x4e03189e500ce 0x11602290431b05))))))))) (q (q (q (q (q (q (w 0x24d2033c4c705c5 0xec2ef4069939e 0x27ec156917e80d7 0xc2c1f287712082) (w 0x104c497406d95d2 0x24f487a891e80e3 0x14f40da803880eb 0x45203bc887204e)) (q (w 0x12c09a4079800a 0x12e0018015069a 0x8402580431291 0x19401d801f001a) (w 0x5140028063006e 0x21b44a4404380f2 0x2b443b7404b800a 0x854039837d19ea))) (q (q (w 0x2524706800f1286 0x10c01b804b122e 0xde03c80051296 0x10e00281251291) (w 0x252470680291285 0x1401b86a70086 0x14001892700d2 0xcfc01d85da806f)) (q (w 0x10e36286c90c52 0x2592025c1250011 0x254c8b18069804a 0x10a03cc037024a) (w 0x14f403c88271342 0x1a9c0328015110e 0xc1a6892f00d2 0x10e01b812500c6)))) (q (q (q (w 0xda4219833f0075 0x494034403b9342 0x172c6b84069806e 0xf5c6ba82e50812) (w 0x20a40a08aab0912 0x2f5203dc82b0ffa 0x9ba03ec53d0b5a 0x1c5a03fd0731f16)) (q (w 0x20626b8f5b02e2 0x23f443b8d9f0055 0xc404084b9099e 0xc3410c807f04a6) (w 0x1c443ac87410f3e 0x1094017853d203e 0xdf44fd89a110a2 0x221c013800d05a6))) (q (q (w 0x455c212802f0a7a 0x2aac0a087fd10a2 0x1edc4fd89a10076 0x20a4415882d00f6) (w 0x19403c882f104e 0x247c31e80690d4e 0x10c497895912a6 0x4940318af30006)) (q (w 0x2c000400d8096 0xdc36c8003001a 0x2164027891e801b 0xbe87d89648057) (w 0x8541be89ab1ee5 0x14012802e8063 0x2c48f403b806e 0x2fb4783400b9c1a))))) (q (q (q (q (w 0x12e011892e8087 0xc2027c02312a5 0x1a600680318c7a 0x1b64034800b009d) (w 0xa4027400b806e 0xa6006803b0d4e 0x17401f80670279 0x40c40ed802700b6)) (q (w 0xfec1fa8847110e 0x3d6c2ff8bcd22ee 0x16442c4863b1f16 0x19cc16d820d0426) (w 0x25d4636902105a6 0x271c1838b4514da 0x1a9c35f86d9132a 0x4443389590d2e))) (q (q (w 0x3f3a01fc37d1c1a 0x1edc6d38c8b0baa 0x1bd41f58975105e 0x1c72027c37d203e) (w 0x1dc40f6873d0866 0xf641858239008e 0x2fb4580804f0426 0x1e3c3fb8437029e)) (q (w 0xfc40a87230e8e 0xec3538af306fa 0xdc02589590b9e 0x4443380730006) (w 0x2c00680291c1a 0x194433c80448017 0x361a680630636 0x467f1801b1e1d)))) (q (q (q (w 0x221c423853d0201 0x18c03280150126 0x2c038401b869a 0x12432840298006) (w 0x1a8a006c00d006f 0x24bc01dc60d001e 0x24f201fc0031226 0xec014404583ca)) (q (w 0x11c4e78914808f 0xda01fc00b007e 0x18c01481850636 0xa601f84050006) (w 0xa44db80310089 0x5ac009400b8016 0x21448f896710ce 0xb2009c0051292))) (q (q (w 0x313417b86810d0a 0x166434a834d143a 0x391c071813c8053 0x545fb82a900a2) (w 0x1664649802900ca 0x247c4b3816b0d2a 0x144a4800300c6 0x24f40058013028a)) (q (w 0x247c00d80088027 0xc497801304f2 0xa4402083a28027 0x2524032802703a6) (w 0x560058967000a 0x644fd8a6b00f9 0x6d424b87250e46 0x1c4a9884702ee)))))) (q (q (q (q (q (w 0x940328001005e 0x51400a8887204e 0x25244ac89670012 0xc005892f000a) (w 0x32000c013080a 0xc6c0928a5f081a 0xc0318001030a 0x2d348ac40018016)) (q (w 0x76c81388471616 0x259c0a28f030646 0x259c48f8017042a 0x25240008009125e) (w 0x3600180050016 0x7428f86870079 0x2d8472c805303da 0x1cac42383a3073e))) (q (q (w 0x1ddc0dd82b70e9a 0x3dcc5a0876f0eea 0x10141ab8073004e 0x1d1a009c953042a) (w 0xadc31d823b0066 0x4c1b8839f0dd6 0x1cc0138953042a 0x328c05680a88027)) (q (w 0x1ba43728f6d0c9a 0x7400f86830042 0x309a00ac02703a6 0x1214252865f1f26) (w 0x18ec3268fe51c26 0x1ff4185820d0bfe 0x1c8c3948847132a 0x16c72c819707f6)))) (q (q (q (w 0x1a54202801501de 0x173c00180730b32 0x1ba43278098802f 0x211a00ccf6d0dd6) (w 0x3bc1b8819700aa 0x6401a8015002e 0xbc0e980130b9e 0x1a54202892f1ffa)) (q (w 0x4004800d0b32 0x14005894912ce 0x344c31340138006 0x12e41dc89a10072) (w 0x2d64482872506e6 0x6d429e912b191e 0x944439027005e 0x5144978af30026))) (q (q (w 0x1cc00180051292 0x244ac8001001a 0x4e0dd8d00801b 0x17c0f6827f00c1) (w 0x8ec11a88471906 0x1d1c24d8ee322be 0xa9c01986570e46 0xe7c31d8eb1056e)) (q (w 0x254c03a82150dd6 0x1d6a00bc1d3004e 0x19a4355886f0f16 0x1b413590410cda) (w 0x8541b88f6d1ee6 0x43cc1f08a2321ea 0x440a280768037 0x1ebc16e8042803b))))) (q (q (q (q (w 0x396c583843b0e46 0x7400b857120aa 0x43cc51183e10036 0x2bcc4a9821521ea) (w 0x259c4ac80110002 0x252449e84b50012 0x2c497800d000a 0x3f942e140178006)) (q (w 0x74c2e786031b9a 0x3bc28f85148037 0x6c48f80150b86 0x6401a893d03a6) (w 0x409c50040158d26 0x12d40088145110e 0x3ac74a4011927a 0x2bc0d0819f00ae))) (q (q (w 0x1f14396915f108e 0x15c482a89770ab2 0x1a4c01381d3002a 0x444b380170b9e) (w 0x144a4800d127a 0x2c49780090002 0xb0c00940098006 0x24005806e801b)) (q (w 0x4e01180088023 0x370443090f50055 0x214008868d1c42 0x4c0048e0d0002) (w 0x43d477489168023 0x144a68943126a 0x4c0048e0d0016 0xec02c40058002)))) (q (q (q (w 0x24706800b1282 0x20f2005c0010026 0x3c0038be9001a 0x3c0038840802b) (w 0x5403990f5001a 0xa04035400d842a 0xe047b68a4f076a 0x74c02688030746)) (q (w 0x1c4408845004e 0x2464494800f067a 0x3704001800d008a 0x140058e0d0d1a) (w 0x400480130022 0x0 0x0 0x0))) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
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
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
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
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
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
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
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
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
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
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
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
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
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
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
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
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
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
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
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
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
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
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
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
  intro h11 h15 h27 h28 h32 h44 h52 h56 h58 h59 h64 h91 h96 h108 h114 h120 h122 h128 h188
  have u11 := negOk (f:=f) (i:=11) (fun eq => h11 ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u79 := (R u15 Z724 15)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2596745 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3831,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u114 Z925 114),Z1815,(R u114 Z2675 114)⟩,⟨⟨Z177,Z3954,Z177,Z177⟩,(R u85 Z1106 85),(R u101 Z1999 101),(R u121 Z2940 121)⟩,⟨⟨Z472,Z4090,Z472,Z472⟩,(R Z1339 u122 122),Z2222,Z3330⟩,⟨Z671,(R u96 Z1583 96),(R u15 Z2391 15),Z3604⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3879,(R u1 Z40 1),(R u1 Z40 1)⟩,Z969,(R Z1870 u108 108),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z261,Z3997,Z261,Z261⟩,(R u85 Z1156 85),Z2048,(R (R Z3102 u108 108) u122 122)⟩,⟨⟨Z497,Z4112,Z497,Z497⟩,(R Z1444 u91 91),Z2330,Z3417⟩,⟨Z723,(R (R u96 Z1657 96) u128 128),(R Z2430 u79 79),Z3666⟩⟩,⟨⟨⟨Z87,Z3908,Z87,Z87⟩,Z1028,(R u37 Z1910 37),(R u56 Z2813 56)⟩,⟨⟨Z332,Z4021,Z332,Z332⟩,(R u56 Z1195 56),(R u121 Z2096 121),Z3168⟩,⟨⟨(R (R Z563 u79 79) u91 91),Z4132,(R (R Z563 u79 79) u91 91),(R (R Z563 u79 79) u91 91)⟩,Z1506,Z2351,Z3495⟩,⟨Z788,(R u114 Z1750 114),(R Z2483 u108 108),Z3721⟩⟩,⟨⟨⟨Z149,Z3933,Z149,Z149⟩,(R u85 Z1066 85),(R u37 Z1959 37),(R (R u56 (R Z2881 u52 52) 56) u64 64)⟩,⟨⟨(R u65 Z440 65),Z4041,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u121 Z1271 121),(R (R Z2164 u108 108) u122 122),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R Z614 u108 108),Z4160,(R Z614 u108 108),(R Z614 u108 108)⟩,(R u96 Z1539 96),Z2374,Z3545⟩,⟨(R u21 (R u1 Z847 1) 21),Z1782,(R (R u114 Z2593 114) u122 122),Z3774⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3854,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u114 Z929 114),(R (R Z1839 u44 44) u52 52),Z2682⟩,⟨⟨Z181,Z3959,Z181,Z181⟩,(R u85 Z1110 85),(R u56 Z2017 56),(R u121 Z2944 121)⟩,⟨⟨Z476,(R Z4098 u60 60),Z476,Z476⟩,(R (R (R u27 (R Z1365 u11 11) 27) u28 28) u59 59),(R u37 Z2284 37),Z3337⟩,⟨Z689,(R u96 Z1634 96),(R u15 Z2398 15),Z3635⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3883,(R u1 Z45 1),(R u1 Z45 1)⟩,(R Z984 u91 91),(R u101 Z1890 101),Z2753⟩,⟨⟨Z284,Z4003,Z284,Z284⟩,(R u85 Z1166 85),(R Z2058 u120 120),(R u57 Z3111 57)⟩,⟨⟨Z501,Z4117,Z501,Z501⟩,(R u21 Z1456 21),Z2336,Z3436⟩,⟨(R u15 (R Z745 u11 11) 15),(R u37 (R u1 Z1677 1) 37),Z2437,Z3680⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3916,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1038,(R u101 Z1932 101),Z2824⟩,⟨⟨Z353,Z4025,Z353,Z353⟩,(R u96 Z1216 96),(R u121 Z2109 121),(R (R Z3181 u58 58) u64 64)⟩,⟨⟨(R (R Z586 u11 11) u28 28),(R Z4138 u60 60),(R (R Z586 u11 11) u28 28),(R (R Z586 u11 11) u28 28)⟩,Z1518,Z2359,Z3509⟩,⟨Z814,(R u114 Z1755 114),(R (R Z2487 u108 108) u128 128),Z3742⟩⟩,⟨⟨⟨Z156,Z3938,Z156,Z156⟩,(R u85 (R Z1075 u69 69) 85),(R u37 Z1971 37),(R u57 Z2923 57)⟩,⟨⟨(R u65 Z449 65),(R Z4047 u60 60),(R u65 Z449 65),(R u65 Z449 65)⟩,(R (R Z1310 u28 28) u58 58),(R (R Z2169 u108 108) u122 122),(R Z3260 u128 128)⟩,⟨⟨Z618,Z4167,Z618,Z618⟩,Z1544,Z2378,Z3568⟩,⟨(R u85 (R u65 Z873 65) 85),Z1796,(R (R Z2615 u52 52) u59 59),Z3789⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3869,(R u65 Z27 65),(R u65 Z27 65)⟩,Z943,Z1854,(R u114 Z2689 114)⟩,⟨⟨Z185,Z3983,Z185,Z185⟩,(R u21 Z1130 21),(R u56 Z2025 56),(R u121 Z3028 121)⟩,⟨⟨Z484,Z4102,Z484,Z484⟩,(R u96 Z1432 96),(R u101 Z2304 101),Z3380⟩,⟨Z708,(R u96 Z1640 96),(R u15 Z2402 15),Z3653⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3895,(R u65 Z64 65),(R u65 Z64 65)⟩,Z995,(R u101 Z1895 101),(R u114 Z2796 114)⟩,⟨⟨Z291,(R Z4011 u60 60),Z291,Z291⟩,(R u85 Z1170 85),(R Z2063 u120 120),Z3129⟩,⟨⟨Z505,Z4122,Z505,Z505⟩,(R u85 Z1481 85),Z2342,Z3449⟩,⟨(R u15 (R Z749 u11 11) 15),(R u101 (R u65 Z1703 65) 101),(R Z2457 u44 44),Z3708⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3921,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u21 Z1044 21),(R u101 Z1936 101),Z2851⟩,⟨⟨Z401,(R Z4031 u60 60),Z401,Z401⟩,(R Z1231 u120 120),Z2135,(R (R Z3206 u122 122) u128 128)⟩,⟨⟨(R (R (R Z590 u11 11) u28 28) u44 44),Z4149,(R (R (R Z590 u11 11) u28 28) u44 44),(R (R (R Z590 u11 11) u28 28) u44 44)⟩,(R Z1524 u32 32),Z2366,Z3515⟩,⟨Z818,Z1760,(R u114 Z2579 114),Z3758⟩⟩,⟨⟨⟨Z160,Z3943,Z160,Z160⟩,(R u21 Z1080 21),(R u101 Z1985 101),(R u57 Z2927 57)⟩,⟨⟨Z460,Z4080,Z460,Z460⟩,(R (R Z1314 u28 28) u58 58),(R (R (R Z2194 u11 11) u44 44) u59 59),Z3317⟩,⟨(R u15 Z630 15),Z1553,Z2382,Z3574⟩,⟨Z897,Z1800,Z2626,Z3820⟩⟩⟩,⟨⟨⟨⟨Z35,Z3875,Z35,Z35⟩,(R u27 Z954 27),(R Z1866 u108 108),(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z189,Z3993,Z189,Z189⟩,(R u21 Z1141 21),(R u56 Z2031 56),Z3087⟩,⟨⟨Z491,Z4107,Z491,Z491⟩,(R u96 Z1437 96),(R u101 Z2320 101),Z3403⟩,⟨Z718,(R u96 Z1653 96),Z2414,Z3660⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3901,(R u65 Z68 65),(R u65 Z68 65)⟩,(R (R Z1013 u28 28) u52 52),(R u101 (R Z1904 u69 69) 101),(R Z2803 u120 120)⟩,⟨⟨(R Z298 u69 69),Z4015,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1188,(R u57 Z2074 57),(R u121 Z3143 121)⟩,⟨⟨Z542,Z4127,Z542,Z542⟩,(R u85 Z1490 85),Z2346,Z3465⟩,⟨(R u15 Z781 15),Z1727,(R (R Z2461 u44 44) u64 64),Z3715⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3928,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1061 85),(R u101 Z1940 101),(R Z2856 u120 120)⟩,⟨⟨Z405,Z4037,Z405,Z405⟩,(R u57 Z1245 57),(R Z2142 u58 58),Z3211⟩,⟨⟨Z602,(R Z4156 u60 60),Z602,Z602⟩,Z1532,Z2370,Z3522⟩,⟨(R u96 Z822 96),Z1772,(R (R u114 Z2588 114) u122 122),Z3762⟩⟩,⟨⟨⟨Z173,Z3949,Z173,Z173⟩,(R u21 Z1085 21),(R u101 Z1995 101),(R u121 Z2936 121)⟩,⟨⟨Z466,Z4084,Z466,Z466⟩,Z1328,(R Z2218 u108 108),Z3323⟩,⟨Z654,(R u27 (R u15 Z1570 15) 27),Z2387,Z3579⟩,⟨Z920,Z1810,Z2643,Z3827⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3832,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z926,Z1817,(R u114 Z2676 114)⟩,⟨⟨Z178,Z3955,Z178,Z178⟩,(R u85 Z1107 85),(R u101 Z2000 101),(R u121 Z2941 121)⟩,⟨⟨Z473,Z4092,Z473,Z473⟩,(R Z1340 u122 122),Z2276,Z3331⟩,⟨Z674,(R u96 Z1588 96),(R u15 Z2392 15),Z3613⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3880,(R u1 Z41 1),(R u1 Z41 1)⟩,Z972,(R u37 Z1875 37),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z262,Z3998,Z262,Z262⟩,(R u85 Z1157 85),Z2050,(R (R (R Z3104 u108 108) u122 122) u128 128)⟩,⟨⟨Z498,Z4113,Z498,Z498⟩,Z1447,Z2332,Z3432⟩,⟨(R u15 Z727 15),(R (R u96 Z1658 96) u128 128),(R Z2432 u79 79),Z3668⟩⟩,⟨⟨⟨Z88,Z3909,Z88,Z88⟩,Z1031,(R u37 Z1911 37),(R u56 Z2814 56)⟩,⟨⟨Z333,Z4022,Z333,Z333⟩,(R u56 Z1201 56),(R u121 Z2100 121),Z3178⟩,⟨⟨(R (R Z564 u79 79) u91 91),Z4134,(R (R Z564 u79 79) u91 91),(R (R Z564 u79 79) u91 91)⟩,Z1507,Z2354,Z3500⟩,⟨Z790,(R u114 Z1752 114),(R (R Z2484 u108 108) u128 128),Z3722⟩⟩,⟨⟨⟨Z150,Z3934,Z150,Z150⟩,(R u85 Z1068 85),(R u37 Z1960 37),(R u56 (R Z2882 u52 52) 56)⟩,⟨⟨(R u65 Z441 65),Z4043,(R u65 Z441 65),(R u65 Z441 65)⟩,(R Z1282 u91 91),(R (R Z2166 u108 108) u122 122),(R Z3237 u59 59)⟩,⟨⟨(R Z615 u108 108),Z4161,(R Z615 u108 108),(R Z615 u108 108)⟩,(R u96 Z1540 96),Z2375,Z3563⟩,⟨(R u21 (R u1 Z849 1) 21),Z1784,Z2594,Z3784⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3861,(R u65 Z23 65),(R u65 Z23 65)⟩,Z930,(R (R Z1843 u44 44) u52 52),Z2683⟩,⟨⟨Z182,Z3960,Z182,Z182⟩,(R u85 Z1111 85),(R u56 Z2019 56),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨Z478,Z4099,Z478,Z478⟩,(R (R (R u27 (R Z1366 u11 11) 27) u28 28) u59 59),(R u37 Z2287 37),Z3339⟩,⟨Z694,(R u96 Z1635 96),Z2399,Z3641⟩⟩,⟨⟨⟨Z61,Z3884,Z61,Z61⟩,(R Z988 u91 91),(R u101 Z1891 101),(R u56 Z2767 56)⟩,⟨⟨Z285,Z4004,Z285,Z285⟩,(R u85 Z1167 85),(R Z2060 u120 120),(R u57 Z3112 57)⟩,⟨⟨Z502,Z4118,Z502,Z502⟩,Z1470,Z2339,Z3437⟩,⟨(R u15 (R Z746 u11 11) 15),(R u37 (R u1 Z1678 1) 37),Z2439,Z3684⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3917,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1039,(R u101 Z1933 101),Z2832⟩,⟨⟨Z359,Z4027,Z359,Z359⟩,(R u96 Z1219 96),Z2112,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨(R (R Z587 u11 11) u44 44),Z4139,(R (R Z587 u11 11) u44 44),(R (R Z587 u11 11) u44 44)⟩,Z1519,Z2361,Z3510⟩,⟨(R u96 Z815 96),Z1756,Z2488,Z3746⟩⟩,⟨⟨⟨Z157,Z3939,Z157,Z157⟩,Z1076,(R u37 Z1972 37),(R u57 Z2924 57)⟩,⟨⟨(R u65 Z450 65),Z4048,(R u65 Z450 65),(R u65 Z450 65)⟩,(R (R Z1311 u28 28) u58 58),Z2170,(R Z3261 u128 128)⟩,⟨(R u15 Z619 15),Z1545,Z2379,Z3569⟩,⟨(R u85 (R u65 Z875 65) 85),Z1797,(R (R Z2616 u52 52) u59 59),Z3791⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3872,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u27 Z944 27),Z1856,Z2693⟩,⟨⟨Z186,Z3984,Z186,Z186⟩,(R u21 Z1131 21),(R u56 Z2028 56),(R u121 Z3036 121)⟩,⟨⟨Z486,Z4103,Z486,Z486⟩,(R u96 Z1433 96),(R u101 Z2311 101),Z3395⟩,⟨Z710,(R u96 Z1643 96),Z2409,Z3654⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3896,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1001,(R u101 Z1896 101),(R u114 Z2797 114)⟩,⟨⟨(R Z294 u69 69),(R Z4012 u60 60),(R Z294 u69 69),(R Z294 u69 69)⟩,(R u85 Z1171 85),Z2064,(R u121 Z3132 121)⟩,⟨⟨Z506,Z4123,Z506,Z506⟩,(R u85 Z1482 85),Z2343,Z3454⟩,⟨Z777,(R u101 (R u65 Z1704 65) 101),(R (R Z2458 u44 44) u64 64),Z3710⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3922,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u21 Z1046 21),(R u101 Z1937 101),Z2852⟩,⟨⟨Z402,Z4032,Z402,Z402⟩,Z1235,(R (R Z2138 u44 44) u58 58),(R (R Z3207 u122 122) u128 128)⟩,⟨⟨(R (R Z591 u28 28) u44 44),(R Z4151 u60 60),(R (R Z591 u28 28) u44 44),(R (R Z591 u28 28) u44 44)⟩,(R u96 Z1527 96),Z2367,Z3517⟩,⟨(R u96 Z819 96),Z1765,(R u114 Z2580 114),Z3759⟩⟩,⟨⟨⟨Z161,Z3944,Z161,Z161⟩,(R u21 Z1081 21),(R u101 Z1986 101),(R u57 Z2928 57)⟩,⟨⟨Z462,Z4081,Z462,Z462⟩,Z1316,(R (R (R Z2195 u11 11) u44 44) u59 59),Z3318⟩,⟨(R Z643 u5 5),(R u27 (R u15 Z1565 15) 27),Z2383,Z3575⟩,⟨(R Z905 u50 50),Z1801,Z2630,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3876,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u27 Z956 27),Z1867,(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z190,Z3994,Z190,Z190⟩,(R u21 Z1142 21),Z2042,(R (R (R Z3099 u108 108) u122 122) u128 128)⟩,⟨⟨Z492,Z4108,Z492,Z492⟩,(R u96 Z1438 96),(R u101 Z2322 101),Z3408⟩,⟨Z719,(R (R u96 Z1654 96) u128 128),Z2416,Z3661⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3905,(R u65 Z69 65),(R u65 Z69 65)⟩,(R (R Z1014 u28 28) u52 52),Z1905,Z2806⟩,⟨⟨Z300,Z4016,Z300,Z300⟩,(R u56 Z1189 56),(R u57 Z2076 57),(R u121 Z3144 121)⟩,⟨⟨Z547,Z4128,Z547,Z547⟩,(R u85 Z1493 85),Z2347,Z3467⟩,⟨(R u15 Z782 15),(R Z1735 u50 50),Z2463,Z3716⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3929,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1062 85),(R u101 Z1941 101),(R u56 Z2862 56)⟩,⟨⟨Z406,Z4038,Z406,Z406⟩,(R u57 (R u27 Z1248 27) 57),(R (R Z2143 u44 44) u58 58),(R (R Z3232 u59 59) u64 64)⟩,⟨⟨Z605,(R Z4157 u60 60),Z605,Z605⟩,Z1536,Z2371,Z3524⟩,⟨(R u96 Z823 96),Z1773,(R (R u114 Z2589 114) u122 122),Z3763⟩⟩,⟨⟨⟨Z174,Z3950,Z174,Z174⟩,(R u85 Z1103 85),(R u101 Z1996 101),(R u121 Z2937 121)⟩,⟨⟨Z469,Z4085,Z469,Z469⟩,(R Z1336 u122 122),(R Z2219 u108 108),Z3325⟩,⟨(R (R Z666 u69 69) u79 79),(R u27 Z1571 27),Z2388,Z3589⟩,⟨(R u114 Z922 114),Z1811,Z2644,Z3828⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3833,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u114 Z927 114),Z1818,(R u114 Z2677 114)⟩,⟨⟨Z179,Z3956,Z179,Z179⟩,(R u85 Z1108 85),Z2011,(R u121 Z2942 121)⟩,⟨⟨Z474,Z4093,Z474,Z474⟩,(R (R (R u27 Z1363 27) u28 28) u59 59),(R u37 Z2278 37),Z3333⟩,⟨Z681,(R (R Z1605 u79 79) u91 91),Z2394,Z3620⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3881,(R u1 Z43 1),(R u1 Z43 1)⟩,Z981,(R u37 (R Z1888 u5 5) 37),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨(R Z270 u5 5),Z3999,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u85 Z1158 85),Z2052,Z3105⟩,⟨⟨Z499,Z4114,Z499,Z499⟩,(R u21 Z1449 21),Z2333,Z3433⟩,⟨(R u15 Z734 15),(R u37 (R u1 Z1666 1) 37),(R Z2434 u79 79),Z3670⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3911,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1036,(R u37 Z1913 37),(R u56 Z2815 56)⟩,⟨⟨(R (R Z350 u69 69) u79 79),Z4023,(R (R Z350 u69 69) u79 79),(R (R Z350 u69 69) u79 79)⟩,(R Z1203 u32 32),(R u121 Z2102 121),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z565,Z4135,Z565,Z565⟩,Z1510,Z2356,Z3505⟩,⟨Z792,Z1753,(R Z2485 u128 128),Z3724⟩⟩,⟨⟨⟨Z151,Z3935,Z151,Z151⟩,(R u85 Z1069 85),(R u37 Z1961 37),(R (R u56 (R Z2884 u52 52) 56) u64 64)⟩,⟨⟨(R u65 Z443 65),Z4044,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1288,(R (R Z2167 u108 108) u122 122),(R Z3258 u128 128)⟩,⟨⟨(R Z616 u108 108),(R Z4165 u60 60),(R Z616 u108 108),(R Z616 u108 108)⟩,(R u96 Z1541 96),Z2376,Z3564⟩,⟨(R u85 (R u65 Z862 65) 85),Z1785,Z2606,Z3786⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3866,(R u65 Z25 65),(R u65 Z25 65)⟩,Z936,(R (R Z1844 u44 44) u52 52),(R u114 Z2687 114)⟩,⟨⟨Z183,Z3981,Z183,Z183⟩,(R u85 Z1112 85),Z2022,(R u121 Z3026 121)⟩,⟨⟨Z479,Z4100,Z479,Z479⟩,(R (R u27 (R Z1367 u11 11) 27) u59 59),(R u37 Z2291 37),Z3341⟩,⟨Z695,(R u96 Z1637 96),(R u15 Z2400 15),Z3645⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3885,(R u65 Z62 65),(R u65 Z62 65)⟩,Z989,(R u101 Z1892 101),(R u56 Z2768 56)⟩,⟨⟨Z287,Z4007,Z287,Z287⟩,(R u85 Z1168 85),(R Z2061 u120 120),(R u57 Z3117 57)⟩,⟨⟨Z503,Z4119,Z503,Z503⟩,(R u85 Z1475 85),Z2340,Z3439⟩,⟨(R u15 (R Z747 u11 11) 15),(R u101 (R u65 Z1692 65) 101),Z2444,Z3686⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3918,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1040,(R u101 Z1934 101),Z2849⟩,⟨⟨Z379,Z4028,Z379,Z379⟩,(R u96 Z1222 96),Z2117,Z3204⟩,⟨⟨(R (R (R Z588 u11 11) u28 28) u44 44),Z4140,(R (R (R Z588 u11 11) u28 28) u44 44),(R (R (R Z588 u11 11) u28 28) u44 44)⟩,Z1520,Z2362,Z3512⟩,⟨Z816,(R u114 Z1757 114),(R Z2511 u50 50),Z3749⟩⟩,⟨⟨⟨Z158,Z3941,Z158,Z158⟩,(R u21 Z1077 21),(R u37 Z1974 37),(R u57 Z2925 57)⟩,⟨⟨Z455,Z4049,Z455,Z455⟩,(R (R Z1312 u28 28) u58 58),(R (R Z2191 u44 44) u59 59),(R Z3262 u128 128)⟩,⟨(R u15 Z621 15),Z1546,Z2380,Z3570⟩,⟨Z883,Z1798,(R (R Z2618 u52 52) u59 59),Z3792⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3873,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u27 Z945 27),Z1863,(R Z2698 u120 120)⟩,⟨⟨Z187,Z3991,Z187,Z187⟩,(R u21 Z1133 21),Z2029,(R u121 Z3037 121)⟩,⟨⟨Z488,Z4104,Z488,Z488⟩,Z1435,(R u101 Z2313 101),Z3399⟩,⟨Z712,(R u96 Z1644 96),Z2411,Z3656⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3899,(R u65 Z66 65),(R u65 Z66 65)⟩,(R (R Z1011 u28 28) u52 52),(R u101 Z1898 101),(R u114 Z2798 114)⟩,⟨⟨(R Z296 u69 69),Z4013,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1180,(R u57 Z2067 57),(R u121 Z3137 121)⟩,⟨⟨Z507,Z4124,Z507,Z507⟩,(R u85 Z1487 85),Z2344,Z3456⟩,⟨(R u15 Z778 15),Z1712,(R Z2459 u64 64),Z3712⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3923,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1938 101),(R Z2853 u120 120)⟩,⟨⟨Z403,Z4033,Z403,Z403⟩,(R u57 (R u27 Z1239 27) 57),(R (R Z2140 u44 44) u58 58),(R Z3209 u122 122)⟩,⟨⟨Z594,Z4152,Z594,Z594⟩,(R u96 Z1529 96),Z2368,Z3519⟩,⟨(R u96 Z820 96),Z1770,(R u114 Z2583 114),Z3760⟩⟩,⟨⟨⟨Z163,Z3947,Z163,Z163⟩,(R u21 Z1082 21),(R u101 Z1987 101),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z463,Z4082,Z463,Z463⟩,Z1317,(R (R Z2196 u11 11) u59 59),Z3321⟩,⟨Z650,(R u27 Z1566 27),Z2385,Z3577⟩,⟨(R Z906 u50 50),Z1808,Z2641,Z3825⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3877,(R u1 Z38 1),(R u1 Z38 1)⟩,Z959,(R Z1868 u108 108),(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨Z191,Z3995,Z191,Z191⟩,(R u21 Z1144 21),Z2044,(R (R Z3100 u122 122) u128 128)⟩,⟨⟨Z495,Z4109,Z495,Z495⟩,(R u96 Z1439 96),Z2325,Z3410⟩,⟨Z720,(R (R u96 Z1655 96) u128 128),Z2420,Z3663⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3906,(R u65 Z70 65),(R u65 Z70 65)⟩,(R (R Z1015 u28 28) u52 52),(R u37 Z1907 37),(R u56 Z2811 56)⟩,⟨⟨(R u15 Z308 15),Z4017,(R u15 Z308 15),(R u15 Z308 15)⟩,(R u56 Z1192 56),(R u57 Z2080 57),Z3155⟩,⟨⟨(R (R Z559 u79 79) u91 91),(R Z4130 u60 60),(R (R Z559 u79 79) u91 91),(R (R Z559 u79 79) u91 91)⟩,Z1496,Z2348,Z3488⟩,⟨(R u15 Z784 15),(R Z1737 u50 50),Z2465,Z3718⟩⟩,⟨⟨⟨Z139,Z3930,Z139,Z139⟩,(R u85 Z1064 85),Z1957,(R u56 Z2875 56)⟩,⟨⟨(R Z429 u11 11),Z4039,(R Z429 u11 11),(R Z429 u11 11)⟩,(R u57 (R u27 Z1251 27) 57),Z2150,(R (R Z3233 u59 59) u64 64)⟩,⟨⟨Z612,Z4158,Z612,Z612⟩,(R u96 Z1537 96),Z2372,Z3525⟩,⟨(R u21 (R u1 Z836 1) 21),Z1774,(R (R u114 Z2591 114) u122 122),Z3764⟩⟩,⟨⟨⟨Z175,Z3951,Z175,Z175⟩,(R u85 Z1104 85),(R u101 Z1997 101),(R u121 Z2938 121)⟩,⟨⟨Z470,Z4086,Z470,Z470⟩,(R Z1337 u122 122),(R Z2220 u108 108),Z3327⟩,⟨(R (R Z668 u69 69) u79 79),(R u27 (R u15 Z1572 15) 27),(R u15 Z2389 15),Z3598⟩,⟨Z923,Z1813,Z2645,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3835,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u114 Z928 114),Z1822,Z2681⟩,⟨⟨Z180,(R Z3958 u60 60),Z180,Z180⟩,(R u85 Z1109 85),Z2016,(R u121 Z2943 121)⟩,⟨⟨Z475,(R Z4097 u60 60),Z475,Z475⟩,(R (R (R u27 (R Z1364 u11 11) 27) u28 28) u59 59),(R u37 Z2281 37),Z3335⟩,⟨Z687,(R u96 Z1633 96),(R u15 Z2395 15),Z3632⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3882,(R u1 Z44 1),(R u1 Z44 1)⟩,(R Z983 u91 91),(R u101 Z1889 101),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨(R Z271 u5 5),Z4000,(R Z271 u5 5),(R Z271 u5 5)⟩,(R u85 Z1159 85),Z2055,(R u57 Z3106 57)⟩,⟨⟨Z500,Z4115,Z500,Z500⟩,(R u21 Z1452 21),Z2335,Z3434⟩,⟨(R u15 Z740 15),(R u37 (R u1 Z1672 1) 37),Z2435,Z3675⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z3915 u60 60),(R u1 Z104 1),(R u1 Z104 1)⟩,Z1037,Z1931,Z2823⟩,⟨⟨(R (R Z352 u69 69) u79 79),Z4024,(R (R Z352 u69 69) u79 79),(R (R Z352 u69 69) u79 79)⟩,(R u96 Z1213 96),(R u121 Z2106 121),(R (R Z3180 u58 58) u64 64)⟩,⟨⟨Z576,Z4136,Z576,Z576⟩,Z1517,Z2358,Z3508⟩,⟨Z795,(R u114 Z1754 114),(R (R Z2486 u108 108) u128 128),Z3735⟩⟩,⟨⟨⟨Z155,(R Z3937 u60 60),Z155,Z155⟩,(R u85 Z1073 85),(R u37 Z1969 37),(R (R u56 (R Z2885 u52 52) 56) u64 64)⟩,⟨⟨(R u65 Z446 65),Z4045,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1305,(R Z2168 u122 122),(R Z3259 u128 128)⟩,⟨⟨(R Z617 u108 108),(R Z4166 u60 60),(R Z617 u108 108),(R Z617 u108 108)⟩,(R u96 Z1542 96),Z2377,Z3566⟩,⟨(R u85 (R u65 Z868 65) 85),Z1788,Z2613,Z3787⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3868,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u27 Z941 27),Z1847,(R u114 Z2688 114)⟩,⟨⟨Z184,Z3982,Z184,Z184⟩,Z1129,(R u56 Z2023 56),(R u121 Z3027 121)⟩,⟨⟨Z480,Z4101,Z480,Z480⟩,(R u96 Z1431 96),Z2299,Z3351⟩,⟨Z697,(R u96 Z1638 96),(R u15 Z2401 15),Z3652⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3886,(R u65 Z63 65),(R u65 Z63 65)⟩,Z992,(R u101 Z1894 101),(R Z2778 u50 50)⟩,⟨⟨Z288,Z4008,Z288,Z288⟩,(R u85 Z1169 85),(R Z2062 u120 120),(R u57 Z3118 57)⟩,⟨⟨Z504,(R Z4121 u60 60),Z504,Z504⟩,(R u85 Z1478 85),Z2341,Z3445⟩,⟨(R u15 Z748 15),(R u101 (R u65 Z1698 65) 101),(R (R Z2456 u44 44) u64 64),Z3707⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3920,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1041,(R u101 Z1935 101),Z2850⟩,⟨⟨Z400,Z4029,Z400,Z400⟩,(R u96 Z1225 96),Z2122,(R (R Z3205 u122 122) u128 128)⟩,⟨⟨(R (R (R Z589 u11 11) u28 28) u44 44),Z4148,(R (R (R Z589 u11 11) u28 28) u44 44),(R (R (R Z589 u11 11) u28 28) u44 44)⟩,(R Z1521 u32 32),Z2365,Z3514⟩,⟨(R u96 Z817 96),(R u114 Z1758 114),(R u121 (R u114 Z2516 114) 121),Z3756⟩⟩,⟨⟨⟨Z159,Z3942,Z159,Z159⟩,(R u21 Z1078 21),Z1983,(R u57 Z2926 57)⟩,⟨⟨Z459,Z4079,Z459,Z459⟩,(R Z1313 u58 58),(R (R (R Z2193 u11 11) u44 44) u59 59),Z3263⟩,⟨(R u15 Z622 15),Z1551,Z2381,Z3572⟩,⟨Z894,Z1799,(R (R Z2619 u52 52) u59 59),Z3816⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3874,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z946,(R Z1865 u108 108),Z2700⟩,⟨⟨Z188,Z3992,Z188,Z188⟩,(R u21 Z1140 21),(R u56 Z2030 56),(R u121 Z3039 121)⟩,⟨⟨Z489,Z4105,Z489,Z489⟩,Z1436,(R u101 Z2317 101),Z3401⟩,⟨Z715,(R u96 Z1646 96),Z2413,Z3658⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3900,(R u65 Z67 65),(R u65 Z67 65)⟩,(R Z1012 u52 52),(R u101 Z1901 101),Z2799⟩,⟨⟨(R Z297 u69 69),Z4014,(R Z297 u69 69),(R Z297 u69 69)⟩,Z1182,(R u57 Z2070 57),(R u121 Z3138 121)⟩,⟨⟨Z510,Z4126,Z510,Z510⟩,(R u85 Z1488 85),Z2345,Z3458⟩,⟨(R u15 Z779 15),Z1723,(R (R Z2460 u44 44) u64 64),Z3713⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3927,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1060 85),(R u101 Z1939 101),(R Z2855 u120 120)⟩,⟨⟨Z404,Z4036,Z404,Z404⟩,(R u57 Z1242 57),(R (R Z2141 u44 44) u58 58),(R (R Z3210 u122 122) u128 128)⟩,⟨⟨Z596,Z4153,Z596,Z596⟩,(R u96 Z1530 96),Z2369,Z3521⟩,⟨Z821,Z1771,(R u114 Z2586 114),Z3761⟩⟩,⟨⟨⟨Z172,Z3948,Z172,Z172⟩,(R u21 Z1083 21),(R u101 Z1988 101),(R u121 Z2935 121)⟩,⟨⟨Z465,Z4083,Z465,Z465⟩,Z1322,(R Z2217 u108 108),Z3322⟩,⟨Z651,(R u15 Z1569 15),(R u15 Z2386 15),Z3578⟩,⟨(R Z908 u50 50),Z1809,Z2642,Z3826⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3878,(R u1 Z39 1),(R u1 Z39 1)⟩,Z968,(R Z1869 u108 108),(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨Z258,Z3996,Z258,Z258⟩,Z1154,Z2046,(R (R (R Z3101 u108 108) u122 122) u128 128)⟩,⟨⟨Z496,(R Z4111 u60 60),Z496,Z496⟩,Z1440,Z2329,Z3412⟩,⟨Z721,(R (R u96 Z1656 96) u128 128),Z2425,Z3665⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3907,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1020,(R u37 Z1908 37),(R u56 Z2812 56)⟩,⟨⟨(R u15 Z309 15),Z4020,(R u15 Z309 15),(R u15 Z309 15)⟩,Z1194,(R u121 Z2093 121),Z3158⟩,⟨⟨(R (R Z561 u79 79) u91 91),Z4131,(R (R Z561 u79 79) u91 91),(R (R Z561 u79 79) u91 91)⟩,Z1500,Z2349,Z3491⟩,⟨(R u15 Z786 15),Z1749,(R (R Z2482 u108 108) u128 128),Z3719⟩⟩,⟨⟨⟨Z141,Z3931,Z141,Z141⟩,(R u85 Z1065 85),Z1958,(R (R u56 (R Z2880 u52 52) 56) u64 64)⟩,⟨⟨(R u65 Z434 65),Z4040,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u121 Z1268 121),Z2161,(R (R Z3234 u59 59) u64 64)⟩,⟨⟨(R Z613 u108 108),Z4159,(R Z613 u108 108),(R Z613 u108 108)⟩,(R u96 Z1538 96),Z2373,Z3539⟩,⟨(R u21 (R u1 Z842 1) 21),Z1775,(R (R u114 Z2592 114) u122 122),Z3769⟩⟩,⟨⟨⟨Z176,Z3952,Z176,Z176⟩,(R u85 Z1105 85),(R u101 Z1998 101),(R u121 Z2939 121)⟩,⟨⟨Z471,Z4089,Z471,Z471⟩,(R Z1338 u122 122),(R Z2221 u108 108),Z3328⟩,⟨(R (R Z670 u69 69) u79 79),(R u15 Z1573 15),Z2390,Z3602⟩,⟨(R u114 Z924 114),Z1814,Z2646,Z3830⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
