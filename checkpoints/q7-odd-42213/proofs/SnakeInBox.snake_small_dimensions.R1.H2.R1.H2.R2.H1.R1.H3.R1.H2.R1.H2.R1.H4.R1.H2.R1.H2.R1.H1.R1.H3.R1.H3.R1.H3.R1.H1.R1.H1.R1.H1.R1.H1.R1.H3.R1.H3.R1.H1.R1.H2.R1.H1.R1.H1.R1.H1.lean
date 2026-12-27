import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s2711032 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3506559) (lf 57349) (lf 57349)) (lf 1324083581831888902) (lf 1035941177349128326) (lf 7449976937)) (node (node (lf 92919001391241) (lf 548899) (lf 92919001391241) (lf 92919001391241)) (lf 11879702695) (lf 1712209) (lf 141304224522429)) (node (node (lf 1237015) (lf 138550679928886) (lf 1237015) (lf 1237015)) (lf 1107989974220161174) (lf 119311441764505) (lf 3178789)) (node (node (lf 8117414157133615939724) (lf 1925350) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 69823216672815) (lf 193520556818512) (lf 3539285))) (node (node (node (lf 873787397950718084) (lf 15771762704) (lf 873787397950718084) (lf 873787397950718084)) (lf 792726454291169416) (lf 1794253) (lf 811059)) (node (node (lf 11745239183) (lf 1335403) (lf 11745239183) (lf 11745239183)) (lf 106114751783057) (lf 5839167571) (lf 17249009856)) (node (node (lf 14429659287) (lf 14362001475) (lf 14429659287) (lf 14429659287)) (lf 12550824091) (lf 14698569883) (lf 3391797)) (node (lf 14966841495) (lf 175926223028272) (lf 125909249589412) (lf 3408225))) (node (node (node (lf 882795696314450053) (lf 125354526933016) (lf 882795696314450053) (lf 882795696314450053)) (lf 1532079) (lf 7315628109) (lf 16712130743)) (node (node (lf 7674638256168252850316) (lf 15302197348) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 12550856883) (lf 51132995510293) (lf 3547567)) (node (node (lf 1261021641035644936) (lf 1597566) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 33538661785629) (lf 68725718556749) (lf 3375425)) (node (lf 864779649611399312) (lf 581699) (lf 876643) (lf 3309933))) (node (node (node (lf 13355901063) (lf 10469769244) (lf 13355901063) (lf 13355901063)) (lf 11611185293) (lf 6375989319) (lf 16980598971)) (node (node (lf 29139004465171) (lf 12080472116) (lf 29139004465171) (lf 29139004465171)) (lf 12148162724) (lf 1540282755446358038) (lf 3326231)) (node (node (lf 120407060603027) (lf 138552827412566) (lf 120407060603027) (lf 120407060603027)) (lf 106115557073053) (lf 53332690034775) (lf 3457353)) (node (lf 10773348923200854310916) (lf 125908377247941) (lf 139104127590605) (lf 3252619)))) (node (node (node (node (lf 548871) (lf 9663963152) (lf 548871) (lf 548871)) (lf 100616656707719) (lf 7046995977) (lf 7449944113)) (node (node (lf 15944059559941) (lf 14227767331) (lf 15944059559941) (lf 15944059559941)) (lf 11745419407) (lf 53331750412305) (lf 1153060609606779068)) (node (node (lf 47830433718279) (lf 116561118134336) (lf 47830433718279) (lf 47830433718279)) (lf 1531963) (lf 119311374647448) (lf 3227943)) (node (node (lf 10805797007) (lf 2031723) (lf 10805797007) (lf 10805797007)) (lf 12953575611) (lf 15504023779) (lf 3473751))) (node (node (node (lf 2483101701) (lf 85772107743256) (lf 2483101701) (lf 2483101701)) (lf 96768366002312) (lf 1925327) (lf 2023651)) (node (node (lf 13892968591) (lf 16912449571) (lf 13892968591) (lf 13892968591)) (lf 106114751733905) (lf 5839151123) (lf 3219847)) (node (node (lf 12282159251) (lf 15301640259) (lf 12282159251) (lf 12282159251)) (lf 35738222026805) (lf 53332555817045) (lf 3522869)) (node (lf 999903581619568782) (lf 106115557105825) (lf 131407143526567) (lf 3514795))) (node (node (node (lf 4764803079) (lf 16644243480) (lf 4764803079) (lf 4764803079)) (lf 1417261) (lf 14027432077) (lf 140754200477912)) (node (node (lf 1543675923) (lf 2031784) (lf 1543675923) (lf 1543675923)) (lf 1482805) (lf 12544200348022960848916) (lf 3326217)) (node (node (lf 119307280507017) (lf 15436775508) (lf 119307280507017) (lf 119307280507017)) (lf 95507501207548606221221916) (lf 105180088500219139439820828) (lf 3506497)) (node (lf 417827) (lf 1630403) (lf 1925347) (lf 3375473))) (node (node (node (lf 1140924423) (lf 15771861020) (lf 1140924423) (lf 1140924423)) (lf 15906218125) (lf 7449731087) (lf 68727732019261)) (node (node (lf 29139004497941) (lf 12080627764) (lf 29139004497941) (lf 29139004497941)) (lf 34638307680279) (lf 119311441748119) (lf 3473689)) (node (node (lf 33537051025429) (lf 876640) (lf 33537051025429) (lf 33537051025429)) (lf 139100905971885) (lf 69825498701903) (lf 3195211)) (node (lf 99517145063557) (lf 954875284410613892) (lf 1135037413930598604) (lf 3375485)))) (node (node (node (node (lf 1204357) (lf 100065222246416) (lf 1204357) (lf 1204357)) (lf 127005338427527) (lf 1477237857080344584) (lf 1657385143260479536)) (node (node (lf 112710479126669) (lf 786467) (lf 112710479126669) (lf 112710479126669)) (lf 16040452239) (lf 794705) (lf 1720444884832075870)) (node (node (lf 10256632912558071889926) (lf 15436611648) (lf 10256632912558071889926) (lf 10256632912558071889926)) (lf 8254873627) (lf 6241869851) (lf 3195179)) (node (node (lf 10403111055) (lf 1032299) (lf 10403111055) (lf 10403111055)) (lf 12819325111) (lf 59930162274341) (lf 3440987))) (node (node (node (lf 4630814725) (lf 98966247473176) (lf 4630814725) (lf 4630814725)) (lf 483373) (lf 1679437) (lf 2056403)) (node (node (lf 97316511015053) (lf 12080971828) (lf 97316511015053) (lf 97316511015053)) (lf 3691421747) (lf 14698602707) (lf 3293443)) (node (node (lf 14429642887) (lf 876611) (lf 14429642887) (lf 14429642887)) (lf 68723570860085) (lf 51133398294557) (lf 3473719)) (node (lf 10805813393) (lf 869299194305052832) (lf 1108016365720846502) (lf 3342691))) (node (node (node (lf 4765048839) (lf 10940022812) (lf 4765048839) (lf 4765048839)) (lf 4094009381) (lf 15906611405) (lf 17181909208)) (node (node (lf 12013723795) (lf 105565196386356) (lf 12013723795) (lf 12013723795)) (lf 11363464594523139899412) (lf 990910679573217476) (lf 3457297)) (node (node (lf 118757524684936) (lf 138552693194836) (lf 118757524684936) (lf 118757524684936)) (lf 106115557187741) (lf 121510733455517) (lf 3162439)) (node (lf 1466531) (lf 5704884293) (lf 7315693645) (lf 3482023))) (node (node (node (lf 1677860873) (lf 1376291) (lf 1677860873) (lf 1677860873)) (lf 4228259887) (lf 16040730831) (lf 1711436586065559612)) (node (node (lf 46732801155093) (lf 116560447045686) (lf 46732801155093) (lf 46732801155093)) (lf 1396149973036613654) (lf 122609976533143) (lf 3244315)) (node (node (lf 10478164998020038606868) (lf 1032288) (lf 10478164998020038606868) (lf 10478164998020038606868)) (lf 9298023808194401632412) (lf 14967070935) (lf 3342667)) (node (lf 125906229502117) (lf 5839118407) (lf 8523735119) (lf 3473789)))) (node (node (node (node (lf 1335431) (lf 117657408552976) (lf 1335431) (lf 1335431)) (lf 8486322024707295297670) (lf 745551) (lf 1007715)) (node (node (lf 112711552966797) (lf 1884195) (lf 112711552966797) (lf 112711552966797)) (lf 4362477613) (lf 14027440332) (lf 14093884496544365527102)) (node (node (lf 100615582834835) (lf 138551351017536) (lf 100615582834835) (lf 100615582834835)) (lf 16845873339) (lf 14967087323) (lf 3326251)) (node (node (lf 14966546575) (lf 16912466044) (lf 14966546575) (lf 14966546575)) (lf 1441187619047702576) (lf 13134568226422339960868) (lf 3342685))) (node (node (node (lf 13221568645) (lf 13087473688) (lf 13221568645) (lf 13221568645)) (lf 10994736881380318609442) (lf 5436448781) (lf 1728691)) (node (node (lf 114908697043081) (lf 1597608) (lf 114908697043081) (lf 114908697043081)) (lf 3691405331) (lf 1744981) (lf 3416479)) (node (node (lf 1253401) (lf 2031811) (lf 1253401) (lf 1253401)) (lf 68723839311925) (lf 53332555767837) (lf 3277117)) (node (lf 12953329809) (lf 1153027620231053472) (lf 9076870067985174806694) (lf 3457381))) (node (node (node (lf 13355786375) (lf 105563585773596) (lf 13355786375) (lf 13355786375)) (lf 11879686309) (lf 1695823) (lf 8389615675)) (node (node (lf 945853788618670227) (lf 117659824472116) (lf 945853788618670227) (lf 945853788618670227)) (lf 11363464594523139899412) (lf 120960776315076) (lf 3162391)) (node (node (lf 1270064576834265106) (lf 15436791894) (lf 1270064576834265106) (lf 1270064576834265106)) (lf 139100906021021) (lf 139103053717661) (lf 3342663)) (node (lf 55528894341157) (lf 6778560517) (lf 7315497005) (lf 3391859))) (node (node (node (lf 92919001325703) (lf 12214255651) (lf 92919001325703) (lf 92919001325703)) (lf 7449468967) (lf 13893165199) (lf 141304224768189)) (node (node (lf 46732801122309) (lf 15436529718) (lf 46732801122309) (lf 46732801122309)) (lf 100617327796375) (lf 9076770979996205891734) (lf 3391773)) (node (node (lf 121508719730829) (lf 16644866148) (lf 121508719730829) (lf 121508719730829)) (lf 35738356211759) (lf 1585320401457348688) (lf 3391829)) (node (lf 8412526040113757855906) (lf 118211393151111) (lf 131407143362735) (lf 3383707))))) (node (node (node (node (node (lf 155653) (lf 3539327) (lf 155653) (lf 155653)) (lf 100617059377319) (lf 7047012421) (lf 7449976913)) (node (node (lf 684626317392527492) (lf 1597475) (lf 684626317392527492) (lf 684626317392527492)) (lf 12819243183) (lf 6510223439) (lf 139104127525053)) (node (node (lf 30238247673875) (lf 12214845494) (lf 30238247673875) (lf 30238247673875)) (lf 1107986125593821334) (lf 136903762043033) (lf 3227941)) (node (node (lf 990895282651873420) (lf 2031846) (lf 990895282651873420) (lf 990895282651873420)) (lf 11732417495893935570990) (lf 193520556802128) (lf 3359063))) (node (node (node (lf 1089541) (lf 16644177936) (lf 1089541) (lf 1089541)) (lf 96768366002340) (lf 1925325) (lf 679987)) (node (node (lf 13892722831) (lf 1925283) (lf 13892722831) (lf 13892722831)) (lf 106114751766697) (lf 6107603027) (lf 3162371)) (node (node (lf 100615582834823) (lf 14362894422) (lf 100615582834823) (lf 100615582834823)) (lf 16845856923) (lf 16846119067) (lf 3424565)) (node (lf 855771900466610318) (lf 175926223011888) (lf 1062975421309026468) (lf 3440993))) (node (node (node (lf 1105927) (lf 15436283928) (lf 1105927) (lf 1105927)) (lf 1925295) (lf 14027432133) (lf 16577781975)) (node (node (lf 7674638256168252850312) (lf 1884328) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 12282388627) (lf 1531274456545771588) (lf 3383707)) (node (node (lf 153933305790472) (lf 117661971955796) (lf 153933305790472) (lf 153933305790472)) (lf 68723570810925) (lf 51132995575837) (lf 3408193)) (node (lf 1335331) (lf 680003) (lf 1007723) (lf 3342701))) (node (node (node (lf 13356032135) (lf 125354795368476) (lf 13356032135) (lf 13356032135)) (lf 15906218149) (lf 7449731143) (lf 16846119099)) (node (node (lf 46731190509587) (lf 15772057652) (lf 46731190509587) (lf 46731190509587)) (lf 103366241173668) (lf 1540278906820018198) (lf 3375385)) (node (node (lf 12550627475) (lf 14362329174) (lf 12550627475) (lf 12550627475)) (lf 139101174472877) (lf 69825498701915) (lf 3490121)) (node (lf 99517413531813) (lf 117111747289221) (lf 139104127590573) (lf 3449251)))) (node (node (node (node (lf 286739) (lf 10939924496) (lf 286739) (lf 286739)) (lf 127005875314855) (lf 7047094281) (lf 7449747505)) (node (node (lf 9887797121270329483268) (lf 14228414548) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 16040452263) (lf 6510223437) (lf 1139548160517701820)) (node (node (lf 47832447000599) (lf 117660629778496) (lf 47832447000599) (lf 47832447000599)) (lf 4228358203) (lf 136354006220952) (lf 3309863)) (node (node (lf 12819112091) (lf 2031851) (lf 12819112091) (lf 12819112091)) (lf 106115691372719) (lf 8634112179769926238370) (lf 3490135))) (node (node (node (lf 4630585349) (lf 10200834072) (lf 4630585349) (lf 4630585349)) (lf 96768365985928) (lf 1794243) (lf 2023635)) (node (node (lf 927837190414786694) (lf 16912769148) (lf 927837190414786694) (lf 927837190414786694)) (lf 864788446912544936) (lf 14430150867) (lf 3227907)) (node (node (lf 14429642899) (lf 15302418532) (lf 14429642899) (lf 14429642899)) (lf 35738222026781) (lf 68725987057755) (lf 3359031)) (node (lf 999903581619536014) (lf 141300197728433) (lf 127008828350631) (lf 3539297))) (node (node (node (lf 1543626759) (lf 138548666662936) (lf 1543626759) (lf 1543626759)) (lf 3288703013) (lf 14832738501) (lf 17181909238)) (node (node (lf 1812127763) (lf 16912810108) (lf 1812127763) (lf 1812127763)) (lf 33538661834789) (lf 1531274456545656852) (lf 3178765)) (node (node (lf 87971199107208) (lf 14227955796) (lf 87971199107208) (lf 87971199107208)) (lf 95509714830349899919622172) (lf 105181121531399715726917660) (lf 3522881)) (node (lf 811043) (lf 1728707) (lf 2056427) (lf 3408241))) (node (node (node (lf 1677795335) (lf 16644276252) (lf 1677795335) (lf 1677795335)) (lf 8707709976289488437388) (lf 100949364644900102929432590) (lf 68726792364093)) (node (node (lf 46731190542357) (lf 105565330604086) (lf 46731190542357) (lf 46731190542357)) (lf 1396149973036711974) (lf 122610110881991) (lf 3490073)) (node (node (lf 51131384569877) (lf 1925216) (lf 51131384569877) (lf 51131384569877)) (lf 139100905971869) (lf 69825364451415) (lf 3244363)) (node (lf 125906229469349) (lf 1026932878448541828) (lf 1067481769849749676) (lf 3391869)))) (node (node (node (node (lf 1335429) (lf 105562780467216) (lf 1335429) (lf 1335429)) (lf 127005875298439) (lf 1477237857751449608) (lf 1657385143260282928)) (node (node (lf 112711552868493) (lf 1335392) (lf 112711552868493) (lf 112711552868493)) (lf 8781505959783715618958) (lf 6510223377) (lf 1720444884832075838)) (node (node (lf 10256777027746147745798) (lf 12885778496) (lf 10256777027746147745798) (lf 10256777027746147745798)) (lf 12819341499) (lf 6376087579) (lf 3244331)) (node (node (lf 12819062935) (lf 1925246) (lf 12819062935) (lf 12819062935)) (lf 12819292335) (lf 13134568226422340206660) (lf 3490139))) (node (node (node (lf 78582687194285503361908741) (lf 100065759117336) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 385059) (lf 5436448837) (lf 2056371)) (node (node (lf 88520417992841) (lf 12215189558) (lf 88520417992841) (lf 88520417992841)) (lf 3959857203) (lf 14430134419) (lf 3326211)) (node (node (lf 14429905047) (lf 1925187) (lf 14429905047) (lf 14429905047)) (lf 68723570860061) (lf 68725718605853) (lf 3506487)) (node (lf 12953329821) (lf 1153027620231151792) (lf 1071983720075411622) (lf 3375461))) (node (node (node (lf 9597689991) (lf 11275567132) (lf 9597689991) (lf 9597689991)) (lf 3020201997) (lf 14832738445) (lf 2056315)) (node (node (lf 14161207443) (lf 12080144436) (lf 14161207443) (lf 14161207443)) (lf 1387141674136125476) (lf 120960776315090) (lf 3178773)) (node (node (lf 972865490711134344) (lf 14228111444) (lf 972865490711134344) (lf 972865490711134344)) (lf 139101174472891) (lf 139103053766813) (lf 3211591)) (node (lf 1859747) (lf 6778626117) (lf 7315693613) (lf 3506545))) (node (node (node (lf 9739988966106397196292) (lf 1376419) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 7449485359) (lf 14027448463) (lf 1711436585126035516)) (node (node (lf 29139004465157) (lf 117659958689846) (lf 29139004465157) (lf 29139004465157)) (lf 11437260579116744491030) (lf 9076798002144061571270) (lf 3277083)) (node (node (lf 10478164998020038557708) (lf 15436906596) (lf 10478164998020038557708) (lf 10478164998020038557708)) (lf 1564735) (lf 14967038159) (lf 3359055)) (node (lf 125905692565637) (lf 5839052807) (lf 8523735087) (lf 3506557)))) (node (node (node (node (lf 1597575) (lf 9664462864) (lf 1597575) (lf 1597575)) (lf 97318121824421) (lf 12175328519692063703106) (lf 1007699)) (node (node (lf 918828891648401540) (lf 1884323) (lf 918828891648401540) (lf 918828891648401540)) (lf 4362477585) (lf 14027440272) (lf 141304224751809)) (node (node (lf 118207768879251) (lf 12885934144) (lf 118207768879251) (lf 118207768879251)) (lf 12819325107) (lf 14967070931) (lf 3457327)) (node (lf 14966841499) (lf 1441187619047702576) (lf 130307497435301) (lf 3211615))) (node (node (node (lf 11074117765) (lf 116558433779736) (lf 11074117765) (lf 11074117765)) (lf 1433773) (lf 6241755205) (lf 1126035161941164210)) (node (node (lf 6493974569610265067656) (lf 14228455508) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 12282405043) (lf 51132995625029) (lf 3449251)) (node (node (lf 13745439023113) (lf 16912449603) (lf 13745439023113) (lf 13745439023113)) (lf 35738221912093) (lf 68725987057741) (lf 3211583)) (node (lf 88521223381137) (lf 1153027620096835744) (lf 860261) (lf 3506533))) (node (node (node (lf 11208351879) (lf 13087506460) (lf 11208351879) (lf 11208351879)) (lf 12685025453) (lf 5436465223) (lf 8523833435)) (node (node (lf 15944596496403) (lf 12080382004) (lf 15944596496403) (lf 15944596496403)) (lf 1387141674136010772) (lf 1761367) (lf 3211543)) (node (node (lf 10537361555) (lf 14362173526) (lf 10537361555) (lf 10537361555)) (lf 106115557138605) (lf 139103053652125) (lf 3375433)) (node (lf 55528357404677) (lf 55531042086981) (lf 68726792429645) (lf 3424627))) (node (node (node (lf 84122371432581) (lf 12215148598) (lf 84122371432581) (lf 84122371432581)) (lf 4228243471) (lf 16040845519) (lf 139105067180221)) (node (node (lf 83417800140907063963435012) (lf 12214689846) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 105015642742935) (lf 9076798002144061472918) (lf 3440925)) (node (node (lf 846764701413228684) (lf 138553766936676) (lf 846764701413228684) (lf 846764701413228684)) (lf 69823350956087) (lf 1585320401457348688) (lf 3424597)) (node (lf 8412490009117514285188) (lf 127007486173319) (lf 131407344877774) (lf 3408255))))) (node (node (node (node (node (lf 155655) (lf 83572547584016) (lf 155655) (lf 155655)) (lf 96218610196615) (lf 4765294601) (lf 7449976881)) (node (node (lf 756688309476966532) (lf 1335363) (lf 756688309476966532) (lf 756688309476966532)) (lf 16040468655) (lf 663631) (lf 1153060609606910172)) (node (node (lf 47830433718291) (lf 12885450816) (lf 47830433718291) (lf 47830433718291)) (lf 1107989974220062870) (lf 136903762026649) (lf 3309861)) (node (node (lf 990895282853224588) (lf 16913318012) (lf 990895282853224588) (lf 990895282853224588)) (lf 11732696719620923932718) (lf 1859683) (lf 3408215))) (node (node (node (lf 872488965) (lf 138548129792016) (lf 872488965) (lf 872488965)) (lf 792726454291169416) (lf 1695939) (lf 1666398938913718322)) (node (node (lf 11745222791) (lf 2031651) (lf 11745222791) (lf 11745222791)) (lf 97318390276241) (lf 5704933395) (lf 3187075)) (node (node (lf 118207768879239) (lf 786499) (lf 118207768879239) (lf 118207768879239)) (lf 9224227824150620029082) (lf 9224371956933029675162) (lf 3473717)) (node (lf 999887088542466190) (lf 141300197744829) (lf 129757741613220) (lf 3473761))) (node (node (node (lf 1543577607) (lf 10201423896) (lf 1543577607) (lf 1543577607)) (lf 1925307) (lf 14832771277) (lf 16577781943)) (node (node (lf 7674638256168252833928) (lf 1376363) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12550824083) (lf 1531274456545771540) (lf 3178761)) (node (node (lf 153933305774088) (lf 14227865684) (lf 153933305774088) (lf 153933305774088)) (lf 68723570810909) (lf 68725718556701) (lf 3440961)) (node (lf 303139) (lf 811075) (lf 1941739) (lf 3285391))) (node (node (node (lf 7305658333200028598407) (lf 15436316700) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 12684992653) (lf 5302181903) (lf 1135045110511911098)) (node (node (lf 46732801122323) (lf 16644472884) (lf 46732801122323) (lf 46732801122323)) (lf 12617949348) (lf 1540282755446259734) (lf 3408153)) (node (node (lf 981886983818403986) (lf 15301640288) (lf 981886983818403986) (lf 981886983818403986)) (lf 139101174472861) (lf 53332690001999) (lf 3539273)) (node (lf 95119098552453) (lf 125907840311429) (lf 130307497500845) (lf 3187075)))) (node (node (node (node (lf 9518817198302440767492) (lf 11275468816) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 127004935774343) (lf 1477237857751449668) (lf 7315726385)) (node (node (lf 86321394720901) (lf 14362001443) (lf 86321394720901) (lf 86321394720901)) (lf 12819226767) (lf 663629) (lf 1153060608667254972)) (node (node (lf 47832446984211) (lf 12885688384) (lf 47832446984211) (lf 47832446984211)) (lf 4094124083) (lf 136354006204568) (lf 3326247)) (node (node (lf 12819112087) (lf 16912449643) (lf 12819112087) (lf 12819112087)) (lf 12953575607) (lf 1876069) (lf 3539287))) (node (node (node (lf 2483200005) (lf 10939990040) (lf 2483200005) (lf 2483200005)) (lf 385069) (lf 1925339) (lf 2023603)) (node (node (lf 44531361882121) (lf 1032227) (lf 44531361882121) (lf 44531361882121)) (lf 864788446912544912) (lf 14698586323) (lf 3252619)) (node (node (lf 118209782145171) (lf 1884227) (lf 118209782145171) (lf 118209782145171)) (lf 68723839311931) (lf 53332555816989) (lf 3408183)) (node (lf 999903581216882830) (lf 141300197728417) (lf 131407143297191) (lf 3228003))) (node (node (node (lf 2617434119) (lf 10201579544) (lf 2617434119) (lf 2617434119)) (lf 4094042157) (lf 15906480325) (lf 140754200477912)) (node (node (lf 5570224147) (lf 1376382) (lf 5570224147) (lf 5570224147)) (lf 33538661834773) (lf 119311307530437) (lf 3244301)) (node (node (lf 972865490711134344) (lf 15772319828) (lf 972865490711134344) (lf 972865490711134344)) (lf 95509714816837451367415836) (lf 105181121517887267174711324) (lf 3547567)) (node (lf 1351843) (lf 1859779) (lf 1941613) (lf 3441009))) (node (node (node (lf 1140924421) (lf 138548935098396) (lf 1140924421) (lf 1140924421)) (lf 1433647) (lf 14027448519) (lf 1711436586065690716)) (node (node (lf 29138736029701) (lf 12214362166) (lf 29138736029701) (lf 29138736029701)) (lf 1396149973036711958) (lf 119311441649815) (lf 3522841)) (node (node (lf 10478020865789331144716) (lf 2031712) (lf 10478020865789331144716) (lf 10478020865789331144716)) (lf 139100905906333) (lf 69825364418639) (lf 3260747)) (node (lf 125905424130181) (lf 1026937276495052932) (lf 1135037413930401964) (lf 3416479)))) (node (node (node (node (lf 1597573) (lf 13087408144) (lf 1597573) (lf 1597573)) (lf 6715398561535624495238) (lf 1477237857751433224) (lf 1657385142991847472)) (node (node (lf 95118293049477) (lf 15301640227) (lf 95118293049477) (lf 95118293049477)) (lf 1450033) (lf 663569) (lf 1720444884831944766)) (node (node (lf 10256777044238822162438) (lf 15772155968) (lf 10256777044238822162438) (lf 10256777044238822162438)) (lf 12685107379) (lf 8255135771) (lf 3260715)) (node (node (lf 14966546583) (lf 16913465468) (lf 14966546583) (lf 14966546583)) (lf 864796144299327662) (lf 13134568226422340206628) (lf 3178845))) (node (node (node (lf 9463472261) (lf 105563317338136) (lf 9463472261) (lf 9463472261)) (lf 483375) (lf 6241787981) (lf 1859795)) (node (node (lf 97317584773263) (lf 12886278208) (lf 97317584773263) (lf 97317584773263)) (lf 3557187603) (lf 14698569875) (lf 3350935)) (node (node (lf 118209782145159) (lf 1597547) (lf 118209782145159) (lf 118209782145159)) (lf 35738221977645) (lf 53332555767885) (lf 3522871)) (node (lf 10805780625) (lf 1153027620231151776) (lf 1108012517094375590) (lf 3391845))) (node (node (node (lf 10134560903) (lf 98966515908636) (lf 10134560903) (lf 10134560903)) (lf 7315234853) (lf 15906480269) (lf 8523849851)) (node (node (lf 12013756563) (lf 13087703092) (lf 12013756563) (lf 12013756563)) (lf 1387141674136125460) (lf 118761551708356) (lf 3227925)) (node (node (lf 118757994471560) (lf 14362083414) (lf 118757994471560) (lf 118757994471560)) (lf 103916399665309) (lf 139103053717709) (lf 3227975)) (node (lf 1351717) (lf 6778691653) (lf 8389501005) (lf 3539313))) (node (node (node (lf 84122371432583) (lf 12080021539) (lf 84122371432583) (lf 84122371432583)) (lf 4228243495) (lf 14966972615) (lf 141304224768237)) (node (node (lf 46731190509573) (lf 12214599734) (lf 46731190509573) (lf 46731190509573)) (lf 105015642841255) (lf 8191327264458147414166) (lf 3293467)) (node (node (lf 103914386186381) (lf 15301697636) (lf 103914386186381) (lf 103914386186381)) (lf 35738356244535) (lf 122610177982670) (lf 3457359)) (node (lf 125906229436549) (lf 12027664488512300269574) (lf 69826438094895) (lf 3539325)))) (node (node (node (node (lf 1335443) (lf 125353990062096) (lf 1335443) (lf 1335443)) (lf 92919941079177) (lf 1695949) (lf 1007667)) (node (node (lf 918828892453707908) (lf 876579) (lf 918828892453707908) (lf 918828892453707908)) (lf 106114751783081) (lf 14027423888) (lf 17249042680)) (node (node (lf 10268893319) (lf 14227767363) (lf 10268893319) (lf 10268893319)) (lf 12819325083) (lf 16846151899) (lf 3506479)) (node (lf 12819030159) (lf 175926223028284) (lf 129757741859012) (lf 3318163))) (node (node (node (lf 13221601413) (lf 117657945423896) (lf 13221601413) (lf 13221601413)) (lf 1532077) (lf 7315497029) (lf 16712130791)) (node (node (lf 7674566190327676371080) (lf 14362673238) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 12550840499) (lf 51132995624981) (lf 3482023)) (node (node (lf 1261021641035644936) (lf 16913031292) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 68723839311917) (lf 53332555702301) (lf 3277119)) (node (lf 106113677893785) (lf 1597507) (lf 893035) (lf 3539301))) (node (node (node (lf 13355835527) (lf 116558702215196) (lf 13355835527) (lf 13355835527)) (lf 15906250925) (lf 6376005711) (lf 8523833403)) (node (node (lf 29138736029715) (lf 125356405981236) (lf 29138736029715) (lf 29138736029715)) (lf 103366241173668) (lf 52232641372183) (lf 3227927)) (node (node (lf 12550643867) (lf 15772336214) (lf 12550643867) (lf 12550643867)) (lf 106115557138589) (lf 1135028616763637916) (lf 3408201)) (node (lf 55528894275589) (lf 55531042021381) (lf 68726792429613) (lf 3506547))) (node (node (node (lf 92918464454789) (lf 12885426211) (lf 92918464454789) (lf 92918464454789)) (lf 7449600047) (lf 16040714383) (lf 141304224653533)) (node (node (lf 83418980732527781374738436) (lf 15772074038) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 855784546461073558) (lf 9076798001593970114710) (lf 3490077)) (node (node (lf 990879889489084556) (lf 15301853284) (lf 990879889489084556) (lf 990879889489084556)) (lf 69823350956079) (lf 193520556818524) (lf 3473749)) (node (lf 8412526040113556504708) (lf 127008023044231) (lf 131407344877742) (lf 3441023))))) (node (node (node (node (node (lf 286727) (lf 85771570872336) (lf 286727) (lf 286727)) (lf 127005338443943) (lf 5436383241) (lf 7449944145)) (node (node (lf 1155085) (lf 1597603) (lf 1155085) (lf 1155085)) (lf 12819226791) (lf 6510223439) (lf 1153060609606910140)) (node (node (lf 30238247673863) (lf 13087801408) (lf 30238247673863) (lf 30238247673863)) (lf 9076653868811560468630) (lf 136354006221012) (lf 3211559)) (node (node (lf 10805797015) (lf 1884286) (lf 10805797015) (lf 10805797015)) (lf 106115691405495) (lf 13060772240729089523746) (lf 3424599))) (node (node (node (lf 1409359877) (lf 9664708624) (lf 1409359877) (lf 1409359877)) (lf 92919873962120) (lf 1794255) (lf 2056439)) (node (node (lf 13892706439) (lf 2031779) (lf 13892706439) (lf 13892706439)) (lf 106114751766673) (lf 6107619411) (lf 3195139)) (node (node (lf 118209782161559) (lf 1597536) (lf 118209782161559) (lf 118209782161559)) (lf 1548349) (lf 1810525) (lf 3506485)) (node (lf 999903581619568790) (lf 141300197744817) (lf 131407143526599) (lf 3490145))) (node (node (node (lf 2617319431) (lf 15771828248) (lf 2617319431) (lf 2617319431)) (lf 1053944579064430754) (lf 15906513101) (lf 16577650871)) (node (node (lf 1204243) (lf 1925288) (lf 1204243) (lf 1204243)) (lf 6863008549520194945170) (lf 1531270608053633044) (lf 3211529)) (node (node (lf 119307817394327) (lf 125358553464916) (lf 119307817394327) (lf 119307817394327)) (lf 68723570745373) (lf 68725718491165) (lf 3473729)) (node (lf 319523) (lf 1614019) (lf 1958123) (lf 3342703))) (node (node (node (lf 1122313) (lf 10469859356) (lf 1122313) (lf 1122313)) (lf 15906349229) (lf 7449862223) (lf 2072701)) (node (node (lf 15944596496389) (lf 138550545711156) (lf 15944596496389) (lf 15944596496389)) (lf 1499191) (lf 119311441748167) (lf 3424537)) (node (node (lf 1286173) (lf 1884256) (lf 1286173) (lf 1286173)) (lf 103915996946589) (lf 69825498701911) (lf 3162443)) (node (lf 125905692598437) (lf 125908377182341) (lf 139104127393965) (lf 3219847)))) (node (node (node (node (lf 1106053) (lf 98965710602256) (lf 1106053) (lf 1106053)) (lf 127005875364007) (lf 1477224662940811272) (lf 1657385143260479568)) (node (node (lf 95118293082253) (lf 14362632278) (lf 95118293082253) (lf 95118293082253)) (lf 16040583343) (lf 6510223437) (lf 69827243663455)) (node (node (lf 47832446984199) (lf 125357211287616) (lf 47832446984199) (lf 47832446984199)) (lf 4228341787) (lf 6376104027) (lf 3162411)) (node (node (lf 14966841505) (lf 16913358972) (lf 14966841505) (lf 14966841505)) (lf 12953575599) (lf 59930162520101) (lf 3359067))) (node (node (node (lf 4630683653) (lf 11275534360) (lf 4630683653) (lf 4630683653)) (lf 368675) (lf 1053962173398220994) (lf 2056419)) (node (node (lf 10035389090457605734408) (lf 1335422) (lf 10035389090457605734408) (lf 10035389090457605734408)) (lf 1466419) (lf 14295916691) (lf 3260675)) (node (node (lf 12282159239) (lf 1884355) (lf 12282159239) (lf 12282159239)) (lf 33539064504349) (lf 68725718605909) (lf 3424567)) (node (lf 10805813401) (lf 141300197630113) (lf 1108016365720846534) (lf 3309923))) (node (node (node (lf 4764917767) (lf 10469269532) (lf 4764917767) (lf 4764917767)) (lf 7315267629) (lf 13758931085) (lf 16712122584)) (node (node (lf 10403111059) (lf 100067638165556) (lf 10403111059) (lf 10403111059)) (lf 33538661720085) (lf 121510599237829) (lf 3293453)) (node (node (lf 118757994471574) (lf 16644735060) (lf 118757994471574) (lf 118757994471574)) (lf 106115557187765) (lf 139103053766869) (lf 3227973)) (node (lf 1368227) (lf 1613893) (lf 8389501029) (lf 3457393))) (node (node (node (lf 1677795333) (lf 10470015004) (lf 1677795333) (lf 1677795333)) (lf 3288719399) (lf 14966989007) (lf 1711436586065690684)) (node (node (lf 46730922074117) (lf 13087719478) (lf 46730922074117) (lf 46730922074117)) (lf 1396146124410372118) (lf 118211661586583) (lf 3195163)) (node (node (lf 10478164980977407000588) (lf 16912449632) (lf 10478164980977407000588) (lf 10478164980977407000588)) (lf 9298023808194401697964) (lf 12913288357932669026382) (lf 3293515)) (node (lf 99517413499013) (lf 1630279) (lf 1957999) (lf 3441021)))) (node (node (node (node (lf 1204359) (lf 116557896908816) (lf 1204359) (lf 1204359)) (lf 8486285992611741450374) (lf 745549) (lf 1657384043480219696)) (node (node (lf 112711552835717) (lf 15302156388) (lf 112711552835717) (lf 112711552835717)) (lf 4362477615) (lf 6510223377) (lf 1720444884026638398)) (node (node (lf 10268893331) (lf 16644571200) (lf 10268893331) (lf 10268893331)) (lf 12685107355) (lf 104576584825608357357961242) (lf 3309867)) (node (node (lf 12819062927) (lf 2031742) (lf 12819062927) (lf 12819062927)) (lf 1581121) (lf 13134550210374361710628) (lf 3277149))) (node (node (node (lf 11074084997) (lf 10201096216) (lf 11074084997) (lf 11074084997)) (lf 483363) (lf 7315529805) (lf 1859763)) (node (node (lf 97316510998665) (lf 1376323) (lf 97316510998665) (lf 97316510998665)) (lf 3959873587) (lf 8043744303020015894674) (lf 3391749)) (node (node (lf 7896026202252887867526) (lf 2031683) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 35738221977629) (lf 68725987057749) (lf 3178813)) (node (lf 12953329817) (lf 9445602264933595480224) (lf 1108016365720617126) (lf 3424613))) (node (node (node (lf 11208302727) (lf 100066027552796) (lf 11208302727) (lf 11208302727)) (lf 7315365933) (lf 8707854109071898083468) (lf 8389615707)) (node (node (lf 14161240211) (lf 116560312827956) (lf 14161240211) (lf 14161240211)) (lf 1387137825643986964) (lf 120960574963908) (lf 3277077)) (node (node (lf 1270046982634954770) (lf 125358687682646) (lf 1270046982634954770) (lf 1270046982634954770)) (lf 139100906021045) (lf 121510330736797) (lf 3293511)) (node (lf 29140078338053) (lf 5704818693) (lf 8389500973) (lf 3359091))) (node (node (node (lf 92918464454791) (lf 12080930868) (lf 92918464454791) (lf 92918464454791)) (lf 3154436111) (lf 16040714439) (lf 141304224768221)) (node (node (lf 46732801187861) (lf 125356540198966) (lf 46732801187861) (lf 46732801187861)) (lf 105015642841239) (lf 9076798002144061571222) (lf 3375389)) (node (node (lf 121506572230797) (lf 15772450916) (lf 121506572230797) (lf 121506572230797)) (lf 69823350956091) (lf 53332690051153) (lf 3375445)) (node (lf 6641602578041397330052) (lf 127008023109831) (lf 13503584176538449985582) (lf 3359103)))) (node (node (node (node (lf 1597587) (lf 15436218384) (lf 1597587) (lf 1597587)) (lf 97318121808009) (lf 1679555) (lf 811091)) (node (node (lf 9731956871) (lf 1925155) (lf 9731956871) (lf 9731956871)) (lf 97318524493969) (lf 1728595) (lf 17249042624)) (node (node (lf 12282175639) (lf 14228676692) (lf 12282175639) (lf 12282175639)) (lf 16845889723) (lf 14967070875) (lf 3375413)) (node (lf 14966513807) (lf 1441187619047702576) (lf 129757741858980) (lf 3375457))) (node (node (node (lf 13221798021) (lf 10201333784) (lf 13221798021) (lf 13221798021)) (lf 1433763) (lf 5167947789) (lf 16712130775)) (node (node (lf 7674638247921714299016) (lf 1376352) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 12148170899) (lf 46734814781461) (lf 3514795)) (node (node (lf 153933305790484) (lf 1032259) (lf 153933305790484) (lf 153933305790484)) (lf 68723839311901) (lf 68725987057693) (lf 3350935)) (node (lf 106113677893777) (lf 565315) (lf 909419) (lf 3178861))) (node (node (node (lf 11208417415) (lf 117658213859356) (lf 11208417415) (lf 11208417415)) (lf 12684992677) (lf 7449747535) (lf 16980599003)) (node (node (lf 46730922074131) (lf 15436513332) (lf 46730922074131) (lf 46730922074131)) (lf 12617949362) (lf 1540282755446358086) (lf 3277079)) (node (node (lf 14698127515) (lf 16644751446) (lf 14698127515) (lf 14698127515)) (lf 139101174472885) (lf 1826911) (lf 3424585)) (node (lf 10773132750418740527108) (lf 97926681115943859833552900) (lf 110016824868412175078228012) (lf 3539315))) (node (node (node (lf 92919001325701) (lf 12886237248) (lf 92919001325701) (lf 92919001325701)) (lf 91277957943850287122137102) (lf 8781650092566125265038) (lf 141304224653501)) (node (node (lf 83418980840616371454885892) (lf 16644489270) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 1107989974220161190) (lf 136903762043093) (lf 3522845)) (node (node (lf 990895282853224602) (lf 1884267) (lf 990895282853224602) (lf 990895282853224602)) (lf 69823216705591) (lf 1585320401457348688) (lf 3490133)) (node (lf 1368103) (lf 963883583311200390) (lf 131407344681134) (lf 3473791))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xcdc345855910d5 0x18b4182499b864e 0x1f8c3d142fd85fa 0xd9c17243058dce) (w 0xaec180499d83de 0x26860f482e4933f 0x13824d1c6550d29 0x9840bd49a58942)) (q (w 0x186c26149a784be 0x1fbc3be89a98cda 0x1edc3dc86bb0d7a 0x173c1ea85bb0b32) (w 0x26b630d86949357 0x1f2c4d7c7ed0f69 0x1b0c3c184e49363 0xb524d9c1430dc6))) (q (q (w 0xb7a4dac2b101e2 0x1fe43c149b786ba 0x1caa4ddc75b1373 0x26fe37189bd8ff2) (w 0x2706158813f05da 0x1fb43f549c381e2 0x19b44e3c7a1138b 0x14ec4e5c57d1393)) (q (w 0x1c040f049cd8bb6 0x273e00686a30d4a 0x16c24e8c2910155 0x1b8a4e9c62d0c6e) (w 0xbb24eac4e11372 0x1ccc4ebc6950c3a 0x1e2c35d86bf0ffa 0x188c27049d98f0e)))) (q (q (q (w 0x1a1431884d293b7 0x277e15882ec93bb 0x278616282c30729 0x10024f1c4a10989) (w 0x279627a84f70c86 0x1fa44f3c7f90fed 0x45c08e802093d3 0x13d431584fa93d7)) (q (w 0x13ee4e287ca89eb 0xcdc4f6c0e905a9 0xb040b249ef8c46 0x1a6c48649f18586) (w 0x1a124fac96f13e7 0xe3c12349f78c4e 0x6dc0a949f98712 0x1e0c3fc877682a7))) (q (q (w 0x1c8c3f186fa93f7 0xb46168817313fb 0x27fe36187d70c49 0x246a500c7ed0e85) (w 0x1e7a501c9990d36 0x281e3fb8a058ff2 0x1f8c3914a098b02 0x28363cf85809417)) (q (w 0x1e9c2c04a0f8d86 0x284e3a48a118d7e 0x280c4cb43998732 0x285e4de871e942b) (w 0x1de250cc61f0b2d 0x28763d08a1b8fda 0x160a502ca050f05 0x288635c8a1f8f42))))) (q (q (q (q (w 0x160a511c72b05d5 0x1de2512c6c30f3e 0x281426f4a279442 0x28ae3d487a69453) (w 0x28043904a2d8e92 0x14541888158945f 0x145632383008623 0x1dea518c6550d21)) (q (w 0x132437d8a338fc6 0x1c9c16b44c982e6 0x1a4251ac77f0d7e 0x28e626f8a378c36) (w 0x1e7c511c6c31445 0x28f63f687a09477 0xe8a51fc6550d25 0xdec34a4a419426))) (q (q (w 0x192522c6551487 0x1fe43a04a47841a 0x1bbe3f386ee9493 0x1b0c525c7410741) (w 0x1b6c0884a4d8fee 0x144c288857e949f 0x15fe4de87408a23 0x91a528c1af0345)) (q (w 0x18b416f4a5383c6 0x295e36d811294ab 0xbaa52cc2a3048d 0x69213bc27b04ee) (w 0xac416b427b835e 0x29763fc87c894b7 0x1bf252fc57f0741 0xcbc11c46fd8d7e)))) (q (q (q (w 0x1e743b74a618682 0x298e11c841b0e2e 0x1932532c2090605 0xafc16f4a678c82) (w 0x11942348a3894d3 0x11a60f182e488cb 0x1c6251cc3270d11 0x134a38cc2390d6a)) (q (w 0x26b426f4a6b8956 0xe3410482fc94db 0x29c6161830094df 0x1a22539c6210b2d) (w 0x19841234a7586d6 0x1b763f086dc94ef 0x10ba53cc55909a5 0xb7a53dc5510aae))) (q (q (w 0x1ad43704a7d8576 0x29fe12c82468dc3 0x82540c7ed0e41 0x1c9a49cc8a71272) (w 0x2a163bf8a838f52 0xac451aca35098d 0x1ee43e8877c950f 0x2a2e2cb84c71513)) (q (w 0xb0c546c15b01b1 0x82c32285b6951f 0x2a4e1b582de9523 0x1fda54ac20305f9) (w 0x293434b4a499492 0x2a5e51384ca949b 0xc0254cc7a90efd 0x73c1134a9b871a)))))) (q (q (q (q (q (w 0x196c34a4a9d839a 0x18ac31c8302953f 0x2a8e32f85249543 0x10ba552c1b70295) (w 0x188c2634aa78aa6 0x1c5e38b82389553 0x8a252eca5d0fed 0x5842924aab841a)) (q (w 0x78c1154aad896a 0x26b42704aaf8546 0x1b0c3c187f71563 0x2ad635c872c9567) (w 0x27aa55bc1bd02a9 0x27ae090888f1246 0xc0a55cc53f02e5 0x74443d8abb8c8e))) (q (q (w 0xaec5494abd839e 0x48c08c8020957f 0xe72560c9411206 0x1cac1774ac38afe) (w 0x282c3f74ac58d86 0xd1433882d5158f 0x134a564c0e90a7e 0x1f8c3f74a7b94f6)) (q (w 0x2b3629f86709597 0xcdc4b0869b1215 0x28bc16a4acf868a 0x2b4e061881895a3) (w 0x199256ac59f12ad 0x147612182410a3a 0x1fa256bc9e90cdd 0xdec33882eb137a)))) (q (q (q (w 0x157c5214ad98caa 0xbac080861d13ca 0x1b0c39587f705e2 0x27961bd83a10e82) (w 0x251a56dc37b05d5 0x19c433785370b9e 0xa1c14083b095bb 0xdec56182ea95bf)) (q (w 0x173c2cf884095c3 0x28043f54ae38b9a 0xb4a572c39d1403 0x22ea573cadd158e) (w 0x11342f64ae98416 0x15d628f857495d7 0x2bb60d581a308ea 0x2bbe31d867709a5))) (q (q (w 0xb52578c33715c1 0x12ac53d4af38c46 0x29ee03183c907fe 0x1afc3fe878b14d9) (w 0xbac39787330d76 0x1e1a536c37b0ace 0x2bde3fe8af58fc6 0x18743118a4309be)) (q (w 0x193a536c56714da 0xcdc1d14af98c7a 0x2bf63f1875e95f7 0x2c062098aff8f46) (w 0x1f8c3974b038b02 0xbac582c7fd0e5f 0x81c4174b078d2a 0x2c2e3f086aa9613))))) (q (q (q (q (w 0x2102586c00d0e26 0x17342e783cf0b3a 0x1fac3af866d081a 0x1e8c29f86b90d76) (w 0x6cc2c088290f42 0x1a5408083730356 0x159c3c187f709ca 0x159c50786550922)) (q (w 0x17b2587c8350922 0x2c462ce85a104c6 0x17b412e82630455 0x2c562488a0c9627) (w 0x58c58bc6650c75 0x4041b981ad01aa 0x1e0c3fb84e50d2a 0xf9c0108b150d86))) (q (q (w 0x16ec4208b11099a 0x1a6c4258655161e 0x107442381cf106a 0x11e423a864b084e) (w 0x18c2d583c907fe 0x20f42b3863d07de 0xb92587caf909fe 0x2c660f5859f0cfe)) (q (w 0x135a58dc369048d 0xb8417286390d02 0x82c5368832963b 0x2c6a58fc1ff07de) (w 0x2c8616f8b1b86ae 0x20f45878b1f105d 0x1daa587caf909fe 0x2c2e20d800d1616)))) (q (q (q (w 0x6ac0d681b113e1 0xc7c3324b1f8602 0x2c8e161863b0602 0x19c24e4c9c90af1) (w 0x19c2592c6b90fd6 0x2ca62c18b27938e 0x2c42529ca5305c1 0x82c4174b2b87ce)) (q (w 0xac41694b2d9066 0x2cc630c8594965f 0x2132599c2bb05c1 0x159c26f4b0f961e) (w 0x1de43f6875c966b 0x193a59cc40d166f 0x2cf626d8b3b8a12 0x2d065878b3f8c7a))) (q (q (w 0x2d0e0af85530a49 0x14e4292815f1051 0xdec51d85830a4e 0xabc417820b1066) (w 0x10bc258865f0c76 0x16ac0ff863d0792 0xfdc587883b108e 0x1a6c41a8b41107a)) (q (w 0x91a51dc491109a 0x2b6c4194b45857a 0x17842ce4b478416 0x2d261e783d51082) (w 0x167a5a5c37b0741 0x139c3274b4d8bc2 0x198431d4b4f8c7a 0x91c5a9c2c516a3))))))) (q (q (q (q (q (q (w 0x167c1f281e70042 0xb7a5aac5e10b3a 0x18841754b57864e 0xdec0ff81d50b2e) (w 0x2d6e15882ea96b3 0x20c45aec36b05c9 0x14e44148b5916b6 0x1cac3bc87b50986)) (q (w 0x1d6c3ae86c30d72 0x2d5442085bb081a 0x82c103883306f6 0x73c31e83ef0792) (w 0x20d4423806303fe 0x2d24248884d0d36 0x20bc2d58b0f1076 0x2d0441e8a3b169e))) (q (q (w 0x2d260d881aa9477 0x2d3e1ac836d048d 0x156c5534b59830a 0x2ab25accb59154f) (w 0x23421780210cbe 0x2d7e5538b590122 0x2d860e782890156 0x2d7a5b1ca070d29)) (q (w 0x295c1794b5f908e 0x1a9c41986a906f6 0x1a4417800d0416 0x1cac36880af00da) (w 0x1e7c3d286c30d7a 0x2be41b882b03fe 0x6ac0d2831d0729 0xbcc52bc1010da3)))) (q (q (q (w 0x25c0104b659066 0x57c0ad8247085e 0x4cc0d581a50722 0x1b4034800c812f) (w 0x2d944de875a80d3 0x20cc034837b081e 0x1dac35686ab012e 0x14d425d85690836)) (q (w 0x21c05785830b02 0x2d7c402829b16b2 0x20ac0ff81cf07de 0x213441a8837108a) (w 0x129425186230922 0x211c41e83f716c2 0x21e58483c900c6 0x1a404bc6b50d65))) (q (q (w 0x15a420d840f0ee2 0x160c2c085350976 0x1294251875b0f3e 0x7fc1758b2c80d3) (w 0x2bc1bd8b2c815f 0x201403486c30e56 0x20ac1f780870362 0x20d45a08837108a)) (q (w 0x188c248884d0d36 0x1a6587883b1476 0x1b0c3958b47105d 0x20a429c85830f3e) (w 0x124451d862300d2 0x7fc34d8835109a 0x2baa034cb0f1076 0x167c11585a104ba))))) (q (q (q (q (w 0xc8c06c408783d6 0x139c27682c50c76 0x7b432780af8042 0x179422682470b42) (w 0x18c0e783c91626 0x193c05782468977 0x12ec2cf81e703da 0x211c03181cf0792)) (q (w 0x2bc2dd8840815f 0x186c571866c8bcb 0x1ae43bc87eb0986 0x19c10e840f0eba) (w 0x212c29b83ef0bca 0x28843f545e59076 0x194c35ac66d0d67 0x8427382c50c76))) (q (q (w 0x7b42e6864f048e 0x21042d0859d03ce 0x179451dc3cf07aa 0x211c03181cf0792) (w 0x179641d884b0a6e 0x18c0e783c91475 0x28ee4258537108e 0x173c10e80af1081)) (q (w 0x130c30d866d15c6 0x1d7435c87790fd6 0x14dc1f78a3b081a 0x164a057c83b1096) (w 0x1ed42618a3b8c3e 0x2ba571c6b90ef2 0x18f410384910bca 0x2be587883d0b56)))) (q (q (q (w 0xb7c1c8825f048d 0x179615d899f05c2 0x2bae0d584ed0c9d 0x20ba584c3cf0b39) (w 0x1a65a08069015e 0x15e433686030d21 0x1aec3cf87e90ffa 0x2be3c187870d86)) (q (w 0x1ea43c54b0f89be 0x137c5a0c733165b 0x2d7e0678136968f 0x2d964d08a690041) (w 0x2d6a5b3c2c1048d 0x13ac3274b6986f6 0x18c31e83c907fe 0x2c1a034c06908ea))) (q (q (w 0x197c31d4b6b86f6 0x14e407b84c496db 0x10bc2f3824696df 0x1a34344865f0cc2) (w 0x192a5b8caa7169e 0x1a60348b738c7a 0x2baa5bac6550ce1 0x28f43904aeb8366)) (q (w 0x2dde2488580947b 0x15f45bcca2d0739 0x28a6514857c96f7 0x15f25bec3d5121d) (w 0xf241ff4b7f943a 0x28f651e82d49703 0x137a5c1c5cf11ed 0x2b943384b858942)))))) (q (q (q (q (q (w 0x2e1e517839c95cb 0x12442c14b8985aa 0x2e36593857c9717 0x19225c7ca050af9) (w 0x173c56a464989fe 0x2ba44784ad58b9a 0x2e4e23a83fe9723 0x2b825caca010cdd)) (q (w 0xbba5cbc2b10672 0xac42728b419682 0x2e6e2b38b998216 0x19ba5ceca6d1165) (w 0x1ea43b14b9f8bae 0x23ac5cc88d08ec7 0x2e8e0d881a69743 0x27e2376c6c10dd9))) (q (q (w 0x6cc1dd83b906c2 0x2e9e0808142974b 0x132a5d4c4970b01 0xf542614bab87aa) (w 0x2ebe0758854975b 0x132c5d8ca330fdd 0x16842e683cf0cda 0x186c2624bb38b3e)) (q (w 0x1afc3f7877f0ce2 0x1c8e39187270d76 0x325dacbab11ed 0x13125dbc6ad0d56) (w 0x1fbc31186bb0ef6 0x2ee6391867105aa 0x2eee2658b37081d 0x1de416b86230989)))) (q (q (q (w 0xa1c5754bbd8e42 0x5740d34aeb8512 0x2f0653688bc977f 0x2ee25e1c3d511b9) (w 0x23da5e2c0f10672 0x10f43364bc787aa 0x233c10588b09793 0x83c5b383009797)) (q (w 0xf544604bcd839e 0x2f465e3820b179f 0x2c8a5e9c0f1119d 0x841f484210846) (w 0x2c8e2ce859f007e 0xb725eac03f07d9 0x3c44584bd78576 0x2f6e18f863a97b3))) (q (q (w 0x73c1238bcd0582 0x1b0439a4bdd841e 0x2f7e10382468e6b 0x199c5f0c3970d3d) (w 0x2f642654be396e6 0x19b43f786bb0ef6 0x2f9e2e788dc97cb 0x2f945f4c5cf1181)) (q (w 0x98c5ec8bb297cb 0x13b459185c517ba 0xf2424f8be50c9e 0x16ac03181cf0c7a) (w 0x82c25c86550cce 0x13b42738b2297b3 0x2f94591c3c90c9e 0x1aec3f7866d0b9a))))) (q (q (q (q (w 0x18f45ec84c30ef6 0x199c2d58063039e 0x2f6610584b90caa 0x98c27684e717b9) (w 0x16742d0864f0b8a 0xb9c5ec83cf17a2 0x2f6629b85ab0c7a 0x296a5f2c15d0301)) (q (w 0x1e845c54a5b81e2 0x1fac5f6c6b917d7 0x17345f8c66d17df 0x2fce29b86550b3a) (w 0x103c311813b05dd 0x1de43af84c30996 0x1b0c35c86bb0e56 0x2e2c3cf87a10f46))) (q (q (w 0x14dc0ff83ef0922 0x1ca25facbf3079e 0x124454b46c18d82 0x2fd446780f10e53) (w 0x2fce29b8bf3079e 0x2e0c35d87ef0cd9 0x18925dacbb50ef6 0x2eea5fac3c3078a)) (q (w 0xa40188bf78922 0x1ab43558bf5001a 0x16f40e282390e26 0x296c1c081070206) (w 0x1c9c17582ef0cda 0x1afc39587d70fde 0x1dec3bf86c30d76 0xcc41a182b10eee)))) (q (q (q (w 0x14dc07886551772 0xe042b48b068faf 0x1c3c3b382390836 0x28865108bbc97eb) (w 0x2fd4352870103c2 0xf4444a89750922 0xefc25183d707aa 0xfbc3eb84cb098a)) (q (w 0xcc41a181ff0562 0x14dc07886551772 0x2c3658682388faf 0x195407887d71769) (w 0x1d7420647d78a6e 0x1fac2dd84910d72 0x23745f38bc30cda 0xfbc5ec8bf30fae))) (q (q (w 0x1a429b86550b56 0xe422683e88faf 0x7ac043859f0b42 0x9045918214976b) (w 0xafc210863b0cca 0xfc01083e90966 0x73c1e4859d0b3e 0x4ac0d64b2380c6)) (q (w 0xa1c28e86650a46 0x73c10a82410512 0x4b45ee451d8cce 0x12cc15f863b0a3a) (w 0x16840f881f50042 0x17b228ec1cf0c7a 0x113459982150476 0x17145da851d0b36)))))))) (q (q (q (q (q (q (q (w 0x16ac03181cf0792 0x14763eb86670972 0x7ac1f484231645 0x2c8e2ce859f007e) (w 0x18f41e487d70a3a 0x147633384b90b56 0x2c8a5decaff0b05 0x2ed44664b238792)) (q (w 0x199c1e48b230b8a 0x2f661e785a09647 0x1874391c72305a9 0x2f1419c80f117cf) (w 0x2eec03384ba978b 0xfbc2cf85a1079e 0x12ec0ea8a208977 0x264c47480f10922))) (q (q (w 0x147459188cd040e 0x12e403485ab0c7a 0x132a25dc5370cce 0x16ec24883d51672) (w 0x3c43eb851d92fa 0x14dc03483ef0592 0x1c4c11c4a218976 0x19b45d884c49647)) (q (w 0x2fd630c859297e7 0x147629b83ef0a39 0x1aec3f78be90cd9 0x106a3bdc5370ef6) (w 0x2f3c265476b8ed6 0x1dee32a85370ef6 0x2aa5e7c35d16c9 0xc9c5b24bf98372)))) (q (q (q (w 0x1ae43f58add17f7 0x12e424885830f42 0x2ff60e786550a6e 0x1dea5ffc34f048d) (w 0xf2428e87d717fa 0x1d7228ec4bb00c6 0xf54206866d138a 0x218c2dd84910b9e)) (q (w 0x2bac10a477b8a6e 0xd745e782df0576 0x1a7c32784eb0ef6 0x18c0e783ef0792) (w 0x91a3bdc6550cce 0x2d941b3c36706aa 0x18f43bd87d695d7 0x147407584bb16e6))) (q (q (w 0x280433944bb80d2 0x264c1b3886e8ef7 0x18cc18c8a528faf 0x1f5c5b24a018b96) (w 0x18c0e783c9040e 0x130c30d86708faf 0x294e35c87790fd6 0x1e943e7c7d10f9d)) (q (w 0x30062c1861717fb 0x16ec2c18aff0819 0x2304601c49107aa 0x3ac3eb88cc980b) (w 0x288428e84bb11d2 0x3c454b44bb80d2 0x14764bd88e707aa 0x1f5e1ea85bb0819))))) (q (q (q (q (w 0x28861f78c0312f9 0x1492511ca230eb5 0xa941234c0782be 0x20940ea82070456) (w 0x19c03885971196 0x73c26381450c3e 0x23a2604c98f07aa 0x6aa605c0f116ca)) (q (w 0x209c1b981b116c2 0x188c03881011446 0x302c2638145027e 0x82c1038903169e) (w 0x26644c9886f119a 0x1e8c37485810abe 0x1ae435d86bd0ef2 0x1f5c3ae875f0ec2))) (q (q (w 0xfbc1e483d50922 0xfdc03181ff039e 0x2886510853912fa 0x11341f480391625) (w 0x2d4a606c59f0b42 0x79c01082470966 0x14e454b4b5383da 0x18ec190818310de)) (q (w 0x10bc1f484b1007a 0x17841e78c0b048e 0x19fc33e86750bc6 0x81c5a9859f0b42) (w 0xf244c98491119a 0x16ac03181cf0c7a 0x12e4510899907ee 0x1c843f686e49443)))) (q (q (q (w 0x28865108b729817 0xb5a607c9af0eb9 0x1c843bc8c119552 0x2fa60ac6b91827) (w 0xfc221844f010a 0x840ad81c0982f 0x7e260bc03f182e 0x6b460b859d05be)) (q (w 0x19e432f842f0356 0x231c34d863b0cea 0x20345a4885283f3 0xe842c1829b0a72) (w 0x1cac36187410f3e 0xdec0fc82af05d6 0x8ec14482870502 0x7fc0e782151166))) (q (q (w 0x21601b808483f3 0x149c29c818510a5 0x98412f81f3180a 0x14e40758bf69693) (w 0x2d6422b8853079e 0x18ec33b865f085e 0x1c45a480210586 0xf2405d849b101a)) (q (w 0x98412c88c707de 0x62c06c445784c6 0xf2401082c30602 0x3c460a875c8317) (w 0x2f444588b498fae 0x12440f981ef1182 0x65c06c41ef83aa 0x62c16184570602)))))) (q (q (q (q (q (w 0x83c5ee81ef0042 0x22d446381f905ce 0x13ac34d81cf07de 0x13b42738491010a) (w 0x28845b9863d0c9e 0x16ac03483f70976 0xb7a042c3c900c6 0x2d44123418b84be)) (q (w 0x304a0f7c1e3057e 0x7ce0788b5b156a 0x18842638adb17a5 0x1de43da85970c3e) (w 0x1d7436186b90e56 0x7e62dd87d70eb6 0x23dc46e837b03e5 0x285c56d41f383f2))) (q (q (w 0x2f0c5e882b114b6 0x243a0f9c1ff03e6 0x7cc4688b7d1692 0xfa42ce41f38922) (w 0x7e65a984230b8a 0xafc0f785cb0c75 0xf2401081f903e6 0x18c0e7863d07de)) (q (w 0x82c0ea84b90b56 0x7b40f941f9840e 0x21410581f903d2 0x2dcc34d864f09ce) (w 0x288431e83ef03aa 0xb5a042c0690976 0xa5411541f381e2 0x108e34d864a83f3)))) (q (q (q (w 0x115e16e86790c75 0xda457088fd048d 0x2ad60ff81cf064e 0x2b6a5a4c5391805) (w 0x2d4e1bd8b5194be 0x243a55acab516c9 0x12443eb840f17b2 0x91c1b48b6496b3)) (q (w 0xf2455a83c9122a 0xabc15e8063039e 0x2d843684ab588ae 0x2f463e8876096c3) (w 0x5145ac8bd38dd2 0x2d860d88b6096b3 0xc6c0d680b5034d 0x91c330863b0642))) (q (q (w 0x1c41158813054a 0x23440788b5900ce 0x2cc1154b59922a 0x168443140b3816a) (w 0x160c2078539079e 0x1aec3d184910fae 0x1ba435e87610dce 0x2ebe0788bae816b)) (q (w 0x2d65d780b50289 0x18ec190831b034d 0x8ac15282470cc2 0x2d8405980b500ce) (w 0x73c1e480630156 0xc6c0d640b387de 0x2d6330863b0642 0x288a06ac0d5058d))))) (q (q (q (q (w 0x12443eb82b106f6 0x2f6640e880f1022 0x2f64152809304d5 0x19e432f859f085e) (w 0x6b406a863b0cea 0x2cc05a8395048e 0x2ad41e48b5903fe 0x91a049c3ef039e)) (q (w 0x178c292863b0642 0x167c217867d0cea 0x81c04940b396aa 0x21a2049c5ab0416) (w 0x2b8419b80d51746 0x20841ca863b0562 0x9142e588fd11c6 0x2ad45ac81ff0126))) (q (q (w 0x73c2d5820b040e 0xac45a9409387de 0x1f5a05ac8fd11c6 0x1d1446e86bb0ebe) (w 0xdec5a983a10562 0x1f5c5e981449043 0x233c47b807101e2 0x125c05a80b31042)) (q (w 0x2ad45ac80930536 0x193c27584ed09ce 0x7fc0e783ef0792 0x82c1fb85ab00c6) (w 0x24e31e8423040e 0x290a059cb37098d 0x1fdc56d80b58c3a 0x16043cf86c30e56)))) (q (q (q (w 0x288404280929043 0x18f432580690976 0x6ac0d8880c8127 0x270c5a981010536) (w 0x2d4a434c37b0562 0x2034171829b055e 0x612471c1ab0362 0x20340d88ab5811a)) (q (w 0x4ac4f280210536 0xdac47184ed09de 0x22d41e488691162 0x132a277c3c9154e) (w 0x1e841e786b90ef2 0x3ac60285830b42 0x21a624888530a72 0x1a2c2f38c07085d))) (q (q (w 0x238e1e488c7154e 0x1aec4f2c7450741 0x1f5c135875f052a 0x10bc1b988c10132) (w 0x19d432f83010b3e 0x139c5ee88e30c66 0x18f432784eb09da 0xf241fb8b710922)) (q (w 0x16ac434820f169e 0x238e1f781cf118e 0x13ba553c15d0649 0xa2414388210abe) (w 0x231c47182151166 0x7fc0e783ef10d2 0x12441fb85ab00c6 0x1a425d8a21116a))))))) (q (q (q (q (q (q (w 0x18f42118093010a 0x5141828582810b 0x13be2f1859e8127 0x1a52434c3cf098d) (w 0x286c37248e38c3a 0x1a94351800c9443 0x2d5610588ca8d47 0x2ed44368b4912f5)) (q (w 0xfbc1e48bcf1693 0x30225acc98f0972 0x1ed437481a702ba 0x1af41b981b30ef2) (w 0x1d84511886d0d72 0x16ec3eb85390eba 0x12440ff897b0a3a 0x147647382b101e2))) (q (q (w 0x58c0d38bf90359 0x79c010824713f2 0xf2428e8c0d03da 0x16ac03181cf07de) (w 0x24044c783f70972 0x18c0e78b59040e 0x193c27684eb0b56 0x192a28ec8cb0c7a)) (q (w 0x18f428e86bd8d3e 0x1a425d808516aa 0x1ae43bc84c4810b 0x14761b382de8977) (w 0x26e438f47618576 0x1ed629c857c8ef3 0xac44c7cb4109c5 0x4042724a238216)))) (q (q (q (w 0x4041b9899e96ab 0x1314510813e96b3 0x7140e481f296e3 0x12e431e8b3a9747) (w 0x1d82042c085179f 0x8523b0c1cf041e 0x130a5ecc1cf15d6 0x2d7c0bf4bf7879e)) (q (w 0x2fe610588cc96bf 0x1d14602c7e30dcd 0x304e1d0813f1813 0x2f2e4748a6d1795) (w 0x305642b8a6d10dd 0x2cd260bc067174d 0x160a60cc567171e 0x306e0a284cb080e))) (q (q (w 0x215a60ec4a11669 0x1bc0a24c1f8a72 0x103a611c0ed1843 0x135c40883cf00e2) (w 0x13fc45e4c258362 0x1d045fd839c984f 0x7bc0f4802097f7 0x1cac56d82af08ae)) (q (w 0x22ec1038bfb0d86 0x29b41bd894309ce 0x7fc0e783ef0792 0x254c4a685ab00c6) (w 0x2145b9869b1212 0x26b20f7c63d0c9e 0x1fdc59a84e516b2 0x2e4222bc5670f06))))) (q (q (q (q (w 0x2ba20f7c08503de 0x81c5b04ae9810a 0xa6c42e88bb102e 0xfdc27584ed066e) (w 0xac44a18ae116a6 0x235c57488f114da 0x24244a9864f03de 0x18f41f783c9129a)) (q (w 0x1a6c042806303fe 0x305c06141ef96e6 0x206437181b10da2 0xa5414d86c310be) (w 0x2d4c103872b159e 0xac445e8b5b15c2 0x23cc23c846d06f6 0xf2448583ff11b2))) (q (q (w 0x159c2af806303fe 0x2d6629384d295d3 0x153c1638245085d 0x2bbc269844b01a2) (w 0x13fc25584f709aa 0x73c31e83c907ee 0x1a6c57482458b56 0x309c57c4ae98abe)) (q (w 0x2ba62b38ae90416 0x1c426b83cf081d 0x214c58f8559101a 0x127c4f7810106e6) (w 0x1d7c59a84e5135a 0x1aec3c187f70e42 0x1e843d186c30d72 0x124445885810f3e)))) (q (q (q (w 0x11e4213820b07de 0x18c1e483ff08ea 0x2c7e34d88b495df 0x18f427f88bd15de) (w 0x1a45b981ef15d2 0x2bbe31e864f0416 0x23f448a8a6d12b9 0x182e3058580922b)) (q (w 0x1ae43a187a10746 0x186c4f786910e42 0xcdc3c187f7166a 0x2e46248882096c3) (w 0x5b25fdc85710b2 0x1b6c04581150196 0x1a9435484310d96 0x15c43878711085e))) (q (q (w 0xddc1be82990472 0xe8c014804500e2 0xb6c09f8145073a 0x1be439086e70e92) (w 0x1e9c35c86bb0d7e 0x12442c087a10f46 0xfdc122833701d2 0x21e447d88fd119e)) (q (w 0x2fec1e48b9111e6 0x1a960ff869b15d2 0x1ab43898a6105a9 0xe04037800d0d56) (w 0xbac0a28103020e 0x1cac39086e705de 0x1e8c36186b90d76 0x12442c0879f0f42)))))) (q (q (q (q (q (w 0x23ac46882b101d2 0x1a9443e89051226 0x1a6c57481ff17f6 0x23cc5c8890a8d53) (w 0x1aa42ac84d30956 0x1aa6574869b03fe 0x2cd442b849f14f1 0x1e7c361878316c2)) (q (w 0x29b446784910b02 0x7fc1f786a91742 0x1a6c57781ef15d2 0x2bb2354c06916e6) (w 0x26b40808373184a 0x1d7c59a84e5093e 0x1b0c35d87830fee 0x12442c0879f0f46))) (q (q (w 0x1aae5c883ef11e6 0x23ac4688b9b1215 0x1aae2ac86aa8d5b 0x233c2488a0f16c1) (w 0x1aac5fd86a51722 0x13fc1ff84790d5a 0xf245748aef0d52 0x1a403181ff07de)) (q (w 0x1a960f78b730d36 0xac42488a3d0b01 0x29ec43780e9066e 0x2e644b183f709fe) (w 0x1aa64c981ff07de 0x6c45a78b5f0da1 0x11e44668827040e 0x21bc2ac83ff00e2)))) (q (q (q (w 0x1b8c38f814313de 0x288c177872b0d86 0x157c12289630216 0xf2448182b10d52) (w 0x18c0ff81cf07de 0x264c47481ef0d36 0x2dcc33386a51406 0x9163528bf900d2)) (q (w 0x73c1038b1b16c9 0x18c4c988cd0d4b 0x153c21746a98792 0x12ac26a84d30896) (w 0x1aae1e483ff09fe 0x73c10a82bb1641 0x1e7c3fc84568d5b 0x159c41085811166))) (q (q (w 0x1aac24883f7117a 0x18f41f788b5118e 0x245222bc06303fe 0x82c352864f09fe) (w 0x7bc12286a908ae 0xfbc1e48b730d36 0x7be03181ff0c7a 0xafc26b80390041)) (q (w 0x96c170822b0c72 0x82122cb6503c6 0xb8431d81e9095e 0x2f642ae8245168a) (w 0xffc20e84270852 0x2d943278a0109fe 0x16ac31e820b040e 0x9161e481cf00c6))))) (q (q (q (q (w 0x18ec24f8c191199 0x97c29f82470632 0x1d8459982df10a6 0x18f41f782150576) (w 0x231c2d58063039e 0x1fa45f4866e88af 0x19543c181f50d86 0x12bc4668b350042)) (q (w 0xfbc1e4863b093e 0x231c46582e10cca 0xeb40d546a9864e 0x1aec3fe8a43116a) (w 0x19542b384e50f0e 0x1aa415f8137119a 0x11e421388cb07de 0x42c1e483ff08ea))) (q (q (w 0x15f2354c8bd1166 0x149c5c746ab8f3e 0xfc2b384d709ca 0x18e415f8021119a) (w 0x42c35482df05ca 0x904143820f1166 0x193c27f88bd08ae 0x1a42d5863d07de)) (q (w 0x2dcc1e481cf00c6 0x9160f782451196 0x115e271862305dd 0x115a354c3e70b41) (w 0x50a22bc72b0f06 0x2b9235fc3a31812 0x2baa36dc65506f6 0x1ad2373c1cf040e)))) (q (q (q (w 0x251c42e85cf0a7e 0x25444a68bb50dce 0x18c1e488bb0922 0x25444a986550b56) (w 0x916042824503de 0x217237cc0ed0289 0x2b2434f83b10366 0x18ec3298319063e)) (q (w 0x8412384e7058a 0x7b410d81e70c9e 0x18c0e783c9181a 0x254447882b1129a) (w 0xdcc0d983b0863f 0x2b24175832710ba 0xac432a869f15ba 0x7fc4a8820b11e2))) (q (q (w 0x1f3430b829512a6 0x1ae435d872b0fd6 0x1d6c3ae875f0d86 0x1aee4a889470b9e) (w 0x126422281970301 0x27e404780c50176 0x75457383270762 0xaa442e81b30456)) (q (w 0x254c32a869f1592 0x104c0338071102e 0xc7c4a385bb0d76 0x81c47882b10922) (w 0x250c1fb88bb0416 0x254446b8b73167e 0x73c31e83ef129a 0x7bc04280690b56))))))))) (q (q (q (q (q (q (q (q (w 0x13fc3274085848a 0x21435dc63d063f 0x25845cd89008e27 0x1e1e0318b808ec3) (w 0xbbc1b9810115d9 0x75456a48c785d6 0x2b4a47ec2d30cde 0x104c14a806700e2)) (q (w 0x24562e785bb0c2e 0x844f7c15b02fd 0x255c5888b2b099e 0x1fa447e8327122a) (w 0x1b0c38f875b0f92 0x124432788c70e56 0x1e1c20e847908da 0x2574485885f0366))) (q (q (w 0xac45cd8b971592 0x18c0e7863d0792 0x1d8432a80850b56 0x7fc03481ef0e26) (w 0x11e41ff48fd87de 0x2b2442b81b315da 0x268c311810106e6 0x1e0c3fb8b3509ca)) (q (w 0x159c32a83ef0792 0x1b0c58a478391e6 0x1d84031869f0f06 0xfbc0ff806903de) (w 0x1c4c47e88f30ace 0x1afe14d86be8e27 0x19c23b0c08f0181 0x1c843f582d50c3a)))) (q (q (q (w 0x13fc53d46b98d72 0x1c4c48147838f0e 0xf2418f83fe8f0f 0x1fde0f7869e8fd7) (w 0x4fc3758a8305a9 0x1ac29d8b0a91fb 0x4fc0a1858301da 0xb545f68720922b)) (q (w 0x1c8615880e9068a 0x42c2488a2508ad 0x21bc3c183f712c6 0x1a40ff83ef0e42) (w 0x2452390c993010a 0x115c36186e30f3e 0x288c08584910952 0x1e0c22c83f712c6))) (q (q (w 0x1c8429f852b10de 0x21403481ff07de 0x264c49f88ad1322 0x1e1c3fb83971406) (w 0xe3457644578e26 0x1c4e50285808d87 0x1e0e2b3872189ca 0xfbc24888cd117a)) (q (w 0x11e410586c30202 0x1b0e03183c907fe 0x214a3c3cbd30285 0x195460c86231592) (w 0x1fdc29f88528fef 0x1b0c0d988cd117a 0x18f41f7864f09fe 0x115c105808500d2))))) (q (q (q (q (w 0x232c22b820b116a 0x1b0e22b820b03de 0x19923fbc3e709b1 0x18c42e58bdd047a) (w 0x22f42b388cc922b 0x12bc161863a941f 0x7be0f78be09447 0x22c2512c4af151d)) (q (w 0x7be12281ef0d86 0x42c47484910f05 0x82c22b88d9119e 0x91403483ef03de) (w 0x6cc4f8406987ee 0x1a432541ef835a 0x18c04287eb0c7a 0x141432740698c7a))) (q (q (w 0x916034863d010b 0x234222bca2d0b05 0x239c46c869b1796 0x193c28183ef03fe) (w 0x2332361c0690c7a 0x22d428188bd173a 0x1a6c35286ad041e 0xffc21483ef03fe)) (q (w 0x18c31e864f0a06 0x3072352c3c900d2 0x1b9c5a447838e26 0x18c1e483ef1196) (w 0x1b0c35289510b56 0x193c28183ff0852 0x1a403183c90c7a 0x1a9631e864b048a)))) (q (q (q (w 0x1c4a361c0d7096d 0x1fae60e86e78922 0x23324f8c56711e2 0x22ec45e8a0f0fd6) (w 0x29863ad87d6947b 0x18f453dc5030c9d 0x2f2547c0691507 0x12dc31d40bd80f6)) (q (w 0x2a3c1f78a3c95a7 0x29ec1ff4a3d8416 0x18f40428a3c95ab 0x112424c4a3d80d2) (w 0x22ca224c0c30176 0x29b44f84add9782 0x30a4f8c3ef03fe 0xa5414d88190102))) (q (q (w 0x6ec40c4a6d8742 0xe8419b829b10be 0x1fe43a08a6d15c2 0xac41bd8b690e56) (w 0x11e423689f111e6 0x7fc03183c907fe 0x1a94034863d010a 0x7fc56e8a8f147a)) (q (w 0x1cae5478a3d07de 0x24243f5c5670fd5 0x214325869b1216 0x1a41f7863d0e56) (w 0xac4463472b951e 0x1e2c52b84e2918f 0xfbc46387330f52 0x1e2e4b184a11206)))))) (q (q (q (q (q (w 0x1dfc5b781af1829 0xa6c57d477f8942 0x6d40d78827182a 0x1e2c3bf87a90e92) (w 0x7fc103808512a6 0x1a9403483ef0c7a 0x280c4668963147a 0xffc23c84750d36)) (q (w 0x1cac32580630792 0x5fa352c63d151e 0x1fac4b0472b82be 0x21432789510a06) (w 0xac4578477f87de 0x1a43bf89988f17 0x2dba352c6a50c7a 0x1dfe2508539144e))) (q (q (w 0x1c8e1a280f70e45 0x19b23f5cb8705a5 0xbd456948c78b9e 0x6bc13d8aed02b6) (w 0x140c45e49f18792 0x1a431e820b0c9e 0x1994361863a944f 0x2bb40d2831d01aa)) (q (w 0x6dc34f46c38792 0xffc21384790d86 0xf240e7850312ba 0x12e4164866700c6) (w 0x159c513895d8c9e 0x1a42d5863d0abe 0x2e4c4ae4a3d8d4a 0x257603183c914f6)))) (q (q (q (w 0x14dc32a80af1839 0x2bc513895c815f 0x16ac1f7863d147a 0x2e324aec6a500d2) (w 0x27c442e853f068a 0x109c23a8479122a 0x214327850307fe 0x16ac03183c90c7a)) (q (w 0x2456352866700d2 0x6bc484878b10b9 0x109c23c86c3036e 0x2534478850307fe) (w 0x73c0ff80850c9e 0x1e2e16480630792 0x11d403183c915a9 0x16ac31e89150f16))) (q (q (w 0x1a9432a866700d2 0x29ec4a1478b92ba 0x25743c58567048a 0x2c5a3c5c0690c7a) (w 0xc8431d4915858e 0xc6c5ed43238646 0x12dc48a83230352 0x159c0574915822e)) (q (w 0x11e408f8914815f 0x140c0a383ff084e 0x18f40e782450c9e 0x1a42d580630792) (w 0x1e2c16486a50cce 0xf242788b92828f 0x4841ff424580c6 0x1e2c12281470852))))) (q (q (q (q (w 0x51e03480630792 0x9162eb83430cdd 0x40443781af0d85 0x73c0ff898f0e46) (w 0x264c164866707de 0xac44a989630942 0x2fe44a985371206 0xffc213847508f2)) (q (w 0x51c042864f0a06 0x16ac03183c90c7a 0x2f20a3c6a500d2 0xc5c1b740bd811a) (w 0xdbe14480aa862f 0xe7a361c15b0349 0x1d241d1478b8536 0x1e9e2c187a70f52))) (q (q (w 0x23a432a8567161d 0x236446b85370942 0x2a3c0a386a507de 0x51e31e8069010a) (w 0xe341d28b650429 0x18c1e481cf050e 0xd7456f8bd8874b 0x47c25b832302ca)) (q (w 0xe940d481ab022e 0x214333869f036e 0x11e423a84270852 0xe9603183c907fe) (w 0xe921ffc35b17fd 0x1a431e81470b56 0x2722034c6a5151e 0x12442e786550a7e)))) (q (q (q (w 0x254c42e8567028f 0x2dca1d2c943128e 0x11342cf406980d2 0x1a9603489708853) (w 0xf543398bb10985 0x253625584d4922b 0xc02391c5450e45 0x18842ca495d823e)) (q (w 0x278c5d8867093e3 0x289e1a280f70a8a 0xffa51ec3f70a11 0x295e1dc83b50542) (w 0x1a1c319825905b9 0x2840614a6d84ba 0x2b4e2a284c4951f 0x16d256aca5d0c29))) (q (q (w 0x105256ec63d0b12 0x2b2c3db4ae5966e 0x2b9e2cc866f1597 0x27ee4d289fb0989) (w 0x2ba61a88361048d 0x4f2575cb7d098d 0xc0a09ec41317a6 0xb92577c06100c6)) (q (w 0x11dc2ff4af183aa 0x2c3e607841095f7 0x104258bc35d0761 0x16242d84b3f9376) (w 0x2d263f187cc968b 0xee41dd838b15d1 0x1ede3f187b696bf 0x1a1a5b0ca890b25))))))) (q (q (q (q (q (q (w 0x2f0c2634b658b9a 0x173c3374b878942 0x2e4e1f785b89723 0x173c5734b978bde) (w 0x101c2cc4ae787aa 0x1ee63e887b89733 0xee23afcb490ebd 0xffc4fc8b498502)) (q (w 0xa9c4fc4b9b86b6 0xa4a5cec3b50776 0x27e41508ba18142 0x2e741ad83ff1736) (w 0x1a2431982de9737 0x2f062618527176b 0x7543198b650b31 0xbfa5b2c2e505be))) (q (q (w 0xe1c1234bcb841e 0x2f661e7859697a7 0x16ba5edc03705c9 0xa0c53f4bdd8bde) (w 0x2fa602c85b494ff 0x13ee33684fb0c2d 0xb725f6c0390b41 0x2fee2cf8bf98c6e)) (q (w 0xb825ffc4950829 0x25c0064c0d8c6e 0x305632a84fa812f 0xb8260bc0a10355) (w 0xa2c17f4c2583ea 0x267c1438302984f 0x19144cf4c298576 0x62e0c582e09857)))) (q (q (q (w 0x6aa3a5c74d0e95 0x30b61c982fd0512 0x185a617c28105f9 0x194c3454c31892a) (w 0x9641554c338b9a 0xaae61485e484b3 0x91a2f2c05f05fd 0x2b4a614c36306a6)) (q (w 0x30bc1dc4ad381ee 0x12844fd4c2f8716 0x55401c84d493f7 0xe3417e4c358c56) (w 0x2b5e56b89a2986f 0x7ea61cc3d512f5 0x274261dc03b04c2 0x16c1b749d188fa))) (q (q (w 0xdbe0e68c3a80b7 0x1992163c1d1058d 0x171c2fd45cb8b96 0x17f62e385fc8bf7) (w 0x162a200c3c90801 0xf2c25b458b879a 0xfa61e383e8896f 0xfb21f5c3c707d5)) (q (w 0x73c10a43ed878e 0x8660e78218842b 0x17fa10bc1cf042d 0x17142f445ff8b8e) (w 0x17ae2e285ea8bd3 0x7ea2f6c5c50bd9 0x7340fb41fb839a 0x7f60e681fc83ef))))) (q (q (q (q (w 0x2f52332c641133d 0x18fc324499f878e 0x35619080d48c93 0xc7a190c6410c95) (w 0x14044a6431f8c7e 0x29fe0e68a7e97ab 0x177a57dc5c715f5 0x71c10045df8b7a)) (q (w 0xf7e1df83de8403 0x77a1fac3c107e9 0x16fc2fb41df838a 0x161e2e085868bef) (w 0x29ba0f0c1c503c1 0x22bc5604a6f825e 0x2576320895c9583 0x29b205ec1bb0179))) (q (q (w 0x19145e64a6d86d2 0x17162e28b12979b 0x1192589c1b91739 0x16ec57344658ada) (w 0x2e6e0dc8b9a95cf 0x324e7c1c5139d 0x1a9c00646b18d62 0x36357800c8d4f)) (q (w 0x8e2019c6b70065 0x1c4411c46af8e1e 0x8e638a82388d6f 0x9fa387c71b04fd) (w 0x1d9c20d427f8e3a 0x1c563b4841a8e23 0x106a38dc76d0835 0x1dc420d471d8ede)))) (q (q (q (w 0x1d9e3b9846a8837 0x145a235c77508d5 0x1e4c28b47698f1e 0x145e3c885168edb) (w 0x161a3b7c7ad0b0d 0x1ebc2c347718f62 0x1dce3ec86248b0f 0x18923bac7db0c49)) (q (w 0x1f74312478f8fbe 0x1d9e3fc87668c4b 0xca3b4c7f90ed1 0x1fb43b940338fda) (w 0x1c3e3e8870e8ee7 0x1dd2235c7d108d5 0x1ea437547758fc6 0x1db63d4876c8dd7))) (q (q (w 0x1b6237fc74d0dfd 0x1f943a846d98fca 0x1abe3f286ae8e9b 0x1a9a388c7e50e21) (w 0x1f9c35b46a78fce 0x1c563f387148d6f 0x1c0a36ac7e10da9 0x1f8438447038fc2)) (q (w 0x1d3e3f0874e8e13 0x1dba3a8c7e10ea9 0x1f1400647558fc2 0x8e63e28238801b) (w 0x1b3a38dc7c50e35 0x1e7437a46cf8f3a 0x1d5e3ce87568deb 0x1c72358c79d0d61)))))) (q (q (q (q (q (w 0x1cfc386471d8f3a 0x1b2639f86c88e1b 0x82212c4250041 0xf1c01043cb8796) (w 0x1cfe4418020878f 0x823b7c9350041 0xf2401043bd877a 0xf361e680208793)) (q (w 0x8220fc41f0041 0x22e4010442b8856 0x1e4e49580208f23 0x823cec91f0041) (w 0x24f401047a9920e 0x1ebe4a080208f5b 0x823d8c9230041 0x24bc01047c591de))) (q (q (w 0x1f6641c80208fa3 0x823edc9270041 0x205401047dd91aa 0x8642d80208fbf) (w 0x10ba00fc01f085d 0x5421747e1910e 0x6e00d842e802b 0x162a217c8a30fc1)) (q (w 0x74406a458b83a6 0x1cfe0e1873e81ab 0xef23b7c8a10edd 0x74c1e643bd910a) (w 0x1dc60e58770879b 0x1d522c3c1cb0b0d 0x21cc3c847558396 0x1e4e44b87928f23)))) (q (q (q (w 0x1ea23cec88b0f39 0x22ac3d647a990fe 0x1ebe45787ae8f5b 0x1f123d8c88f0f61) (w 0x226c3e847c590f6 0x1f6641687d88fa3 0x1f723edc8930fb5 0x202c3ef47dd90ee)) (q (w 0x8642880208fbf 0x2c323f0cbcd05f9 0x7ea3f1c2b50566 0x1f96170818b006e) (w 0x5400d801f1271 0x4641e347e79316 0x46449c47ed8246 0x19142da47f98246))) (q (q (w 0x1cd4176480b8416 0x1a2241cc803102b 0x18c4428c5eb04ce 0xafc170485b889a) (w 0x30c2443c1eb1107 0x2eda451c29b0b9e 0x138427284a907e6 0x23561ea897c9173)) (q (w 0xaec477c1e905c1 0x2a8410483ca920f 0x21464288684923f 0x2f4a491c9d91349) (w 0xeec1da82a1054e 0x24ae1c583b8924f 0x2ea497c3cf09ad 0x19b249ac283051a))))) (q (q (q (q (w 0x26bc4e285950c32 0x12942518b0a927b 0x2c2e07584ca9283 0x2a5a586c4910829) (w 0x132a5cec53901d6 0x2f360a28a219442 0x10525e9c53901d6 0x7542cb4bbd977a)) (q (w 0x130c30f82e51863 0x30f613185ea9877 0x30ee50d89af1875 0x1a2416e84511879) (w 0x30fe313862d0d0e 0xb52620c55f09f9 0x2aa65408a1b1552 0x1a34344825d14ed))) (q (q (w 0x2ee65f38bb894ef 0x91a5f3c2bd05bd 0x2eda153c2a70542 0x158c54f4c438206) (w 0x121c247841a953f 0x311e319868a988b 0x23c04882e30bd6 0x18421b7c18506de)) (q (w 0x2d0a624c5bd0b7e 0x2d0e32f85710962 0x312e259812b01b1 0x1b7a626c15b057e) (w 0x215a627c115001a 0x177a628c811037e 0x106a3e0c71d0f82 0x281c2be4c538ad2)))) (q (q (q (w 0x14a42b18a9f18ab 0x316615c82ec98af 0x4cc54d4c5b8206 0x317e29484c298bb) (w 0x14a4630c5630af9 0x319622885ea98c7 0x286c4f389ad0989 0x319e2be87a10f3e)) (q (w 0xd361a682390e71 0x318236bc00d0dad 0x6c442c4c618a5a 0xfc1f54c699026) (w 0x31b63af841498d7 0x31be2b985710fcd 0x36c3584c7189ee 0x183c619869098e7))) (q (q (w 0x18741754c338be2 0x5400d87ae98eb 0x17343074c779326 0x27c04780ba98f3) (w 0x123e247858298f7 0x7140e585951129 0x310e0838c4298fb 0x1e7c39a89e713ad)) (q (w 0x173c2c949d78f56 0xefc1e289291276 0x320629b858298ff 0xd22641c6551721) (w 0x8e439e43498e6e 0x19b21c2c30b070a 0x196433847378b86 0x4ac0988938990b)))))))) (q (q (q (q (q (q (q (w 0x9c41398692990f 0xf0c1df84c29913 0x9c413986969917 0x170c2df8692991b) (w 0x9bc63a8c88991f 0xe4c5d04c7584e2 0x1b86370841a9743 0x2c6a648c5c10b29)) (q (w 0x324e0e785c70516 0x19ca39bc5bd0e6d 0xcb46424c95849a 0x32665fa866c992f) (w 0x51207fc6d701fd 0xf6c4a046d781de 0x326e64584c50996 0x2f5a64ec4830ed5))) (q (q (w 0x36c2a64c9f86be 0x1c6c5db879701be 0x18cc3444ca18ed6 0x16fc3484ca385c6) (w 0x12ac26b4ca58b86 0x160422f8690994f 0x16f4648445f8ad2 0x2fd65fa866e9923)) (q (w 0x1312654c03f078d 0x1e4a066c0df019a 0x32ae00a801f0036 0x1a5264ac24f1929) (w 0x7346544cad86e6 0x16462c8866c9953 0x164a657c6dd0229 0x1a4a658c5bd0b82)))) (q (q (q (w 0x112c2ae4cb38cba 0x4c43c94cb589aa 0xfd43a8876a996f 0x160457f84149973) (w 0x32ee0d88c1695ff 0x329a580cb010b05 0x32fe57f8cbd879e 0xe72660c4a30985)) (q (w 0x512661cc050e8a 0x154c3f34c099812 0x19843454cc58ab6 0x279c05a82ec998f) (w 0x2f4420a40b5937a 0xf642084cc98dd2 0x33361ae8a7c9997 0x1f9a667c9e70d29))) (q (q (w 0x2b2c2c94cd18862 0x33561c0871699a7 0x134c26a844b07d5 0x268a66cc01119af) (w 0x11742be4c5598aa 0x337632a8b8c99b7 0x112c66fc01507d5 0xe72670c4d309aa)) (q (w 0x158c38e4b95972a 0x26fc1784ce38ad2 0x158c3b54ce58286 0x3ac6334ce78ad2) (w 0x128c62f4c678a72 0x264c00f8c7698bf 0x12ac27f84d29327 0x295c14783fe98ef))))) (q (q (q (q (w 0x295e0dc8b131736 0x2c4e0e881cd05b9 0x16025cdc75307e9 0x16d2674c145060a) (w 0x2402675c4fd0c6a 0x173c5714ced8a6e 0xd741724cef8a6e 0x1d044de82ec99e3)) (q (w 0x175c3bd83a299e7 0x15cc279477b867a 0x2d61bd80b499eb 0x16d42d7828b0429) (w 0x279660289e499ef 0x157c08089d70b01 0x132a67cc4f309f2 0x17242c54cfb943a))) (q (q (w 0xdec05a8a4a8b17 0x292e50e84c4816b 0x12cc1e54cfd8afa 0x15f4503869099ff) (w 0x340e04881849a03 0x2f2a682c0a10181 0x27c05d4bcb8726 0x342623885fe9a0f)) (q (w 0xfd2685c5371355 0x11842c04d0d8eb2 0x50a687c483081a 0x2343e84d1180d6) (w 0x313406180c5013e 0x1c241004d138362 0x11341f54d159646 0xf041df840c9a2f)))) (q (q (q (w 0x103403583f49a33 0x2a642614d1b882a 0x336c2c14d1d8f76 0x347e1f7840c99b7) (w 0x348606180350181 0x1e4a691c20305fd 0x9540ef4d258256 0xf7407784ca9a4f)) (q (w 0x34ae35285b09a53 0x12da696c3390cdd 0x140c32644b781a6 0x12442bc4d2f8c7e) (w 0x34ce29f89ca9a63 0x69c0d2828d0155 0x34de3b987fa9a6b 0x31b624a8c6d1145))) (q (q (w 0x2fa269cc0590801 0xe43c84be980ae 0x1e7c4dc84e09a77 0x173c66986729a7b) (w 0x34f42be4d3f8672 0x350609384f69a7b 0x268c32a8b250ff5 0x85a592c53f068a)) (q (w 0x85e031828b0b5a 0x19326a1c0a10345 0x26e44d2464d8d36 0xa6c24b8c009a8b) (w 0x18545fe85829a8f 0x53c02a81549a93 0x2e3430d8d3c9a97 0x353e090814e9a9b)))))) (q (q (q (q (q (w 0x19ca6a8cc0d0b41 0x178c3454d538d66 0x17cc32e8a629aab 0x137c34b869508c6) (w 0x6aa6abc9b913ce 0xd841d840ab8156 0x356e3cf85789ab3 0x31020fdc1fb05c9)) (q (w 0x1a42d84d5d893e 0x16242ce4d5f8b5e 0x309a6b1c5cd1ac3 0x84c56e4c27851e) (w 0x19042f286649acb 0xf5458545e58576 0x2d8e5b1857c9617 0x359e31e85891abd))) (q (q (w 0x25a6b4c5f10d21 0x106c45c81050212 0x11943b34d6b8ed6 0x279c4dc85f107e2) (w 0x1d9e52e860e88cb 0xec26b6c9e70d21 0x2ffa6b7c1b9054e 0x35143714d7180e2)) (q (w 0x35ce3ad84129a8b 0xf546bacb61098d 0x28ee51d84c69aef 0x15846bcc4a71a79) (w 0x271c3394d7b8a56 0x35f629d85d51716 0x325619e8c950745 0x29fa6bfc10b09c5)))) (q (q (q (w 0xc761dd83b5063a 0xb526c0c5890c75 0x288409f4d838562 0x361603f81549443) (w 0x32a2645c5371915 0x361e17282df057e 0x135a6c4c0e9027d 0x14e42654d8b9b0e)) (q (w 0xdec4ec4d8d81d6 0x241449f8d8f8ace 0xf0c6bf810b0d36 0x2cd449f4d918782) (w 0x17bc6b34d939372 0x1f5c34b89291b2b 0x365e5e88801125a 0xb523dac5670f69))) (q (q (w 0xcd41d14d99950a 0x7ac1724d9b8532 0x367e07b82d49b3b 0x5526d0c1b7029d) (w 0xc741724da3836e 0x36962cd84d6863b 0x1e326d3c5590d15 0x6bc0aa4815902a)) (q (w 0xa5411088b69b53 0xdec5b483a103fe 0x1bb40a28067127e 0x1e040ea874b0e6a) (w 0xf0c07884c7150e 0x140c6a74dab877e 0x36be36087bc9b5b 0x13e26d8c1b70769))))) (q (q (q (q (w 0x13da6d9c4f708ea 0x36326dac63f09fe 0x2040a54db7943a 0x286c6c64db9836a) (w 0x112c26a4dbb8e86 0x32d42694dbd89a6 0x33ce679839c996b 0x6f40a74dbf8672)) (q (w 0x370e2488d189b83 0x3716327863d1259 0x24b26e3c63f0c9d 0xac43124dc996e6) (w 0x372e32a83c50786 0x13da6e6c6c105ad 0x13d26e7c4f300c2 0x192a6e8c13107f2))) (q (q (w 0x36ac41b4dd38c7e 0x241431f864f0a06 0x373a6d5cdd30d36 0x374e31f84ab09fe) (w 0x131c54c8dcb127d 0x372e1df83c301e2 0x13f253dc63f14f5 0x30344694dd58262)) (q (w 0x131c2cb80f103aa 0x370c3ae8a1b135e 0x13fc281891d106e 0x24a41e283bf0786) (w 0x2d341f485a09baf 0x376e2dd8c7e9bb3 0x164c6eec9b10c1d 0xf0c07884c69bbf)))) (q (q (q (w 0x303c63f4de1877e 0xf0449485bb081a 0x1c40a14c7f877e 0x37962b38a449bc7) (w 0x8a26c9cd930eb5 0xfe427e4de780f2 0x198429181649bd3 0x12ac2808a788a47)) (q (w 0x37b64fc83b09bd7 0x373a6f7c6310d11 0x1dca6e7c6270c62 0x4740a54df18562) (w 0x37d602b80829be7 0x17b26fbc4af09a5 0x16242d04df984d2 0x37f66cc84c69bf7))) (q (q (w 0x24c444082991a29 0xcf45cf40098012 0xac41bd82ec9263 0xa6c24a8614973f) (w 0x37fe13385ec9a2b 0x17bc6b38ddb1251 0x26bc4008691125a 0xf0426f8785165a)) (q (w 0x195449285670786 0x372434d893b127e 0x2cb42488d969bb7 0x141426f891d0f12) (w 0x365e2b383c30782 0x1a7c6c888371b8a 0x23b46e4892506f6 0x364649f8ddb120a))))))) (q (q (q (q (q (q (w 0x22da6e2c31f1239 0x103c2c48067010e 0x372c5e8892d11a6 0x322c41b8c7f0efa) (w 0xc7c327891d0a06 0x23b41df89330782 0x3644490863f124a 0x247649284910cce)) (q (w 0x187414b800915b5 0xdec3498cb30c2a 0x375c327400991da 0x359c490863f1abe) (w 0x1d8c3e980090bde 0x1d9439a875b13ce 0x364434d89051a32 0x24ec49f8491125a))) (q (q (w 0x264928dc9123a 0x3712482ca090d2d 0x162458c88d31b56 0x242dd88b71252) (w 0x23b448e893b125a 0x266c889211b92 0x1692476c55f0b01 0x1004279491d83aa)) (q (w 0x322e0de817e98ff 0x29aa68cc20d044d 0x2449b4d918a02 0x12c42b884f68013) (w 0x371610582269b57 0x24dc6e4c6410c9d 0x1d2c1d14dcb8012 0x376e08f80089baf)))) (q (q (q (w 0x98c3f083731b2d 0x35842d089251242 0x376c6e589330a06 0x24dc49f85890012) (w 0x364c6e14d97925a 0x24a41e183c10b76 0x29ec49b4d939b2e 0x24864928d931242)) (q (w 0x5426c9c20b0605 0x19040424d978072 0xc0415782d49b87 0x24dc6e180089b97) (w 0x38066e288b69bb7 0x241f6899f0072 0xfb66ed892d1242 0x2401c803f1c01))) (q (q (w 0xb041478246933f 0x82c0f3830305fa 0x22dc0048933110a 0x1fb41f4844d0b3e) (w 0xfb46b38589133e 0x22143208925125a 0x24dc6ed89210012 0x22160b1832487db)) (q (w 0xe72490c1eb1665 0x276c17749338672 0x13dc1fe8cfe933f 0x291a27bc64309ea) (w 0x17fa523c3fd013e 0xaf416e4cff850a 0xa7452c4ddb83d6 0x380632282fe94b3))))) (q (q (q (q (w 0x16c42d986431701 0xdfc1c08a629c07 0x14dc32a89ca9c0b 0x382601f81f69c0f) (w 0x202a705c36b10b1 0x19546804e0d8b12 0x2d3c6634e0f8a6e 0x3e404b4cc7848e)) (q (w 0x14dc5294e1181ca 0x6c00f87d89c27 0xbb2423c847002a 0x26e44de810b13b6) (w 0x385e18982469c2b 0xb5270cc7350f01 0xd1456647e38fc6 0x141c0a74acd8caa))) (q (q (w 0x79415282249c37 0x9543394e1d80fa 0x2714540834305a6 0x38862b38ab09c3f) (w 0x18f444c4e2386f6 0x389e59689a49c4b 0x159c29b89ff1ab5 0x223444484910942)) (q (w 0x72c0e485030a0a 0x389c3124d5b8caa 0x72c0e484a10ace 0x1cfc03f88709c4f) (w 0x6dc0aa8055022e 0x22444548d5b1b42 0x1b8239fc69b115a 0x14d429481110be2)))) (q (q (q (w 0x1ff42bc8a430d22 0x27fc3ba8e270f3e 0x72c00580070392 0x12842b3889d1102) (w 0x225470688708223 0x293a370c3ef175a 0x226437085350e2a 0x2b6c60e89a510f2)) (q (w 0x1cd450d89b908ca 0x71c3d587a10f3e 0x220400580070392 0x196c2508567113a) (w 0x160443e84910222 0x223444484910ace 0x1cfc09c85030a0a 0x21e433288748223))) (q (q (w 0xe8456d833706e6 0x71c3a587350746 0x1eac5bb46e18392 0x53c0d7884f0dc2) (w 0x20443846e18ace 0x544370829b1012 0x4446e3888d10fa 0x44644888ad0e7e)) (q (w 0x1cfc43e8e231159 0x1cd44018733165a 0x22440e481c705de 0x47c0908879111a) (w 0x21c2088c1110202 0xcfc5c646e19242 0x80c590473f8a7e 0xaec44f81c305fe)))))) (q (q (q (q (q (w 0xe4c5904e278c82 0x70e15d81c3113e 0x70e0e18e2710e1 0x31f244fccc3027d) (w 0x16ec2e78b911596 0x22b432a86e1112a 0xb7c19381c31152 0x124458041c38576)) (q (w 0x2c061c58d228dc3 0x19b2590c50509a9 0x22542e78c7d1596 0x330e1ea85969597) (w 0x330a532c13514c9 0x2f2a713c1cb038a 0xe2c54a4bcb8c8a 0x80c1c982fc9c53))) (q (q (w 0x70e0e188a49c57 0x13825a2c20f1689 0x38943254a37946e 0x38be08582ee9c5b) (w 0x13ba5a0cb4109c1 0x38b44524e3183e2 0x291e03b8a469c67 0x38d631d85a709f9)) (q (w 0x7240e3873115b5 0x2e2c29a87c09c6f 0x183c18f88891c4e 0x159c2b4888d0922) (w 0x28ac4018697153e 0x1f3c56d87330e6a 0x7240e38e370f72 0x199c44e8881045e)))) (q (q (q (w 0x1a6c43e837b1122 0x8be0e188791c66 0xdec0e481c716a1 0x31f430281c310f2) (w 0x359c719869b10fa 0x8be448822f0bde 0x8bc3de873515b5 0x7240e3869b10fa)) (q (w 0x8be71981c310f2 0x2d460dc8ba91011 0x22b444c822f1149 0x389e14289d2845f) (w 0x225471bc5891631 0x8bc44c8e330b76 0x2c14349422f90e2 0x11341f44e3986f6))) (q (q (w 0x2fea71ec0391c77 0x19c433683270b9a 0x21c40f58bef17f7 0x222429b89ab112a) (w 0x22b432a81c509fe 0x31da4d5c22f1152 0x26ac3274e3f8a4e 0x22b24d5c8910c7e)) (q (w 0x38bc4154e418caa 0x72425087729c87 0x2147214e458396 0x226431e8d0b1112) (w 0x70c43c81c9038e 0x1cd444889ab111a 0x72c2e785950f7a 0x390e11788a9038a))))) (q (w 0x354626183cf1aa1 0x38be0e481c71c5d 0x35443bb8e4113fd 0x72c0e485370942) (w 0x8bc45489ab111a 0x390c44a81eb1122 0x1aa3 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(4,1491011),(6,14794586003383372529668),(10,1053962173398220933),(13,1053962173398220935),(15,1053962173398220947),(16,702641815212294172),(25,126033025614159698469126149),(45,113260906021007),(52,1121523314164293729),(66,136905708183705),(67,76170960743396705706516616),(73,3579082725447514095624),(75,15089733908562725355524),(85,549707644132965457773498335366),(87,4686035998007800537158),(89,1481731012152557588),(90,4685896368825018220566),(94,7674552683927042113669),(102,12544200348019135275027),(106,100067639189659),(127,1703885830509216145507382959587332),(136,141303955529763),(158,31435023104297871358459912),(163,4686036000207494955037),(169,972883632652992648),(197,12148162733),(225,12282404899),(239,1315079681447600132),(240,1315106069726666756),(247,4503234732205480643327162018087054),(249,11363577184513824161817),(251,810742502202318980),(252,92919739514929),(253,8412562073858847604868),(254,1026919682631049348),(256,161631296610310),(266,819750800968704134),(267,131404995559591),(268,1035927981531652230),(279,16980025379),(284,14794766160564486242338),(290,1711436586065240109),(300,864788446912512165),(315,1396146124410445839),(317,8191061518541202309262),(319,129359121261711106125381646),(339,8633945523490613641361),(341,9076852027195366064278),(355,837769598330101906),(360,227799103071384261606796066828),(382,104465886920854),(386,2892057),(392,155039394127890),(395,9298023808193998979227),(398,77379886400860857574883483),(399,16711868629),(400,17181909175),(401,1108009767241474203),(420,117268165960611931365933084),(422,2515281252579394438835855339831324),(435,8633927506343123763357),(439,5132014196879643620484230245752977),(450,311992928795602618697247981602),(460,29319919473864323361112112),(466,68916667879346301945258068),(478,80273342496835),(483,887298196832829572),(484,896305396087570564),(485,950348591616016516),(486,124804368744580),(495,11953940565911115702276),(500,116561924366468),(501,125358017388676),(502,1253443),(506,1468220762757849094),(511,8633945525140149616802),(512,126457663250566),(525,15053020595190753755202),(527,923326993851793540),(529,139104933036225),(530,932334193106534532),(532,1031448573240713380),(533,986377388634980484),(535,119860593524899),(548,7600851279873414643848),(555,176478126571600),(559,14094897809210108289103),(562,15237582613719651319887),(564,103366241132713),(565,128452427041132916653998094),(583,193520556802125),(603,981902380739747991),(605,1878051627853299732),(612,227806659927749087301724176396),(631,1139536614974136484),(634,999917878962077846),(635,69823657410009289765077124),(637,37783433354957087375491120),(648,1585320401255923739),(650,968378385771675798),(651,126941712488478997090025498),(654,8633891475896837357725),(657,1139548704904274066),(698,122609909481627),(703,2629943),(707,222108060508226),(709,15436906723),(712,114852565098902885035974693),(738,1135037411916849288),(741,138555311210682),(751,13429788191944442740780),(754,1121500773102297223),(756,138554371768524),(757,130307430383788),(758,138554371571884),(763,1648386740299874350),(765,16040902862),(766,16040902830),(767,16040706222),(773,1585328098240086065),(786,1927607717301207090),(804,140754200223957),(806,1139547611432943809),(818,1121500773102297238),(849,14351864145614343290884),(850,1121523314164293758),(851,14499438098204019703812),(852,1031448573777313925),(853,226505905651804),(854,76473191982098992711655558),(855,14352044302795457003554),(856,14942159955973048942596),(857,209463475404880),(858,4612235516962065317968),(859,14499618255385133416482),(860,15385147558008749203476),(861,136904701567189),(862,138555177222336),(863,2398346959305255821320),(864,3547445),(865,8191075030989150511246),(868,3350793),(871,3318029),(872,67102467358087024095707278),(874,3252501),(875,1261054626585706501),(876,3186967),(877,4686035995257544867895),(878,3252503),(880,468427693735067656),(883,23019135070),(885,3514649),(886,3547417),(887,3219739),(890,3318043),(892,1261037034399662085),(894,3514653),(895,3547421),(897,3252517),(900,3252519),(902,3350823),(903,128452426897000134244352014),(904,14352044320389790793794),(905,188572754493520),(906,14499618272979467206722),(907,14905446625006743552034),(908,15089914065743839068194),(909,14794766178158820032578),(910,14942340130748496445506),(912,3579091736498750930966),(913,562996686222671901),(916,436899747094626324),(917,990912327162527901),(919,3449143),(922,3547447),(923,208915598762076),(927,4612235510914549817373),(933,3547457),(934,3187015),(935,3252549),(936,3252551),(938,218259769811010),(939,3318087),(943,3023177),(944,62870636653085369849487502),(945,3514697),(947,1724939137671037008),(948,124826092304153396034289690),(949,14610298737421724516418),(950,129661795582611912733114394),(951,80273342496875),(952,224307083763778),(953,1878068121400131634),(954,1896082519909613618),(956,2810165),(957,563000535318659117),(959,3579060210201847570461),(961,38386973864500975383478342),(963,180871340670984),(965,1441187619047702545),(967,1945622115810689074),(968,92368775725188),(969,1026900988382969956),(974,954843394345042004),(979,3579082725450198777904),(980,864771401797632064),(982,1134987379439861884),(983,80273342496894),(984,963850593599782998),(986,12987079838376353505309),(987,3449189),(988,3481957),(992,2515288693821595319438654726225964),(994,819735405523927094),(999,3481969),(1000,126453636186244),(1003,1477236208819634246),(1004,684627416702812184),(1005,80273342496864),(1006,810728206269186100),(1007,657604719426961424),(1008,8634116662475879710870),(1009,419245489656327939787882393938688118669316),(1010,1026920232789541001),(1011,136354073264332),(1013,2398355985748044693540),(1014,7268841412844082880644),(1019,1031445275444158597),(1020,1116993323170717828),(1029,1040455772025577641),(1034,1544768760739938326),(1040,38386973864497125750399014),(1052,1724912745834758166),(1059,981897982155882520),(1064,9445872513899271258316),(1069,77380587575316034992365765),(1076,1531332180906229780),(1089,12148048019),(1090,9224227824150620029075),(1091,125906229469331),(1103,2398355985746165415956),(1105,13577366645385034473489),(1116,983027757818548724375484547076),(1123,1711436586065633372),(1130,125352781979717),(1137,1720444882952634419),(1142,193529012559952),(1143,99517749076101),(1150,2213848007114865426452),(1154,4685968444013859700798),(1155,100617462030469),(1162,37782916814591228576940092),(1166,129757741613093),(1167,63777589254200074196631684),(1168,125906363785385),(1169,38386863152510234679238678),(1171,633896029395852146353091379345),(1173,9445602261084499468448),(1175,120960574963781),(1176,1711436586065338413),(1177,1441220604597878837),(1178,7047444454062500708488),(1180,136349240836228),(1182,126035128867289459990429732),(1184,2150145892881844370974053398265860),(1190,118761685950660),(1198,1121500773102272665),(1223,26297162157928486757777430),(1225,119860593524862),(1229,626473226892776360596723966005),(1230,99517413433477),(1231,103374594981762691779313686),(1232,103366241099909),(1233,1720444885033271358),(1234,1540282755446382614),(1235,779213455983091866),(1236,114860497212369227316109380),(1237,136903627546659),(1238,1720444882952806462),(1239,3416421),(1240,3023205),(1241,3468379737509561810952),(1242,11363577188362450542617),(1243,106115020243101),(1244,3383639),(1245,2810185),(1246,3383607),(1247,2547993),(1248,2287643992258225815572),(1249,3136225745947647483926),(1250,3416445),(1251,3121505),(1252,37783433354953239219109968),(1253,4612235516962065334364),(1254,4612235513113774637133),(1255,30225580658762184805892100),(1256,131401304367238),(1257,130857387319462),(1258,1265563178176757782),(1259,13023973324872827199510),(1260,12655038443398636167190),(1261,1540282755446104086),(1262,9445872506202152960213),(1263,1396149973036736534),(1264,864796143829500051),(1265,1531274456680013844),(1266,154485746286640),(1267,3383679),(1268,3137917),(1269,84122774044758),(1270,11363464594523139842073),(1271,990895282853224595),(1272,13134568226422339821604),(1273,1157564209166024768),(1274,1157562001754161216),(1275,1153060609405583580),(1276,1053948428495978658),(1277,3468402264857574031380),(1278,2531613),(1279,1860053722890649650),(1280,9261116804849248575650),(1281,1157562001888608320),(1282,2892119),(1283,3137889),(1284,210562987049040),(1285,3449141),(1286,226505905651792),(1287,117659019255903),(1288,235851754487888),(1289,176478126587984),(1290,141295700901952),(1291,2548021),(1292,13134550210373355077668),(1293,3416405),(1294,2892117),(1295,228704928890960),(1296,3394583752915957235732),(1297,9224480046622218576019),(1298,959367336481177747),(1299,4612235505416387600413),(1300,3579091739247999860806),(1301,3514721),(1302,2892097),(1303,2629941),(1304,1720444885033402462),(1305,3449173),(1306,25692699239112873404039188),(1307,115465033918161135642271766),(1308,1153060609606778941),(1309,881516070650823149021578166292),(1310,8523373159735077953688),(1311,1720444885033402430),(1312,3579091732649453518896),(1313,14093884496543291547703),(1314,14093884498192558989367),(1315,8523364128892497567879),(1316,3137857),(1317,1589821251701587988),(1318,4685968442362645954608),(1319,14462490561363849658374),(1320,7010469897823791005838),(1321,15385147558010427047996),(1322,16577429685),(1323,9445786914167115235473),(1324,8633945523490613698722),(1325,11363577185613537116185),(1326,3137905),(1327,170978420703280),(1328,1855538577518755910),(1329,2150158270771006118241827568320546),(1330,9076766458802244755591),(1331,140754200232119),(1332,12617949331),(1333,120960776331477),(1334,1153060604975915181),(1335,106115154387079),(1336,1107989974219931795),(1337,13134550210372348305444),(1338,9445872513898734067869),(1339,633901773306272447823716139170),(1340,1139529467276443805),(1341,16711868569),(1342,12617965749),(1343,1053947328648847525),(1344,3416373),(1345,136904701567129),(1346,2793781),(1347,25692699239113973116993556),(1348,2924885),(1349,257522057164249056065618214932),(1350,945853788819996819),(1351,7674638264415596716168),(1352,1071983718196240553),(1353,139100369076381),(1354,855784546259771542),(1355,3579082728199984545812),(1356,3514709),(1357,1107991623487602838),(1358,11342733448),(1359,1720444883154198590),(1360,116010759012502),(1361,9335052421375286984858),(1362,106113140965512),(1363,9224227824150620029085),(1364,15384967400829514850324),(1365,1040428282288341127),(1366,9224371956933029240979),(1367,869294245496037512),(1368,115465033918152339079282710),(1369,15237582613719651172374),(1370,8117414157133615865989),(1371,972883632921452680),(1372,85838345315539249942134796),(1373,968374537145335958),(1374,118208439959606),(1375,139100503318685),(1376,689133764974985270),(1377,170978420703292),(1378,1860016886029533206),(1379,3121461),(1380,37783433305389451108917273),(1381,8412278314642166218787),(1382,14020097521897922011165),(1383,77682671352606235182931997),(1384,1445688469291941908),(1385,12544348966810663952413),(1386,1724939137402404912),(1387,38388007008281438160666684),(1388,314474552304843223513463930918),(1389,11437553318590417354790),(1390,1121523316177813670),(1391,869298093920936096),(1392,4685765761687045423142),(1393,126034501659974905484714052),(1394,1535784652907249672),(1395,4612235513112969052196),(1396,8633945525139679756445),(1397,102767107247278954608328724),(1398,7896102784337878106254),(1399,1107994922022486151),(1400,12617949221),(1401,1387154318989631508),(1402,3449175),(1403,3137879),(1404,16711999704),(1405,16040648878),(1406,3449161),(1407,3837359668177857445896),(1408,9076667379610442653865),(1409,3837359668177857462280),(1410,3137847),(1411,38387896201690914952200230),(1412,129757741858885),(1413,12544240884268098887705),(1414,1477237858892283912),(1415,1607842246274088968),(1416,9298212981371668365508),(1417,12617949347),(1418,27649646686),(1419,7121298995898702102685),(1420,9482765990501683732649),(1421,9335106447525834768546),(1422,9482765981703577444516),(1423,1157564209166614592),(1424,1121513419298078873),(1425,14610298719827390726178),(1426,38388006895683748747452445),(1427,1589839396126556220),(1428,4612235510914415722556),(1429,76170960743396707854286981),(1430,3514711),(1431,1387141674270367780),(1432,13134635782615975370788),(1433,12282405028),(1434,12618144956902162448454),(1435,2793801),(1436,1535784652907266116),(1437,1121531561508503704),(1438,1121531561373794391),(1439,1544791851490902024),(1440,28412966863738020437475350),(1441,139102919516317),(1442,9076870067985376010415),(1443,1400671166997872710),(1444,9445602264932722991264),(1445,1441221704109449264),(1446,1139536614974398628),(1447,9335106447525364908189),(1448,12987377111136803209251),(1449,4685765758937930792998),(1450,1540314091997552710),(1451,12148162621),(1452,118761551708253),(1453,1396149973036736550),(1454,139100368961693),(1455,633896029395829624506663829661),(1456,12581165904211053658180),(1457,4686022487209388245054),(1458,881490688558545369535118876740),(1459,8633900483645847994530),(1460,11437553318590417379366),(1461,38387896201692564219641894),(1462,9335160511064878760114),(1463,12544222866021097578525),(1464,3394583760612538630164),(1465,17181909223),(1466,1711437685778513980),(1467,23623114846),(1468,194068164886588),(1469,3579091739246523301948),(1470,1026926273861558336),(1471,187473242865756),(1472,117661570228358),(1473,1026920778988101686),(1474,1540282755446382662),(1475,102767107193236858792738836),(1476,2398355985748044693524),(1477,23623114844),(1478,4612235510914550038588),(1479,188572754493532),(1480,1711436586065633340),(1481,9076870067985174544455),(1482,4612235516959917588540),(1483,9076838540034976899143),(1484,107598382910851809831845897),(1485,1765458338164301830),(1486,3579051200253008257049),(1487,11437553318590417379350),(1488,8781474434586324025489),(1489,1387155418031349785),(1490,9445786914166779691165),(1491,153941761531912),(1492,193520556818449),(1493,1531279404817883156),(1494,1531279404817883218),(1495,810733700538114069),(1496,3121493),(1497,567044848352607465658708041748),(1498,1153060607593250997),(1499,14647012050793696116740),(1500,4612100396326377136148),(1501,27808430157955459302195208),(1502,3837359667078345818120),(1503,8191210155471317213334),(1504,841876607301413200737071677508),(1505,1026919676791791668),(1506,4612100396326712680473),(1507,1026920776303419446),(1508,14020088513049064480837),(1509,127005875388591),(1510,3394583752915957219336),(1511,1121523315170803797),(1512,3481929),(1513,3579051193653321211912),(1514,118211795779737),(1515,103366375415972),(1516,13134969046789176180772),(1517,103366240837765),(1518,1108012517094375535),(1519,70730683680981960566825122),(1520,17249042497),(1521,136904700829761),(1522,8117414171977224265868),(1523,12617998517),(1524,1108012517093875847),(1525,27918082140),(1526,1031448570488758405),(1527,25569271900),(1528,563017030879158364),(1529,37783433354950489835978772),(1530,940942028867007175288410374204),(1531,1531332181376016466),(1532,124807187701924),(1533,114856402287417231468871772),(1534,3023201),(1535,1477237856945709064),(1536,3984965147614998298672),(1537,454916894853079110),(1538,3449113),(1539,9224371956933029675165),(1540,176473294143496),(1541,2531609),(1542,15235195044),(1543,2924873),(1544,102770058244436240212721684),(1545,2398355979149095649300),(1546,38388006945228844220153904),(1547,8191210148874247389329),(1548,4685909894469455069254),(1549,871612556682188538033276657684),(1550,12618144956902162473030),(1551,6715317457704702353462),(1552,153933305774085),(1553,153935184863237),(1554,125906229543045),(1555,1108016912255041711),(1556,9335106449725394895010),(1557,1040435979809628310),(1558,999899734335553686),(1559,9445602261084432236694),(1560,13134824931601100324932),(1561,63478101351928034480901809468806398031),(1562,9113664467040757555333),(1563,106115154362518),(1564,1135032458745126981),(1565,1032498818955718821412696924228),(1566,130307430383781),(1567,9445872512250003554485),(1568,9076766473646993752159),(1569,119988322814686348131360772),(1570,15053020599039849799746),(1571,1139540462862303411),(1572,202317321011248),(1573,118209446625427),(1574,118209647976595),(1575,212945636025510543657585917956),(1576,7121262956098378498064),(1577,1010197459362789713817104908354),(1578,4686035998008270356542),(1579,572010485097603134),(1580,1396149973036482579),(1581,1396149973036507155),(1582,1108003718786638002),(1583,1531277205727518788),(1584,1585336894333083677),(1585,1585336894333083733),(1586,130307430523052),(1587,38386973864499874327928857),(1588,864779643436367888),(1589,125358017388709),(1590,37782769240625443418284040),(1591,136354408882380),(1592,74962477587087005037723798),(1593,1002751380351690879196421210116),(1594,14094708658021262041135),(1595,136903963369685),(1596,1657454962383061072),(1597,53199119357155448965890183),(1598,1603406818918072355),(1599,609136020754362200886062203014),(1600,1585335794821406800),(1601,1711437685778587708),(1602,1711436584052031547),(1603,136353871487108),(1604,1720444884831576111),(1605,8117436690524915581081),(1606,1720444882952527919),(1607,210015244607550),(1608,1603340298196131876),(1609,1139542110049312935),(1610,14020966716625669070893),(1611,1711436584052072507),(1612,940942028867007175288410570820),(1613,56494340006368608041272482465790869508),(1614,119687567288490562035482690),(1615,1139516820879220900),(1616,1382790497486574173689316830798016512346079236),(1617,9445872497403912167588),(1618,210015244607582),(1619,120960709206212),(1620,108312969494662),(1621,8634103167071704154212),(1622,1720480069539807326),(1623,14647102133781695447046),(1624,1603340298196131908),(1625,1720444884026376251),(1626,9298140916629932490908),(1627,8412683654554367066212),(1628,262470492332633250670230126598),(1629,8191210148874046062737),(1630,120960709206085),(1631,544758604907153010367893471240),(1632,1531274456948449348),(1633,13134550210374361849892),(1634,1139547059999326365),(1635,626468995135826796303411855517),(1636,1265568675265019912),(1637,12101532542244747280389),(1638,106115154485405),(1639,1860056473280430142),(1640,136354073264205),(1641,14056905430107817787460),(1642,1000293939048353528887267131426),(1643,1026939476592181380),(1644,1026939476592181395),(1645,193520556802127),(1646,4686035998008270356540),(1647,8634103167071704154309),(1648,70730573144656898594324686),(1649,122408425186410819356295234),(1650,2287643984011888607240),(1651,119688342092277903713206338),(1652,3579091732646768836616),(1653,74357461301979076122427542),(1654,9297978721614351212598),(1655,126035128849273411945013316),(1656,106115020128413),(1657,2398355985748178911254),(1658,9076770979996205965510),(1659,74357461319984127709347974),(1660,40878142403238244656329589621535522871),(1661,1589821251701473300),(1662,3579091739247865643028),(1663,16040706225),(1664,4686022494356415168604),(1665,8117490733720645378193),(1666,7674638264415596716172),(1667,6493974569610130817159),(1668,16040730798),(1669,563005485268770852),(1670,1837515932202229766),(1671,12987985065750416711748),(1672,153933305790471),(1673,569517405508739995735025655944),(1674,1657385142991724561),(1675,130307430326404),(1676,1040424433662099591),(1677,812187197062818173496804802585),(1678,1607835650211070020),(1679,1477290086164463684),(1680,7674638256168252850309),(1681,9076653868811560542377),(1682,8412683654553561759844),(1683,1315111018065862660),(1684,12544240884268098854917),(1685,75264709141078651300274302),(1686,14020088513050138124341),(1687,140754200223897),(1688,193520556818524),(1689,4612235516962065334301),(1690,67102983767830900373586054),(1691,1724945734069534770),(1692,126457663250569),(1693,887301495367737478),(1694,3579091739247999860758),(1695,309516445619338755318233964597),(1696,74357129233564152391721113),(1697,7010550965915685666961),(1698,1265563178176782358),(1699,3984965147614998175761),(1700,4058752123909836505136),(1701,118757994471559),(1702,37782510954696409709248534),(1703,118761685516441),(1704,9187293793155623329827),(1705,4612172460519632535612),(1706,9335178527112722612397),(1707,4605276764553147228974948024151162194055495714),(1708,7121298993149721706653),(1709,75263638847059226436313123),(1710,9076766467046702309459),(1711,9187586565073077551201),(1712,129757876101316),(1713,127008962543725),(1714,9187519006128649724039),(1715,1121527164602982497),(1716,1720444884831944783),(1717,465523892125557326400555437714272176775172),(1718,1860056473280561246),(1719,70729281746455554384216209),(1720,1477237856945774609),(1721,1855540226450571272),(1722,267426484283635822124312592404),(1723,32644834507279763442909204),(1724,3579091739248268337174),(1725,563003285842878486),(1726,68725986926652),(1727,12617964804669589348377),(1728,9224480049372071608498),(1729,1387141674270367764),(1730,972870438983245957),(1731,108314513285254),(1732,1261037034668236822),(1733,8117526774614171492486),(1734,12544222866020157857817),(1735,103670074941846170930438166),(1736,120960709206169),(1737,9076838516396282683542),(1738,1121523316177100897),(1739,972885831676248197),(1740,1535760461839351828),(1741,175926222954541),(1742,125906699329705),(1743,11363577188362316300317),(1744,118760209064086),(1745,118760209064072),(1746,8744788136213570273445),(1747,9335178530960543547549),(1748,118757793144968),(1749,1108005919353659542),(1750,136903627374745),(1751,2924853),(1752,1153027620231151769),(1753,9076770979996205965462),(1754,9187478466036428849302),(1755,13023838211936606199833),(1756,92919001432209),(1757,11843246591219194896409),(1758,118761551708365),(1759,37781330218940160975192086),(1760,972883632921452694),(1761,136903493345433),(1762,1040432130579267720),(1763,16711876823),(1764,16711876791),(1765,762645420148287538240942415892),(1766,1950087779065298964),(1767,1130525566757953671),(1768,999917878962151559),(1769,1121518367436087431),(1770,9076798001593970114695),(1771,238048629981232),(1772,9335083949870743322756),(1773,1031427681311695017),(1774,1607845547359404112),(1775,33249445004552116728627268),(1776,1531270607046877209),(1777,153933305790481),(1778,115457101809195093984813111),(1779,792726454291079303),(1780,74357129229057803783684231),(1781,1139528917520195737),(1782,70729281737441757120184480),(1783,1153060607593439420),(1784,15385134050509878386741),(1785,87971198992519),(1786,752184710319382660),(1787,120960776315027),(1788,138554371571853),(1789,127008962543780),(1790,25692699239116721896177684),(1791,138554371571901),(1792,1040435979809603750),(1793,8781690634858308878470),(1794,21103644591356310488466181658901839906),(1795,4686036004055785652309),(1796,887308094182588581),(1797,9334917296341484306460),(1798,1040457421293019305),(1799,4686036005155297280085),(1800,123615801299355078483943430),(1801,15385147560759206117436),(1802,15237433991081979469849),(1803,8633936517940425097378),(1804,2793783),(1805,9150548947439166103702),(1806,779215655408902277),(1807,15385147558008279416877),(1808,115465033918153988346724374),(1809,945889557857517472536567668758),(1810,16712130595),(1811,1040429932092973222),(1812,869295345141883030),(1813,100617059377302),(1814,17181909027),(1815,1396163716931936281),(1816,1139536614974202029),(1817,2097187),(1818,5071211539654087130735539062718614),(1819,9482765991601396687017),(1820,11474446838077608960055),(1821,130306356584580),(1822,130306356584585),(1823,136903627808861),(1824,8389615651),(1825,1121495819997716515),(1826,1878068120661958691)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2711032,get4 s2711032 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2711032 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x214723c62d05c1 0x1a446ca88989c93 0x159c39a88031c97 0x71c456865505de) (w 0x224411788a90392 0x21e44d5888d0216 0x2224724882b0386 0x390c44a81eb1aa2)) (q (w 0x390e2b386909aa3 0x35444384e4d8caa 0xaa458b884e9aa3 0x2ea45fd88090a7e) (w 0xdcc43881eb16a2 0x1cd44e28a2b05e6 0x392c40187fb1002 0x20ac08585bb112a))) (q (q (w 0x7240e3864f1ab6 0x19546a881c310f2 0x22342b3822f1152 0x21f2404c8911356) (w 0x7240e3880916d6 0x22a432a81c310f2 0x26ac4468567045e 0x70e4568e251122)) (q (w 0x160a117c53713c5 0x11342e248098926 0x37b24d5c59f0b42 0xd3c6ed49e3836e) (w 0x70e0e188a4962f 0x16c45a8c4771701 0x48c03c814a96d7 0x15e45038e4a97f7)))) (q (q (q (w 0x17bc3074d519596 0x22643ff8d670f9e 0x35443358c7d1c96 0x22545048e4a98fb) (w 0x12442b38c7d0b76 0x7141698891115a 0x70c43a89af1502 0x31f672088a50392)) (q (w 0x2126adc20d1701 0x37b644488a51c4a 0x1cf41c1810b133d 0x14ac29d83970e36) (w 0x354434f89a30be2 0x71c32a85671c9a 0x227444082370466 0x1fec3c2872d0cce))) (q (q (w 0x12443258ded1056 0x229463e8e251122 0x39344564233915a 0x16ec44a8d670bde) (w 0x229463e87fb1122 0x2b2a119c8990466 0x393472585790c0e 0x1fec3d086550ace)) (q (w 0x224445682330a6e 0x8dc7208e44846f 0xbfa119c8a50466 0x285c71742378582) (w 0x70c43a81c514b6 0x1cf636082d28c0f 0x285e22a82690bd5 0x20aa247c535091d))))) (q (q (q (q (w 0x70c43a8ba30222 0x31f62848dc89597 0x136c415860710f2 0x38cc08888a50972) (w 0x1a6c7164111914a 0x135a303c2331152 0x15646d38d518c62 0x17341938337109e)) (q (w 0x165c2ca82d3079e 0x21d40e581c50392 0x26bc3d586c10386 0xfbc59a41c58f42) (w 0x22547258e0d0c36 0x222444c81c50393 0x159c303887d0222 0x224411988a9115a))) (q (q (w 0x4463cf89e71372 0x4442dd81c91131 0x1e7c4dc89e710e2 0x1244410858110f2) (w 0x21f44568567038e 0x2a3a088c8910c0e 0x196c3b941c5853e 0x116c30d8b348393)) (q (w 0x19145a241cb88be 0x117e1608aa68467 0x28da088c1111149 0x3582303c4e5172e) (w 0xc7c4464821879e 0x14dc5dc484f8222 0x4446e3888c90e3 0x2da46578ce690f3)))) (q (q (q (w 0x4fc2c08535115a 0x20ac07884911716 0x71c43c85031122 0x2274440800b000e) (w 0x44444681c310ea 0x1c7c4de884f1112 0x1e3938a2b0dd6 0x132c1e78d611131)) (q (w 0x193c281882b01e2 0x19b42e685cf112a 0x22a444886550a6e 0x18fc716869b115a) (w 0x213c4448111111a 0x1c9c54c81c310ea 0x1c43e86c10fea 0x213c5658888800f))) (q (q (w 0x2e8c43a400b800e 0x1c42788890386 0x444697888c800f 0x2294003882b0016) (w 0x2e01f83e8800f 0x18ea088c0670829 0xc8c06a815f0b96 0x71e1f688368387)) (q (w 0x1d521f6c3c50b0d 0xf143b84587878a 0x1d5622a8df8878b 0x71a3b8c4ab1b69) (w 0x18f46af482b9bc2 0x213e31e8d80906f 0x291a43ac64714c9 0xd7464548798262)))))) (q (q (q (q (q (w 0x22062dd88a290fb 0x1dea3e0c5bd0f81 0x16ec636477b8532 0x11962b684649113) (w 0x126a446c6431c69 0x16da24dc49d083a 0x336224ec5b30c52 0x121423245b3895e)) (q (w 0x16de0f18c9e88cb 0x224629485350835 0x225600380e718e5 0x1a3465186311b49) (w 0x22661b585590d12 0x18c426b803f1a2d 0xdac53a8ca30d1a 0x285c0c2489d8ab2))) (q (q (w 0x2c8a452c68d1147 0x95c13e830b0b0e 0x1cdc33689a30d22 0x2cb44e287731002) (w 0xae408689a50f0a 0x2c8a454c0070942 0x1a4412b827d0616 0x200439b866d1346)) (q (w 0x138c3c28b2d138a 0x1b5435183f3021e 0x1c17380090da6 0x95c1858cd48dab) (w 0x200439b866d1346 0x1c3c28b2d138a 0x19b412b8b22915b 0x27fc3fd87e9194a)))) (q (q (q (w 0xba418583810ee6 0x5a43b64a47800e 0x1cdc166841b01f6 0x1fec40089c50ee6) (w 0xfc41e28a470d2a 0x1ac404b88ad09be 0x24087810b176e 0xb3600386d505ce)) (q (w 0x1c7428b816902ad 0x268c348830b0be2 0x271440086f50e6e 0x1e145968af5115a) (w 0x2445482cd134a 0xf5c1ea84a105ce 0xf144ff416987a2 0xfcc08682e9012e))) (q (q (w 0x279c26f84e11346 0x1c17380091372 0x19c40b484c4859b 0xf5c16687e90eee) (w 0xf120b4c4a107aa 0x95c31287190b9e 0x19c4174830b0702 0x13844d18ca50cda)) (q (w 0x2a644dc89e70fe6 0x12840b484c30eee 0x77416b4169800e 0xba657284c2859b) (w 0x267a28bc44d0d19 0x2242312c9bd1372 0x1c5d684c71c22 0xb5c6d785968dab))))) (q (q (q (q (w 0x1db66a2813e8deb 0x22a6185830d05d5 0x22b624885cf1aa5 0xdc3f280790795) (w 0x32aa3f2c1cd0c72 0x414270497792ee 0x1e41048226933f 0x2e2c49e87a0948f)) (q (w 0x1e6c2b7493d8b9e 0x17442c9456f8e2a 0x5923cdc61f07a6 0x29960d581ad035e) (w 0x2a3e08682b905dd 0x286c2a08bc90985 0x9e42fb4acb938a 0x1a8c36980fa95cb))) (q (q (w 0x46c0a740fb800e 0x2e5e03f8da2968b 0x1a741dc898b14b1 0x27e25d1c35f0026) (w 0xaf45d14c6d9316 0xb941ad88ef18da 0x102477c01303d2 0x6dc47740418eaa)) (q (w 0x135a477cb970a0a 0x107c21583c70aba 0x2e5c02f8226972f 0xb840e88639057e) (w 0x135a5d1c35d06be 0x14fc6a94c6d87d6 0x47408b8b9698e7 0x2e8c0e6835d06be)))) (q (q (q (w 0xf2a645c8ef0292 0x73464584af023a 0x2e8e0a488ef1746 0x18e45cb80791549) (w 0x221c0f582e103a2 0x2e8c1ae835f11de 0x7343f28b96954b 0x265445689788fcb)) (q (w 0x21aa5d1c35f064e 0x14fc4ca4c8b86ba 0xd7c5528ba31916 0xa744f14aa58a0a) (w 0xb940f18b130486 0x262c1234243954a 0xb7c15e8b130486 0x141455282e503c6))) (q (q (w 0x2a9610282208487 0x25b2598cb311721 0x1f92121c2430a0a 0xd7c47782291bce) (w 0x5523f2c1eb06ba 0x1f925d1c3a9043e 0x90c5d181eb0b66 0x296455282468fcb)) (q (w 0x32d45cb842d00f2 0xd740e88639057e 0xb841ad835f069e 0x10b612188ef05ca) (w 0x10b4121821d1b45 0xf1c0db8d4a954b 0xb7c31c82bf09aa 0x10b40e6824311de))))))) (q (q (q (q (q (q (w 0x23be2f782928487 0x10b455287e50485 0x15e450289a48487 0x43c07d442d8a6e) (w 0x185207dc10b021a 0x35a23f2c26f04f2 0x93c3e04a058c36 0x385a3e0c60f0c2a)) (q (w 0x5f40bf828d04ca 0x44a132c1a704f6 0x44e17682eb009a 0x13d2552c8870b65) (w 0x1a5a5cbc05500b2 0x174c5314ad595aa 0x1c2cb8595087a 0x196c2b58690887b))) (q (q (w 0x15ac2b68a629747 0x18d426b4c8b800e 0x160421a857c993f 0x1a8e00386a29957) (w 0x1a9a006c0070019 0x1c4a046a7800e 0x25e00380969283 0x1ac25dbc007176d)) (q (w 0x1c38b46b1800e 0x1c6600387188e2f 0x1aba591c0071645 0x1c35b46af800e) (w 0x8e600382388d6f 0x326a45cc0071171 0x1c6274c9b800e 0x298e0038a62989f)))) (q (q (q (w 0x32821a6c0070699 0x1c07f4ca1800e 0xe16003838481ff 0x355a621c0071885) (w 0x1c6b54caf800e 0x33660038e0499ab 0x38423f1c0070fc5 0x120c5314007800e)) (q (w 0x355e19c8b749a8b 0x357e424850112bd 0x357c27f85051079 0x35a631e88f89abf) (w 0x164a6b5cdc90c9e 0x20440f4da387a6 0x140c41d4da59086 0x1c2c1004daf9286))) (q (q (w 0x1c6c3cb4db58d62 0x37b635887169bc3 0xc0a6d7cd5f1b5d 0x3c45c44df993a6) (w 0x162410585b09c0b 0x385e01489ce9c23 0x2b52712c56d0d2d 0x124430a4ad58922)) (q (w 0x15842948cfc9c5b 0x38ce31e89869c5f 0x1f6a71ac10b0ed9 0x25ac00f80150036) (w 0x391604b841a9c83 0x392e24183f10819 0x298a225c44b0a2d 0xdc11145178bb6))))) (q (q (q (q (w 0x3a442e4e4f8452 0x9a413381849ca3 0x2f7e0e78bde84d3 0x2c3c2c94e53893a) (w 0x35c2908164961f 0x1c443ca854881af 0x13dc20084f48a43 0xb5401689ce89eb)) (q (w 0x1c1e2454985a6 0x1a9c5274e5587e6 0x8341fe85b4949f 0x15843b54e578c86) (w 0x80c5b34e598aca 0x2d9e32082fd0602 0x39126cfc3371b3d 0x19146c94e5b87a2))) (q (q (w 0x18bc31b83249b27 0xac408582ec9cbb 0x2e005859e9cbf 0x268a730c6451c21) (w 0x1645c04e638ace 0x37561fe8dd49ccb 0x16e2733c2790401 0x159c0b44e699702)) (q (w 0x1bb40a041698caa 0x374c2558c7e9cd7 0x175c5314c7f8c7e 0x39b608586249ba7) (w 0x2d52737c10b09c9 0x35fa5aac30707de 0x1672738c2ef0c46 0x1dca704c59f1c12)))) (q (q (q (w 0x43427045878b0e 0x130c01780fa9ce7 0x159c08580b49ceb 0x171c41b898a816b) (w 0x1f5a2e3c96b0b92 0xb40ef45c987de 0x25ae090814a83bf 0x2dda4c5c12705f9)) (q (w 0x9f45314a2d945a 0xca419a87189cef 0x39ee517839a9cf3 0x2f122e3c5c71301) (w 0x45c6dc49818a6e 0x4cc55084fc978b 0x39fe31682dc9cfb 0x1ca2200c0630801))) (q (q (w 0x140c6e44e8187aa 0x2b0e5618e5e9d07 0x363c4ed88390d2d 0x3a162b3810b06f6) (w 0x164a743c1ff16d1 0x159c2bc4e898f72 0x2aa2746c4911d17 0x303c2064e8f81e2)) (q (w 0x17445314e918b26 0x30241d14e938ba6 0x27644ed88389813 0xdec0858a451073) (w 0x3a5e5d88bac9d2b 0xf542634e998cda 0x39ba74ec0f11d37 0x40c09f4e6f8ace)))))) (q (q (q (q (q (w 0x165c69385929d3f 0x3a8606e8e449a4f 0x3a8e07883d51551 0x33061ea852f1981) (w 0x2a323dfc6af0f7d 0x3a9625782c30252 0x19b2753c3771965 0x25a754c6570a1e)) (q (w 0x19ba755c1050212 0x2c8a756c6590662 0x14fc2be4eaf8be6 0x336462182ec9d63) (w 0x1240238e709d67 0x1adc3834e718216 0x3ade21a86169d6b 0x3ae622e84610819))) (q (q (w 0x1c5a75aceb50401 0x2b2a75dc37d06ee 0xf40c24acb8942 0x3afe03f814a9d7b) (w 0x298a760c10f176d 0x1b7a761c379091e 0xfa236fc113001a 0x95c30b4ec58072)) (q (w 0x30ee1ea8c3a84af 0x2eda763c3d51431 0x117430a4ec981f2 0x1e5c2a5445d88ce) (w 0x330420d471b8e36 0x33061f98797812e 0x1a4a705c35f1c15 0x10140a04ecb86f6)))) (q (q (q (w 0x5740d14ecd89c6 0x128476684c69d9f 0x106c1f980969d9b 0xd2c11c87389da3) (w 0x1954565841a8473 0xb6a1a5c56b0ada 0x391239cc33503b2 0x16d2565c3d707e2)) (q (w 0x32b41804ed38426 0x91a656c6270ca6 0xc0c1c3838b039e 0x391276ac5c70602) (w 0x150e07a85310a86 0x3b5e2e185c113fd 0x3b6622d84630c1d 0x106a76dc3d10835))) (q (q (w 0x1a5c34a84630cb6 0x395432d89fe9dbb 0x12841ea83d11596 0x1e5c1e24edf81ca) (w 0x27c0324797812e 0x1e541f887109dc3 0xfb22a5c43b0a96 0x177a1f6c3f10e3a)) (q (w 0x14bc3b547118882 0x3b6c26147958a82 0xf441f98aca9db7 0x1c6c2208eb69dc7) (w 0x27fa22ec45d0a1e 0x73c17f42cb8596 0x22c0b6450f83a2 0x3ade071854282db))))) (q (q (q (q (w 0x7da62cc10d18b1 0x5ac1ce4ee58bc6 0x91e2e3824682d7 0x2caa4fcc5c713f1) (w 0x171c3f04b2b8b8e 0xaae2e382aa8fc3 0x21a5d2c5c71749 0x171c5a740878b8e)) (q (w 0xd9e2e38366969f 0xffa588c5c71621 0x171c57443ff8b8e 0x1ab62e386ac95d3) (w 0x29fa5afc5c716bd 0x171c6144a7f8b8e 0x2c6e2e38b1a9853 0x249a00ac5c70029))) (q (q (w 0x171c53b49278b8e 0xa9e2e382a694ef 0x7a00dc5c70035 0x171c670401f8b8e) (w 0x337e2e38cde99c3 0x295a28ec5c70a39 0x171c6b74a578b8e 0xc762e3831c9adf)) (q (w 0x331a52cc5c714b1 0x171c1324cc78b8e 0x278e2e389e284cb 0x394a5b3c5c716cd) (w 0x171c5ef4e538b8e 0x71c0648a4e8b8f 0x3b9e0db883e97bf 0xbf2774c0150fb9)))) (q (q (q (w 0xde438b4eeb825e 0xd2635783489ddb 0x1f122b7ccd90add 0x201a357c015003e) (w 0x31a663481b90366 0x3ba600f801b1dd1 0x27e4777ca590761 0x5400f87909de3)) (q (w 0x3bd652c83b89de7 0xeec1da838714b1 0x30a452c892a9def 0x20ca495cef706a6) (w 0x19ca77bc8cf01e2 0x18741694ef98672 0xa642e986169df7 0x1524125839a9dfb))) (q (q (w 0xcd438b4eff85a6 0x3c446d4f018652 0x3bec3384f03907e 0x43c1f984e29e0b) (w 0x7440e682e09e0f 0x20a407b88309e13 0x3c44204f0b975e 0x2442f54f0d91ba)) (q (w 0x17ae0c2868b011e 0x3c3e00e80130f89 0x56c12380950f89 0x3c3c0c2817f02ba) (w 0x3c4614d80729e1f 0x201a789c1af10c1 0x386a403c1af036a 0x6bc4294f15835e)))))))) (q (q (q (q (q (q (q (w 0x3c662e785989e2f 0x2ea78dc1eb1bf5 0x6140c88b4f053e 0x2ea78ec08d02fa) (w 0x383446f4f1f8142 0x2d3c7874f2187de 0x5741234f0f90f6 0x6140bf808f1e47)) (q (w 0x47c70d4f25969e 0x3ca60f58bd69e4f 0xe461c98391048d 0x3bba795ce0d130d) (w 0x2ce42634eef82ba 0x1a2c22a809a9e5b 0xb9431981e30bd6 0x268416f8d9d030a))) (q (q (w 0xa8c6ac4f2f86d6 0x3cc677184de9ab3 0x22c25efc0f917bd 0x3cce4598853157e) (w 0x19279ac4971021 0x8279bc205014a 0x8600a801f0036 0xb4a132c15b04c9)) (q (w 0x2d6a79cc33503b2 0x17de2fb8ae506f2 0x1aba572c01b1de5 0xcd44e746af8036) (w 0xe1c1234ef38062 0x3cee1ee8e44870f 0x3cae1f78f2b11a9 0x80279ec2bb1b25)))) (q (q (q (w 0x2a3c62c8f3f84ea 0x3d06777817e951f 0x37c0778f07012d 0x3bc60ae8ef09e87) (w 0x82c405863705fd 0x5fa7a2c38d0c8a 0xaa404d4f479de2 0x3d1c0bd83b108a6)) (q (w 0x3b6a04dcef113f2 0x37ca229ceb7012e 0x45c1324df380f2 0x3d4071845284cb) (w 0x3d615189f881c7 0xe1a229cdb10776 0xf5c72d43878716 0x36c638682008717))) (q (q (w 0x396e094812f0fb5 0x3ade06f80ef012d 0xe2a76dc38b098d 0x17cc3494ef1877e) (w 0x3d2600e82649e8f 0x38420e4c3c50391 0x38463228e0d15f6 0x3c3a790cf211785)) (q (w 0x30da787c207041a 0x3c4c0a54f4b839e 0x2efc1234f4d81ee 0x2ba47774bbf8722) (w 0x3d3e644839a9ddf 0xed2308c5f30c21 0x2edc3ca4f519852 0x131c26180e501f2))))) (q (q (q (q (w 0x1adc39d83829ea7 0x3d5e0fe82229eab 0x14a47714f599c9e 0x3d7612881e09eb7) (w 0x399e5ad8e670d2d 0xf541c580970391 0x82c4bf41c987ae 0x3d8614e8ae89ebf)) (q (w 0x21da7b1c36714f9 0xaaa7b2c1cd1666 0x25b446d8641023e 0xe446914f679eca) (w 0x190416f818b06ce 0x4a449c4d238576 0x96c1114f69825e 0x269c04a817b1ed7))) (q (q (w 0x190417f83910326 0x269e09781290fba 0x16d27b6c20b11bd 0x3dbe46f8b6b96d6) (w 0x3dc62da8afb0b61 0x3dce43580eb1091 0x20fc69180eb10c1 0x3d947b3896d11b6)) (q (w 0x173c5874f678ace 0x8a42c283ef00ce 0x25f44c385b11ca6 0x309c17f828311aa) (w 0x62c1b383550406 0x24844cb864105be 0x2bbc2da43558576 0x3dd66918996961f)))) (q (q (q (w 0x1852020c0410b49 0x3dd44744f7797fa 0x3ac4264f759eca 0xb9c1558ac110de) (w 0x265c3208b3303d2 0x3d9c7ba88e91583 0x3cf44c14f679eca 0x348a79ec9071ed2)) (q (w 0x14dc4304d239eca 0x25ba7bacb750a8a 0x20fa7bcc86d0f6a 0xbfa7bdc86101d6) (w 0x3de458d82030726 0x27143cf8d231eea 0x4044d287851372 0x190416f82ab064e))) (q (q (w 0x3d9c7b282bb1e7a 0x1b9e37389a48727 0x3c8457f4d238202 0x6bc0a580671606) (w 0xa3c57d4f758922 0x2cf27bec2fd1ef3 0x12e446d8d231eea 0xe4c47286411ece)) (q (w 0x286c79084c2967b 0x1ed429c87a11832 0xe4c59e885511b6 0xd544cc43938942) (w 0x34c1e54355957e 0x2b022c5c58b0c76 0x3d941c988e906aa 0x2eb45d888c686ab)))))) (q (q (q (q (q (w 0x2b0634d83208727 0x292a59ecb0107fd 0x292e25087b50a72 0x22261ea80711111) (w 0xe42691c12f0f5d 0x162a790c2bb0316 0xbfc101820b1402 0xb7c0f48f210bca)) (q (w 0x190415d89211666 0xaaa2c5cf091e7a 0xaec2c58303039e 0x261a2c5cf3d0c82) (w 0xaec59e4a018416 0x159c29b89fa967b 0x6344d34f2191b6 0x239417b82fb10ee))) (q (q (w 0xa1472742f78b16 0x4bc3ee88df13a6 0xb0c2c58877048e 0x97c7b542fb8582) (w 0x239432082ff05f6 0x239a17bc2f70b16 0xbdc1018b4f1e42 0x4042c5887706aa)) (q (w 0x5ea17bc58b11d2 0x64c0c687dd012a 0x21dc09781290722 0x3dba17bc2f70b16) (w 0xbdc17f8637025e 0x162c472864109b6 0x2fea17bc58b1eda 0x399411442fb835e)))) (q (q (q (w 0x274c7bc880a934f 0x1904181863705fa 0x162c47288df17f7 0xbde2c58f6d05ee) (w 0x2faa790ca4b11b5 0x3c844744f3d9436 0x162c1aa82f710aa 0xd566ca88de85ef)) (q (w 0x79c277458b8d22 0x3c8603888229b2b 0xcfc2a28e9716e9 0x2cb47a184c69ecf) (w 0x1cb43998a1b0696 0x47449c434b8942 0x15141c94f43822e 0x14dc69e4f6b90d6))) (q (q (w 0x26a7b6c4a10ace 0x11a61ae89a108d2 0x3dbe0808f6d12d9 0x3db40858f151091) (w 0x23fc26d84b912da 0x21aa7b7cf6f05ee 0x3d9e2508f6f1ece 0x229c234c1b308d1)) (q (w 0x3dac7b389171edf 0x3d9e4cb84a10caa 0xbcc34985f30401 0x3dd61ed871a9ed7) (w 0x286c78380e3098d 0x1d043a189b908ca 0xe7e1bd839f0942 0x3de617281e91e85))))) (q (q (q (q (w 0x2eb27bfc36b1e2a 0x3de470d4f819e7a 0x3e0e03c89389ef3 0x21ac7c2c5391f01) (w 0x128426d84b91efe 0x159c6c789a49eff 0x42c7c4c9971f0f 0x23fc4b68f7f1092)) (q (w 0x36c44484f7f932a 0x238c2f885f305e6 0x3dbc43542f38d2e 0x128469e4db18a72) (w 0x3e2e2b389969edf 0x25b448b8db11ede 0x21240db8f789b63 0x245c1af8db10216))) (q (q (w 0x12e47b389951efe 0x3d9e17b84db11fe 0x286c3758b2d1d99 0x24e27bcc72d0e66) (w 0x221c6f9814b00fe 0x3e367b689969eff 0x168c3d083cf14a5 0xdc424b82670b06)) (q (w 0x30346dc82bd1046 0x199c0f582e505c2 0x3c54435833f0a6e 0x3e34080810b1092) (w 0x23fc25c839712da 0x3d9c4bc82f709b6 0x294e7c6896c86e3 0x35ca63dc07718f5)))) (q (q (q (w 0x3dfa6b9c46507e2 0x4040858849036e 0x23fc1b8891714a6 0xdc67b3897905ee) (w 0x294e48b835f05c9 0x208a7bfc5e3048d 0x8145d4822100ee 0x178c4d082471272)) (q (w 0x26e4293879f0d16 0x229c52c89a51ede 0xb7415f8633162e 0x245c7c581eb06be) (w 0x25e447f896d1f12 0x286c5fb4f6f932a 0x160c2e687a10b46 0x36e441184971a8e))) (q (q (w 0x2d744358539181a 0x13bc12345a383d6 0x25b425085a297ef 0x42c4248a530202) (w 0x7ac1b889951ede 0xbdc47f8f6712f2 0x376c5fc8bf686e3 0x89c11582811636)) (q (w 0x294e0df83b08b47 0x3a225fbce970ce1 0x2eb41c9877d0c32 0x3a262a283938b9e) (w 0x195c32c85dd0a2d 0xd9c5fb891504da 0x326228bc2e5064e 0x1ee43f9858d1706))))))) (q (q (q (q (q (q (w 0x14dc5d6877d1532 0x12844808bc711ea 0x1af25c1c58d05ee 0xb8431682e506ba) (w 0x5a629b81688d7b 0x1f6c534832715cd 0x19540b481af1be6 0x2e0c35e81e903aa)) (q (w 0x1d747254b8386e2 0x25c429b8e130a2e 0xb9419384a107aa 0x145e17b80091e12) (w 0x145c0ea8d0b12e1 0x3a2443045179706 0x12841c94b8387aa 0x12845c183d50a6e))) (q (q (w 0x1e43d645178a2e 0x29641148b8380fe 0x26dc15e82bf0b8e 0x78c4c28b730d3e) (w 0x91a35ec8ab0d7a 0x21b24dbc36717ce 0x145c4b786bd1f0a 0x1e4a28bc3710942)) (q (w 0x11342f646bd822e 0x30342d0859f04ce 0x23dc5f3c1eb1b3a 0x25940b4897c97ef) (w 0x167a74bcbe71d13 0x3a5c5fb4e3b9c76 0xb925fbc2f70a2e 0x2f9c4bd4e9786ce)))) (q (q (q (w 0x219228bc51717ee 0x259c2508be79f0a 0x215c7c288f497ef 0x89c03c8b6a9ecf) (w 0x18b45fb8f6f840e 0xb9460682e11636 0x2fde5ae84db1e12 0x25ca5f3cbe712cd)) (q (w 0xb8458d862d1ede 0x225c26d82e5181a 0x3e363a587d49f13 0x3e2268ccd1912e5) (w 0xa146f34bf797ee 0x18dc2d88b6b1f13 0xdac4db82df040e 0x136c47c8f671f1f))) (q (q (w 0x2a245e04f678942 0x174c2cc4a8996ca 0x1e7c29a89af195e 0x2ea47c08c570f42) (w 0xdec114829f103e 0xf5400484a10ace 0x1f444c3820500f2 0xdac4db82df057e)) (q (w 0x12844b3891117ce 0x7a40f181d5039a 0xd7c34d8a88936f 0xbdc25083d5136e) (w 0x165a4dbc51706e2 0x26dc7b34a899a3a 0x145c5fb81cd03c6 0x7347c749b785ee))))) (q (q (q (q (w 0x3c1c2a14b6583c6 0x165c3d989b908ca 0x1f6c2c280c71516 0xf5425084db16d6) (w 0x8a414a839e8a87 0xf54298854300f2 0x1a4c2f785b0873f 0x18642c289e70a63)) (q (w 0xe7c5d68a890eee 0x128419383570b8e 0xf540f481e303aa 0xdec26d8b6510c2) (w 0x192c34d890d12e2 0x150e1428228873f 0x171c3ed8f8913a5 0xb7c15e82bf048e))) (q (q (w 0x7a40f181cd073e 0x2a2650e8bac873f 0x3bf25e0c5390f6a 0x1ecc4d78caf0f96) (w 0x16d43ad8d1e97cf 0x165c2e98585195e 0x382c1bd8be70b32 0x128429c85350a52)) (q (w 0x3476248856707aa 0x2eb450eca1d1d19 0x34762508d1d1a3f 0x3472705cf8510dd) (w 0x78c0ea83570b8e 0x17e44d385b486af 0x20dc12385c7050a 0xd5c16f8637057a)))) (q (q (q (w 0x734250839f1c16 0x26dc26d8b6503c6 0x78c0e680091ece 0xbdc1b8851717ee) (w 0x21945e0896686af 0xdc431e84a11c66 0xd5c28b8a5506d6 0x136c5b2897286af)) (q (w 0x26de60c897c873f 0x286c1c580e30995 0x34f43d08c57021a 0x243c2b38e8d06f6) (w 0xfcc325869b12fa 0x128429c89b707e2 0x38c1cf886281c7 0x18f44b940e392ca))) (q (q (w 0x2fdc1ab88f701c6 0x145c1b882f70012 0x303433f859e86af 0x2a742d1439f85ca) (w 0x2d341f445a383d6 0x1e41e68dd8936f 0x7ac44385a300fe 0xd5e28b84b906ae)) (q (w 0x145e103829f0445 0x7fc1134bc19d2e 0x136c25c8b3a97ef 0x391c1ab83711a3b) (w 0x382e64486109bb3 0x3c1c1f9806b167d 0xb7c1b3826d1b6a 0xd2c17882ed055e)))))) (q (q (q (q (q (w 0x36d21a5c10b0942 0x3a5e349806f0be6 0x3a52735ce6b0f19 0xd74488837b0696) (w 0x37c0778a5510ca 0x1c347b5434b81d6 0x17742ed841b19b2 0x26942cc83f10ad6)) (q (w 0x279c3dc8f071afe 0x1df431087351372 0x131c54587810eee 0x42c71986550696) (w 0x2425088f91086 0xf5431e81d5039a 0xbdc327863d130a 0x136c2848dd906e2))) (q (q (w 0x25ea1a5c3570972 0xbdc1a588f71d12 0x176e5b988f88697 0x136c25c85091ad5) (w 0x3bc1f98ca08bbb 0x131c2068e4b0a6a 0x286c5e88bad18be 0x12444d287850f12)) (q (w 0x210c4c3810b0ace 0x2be41ea84a112ce 0x136c25c85dd0a12 0xd5c1b882f70012) (w 0x25ca1a5c34b0cce 0x12e41a5850915f2 0xd2e1ab837109b6 0x3c6c0438e3d0b3d)))) (q (q (q (w 0x2cea6ecc1eb0b12 0x12e41a581eb1c8e 0xd2e1ab837109b6 0x2c6c64982850445) (w 0xd5e60682e5106e 0xb9415e81e3048d 0x2cee1b3837185be 0x38f63ed80430d61)) (q (w 0x3e1a63dc2a518f5 0x17546e94e898216 0x3bf65f48b6a9ba7 0x23a25fbc1d517ed) (w 0x16ba7b3c8db02d2 0x2dac5c082070bfe 0x2dcc46f4f6b8c7a 0xbdc7b388ce9f03))) (q (q (w 0x130a7b3c34b11ce 0x3e341d04b6196c2 0x1f5c1f982f29f13 0x1a6c468849106f6) (w 0x20045d688df16e6 0x2cb439a8a1b17a2 0x26943c687850f12 0xbdc46780090942)) (q (w 0x159c46e88e51ece 0x2bfa179c34b11b6 0x186421e4f8f804e 0x290c118822d03b6) (w 0x2e1c3bb89e7195e 0x2f0c44880971f1e 0x2f9c179810f021a 0xdec2b384910a52))))) (q (q (q (q (w 0x237446788db0a6a 0x128417b80090696 0x11943ad8e4a83b7 0xbcc0ed8d1e85e7) (w 0x237c5b9869b11a2 0x236c4728f670942 0x23a41a58bc311ba 0x17bc3e041db8696)) (q (w 0x237c29a85291ace 0x26e43e7879f1d1a 0x12442c688e50f12 0xa6c40747c185e6) (w 0xdec3688ad5036a 0x17fc468847b08fa 0x2dcc10385ef0d36 0x237c0808add1ace))) (q (q (w 0x233c60e89a507de 0x2b56474856711ca 0x359c6b085ef18f1 0x1f3c1e788df170f) (w 0x23a456a87890f82 0x239424886670012 0x3d9c17b883103b6 0x23420edc34b11b6)) (q (w 0x1f06467810b1f0e 0x23a43e0869b1f01 0x23947b388db03b6 0x1a4a0edc2f70696) (w 0x1f946da42f784f2 0x2f9e1ea839295ab 0x1c414d89e50285 0x3d9e14b83a098f3)))) (q (q (q (w 0x2cfe78383f3167d 0x50a7c0c0471b69 0xfa45884cc99992 0x7ac723864a9f1f) (w 0x356e6ad85b09f23 0x3d3a5b0c3d516c1 0x1ce40ee87e306fa 0x1fec3c086c105b6)) (q (w 0x1f8e2638aa90e86 0x3b641f980e50f2d 0x1f3c27184c70b26 0x1fc44dc8a330f6e) (w 0x2e440ee87e90fde 0x24542a083d515ce 0x33023cbc4a10b9e 0x2a643e584e31db2))) (q (q (w 0x1ecc3dd89af1372 0x35d42c980e501f2 0x24542a087970c32 0x1e5e2e784a107aa) (w 0x502308c2970c21 0x17bc24e491580d6 0x2b9e1058bfa9553 0x131c54582cb0eed)) (q (w 0x2a2e755841a8597 0xb52660c6051a59 0x1b0477f4d2d93b6 0x2a647664d758e96) (w 0x1c7c39389b90dd6 0x3d3e1058b6a9d9b 0x210a7c9c6410b12 0xe445b34f9595ce))))))))) (q (q (q (q (q (q (q (q (w 0x3e6657389869f2f 0x16827cdcae71309 0x45c3d74f9d8c52 0x1d743eb4f9f823a) (w 0x124c14d87a69f43 0x2bbe57783c88f4f 0x263a525c0f71495 0x3e8e1f98b3f008e)) (q (w 0x396472589bb1349 0x3e40038bb71122 0x367a4ddc53501ca 0x2a161588b6f150a) (w 0x17127d2c1af1d7d 0x167c1e3844d00fe 0x291c31b82c30b42 0x3e9e1408218948f))) (q (q (w 0x21827d4c22b044e 0xa8c1d88ae9144e 0xe340db8f97152a 0x24344b886551126) (w 0x2a560ed896d023e 0xc9c7a0819302fd 0xf541c987970a4e 0x1e5e08081db0942)) (q (w 0x7b44d5c5891355 0x21844b3879712ca 0x224c09c81c7144e 0x1f6c03f81b70caa) (w 0x24344b8811d022e 0x3d4a3cbc1db17c2 0x128459f8bff166e 0x2c4420e8f6a944f)))) (q (q (q (w 0xf3c1ea89650b12 0x206c24a8d73144e 0x52c6dc8df300ce 0x259c09c81c709b6) (w 0x24340db81db12e2 0x2a544b6879711ea 0x2fdc52d479797c2 0x3c47bc8ecd05de)) (q (w 0x17c45314a278562 0x142457c8966952b 0x25b459bc4db0972 0x35647cb47978f2e) (w 0x27d44ca4b3f871a 0xe123cbcbe10f2e 0x2ffe177838584ea 0x3ea2216c4910859))) (q (q (w 0x3d4a4d5c1ed1356 0x158426e838b1672 0x213259cc4a10aca 0x3566080811f1eda) (w 0x12845f38a4712e5 0xa8c1d8825f0a6e 0x3d2c1058b670602 0x190461b838d036e)) (q (w 0x39343018bf2948f 0x3b3629b84a10caa 0x1e5c34e8a470d3d 0x1e5c34e8d591f2a) (w 0x25f446a8392948f 0x45c3d7807f1356 0x14dc2508567023a 0x34f21c9c101085a))))) (q (q (q (q (w 0x4041c9884d0ace 0x1e5c52385370942 0x274436187ae8727 0x36e46f9886f00fe) (w 0xb62216c0f70296 0xfb40ea89ff0cd2 0x183c2e685d50b3e 0x1b044dc87cf09c6)) (q (w 0x13143c087770efa 0x359c2c485ef085a 0x12445f3897d130e 0xfb629b81db0942) (w 0xfb4086810f1671 0x240c0db82b10922 0x76c2af85670ac2 0x279c2f78e4c87db))) (q (q (w 0x23e447b879f1ace 0x12840b48be71d1a 0x3b342bc442d8a6e 0x1ddc50d89e70f42) (w 0x19a629b84a1098a 0x130c30783cf1ac5 0x359c50d87cf0bde 0x25f44c387a10f4a)) (q (w 0x10b42488be70af2 0x1a7434f84a107da 0x21321f6c7970a6e 0xe4c1f6883302d2) (w 0xe4e0e38797148e 0x2c3420680490da9 0x128461c897b05e6 0x1e245e887851436)))) (q (q (q (w 0x26ac3d643ed8922 0xfb408e81171706 0x4044d2811f03b6 0x28542b3884b038e) (w 0x10b63cb8be10726 0x32342ef865d0f7d 0x38b43078691049e 0x359c74685ef0a6a)) (q (w 0x1f3c3cf88010b1a 0x1e244dc8b2d07da 0x93e4c284910ace 0x131c50d87a10b01) (w 0x14a44488acb000e 0x12440e384a10a6a 0x72426143ed87e2 0xfb42bc87a11436))) (q (q (w 0x137c783810d07e2 0x1284248824f134a 0x24041588567038e 0xe4c50a842d1f36) (w 0x1a743cb8be103b6 0x10b62b386688727 0x128429b8f3d0989 0x93c4d2466981e2)) (q (w 0x159c49d8101049f 0x1a741c98669142a 0x1b0e3cb8be103b6 0x2dfa3dfc1b3167d) (w 0x1efa4d5cb6f0a72 0x26ac43688ab0d86 0x19a42508a150ace 0x1e5c34e869f0726)))))) (q (q (q (q (q (w 0x93a361c1db17c2 0x159c36189010216 0xe4c334893b142a 0x1a743cb8be103b6) (w 0x29641d38236849f 0x23fc0b48996846f 0x3c544354393823e 0x12e41c984910efe)) (q (w 0xe4e42481db09b6 0x19a65ba89e91bc9 0xe4e4ca839312d9 0x1b0e038829b1811) (w 0x265a3bfc98112d9 0xe4c078896d085a 0x3d3a1c9c99503b6 0x1efe09787978c82))) (q (q (w 0x26124d5c15f02f9 0x7941c849d196e6 0x93c4e8839293d3 0x114c7b08ba4948f) (w 0x2dcc4b34acb836e 0x2cfe1c9824f1673 0x7f25bfc7091cb1 0x18f45b54be19c9e)) (q (w 0x176e19085da96d7 0x2cfc1c9824f02d2 0x2f9e719864a967f 0x291c59f8393049e) (w 0xe4e1f78aa8849f 0x392c3eb83f30da9 0x3c1c7b38db4948f 0x1cd44dc8b6918b2)))) (q (q (q (w 0x7743c087770e96 0xf542508a87098e 0x36147a14aa986f6 0x2ce0598b0c967f) (w 0x6dc646cb3f1c35 0x356648b84db0972 0x2f444e780290821 0x131c6fe877d066a)) (q (w 0x399a6b1c2b1150e 0x26f4725c9e70e0e 0xb5c1eb871f0d4e 0x3b361bd82b1150e) (w 0x104a78ac3970d41 0x3c546ac4f41808e 0x136c42484b90a0e 0x3c560de8e1a9ab3))) (q (q (w 0x106a7a5c29b0741 0x3d9a7a7c007091a 0x2c1c4018db50e96 0x399a7a9c37b1486) (w 0x183a7b0c72d0ff6 0x1dcc38884350d1e 0x1f0c20d84c3066a 0x1c7718eff1caa)) (q (w 0x2cb43a08f0709c6 0x1cc439989bd0f9e 0x93c33384a105da 0x15ac2b6837b0562) (w 0x76c0728a1b1502 0x10343af860e8e23 0x1dcc22084350d1e 0xe2c1e2841b0986))))) (q (q (q (q (w 0x1c4408784dd000e 0x15ac2b682b10942 0xf160ed80e51436 0x131c26283d10e35) (w 0x199c2508a1b078a 0xf162b5856d049e 0xe2c2068f4f1ac5 0xbb462c8f0709ba)) (q (w 0xf14396875d0f0a 0xac4250856d0ad6 0x1f921e2c37b03b6 0x399c6da87ff0f9e) (w 0x1a9c383837b16d2 0x105478886168d1f 0x1a3c3988bd10f9e 0x106c2618441086a))) (q (q (w 0x1c50d82b10392 0x1c4607c86a30d8a 0x12141f88b470d1d 0x43408784a10e22) (w 0x76c07c837b1246 0x3d4c383865b1ec2 0x76c15880f90d4e 0xdec491810d021e)) (q (w 0xe2c4dd84c28e23 0x3942b085650942 0x263c5e88f408e37 0x1d7e78383f30f12) (w 0x1cd43e785f71a29 0xba43c0877d00e6 0x26ec38d87c70d8a 0x1d7c00386a30716)))) (q (q (q (w 0x159424882b10942 0x76c07c80e50ac2 0x13741c58f2c8e37 0x26923b9c10f021a) (w 0xcd40f0498f8e26 0x13125a3c2d505ae 0x286c6cf84c71eea 0xf6c79d4d159502)) (q (w 0x13142a584e29ac7 0x286c5968d9f098e 0xbb439687331502 0x183a2a5c2b10942) (w 0x2b8c39687cb0bee 0x311420d85d107b6 0x185a2fbc7c71122 0x176414c877d0f9e))) (q (q (w 0x311420d8b230986 0x3940038bb71122 0x3b0c17645d981f2 0xcd419487350f42) (w 0x131c6fe87811436 0xca42ec47c78562 0xac41758d750fca 0x1f3c3c08735188a)) (q (w 0x1c44884c30efa 0xdd41bc85d89aeb 0xa7c12345d99aea 0x14d476e4d75854a) (w 0x2cb440184c3183a 0x1cb439987351436 0x20544d24c1d8942 0x125c5098f4a902b))))))) (q (q (q (q (q (q (w 0x1cd43538e4a9cab 0x2a1c3c0877703ba 0x43c1bd84a1098e 0x25b2725cf87021a) (w 0x199c50a8e678ace 0x187416587e29d87 0xb2e15a8d630c42 0x106c59185d10c21)) (q (w 0x1b041668097176e 0x37f43c083350652 0x7ca308cd63098e 0x1f8e07882d51de6) (w 0x1044246806f1515 0x131c3be8bd1081a 0x137408284a10716 0x2a2e7c5896c89bb))) (q (q (w 0x131c54083d7168d 0x42426e4d639436 0x34543e5861089bb 0xa641d146118596) (w 0x286c3d08b769a2b 0x137c62287129dbb 0x1c4e01584051d56 0x51437189b91e61)) (q (w 0x41449b84a10e26 0x3c47178edd098e 0x2a2c4b686e70942 0x35660ed8d590e27) (w 0x3c9a76ec3d50f8d 0x21aa779c4db0972 0x3bfe4cb8a4b035e 0x1cd45cf88ff1de6)))) (q (q (q (w 0x76c4cb89a50f1a 0x1054024840c9de7 0x1c44849bb9376 0x6f41b284529e23) (w 0x1e1450d8b6f10d6 0x245c45384a1134a 0x356412781db1de6 0x35664b68a8b1092)) (q (w 0x386e26d84b91c35 0x17c47128b050d1d 0x76c2948891188a 0x386a712c09706f6) (w 0x265c525886b035e 0x3bb270dc10103b6 0x27e477a4eed86ea 0x6dc229836306a6))) (q (q (w 0x25b470d8d589de7 0xdec2a54d599092 0x375c3ea454b8ad6 0x76c3898d589baf) (w 0x386e0788e349ab3 0x2a0438c83351369 0x1b94448837506f2 0x159477ac9c316e2)) (q (w 0x94411c4f27827e 0x124c2bd42398616 0x2dbc29c8a1b0f42 0x6e40d9882310d6) (w 0x3e2c453892b0942 0x24ae29c8b7084a3 0x2cdc08f8ae712cd 0x1cc20a4b379ab2))))) (q (q (q (q (w 0x2eb422e84350536 0x2f443e7841b0d8a 0x1cc400386a31436 0x12845cf8fa30e5a) (w 0x15ac2b6824f0cce 0xf5407c80e50562 0x10d60ed80f7078a 0x99424a852705d1)) (q (w 0x36e43ed80671036 0x10d40808fa51e9a 0x3c4c6f983c507aa 0x224c25080f710c2) (w 0x23d44b8855f124a 0x76c33389f5166e 0x9966ac824f107e 0x43c30881670789))) (q (q (w 0x15ac2b6854b021a 0x2cdc47a826512e2 0x199c6ac892513ea 0xf1625081db049e) (w 0x218419b838b1bf9 0x152c087810d078a 0x15b449284a104ca 0x23d40ed82b10ad6)) (q (w 0x25c433389f5166e 0x152a132cd59049e 0x23d413280f10216 0x199c4fa81db166e) (w 0x35641278971124a 0x386c492871084cb 0x16244db43c583b6 0x2aa40ea89651bf6)))) (q (q (q (w 0x12e47d289671d9a 0x43c08089250942 0x386c41f8923021a 0x25c433389f506f6) (w 0xfc432d838a886b 0x26e44f38b851486 0xcdc6cf8dfd0e3e 0x4341e2843510c2)) (q (w 0xac41bd8923021e 0x25c41328b3711ea 0x76c25089f5124a 0x9961278d590cce) (w 0x21341e2c11f1f31 0x138a21ac5671206 0x131c37189b91e56 0x128409f86e51436))) (q (q (w 0x240c0ed843501e2 0x13746ac82650ace 0x159c49f85610aca 0x3564132843501e2) (w 0x17dc2ec443583b6 0x1c6c08780070716 0x24fc2b0856501ca 0x76c3338a03086a)) (q (w 0x93c13285670942 0x158476e84dd9ab2 0x10d42b286671406 0x93c1328567127e) (w 0x176625081db1ab2 0x1c245478d630e59 0x396420d80970e06 0x12441eb83d10ebe)))))) (q (q (q (q (q (w 0x280c2b087c70562 0x24fc21a85650cce 0x356412782650ace 0x13742ec84a103b6) (w 0x159426e84910ee6 0x128421a893f0ac2 0x4fa26ec2650ace 0x1374078810b1dea)) (q (w 0x1594501893f086a 0x199c0ed84a10ace 0x10d61328d59049e 0x47c6dc8ae7103d) (w 0x17661f9840c89bb 0x124474684c11375 0x1e244dc8bd10f3e 0x71c21a8265134a))) (q (q (w 0x1e7c5d445f783b6 0x137c4dc84dd0c23 0x1c462508bdf009e 0x4043888db91021) (w 0x137c4dc879f1752 0x1c462508bdf009e 0x1c444218ae71ded 0x10d41328d590592)) (q (w 0x1c462fb810103b6 0x1c6e2848af91085 0x12e426e875f89b6 0x12445c388f889bb) (w 0x35645d484dd178e 0x1e7c3c487cf04ca 0x286c26383cf1372 0x128421a89a50f0a)))) (q (q (q (w 0x3b8c58144dd8e22 0x19c0638aff1c5e 0x128417d814b0fa2 0x6bc573843504ca) (w 0x21942488d591f4a 0x292c6ac826515ce 0x12e43af81db04ca 0xe2a3b9c1c71ab2)) (q (w 0x2c0c0638e2f009e 0x19c3e28d7315fe 0x10d4250814b1be6 0x215c0d784911f4a) (w 0x99408081db1496 0x1c440e387731066 0x130a26ec4dd0202 0xf146ac47119e22))) (q (q (w 0xf1626e884d1206 0x137608b811d0f51 0x2bac2488b871221 0x2e7c2fb84c7079e) (w 0x1e2439a8a1b0f9e 0x12844d2878d0f0a 0x9941278d590d36 0x17de0ed83c5086a)) (q (w 0x1a3c39681c91839 0xac425084911ae6 0x1a8c3628073000e 0x17dc08781c7021a) (w 0xdec13284351caa 0x7260ed80f9078a 0x37f405983351c2d 0x99476682b11c96))))) (q (q (q (q (w 0x43c0e48435021a 0x76c0e383c50bee 0x12ec39647738942 0x1dcc1eb868f1c4a) (w 0x10d413284a10922 0x17dc086810f038e 0x7260e481db078a 0x75439a8e87044d)) (q (w 0x12ee2638a870f02 0x30641748edf0f3d 0x19c6b988911d1a 0x204c0d784970296) (w 0x3dc0038db910b2 0xac40e382650942 0x20d4087810103b6 0x1a6c1e285f70392))) (q (q (w 0x3a32347cd59049e 0x26e43d08b8507da 0x183a1f6c7771436 0x17bc2e684650f92) (w 0x14a46b38d610716 0x131c2628aeb079e 0x1284248891107da 0x4340e4868f038e)) (q (w 0x1a6c0ed85f7021e 0x10d4132824f1ab2 0x10d437341c9878a 0x19c57f438b84ca) (w 0x10d41c581010296 0x21bc4268491035e 0x76c1e28a03150a 0x199c6ac81c90942)))) (q (q (q (w 0x2daa1c5c265049e 0x16246fd814b043a 0x235437389870202 0x37cc21a84db079e) (w 0x1284542886f035e 0x9943338a03109a 0x93c0e481db078a 0x3b6a0e4c38b1ab2)) (q (w 0x1e7c50d84651056 0x38bc24885810f42 0x1db408281090942 0x7241c5c0f1049f) (w 0x9960ed8265086a 0x14241e2caf9130d 0x356413284db0972 0x37ea0e4c1c90272))) (q (q (w 0x2ce46ac4265879e 0x10d62b383ed8392 0x286c5e885d90da9 0xf5425087850f12) (w 0x35640e485da8bb3 0x4046dc881e8bef 0x17dc1bd8f871caa 0x7245b983ed086a)) (q (w 0x142432843ed9ab2 0x356425c83ed09b6 0x7245b943ed8392 0x7241f68be6886b) (w 0x3dc43743ed9ab2 0x183c5fe85808bef 0x242508f268d1f 0x42c70d80f105ce)))))))) (q (q (q (q (q (q (q (w 0x1db62848a668dcf 0x24443b9c89b1de5 0x2dcc42181c916e6 0x75411347898392) (w 0x50452d81ff00ce 0x1cd437686c105de 0x3c425084e10f1a 0xed23c6c10b0562)) (q (w 0x22bc0d98ba501ea 0x24ac2b3886506ca 0x3c4250810b0f1a 0x2dcc47c8b731222) (w 0x12e426d81390eda 0x2dcc0ed878912ce 0xa0c53b40f58392 0x1e265b988c28edb))) (q (q (w 0x2cd42628f5b098d 0x1c7c39389b91532 0x3d43c4478d8942 0x1ea64fc81a68f13) (w 0x1b4202ec05d1701 0x20ae2fc847b08fa 0xa3c1488aed15b9 0x15e2491c5ff0516)) (q (w 0x1e8474649259512 0x1b540038a1b1122 0xbcc2ec8b3507e6 0x1e1ea84a10922) (w 0xbce2508a1d0989 0x2a3236ac4a11a3d 0x24ae1e686370c6a 0x1672491c82b1245)))) (q (q (q (w 0x56c2f184ef1952 0x11f423d827b177e 0x9ee08f85890bf2 0x17fc5c0828b15b9) (w 0x359213dc27b136f 0x47c13d82131efa 0x3d458f878884f7 0x3c42b38e3481eb)) (q (w 0x26ee73589a48f13 0x249c1dc8353054d 0x3d4250ec38d0372 0xd7c61f450f8a1e) (w 0x20842614a898d36 0x244a410c5270cfa 0x25fa554c0f50846 0x3d607a8aa90c7a))) (q (q (w 0xab2554c5f9048d 0x3dbc238847d017a 0x4740f689b70456 0x6bc491814909ba) (w 0x162442c84db05ce 0x48c3cb44dd9ace 0x365426e88eb15ce 0x292c2dd890f0b12)) (q (w 0x3d426d88b515f2 0x137621188351222 0x243c48881eb06ad 0x1e5e43f85bb116a) (w 0x234426e8a030c95 0x108c07a86670f2e 0x6140c3818281eb 0x3d409c8d1c89bb))))) (q (q (q (q (w 0x3d44f9864a81eb 0x226c77988c281eb 0x3d434d863d1086 0x1e2454488de8f2f) (w 0x190431e88f91c66 0x1e5c07a863d12ce 0x7ac461487f8b1a 0x1e2446f835f05ba)) (q (w 0x190447c8e330c5a 0x18f44b989670c7a 0x244407a879710fe 0x91a07ac0f50c7a) (w 0x17cc5314789814a 0x3d46ac88c88f2f 0x167477285a090ff 0x21ac59f8f14936f))) (q (q (w 0x141c0db8a4b1192 0x212426d84b912da 0x16ec4bc49f381ea 0x3d44f989969407) (w 0x23246ce897893e7 0x27cc472835f0b76 0x8a243fc87f01ea 0x15e24f9ca9d14b2)) (q (w 0x262443f4a898f42 0xa14119487f81ea 0x26ec0338a26953b 0x26ee078810b1cce) (w 0x3802513c10b1b61 0xaec10585b7070e 0x23fc128896c8b6f 0x296c7ae89b484a3)))) (q (q (q (w 0x33f259bc70115d7 0x3d44dd4b3f8a72 0x2394464825110fe 0xe2c4b6425181ea) (w 0x3d44c488e51d86 0x21fa128c25110fe 0x3d44648251144e 0xe2c2db88fe8717)) (q (w 0x229c12888c91306 0x3d44cb425181ea 0x3d607a891704a2 0x91a128c6451bf1) (w 0x2924471438b88be 0x16de0ff839288bf 0x127243fc5ef1ad9 0xfbc56d85ef03fe))) (q (q (w 0x279c59a88e30d2e 0x1e043bb87351372 0x1f82471c37b0ace 0x17cc54a49bb8722) (w 0x2a563308f7e944f 0x1a2c2f183910715 0x17842ad86848717 0x17bc6b3884296e3)) (q (w 0x2f7e4918d66978f 0x30762f78d6711f1 0x33f62f78d6711b9 0x12842dd83d5148d) (w 0x2bf43d08a1b0922 0x2a543464a478f46 0x28e254acb4f0d12 0xfa44db4a398ca6)))))) (q (q (q (q (q (w 0x298268ec00f136f 0x29861f8848508ca 0xb2c36082cd00e5 0x269402287810d92) (w 0x2cc2638ba91122 0xf545238a610bb2 0x12442b384a10b76 0x1a059c2f30a52)) (q (w 0x6bc13d40078b76 0xb2e0808f8684f7 0xe4412382c112b9 0x93e2b3824e8bb3) (w 0x9ec45982cb17bd 0x3d41cb84db1e2e 0x359c42988cd10e6 0xa5c780427b917e))) (q (q (w 0x230413d88c28597 0x93c41780b304f7 0x3d452588b7118a 0x20ba059c8bf119a) (w 0x2cc078800704f6 0x22dc46688bf1496 0x2e22003c8b1118a 0x1c46440b388be)) (q (w 0xdec73d82d4849f 0xa44734427b8562 0x1e6a052c0a9014a 0xf0c4a0445f8b76) (w 0x1e6e27f8c7e8d93 0x39f24a0c64319d5 0x71c5274a478c8e 0x29867848b3a949f)))) (q (q (q (w 0xaaa1b8cb1306e1 0x6dc2294b139e12 0x2cee2de8dd288a7 0x29263fc5bd1d25) (w 0x18cc65640a58512 0x32b60d98eee8513 0x35ca547c005151d 0x16ec49e4ceb890a)) (q (w 0x347e1058f0e927b 0x117204dc1b30135 0x4c78e445d9892 0x10f6648843c9893) (w 0x345a648c36b14d1 0x135c2cd8d8b001e 0xb7c319868b0c72 0x358e1b582e50ab2))) (q (q (w 0x31ea44cc8991139 0x2d3c1c5489d8362 0x31260d88c488717 0x35da63dc3730741) (w 0x17cc30c865b18fe 0x1ddc4f386970d2a 0x11742654d6d9d36 0xfc432e8d6c88bb)) (q (w 0x26e44f384df0d2a 0x35b62508e9b0eee 0x22fc2b38b3f1e65 0x35b259fc2c90942) (w 0x6d45ef88c10b76 0x4044178e55101a 0x22fc2b38f871c6a 0xb9c45b839709b6))))) (q (q (q (q (w 0x230c07a8b3f06f6 0x1b9a59fc007119a 0x23a425082b11dae 0x42c07a813f0dc6) (w 0x365412346e792e2 0xe2e1c5862f0cc2 0x1cd42e185c10f1d 0xac470d8e5f0a96)) (q (w 0xb9c004837b0942 0x240a2a5c10b1f0e 0x4e426d84b918fa 0x35b665883ec8f1f) (w 0xfb2373c6e70f1d 0x3d44c8878f8b76 0x2b9c0918f929ae7 0x25f442689870247))) (q (q (w 0x362e6b984db1206 0x1f1a6d8cd73167d 0x15942b081ed04ca 0x47408b898f0f5e) (w 0x21bc0d78bdf0202 0x261c4b88a850922 0x136c474897d109a 0x71c07a83970942)) (q (w 0x2cfc3738d8b05ce 0x512132c9911b62 0x4e42ee46e780e2 0x152c3e088da8f8f) (w 0xe5c33387c705ce 0x47c573454b81ea 0xe2a3e3c8f712e6 0x149c08f8f970476)))) (q (q (q (w 0x226c52582f310ca 0x237c4b384db0246 0x35ac28487c70246 0xbce25c85bb09b6) (w 0x263e080880717bd 0x26e43d089a51752 0xe5c26d87771436 0x1e0a542c8f50ace)) (q (w 0x23e454284c70806 0x23d452585670922 0x14243e382f3119e 0x35ac25084db0972) (w 0x25fa179c5bb01ea 0x23ec6bb89750246 0xfb42de85c1108a 0x3d425084db05e6))) (q (q (w 0x16ec6b642f38a96 0xf5474d877d0f72 0x1e4a3c1c0f50942 0x2f1404081d51a32) (w 0x43440e8fa51d9a 0x39544318101021e 0x23741588a4b102a 0x292e2b3837b0942)) (q (w 0x128447188691bf5 0x1a8c3808b4690d3 0x36943c684bb07ae 0x3b340ea886912fe) (w 0x205472a810f021a 0xdec0e384a10562 0x1ed44c748158ace 0x2bd451589a51752))))))) (q (q (q (q (w 0x17bc34b87fd1002 0x205446f87b59ace 0xe5c26d85671496 0x20561bd82e7038e) (w 0xf3c1f480390975 0x162425c8dfb169a 0x2e142b58ef08977 0x26e42328c591e0e)) (q (w 0xb5c201871f137a 0xac425d81d5150e 0x25944b488db12ce 0x136c25c871b102a) (w 0xbcc1bd854b0942 0x2cfc132878301ea 0x159c3fd8ca48977 0x170447089691be2))) (q (q (w 0x128425d83ed0b86 0x2cfc13282f301ea 0x7ac1cf8f9084cb 0xe7e6b9897c85e7) (w 0x136c6b587c70a11 0x18f407183568977 0x24a444b897512e6 0x12ec71a871b01c7)) (q (w 0xe7c3c189650ace 0x99425c84db05e6 0x248c2d84265967e 0x2e7c5b4810103fe) (w 0x152e2c4863d072e 0x1c6e3138633060d 0x2624424871311c9 0x16ec6ac471384ca)))) (q (q (q (w 0x16246ca89ba8f07 0x47c2dd89791306 0x93c6ac8713114e 0x93a389c2651312) (w 0x93e13289890f06 0xb5c0ea88691305 0x24dc7c3810d0f1a 0x25e407a82b11312)) (q (w 0x25b4127899704ca 0x99438988ff11ca 0x16ec0ed88c8849f 0x2efa389c2c91312) (w 0x3b123c1c391182e 0x162478d85a3169a 0x23243c6c1eb1306 0x93c25c871312f2))) (w 0x2b14371424f84ca 0x16ec3c6897884cb 0xe27 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,9335173996571569872981),(4,1491011),(5,8707894651364618895557),(6,1805979735667294212),(10,119860593524869),(13,119860593524871),(15,119860593524883),(16,981897982155915292),(25,126033025614159698469126149),(32,9298190445227428348037),(45,113260906021007),(46,117661570228367),(52,1121523314164293729),(66,136905708183705),(67,9298190461721243885704),(73,3579082725447514095624),(75,1842008532686258180),(77,58337607546889627984175236),(82,9076838540038198648975),(85,549707644132965457773498335366),(87,4686035998007800537158),(89,794795892084267554883596886036),(90,38386973832963681350451225),(94,7674552683927042113669),(102,12544200348019135275027),(106,100067639189659),(107,116010960257179),(113,344407132170196105541042430853120076193847),(122,139094060081216),(125,215421516141055859897210675204),(127,207993875794555023565875363844),(136,1477256001304002628),(137,767606847874518221259964350482),(145,75264155698214694632628377),(158,31435023104297871358459912),(163,4686036000207494955037),(169,972883632652992648),(180,4686035998007800537143),(181,11806335077677747380245),(182,47193029724323313617874886896212115460),(197,12148162733),(225,623996137076612135549507182747),(226,7674633757517434462344),(227,548888),(228,9482387620504831451221),(229,945892588104301574292467490895),(237,6235476935654773530676),(239,1315079681447600149),(240,1315106069726666756),(247,4503234732205480643327162018087054),(249,11363577184513824161817),(251,810742502202318980),(252,92919739514929),(253,8412562073858847604868),(254,1026919682631049348),(256,161631296610310),(266,819750800968704134),(267,131404995559591),(268,1035927981531652230),(279,12544348973408069525524),(281,1071983720276615343),(283,636375536251859229494211821730),(284,307041168638461097597651427356),(289,959372835650085017),(290,1711436586065240109),(291,102266259734690),(295,139094060081172),(296,1071983717189468310),(299,13577272056596035665965),(300,864788446912512165),(306,1265541735216627734),(308,1067474069577007261),(315,1396146124410445839),(317,38385793119740276307787796),(319,129359121261711106125381646),(324,14094442976435948740702),(339,869296994543485073),(341,1107986125795115158),(355,837769598330101906),(357,14905446628856040955953),(358,11363649242107861958661),(360,227799103071384261606796066828),(372,31435465893740974772355080),(377,1139547610291806377),(379,14093884496541143916583),(381,824251651078692999),(382,104465886920854),(386,2892057),(392,155039394127890),(395,9298023808193998979227),(398,9445602263833613959323),(399,16711868629),(400,17181909175),(401,1108009767241474203),(420,262462633392378466706752110620),(421,54710128814497624928985140),(422,307041168527758110209454997532),(426,9187509971985520926772),(427,626472924033884436271188951137),(435,851279847053607069),(439,5132014196879643620484230245752977),(440,103366241140905),(450,38085074315869460290175015),(451,869299743725289634),(453,626466878998967003452074639517),(456,105015642783906),(457,127004733988935),(460,29319919473864323361112112),(463,9335079414929262567509),(466,68916667879346301945258068),(478,80273342496835),(482,16711876734),(483,887298196832829572),(484,896305396087570564),(485,950348591616016516),(486,124804368744580),(495,11953940565911115702276),(500,116561924366468),(501,125358017388676),(502,6235476935654773530689),(506,1468220762757849094),(511,869298644079460514),(512,126457663250599),(525,15053020595190753755202),(527,923326993851793540),(529,139104933036225),(530,932334193106534532),(532,1031448573240713380),(533,986377388634980484),(534,4686035998007800537108),(535,119860593524899),(538,75264155427939338060226645),(542,59152755433121046056936128967443071012),(548,7600851279873414643848),(549,1153060606586691772),(553,9445602263832808669337),(555,176478126571600),(558,4103799921153790677331060822628139486268325908),(559,195719848419405),(562,227057674674255),(564,869294245227544733),(565,128452427041132916653998094),(583,193520556744781),(589,1712272),(590,130857387475110),(603,981902380739747991),(605,75264044941164314127687734),(612,227806659927749087301724176396),(622,990895282651848844),(631,1139536614974136484),(634,549710667369995814319500083332),(635,69823657410009289765077124),(637,37783433354957087375491120),(647,633901773748872709502720655520),(648,1585320401255923739),(650,968378385771675798),(651,1040427732532756625),(654,815249400767201437),(656,2150173130585465956269840052797468),(657,1139548704904274066),(664,945860547475350496554762846270),(673,1076456529551736968),(676,6247229765882061438279230744051718),(677,421991511889136159866903901179117507633205),(695,17614218290707897049534109230584750124),(698,122609909481627),(703,2629943),(707,15386372553602752987186),(709,7748497031952146794153034841309236),(712,114852565098902885035974693),(721,1139536611954204808),(729,125358822826131),(731,127001042673703),(738,1135037411916849288),(739,1040433780048076967),(740,1477290085963178064),(741,138555311210682),(748,9187302803108221173913),(749,17181909046),(750,1121479875938132022),(751,13429788191944442740780),(754,1121500773102297223),(756,138554371768524),(757,626473226154834526316784754833),(758,138554371571884),(763,702630816807034901),(765,16040902862),(766,16040902830),(767,16040706222),(771,63477573991950504935607605853692813334),(773,1585328098240086065),(776,226505905651729),(786,15237433991081509568534),(804,140754200223957),(806,1139547611432943809),(818,1121500773102297238),(820,314474552489432276284576596023),(839,4058770142156972343376),(849,1751936540138848260),(850,1121523314164293758),(851,1769950938648330244),(852,1031448573777313925),(853,226505905651804),(854,9334867748498374451334),(855,981897982156128310),(856,1823994134176776196),(857,209463475404880),(858,4612235516962065317968),(859,1769972931565568044),(860,15385147558008749203476),(861,136904701567189),(862,8412404431376664789092),(863,2398346959305255821320),(864,3547445),(865,292766962805800977),(868,32039670540121858879045636),(871,3318029),(872,67102467358087024095707278),(874,4685927911617079205973),(875,1261054626585706501),(876,3186967),(877,4686035995257544867895),(878,3252503),(879,51509329287318229683920247373133037572),(880,468427693735067656),(883,153933305774097),(885,3514649),(886,3547417),(887,3219739),(890,257522057164172478927826354196),(892,1261037034399662085),(894,3514653),(895,3547421),(897,3252517),(900,3252519),(902,3350823),(903,128452426897000134244352014),(904,462801633251024666592253287776828581388294),(905,9335169510565001633897),(906,14499618272979467206722),(907,1819512527466643500),(908,1842030525603495980),(909,1130507972356915350),(910,14942340130748496445506),(912,3579091736498750930966),(913,562996686222671901),(916,436899747094626324),(917,990912327162527901),(919,3449143),(922,3547447),(923,208915598762076),(924,11363649248705133256724),(926,1950091627557437476),(927,4612235510914549817373),(933,3547457),(934,3187015),(935,3252549),(936,3252551),(938,16913375373),(939,3318087),(943,1121512865649057816),(944,62870636653085369849487502),(945,3514697),(947,1724939137671037008),(948,124826092304153396034289690),(949,14610298737421724516418),(950,77380587498734498214191266),(951,80273342496875),(952,1121518367436087446),(953,9445872502901805752473),(954,1896082519909613618),(956,2810165),(957,68725651284013),(959,9150148057246965604377),(961,549700692145365843807141281937),(963,180871340670984),(964,837764099563708551),(965,1441187619047702545),(967,6235476934005506089025),(968,92368775725188),(969,1026900988382969956),(970,119688268305299409180672066),(971,2576140874392338483305826174320684),(973,9187514498681872752846),(974,954843394345042004),(979,436899745752383505),(980,67102504206532578171371670),(982,1134987379439861884),(983,80273342496894),(984,963850593599782998),(986,22747195278766815794657871938178072598581999214654),(987,3449189),(988,3481957),(991,75264155684703895750516887),(992,3894673308481768392367968931446809),(994,819735405523927094),(995,9187505462341398200374),(999,3481969),(1000,126453636186244),(1003,1477236208819634246),(1004,684627416702812184),(1005,80273342496864),(1006,810728206269186100),(1007,657604719426961424),(1008,1040435979809554582),(1009,419244493120719170420776521546877722836998),(1010,1657381842846081063),(1011,136354073264332),(1013,2398355985748044693540),(1014,7268841412844082880644),(1019,1031445275444158597),(1020,1116993323170717828),(1027,88520953921552),(1028,193520556802065),(1029,1040455772025577641),(1040,841876909533061785575748182098),(1045,72241841050086835198623894),(1051,1121527164602957921),(1052,115759333124481663594061846),(1059,981897982155882520),(1063,9224493560170953719986),(1064,9445872513899271258316),(1069,77380587575316034992365765),(1080,4612122914324513988628),(1082,968374537145360519),(1084,1040449722765156487),(1086,8117436686676624883865),(1087,1860118046267359326),(1088,1657393389127606289),(1089,12148048019),(1090,9224227824150620029075),(1091,125906229469331),(1092,4612140928723358785553),(1094,619042261483807790925434208406),(1096,123314344747336099095494722),(1098,14942159953224739758086),(1100,1153060607123431581),(1102,779215654804922503),(1103,2398355985746165415956),(1105,8744783632612264771741),(1106,77380587534779238151618717),(1108,1396149423549374502),(1110,563005485268828220),(1116,119998505593084561080893444),(1123,1711436586065633372),(1130,125352781979717),(1142,193529012559952),(1143,7010555477762455486575),(1150,2213848007114865426452),(1154,4685968444013859700798),(1155,100617462030469),(1162,1261021641035644935),(1166,129757741613093),(1167,63777589254200074196631684),(1168,125906363785385),(1170,30528956037008634526974032),(1171,77378373745326065200660625),(1173,1022403437143310468),(1175,120960574963781),(1176,1711436586065338413),(1177,1441220604597878837),(1178,7047444454062500708488),(1180,136349240836228),(1182,563005485268828196),(1184,8523395679381877997718),(1190,118761685950660),(1198,1121500773102272665),(1205,118208238657672),(1211,1026940575633997924),(1216,4612122914324849532953),(1221,968378385771577497),(1225,119860593524862),(1229,626473226892776360596723966005),(1230,99517413433477),(1231,12617996332616565071891),(1232,103366241099909),(1233,1720444885033271358),(1234,1540282755446382614),(1235,7896134314484145922214),(1236,114860497212369227316109380),(1237,990912325283455116),(1238,1720444882952806462),(1239,3416421),(1240,3023205),(1241,3468379737509561810952),(1242,11363577188362450542617),(1243,626466879220458553219195666564),(1244,3383639),(1245,1040432130780577942),(1246,3383607),(1247,2547993),(1248,2287643992258225815572),(1249,3136225745947647483926),(1250,3416445),(1251,3121505),(1252,37783433354953239219109968),(1253,4612235516962065334364),(1254,4612235513113774637133),(1255,30225580658762184805892100),(1256,140754401828988),(1257,130857387319462),(1258,1265563178176757782),(1259,13023973324872827199510),(1260,12655038443398636167190),(1261,1540282755446104086),(1262,9445872506202152960213),(1263,1396149973036736534),(1264,864796143829500051),(1265,7121289985950399873177),(1266,154485746286640),(1267,3383679),(1268,7047480487808664354949),(1269,84122774044758),(1270,11363464594523139842073),(1271,990895282853224595),(1272,13134568226422339821604),(1273,869296994006646920),(1274,1157562001754161216),(1275,1153060609405583580),(1276,106115691282594),(1277,3468402264857574031380),(1278,2531613),(1279,1860053722890649650),(1280,100616656707710),(1281,16644866153),(1282,1720444882952806479),(1283,3137889),(1284,210562987049040),(1285,3449141),(1286,226505905651792),(1287,117659019255903),(1288,235851754487888),(1289,176478126587984),(1290,141295700901952),(1291,15906668685),(1292,13134550210373355077668),(1293,3416405),(1294,9445872482560169492625),(1295,228704928890960),(1296,3394583752915957235732),(1297,9224480046622218576019),(1298,959367336481177747),(1299,314470321581096005162735452204),(1300,3579091739247999860806),(1301,3514721),(1302,21542740062),(1303,2629941),(1304,1720444885033402462),(1305,3449173),(1306,25692699239112873404039188),(1307,115465033918161135642271766),(1308,1153060607592718397),(1309,881516070650823149021578166292),(1310,8523373159735077953688),(1311,1720444885033402430),(1312,3579091732649453518896),(1313,14093884496543291547703),(1314,14093884498192558989367),(1315,999917328065290406),(1316,3137857),(1318,4685968442362645954608),(1319,1992356458997280194564),(1320,7010469897823791005838),(1321,7121298999746992775313),(1322,16577429685),(1323,1153027619626958993),(1324,869296994543542434),(1325,11363577185613537116185),(1326,3137905),(1327,170978420703280),(1328,99517480640669),(1329,262470492037476332793191841836),(1330,549711270910478341008260219022),(1331,140754200232119),(1332,12617949331),(1333,120960776331477),(1334,1153060604975915181),(1335,106115154387079),(1336,1107989974219931795),(1337,13134550210372348305444),(1338,9445872513898734067869),(1339,77380587498732848208527522),(1340,1139529467276443805),(1341,16711868569),(1342,12617965749),(1343,105015844151461),(1344,3416373),(1345,136904701567129),(1346,3802616015973028001086551947563594716675489820),(1348,1873550777609060432),(1349,16643776599),(1350,945853788819996819),(1351,1396277518533058579),(1352,1071983718196240553),(1353,139100369076381),(1354,77380587539282836839481501),(1355,3579082728199984545812),(1356,3514709),(1357,1107991623487602838),(1358,1040457420286337199),(1359,1720444883154198590),(1360,116010759012502),(1361,9335052421375286984858),(1362,972894629648474259),(1363,9224227824150620029085),(1364,8818584112559025389730),(1365,1040428282288341127),(1366,9224371956933029240979),(1367,869294245496037512),(1368,115465033918152339079282710),(1369,15237582613719651172374),(1370,8117414157133615865989),(1371,972883632921452680),(1372,85838345315539249942134796),(1373,968374537145335958),(1374,118208439959606),(1375,139100503318685),(1376,139104932602039),(1377,26296534932603932728795161),(1378,1860016886029533206),(1379,3121461),(1380,37783433305389451108917273),(1381,9445602253386978402457),(1382,14020097521897922011165),(1383,77682671352606235182931997),(1384,1445688469291941908),(1385,12544348966810663952413),(1386,911155303937126173494917251076),(1387,38388007008281438160666684),(1388,314474552304843223513463930918),(1389,11437553318590417354790),(1390,1121523316177813670),(1391,869298093920936096),(1392,4685765761687045423142),(1393,126034501659974905484714052),(1394,119860593524904),(1395,1121523313090568342),(1396,869298643609600157),(1397,762659319474357768217977626628),(1398,7896102784337878106254),(1399,74356280534697629862477956),(1400,12617949221),(1401,1387154318989631508),(1402,3449175),(1403,3137879),(1404,16711999704),(1405,16040648878),(1406,3449161),(1407,3837359668177857445896),(1408,9076667379610442653865),(1409,3837359668177857462280),(1410,3137847),(1411,38387896201690914952200230),(1412,129757741858885),(1413,12544240884268098887705),(1414,1477237858892283912),(1415,74357461319975881103687815),(1416,1135033015347019972),(1417,135252212621462),(1418,27649646686),(1419,1031430430090764457),(1420,9482765990501683732649),(1421,1139514621721690274),(1422,9482765981703577444516),(1423,1157564209166614592),(1424,1121513419298078873),(1425,1783483730447679532),(1426,38388006895683748747452445),(1427,1589839396126556220),(1428,4612235510914415722556),(1429,9298190461723391656069),(1430,3514711),(1431,1387141674270367780),(1432,940942028867007175288410308644),(1433,12282405028),(1434,12618144956902162448454),(1435,960734561463297070718536327172),(1436,17181909088),(1437,37782953658532082238308398),(1438,74356059200793093166407842),(1440,28412966863738020437475350),(1441,139102919516317),(1442,972895727750684819),(1443,762659319474267695125717221380),(1444,9445602264932722991264),(1445,1441221704109449264),(1446,1139536614974398628),(1447,1139514621251829917),(1448,131406002446470),(1449,4685765758937930792998),(1450,6937193211099269804917620864696407),(1451,12148162621),(1452,118761551708253),(1453,1396149973036736550),(1454,139100368961693),(1455,77378373722804218773110941),(1456,32644834507279763912695890),(1457,4686022487209388245054),(1458,5132058766046563128806739832709273),(1459,75262642858011976906588310),(1460,11437553318590417379366),(1461,9187519004480455884934),(1462,9335160511064878760114),(1463,12544222866021097578525),(1464,9445872513899338244253),(1465,17181909223),(1466,1711437685778513980),(1467,23623114846),(1468,194068164886588),(1469,3579091739246523301948),(1470,1026926273861558336),(1471,89162190343223924555874370),(1472,117661570228358),(1473,9297920205609078169724),(1474,1540282755446382662),(1475,911199133069738087119481217104),(1476,2398355985748044693524),(1477,23623114844),(1478,4612235510914550038588),(1479,188572754493532),(1480,1711436586065633340),(1481,9076870067985174544455),(1482,4612235516959917588540),(1483,999917878961578119),(1484,107598382910851809831845897),(1485,1765458338164301830),(1486,3579051200253008257049),(1487,11437553318590417379350),(1488,8781474434586324025489),(1489,1720444884026613847),(1490,1153027619291414685),(1491,153941761531912),(1492,193520556818449),(1493,1531279404817883156),(1494,1531279404817883218),(1495,810733700538114069),(1496,3121493),(1497,567044848352607465658708041748),(1498,1153060607593250997),(1499,1787965337157812228),(1500,4612100396326377136148),(1501,27808430157955459302195208),(1502,3837359667078345818120),(1504,69822144565298025548980369),(1505,1026919676791791668),(1506,92919001407633),(1507,9187509956592358137880),(1508,14020088513049064480837),(1509,127005875388591),(1510,3394583752915957219336),(1511,1121523315170803797),(1512,3481929),(1513,3579051193653321211912),(1514,118211795779737),(1515,103366375415972),(1516,13134969046789176180772),(1517,103366240837765),(1518,1108012517094375535),(1519,5050891988826315025442131657539681),(1520,68915413338628502156787877),(1521,136904700829761),(1522,8117414171977224265868),(1523,17181909118),(1524,1108012517093875847),(1525,27918082140),(1526,1031448570488758405),(1527,25569271900),(1528,563017030879158364),(1529,37783433354950489835978772),(1530,940942028867007175288410374204),(1531,92917859672101),(1532,124807187701924),(1533,9187518980837935988886),(1534,3023201),(1535,51510140682738183651674896389533696022),(1536,3984965147614998298672),(1537,454916894853079110),(1538,3449113),(1539,9224371956933029675165),(1540,2398346971949840891912),(1541,2531609),(1542,15235195044),(1543,2924873),(1544,102770058244436240212721684),(1545,2398355979149095649300),(1546,38388006945228844220153904),(1548,4685909894469455069254),(1549,871612556682188538033276657684),(1550,9187509973085032554550),(1551,6715317457704702353462),(1552,153933305774085),(1553,153935184863237),(1554,125906229543045),(1555,1108016912255041711),(1556,1139516821281816738),(1557,1040435979809628310),(1558,999899734335553686),(1559,9445602261084432236694),(1560,13134824931601100324932),(1561,63478101351928034480901809468806398031),(1562,9113664467040757555333),(1563,106115154362518),(1564,1135032458745126981),(1565,126037453485805520191979605),(1566,130307430383781),(1567,9445872512250003554485),(1568,9076766473646993752159),(1569,14647012062339038109700),(1570,15053020599039849799746),(1571,1139540462862303411),(1572,626464157034187868781751107717),(1573,118209446625427),(1574,118209647976595),(1575,25994340335139282386731012),(1576,7121262956098378498064),(1577,1010197459362789713817104908354),(1578,4686035998008270356542),(1579,572010485097603134),(1580,1396163717401862163),(1581,1396149973036507155),(1582,1108003718786638002),(1583,1531277205727518788),(1584,1585336894333083677),(1585,1585336894333083733),(1586,130307430523052),(1587,38386973864499874327928857),(1588,88514981232656),(1589,125358017388709),(1590,8412706206641659936900),(1591,136354408882380),(1592,74962477587087005037723798),(1593,4612172460518827065373),(1594,14094708658021262041135),(1595,136903963369685),(1596,292768062317445137),(1597,175934678769712),(1598,1121513969188003992),(1599,32946955232168386186657838),(1600,1585335794821406800),(1601,1711437685778587708),(1602,1711436584052031547),(1603,136353871487108),(1604,1720444884831576111),(1605,2576128491667288936085707345477676),(1606,74961370773433731190620313),(1607,210015244607550),(1608,139100368904339),(1609,1139542110049312935),(1610,14020966716625669070893),(1611,1711436584052072507),(1612,940942028867007175288410570820),(1613,6896281739058667973788143892611076),(1614,119687567288490562035482690),(1615,124809335447748),(1616,168797668150216573936684183442075429158916),(1617,9445872497403912167588),(1618,210015244607582),(1619,120960709206212),(1620,108312969494662),(1621,193520556818509),(1622,58337681342873122077122715),(1623,562167573797991605099480959979389916266540),(1624,1603340298196131908),(1625,1720444884026376251),(1626,9298140916629932490908),(1627,8412683654554367066212),(1628,262470492332633250670230126598),(1629,8191210148874046062737),(1630,120960709206085),(1631,544758604907153010367893471240),(1632,114852565098908380782043185),(1633,13134550210374361849892),(1634,1139547059999326365),(1635,76473265944715673285705885),(1636,3837283092686849622024),(1637,12101532542244747280389),(1638,106115154485405),(1639,1860056473280430142),(1640,136354073264205),(1641,14056905430107817787460),(1642,56826646987983072070380302455355416580),(1643,1026939476592181380),(1644,2576128490155799620174094440783916),(1645,193520556802127),(1646,4686035998008270356540),(1647,1026940575633998021),(1648,8412697201091874013390),(1649,122408425186410819356295234),(1650,2287643984011888607240),(1651,119688342092277903713206338),(1652,3579091732646768836616),(1653,572014333119815688),(1654,9297978721614351212598),(1655,126035128849273411945013316),(1656,106115020128413),(1657,2398355985748178911254),(1658,9076770979996205965510),(1659,74357461319984127709347974),(1660,40878142403238244656329589621535522871),(1661,1589821251701473300),(1662,75264155477481682472017972),(1663,16040706225),(1664,4686022494356415168604),(1665,8117490733720645378193),(1666,7674638264415596716172),(1667,6493974569610130817159),(1668,16040730798),(1669,563005485268770852),(1670,1837515932202229766),(1671,12987985065750416711748),(1672,153933305790471),(1673,569517405508739995735025655944),(1674,175926223011885),(1675,130307430326404),(1677,812187197062818173496804802585),(1678,626466879220458553219195666567),(1679,626467483461813756522984087606),(1680,7674638256168252850309),(1681,824241754735673470),(1682,8412683654553561759844),(1683,881501563393400308432514744324),(1684,12544240884268098854917),(1685,75264709141078651300274302),(1686,846844077627690166491336065044),(1687,140754200223897),(1688,193520556818524),(1689,4612235516962065334301),(1690,67102983767830900373586054),(1691,1724945734069534770),(1692,126457663250569),(1693,887301495367737478),(1694,3579091739247999860758),(1695,309516445619338755318233964597),(1696,74357129233564152391721113),(1697,7010550965915685666961),(1698,2150175605558518084890695901233196),(1699,3984965147614998175761),(1700,4058752123909836505136),(1701,118757994471559),(1702,37782510954696409709248534),(1703,118761685516441),(1704,138003474981060),(1705,4612172460519632535612),(1706,9335178527112722612397),(1707,14020097521897586565173),(1708,9150346227178059522133),(1709,609138438938087858917432942761),(1710,9076766467046702309459),(1711,119311306506264),(1712,129757876101316),(1713,139102516584605),(1714,9187519006128649724039),(1715,1121527164602982497),(1716,136905775038518),(1717,16711876662),(1719,7121298999747663904913),(1720,1477237856945774609),(1722,837766848812695697),(1724,3579091739248268337174),(1725,563003285842878486),(1726,68725986926652),(1727,12617964804669589348377),(1728,9224480049372071608498),(1729,1387141674270367764),(1730,972870438983245957),(1731,108314513285254),(1732,1261037034668236822),(1733,626472921746240428066419949592),(1734,12544222866020157857817),(1735,103670074941846170930438166),(1736,120960709206169),(1737,1040432131183288470),(1738,1139536614974136489),(1739,972885831676248197),(1740,1535760461839351828),(1741,175926222954541),(1742,125906699329705),(1743,11363577191111095369757),(1744,118760209064086),(1745,13134568226422340206669),(1746,1035920832221872144),(1747,9335178530960543547549),(1748,118757793144968),(1749,1108005919353659542),(1750,136903627374745),(1751,1121515609998917656),(1753,9076770979996205965462),(1754,2435177404754204606468),(1755,13023838211936606199833),(1756,92919001432209),(1757,11843246591219194896409),(1758,118761551708365),(1759,37781330218940160975192086),(1760,972883632921452694),(1761,136903493345433),(1762,1040432130579267720),(1763,16711876823),(1764,16711876791),(1765,762645420148287538240942415892),(1766,1950087779065298964),(1767,1130525566757953671),(1768,999917878962151559),(1770,9076838537839242788999),(1771,202864257892400),(1772,9298199470571846541481),(1773,1031427681311695017),(1774,1607845547359404112),(1775,33249445004552116728627268),(1776,12876304794493026664514),(1777,153933305790481),(1778,115457101809195093984813111),(1779,792726454291079303),(1780,74357129229057803783684231),(1781,1139528917520195737),(1782,262463237744553761983627837444),(1783,1153060607593439420),(1784,15385134050509878386741),(1785,92919471218823),(1786,752184710319382660),(1787,120960776315027),(1789,127008962543780),(1791,138554371571901),(1792,1040435979809603750),(1793,8781690634858308878470),(1794,25692072022796618007199769),(1795,4686036004055785652309),(1796,8707894651362471149736),(1797,115465993148859566548385839),(1798,1040457421293019305),(1799,4686036005155297280085),(1800,1040457420286312617),(1801,15385147560759206117436),(1802,15237433991081979469849),(1804,2793783),(1806,779215655408902277),(1807,15385147558008279416877),(1808,115465033918153988346724374),(1809,945889557857517472536567668758),(1811,1040429932092973222),(1812,869295345141883030),(1813,100617059377302),(1814,1657385142991986736),(1816,1139536614974202029),(1817,16712130686),(1819,9482765991601396687017),(1820,11474446838077608960055),(1821,8449626715836214706308),(1822,122409126279778658928443396),(1823,136903627808861),(1824,119860593524832),(1825,14093884496544365551703),(1826,262470492037476332790507159556),(1827,16577372324),(1828,1121513417351659673),(1830,14093884498193632993367),(1831,96768366002309),(1832,7822122094977765023765),(1833,8781690619463803961513),(1834,436900845264027665),(1835,1040455773166313607),(1837,100615448461408),(1838,1022421581635739802),(1839,11437373172956055117849),(1840,1071983720276615337),(1841,14093884498192760496190),(1842,117661570228361),(1846,15237433991081509568537),(1847,103367843486942513972305945),(1848,103374594950219900188172295),(1849,12617996332616565317651),(1850,462799306899207946952516221462738133770261),(1851,2251609936497372893390938420232236),(1852,15089914069593136472110),(1855,135802303979684),(1856,454916894853079060),(1857,136903627563161),(1858,38387453493357689371549721),(1860,38386973832974677137874969),(1861,12987079838376689066064),(1862,1585336894333091927),(1863,15384967400829514850329),(1864,32644834507279763107266628),(1866,38388006882169101775986713),(1867,63473212966826715842528976156623970310),(1868,37783433354955438108090450),(1869,1531279404348096532),(1870,12544240880419607060505),(1871,1261038133911388179),(1872,17614096554156082120614521895129235460),(1873,15385039467769401614361),(1874,117110270566547),(1875,1720444884026400827),(1876,1711436585126060123),(1877,15089828501747556081668),(1878,1711436585125765173),(1879,14610393324560650289196),(1880,1585335794821480477),(1881,36266966164659857396906763469619957039424327589892),(1882,3910970977696532979718),(1883,15089819494548301324294),(1884,1477237858758156356),(1885,14905541226988472623148),(1886,8117454704923626414213),(1887,761196308224721029),(1888,119989097627488584571437060),(1891,13134550210373489418276),(1892,119989023840511190087385094),(1893,14093884496544365289527),(1895,7010605009111415439502),(1896,2150158273491163044394182490865668),(1897,9076838540037124972679),(1898,9076667379610442629270),(1899,227056332455986),(1900,1657384043480211527),(1904,7305658333200229924999),(1907,106113677393944),(1908,981897982156111924),(1909,104465886920839),(1910,14905446628856175190060),(1912,32039855016569794759639046),(1915,6715425574331791884309),(1916,14020088505352482988085),(1917,1387176309222187044),(1918,9076838540038198575241),(1919,74959341356802818448203829),(1920,14905446628856040955950),(1921,810731502253547541),(1922,114859316620739711664037924),(1923,1540278906819895303),(1924,1482915),(1925,810733705034899477),(1926,8412526029114077519893),(1929,88520954478620),(1931,92369782513692),(1932,13134644787616005259300),(1933,1040457421158785193),(1935,6494042131851214160008),(1936,136349105725449),(1937,783720904035377307),(1938,76472675441733133845897361),(1940,1031427681043259561),(1943,9335043392732199649437),(1946,819734303528853558),(1947,7305698876042572267655),(1948,11363649248705133297709),(1950,22884917340),(1951,161632437460998),(1953,136349710737540),(1954,1040440378527244457),(1955,1720444884831682607),(1956,8191345248616529993875),(1957,175926223028241),(1962,32038895686787773938122796),(1963,68915413338628502156787844),(1964,8412526042313049579686),(1966,1315106070867517444),(1967,100616656707691),(1969,824258249289384093),(1970,12282257460),(1971,175926223028271),(1972,136351724003460),(1973,75264155684703897294020742),(1976,1108012517094178982),(1977,1116978479696093205),(1979,1589831148581290032),(1981,702645111196655637),(1984,2435177404754204631044),(1985,9150346253019401756804),(1986,454916894383292445),(1987,38386973832974677137874966),(1988,202864257908784),(1989,136345952182359),(1990,3023169),(1991,9298190461723324547204),(1995,9187302802008508219542),(1998,135805055565988),(1999,84122774044798),(2000,1873552976028237894),(2002,761194658957279365),(2003,1035927981732978822)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2711032 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x214a059c0b30739 0x34f23c6cabf01d6 0x213441485670a72 0x3dec55f84a10f1a) (w 0x3ec7c3478d8202 0x21a67c388cc902b 0x2442b881510dd 0x21a240ac0eb01de)) (q (w 0x20bc07a88b30216 0x2afc3c68b1290d3 0x1c45f88690c82 0x47c589478d849e) (w 0x21a63c68641000e 0x214c406836b06dd 0x3e1478b8e550a4e 0x22cc460837b0daa))) (q (q (w 0xdbe07a85670942 0x39545ef81b51019 0x3e1c1bd81011186 0x23342b3836f1166) (w 0x22fc07a839709b6 0x23243c6800710d2 0x125c22b8f4a800f 0x233c07b885686df)) (q (w 0x17de2fb88e888af 0x1b5646f80f710c9 0x1f023c6c5f31499 0x16ec0ed47c181e2) (w 0x238e00388e110d3 0x238c07888450f1d 0x3d4003824f1e1a 0x8a41608d748f1f)))) (q (q (q (w 0x1f0447448e385fe 0x6c45ef47c181e2 0x40472a8843100a 0x21342b3837b1f0e) (w 0x14246e48ef70f82 0x3c2c25c84db0f1e 0x93c78180f5072e 0x1f0609c8d8a8f1f)) (q (w 0x7b405e82ad0455 0x11f43d785f908e2 0x52408b8f6b1b2a 0x37cc2c48d6715f2) (w 0xe7c0d7898717be 0x1f0417389710bee 0x1c3c7824f09b6 0x1f4205ec0f5072e))) (q (q (w 0x40475f8df3151a 0x259c36a8f87035e 0x176c325862d0c56 0x1c3c7824f16e6) (w 0x2daa156c0bd01ea 0x20840d78d1f1be6 0x48c2c48457150a 0x1c3c784a109b6)) (q (w 0x2f412780f701ea 0x24ac6ca4457855a 0x47c17d8f971f4a 0x115c36a88f91136) (w 0x12ec003878f049e 0xbee00384b90b76 0x159c24887671949 0xfb42de85bf12d2))))) (q (q (q (q (w 0x3d400382fb08af 0x2f7c40e42fb817a 0x201c0a580811b4a 0x159c7c38e550202) (w 0xb9c1cb813909b6 0x20840bf44bb86f6 0x171c50d8b4f02ba 0x36545b5872d040e)) (q (w 0x25942c4854b1be6 0x224c789896710c2 0x128426d85bb0976 0x1c07a82e701ee) (w 0x34dc34944bb849e 0x152e2e185bf0b82 0xdec2a584bb07d9 0x2f415682fb0562))) (q (q (w 0x3d43c780070942 0x237c09188dc817b 0x1ed446e41238b76 0x233c1bd85bb11be) (w 0x76c47485670246 0x136c05e88db11c2 0x3d41cb80070f1e 0x3dec40a875e817b)) (q (w 0x93c3278a5506d6 0x12e428480f50592 0x177417380bd09b6 0x1f1c2dd84568247) (w 0xbcc1cf812301ea 0xd5a07ac007017a 0x25fc433863d16ca 0x38c2dd8f850696)))) (q (q (q (w 0x3d478482c90942 0x2f409184db05e6 0x21a44b240e3800e 0xb2417980e312d2) (w 0x3a4205ec007017a 0xa5c38c40e387aa 0x2c6c1b840f58532 0x25b477f8c8c8247)) (q (w 0x212425c84db0a0e 0x1c12788e501e2 0x356425c8713017a 0x1e05e8989000e) (w 0x2f631486370601 0x1a5a127c37b1165 0x18dc2f7830706e6 0xfbc08085b5093a))) (q (q (w 0x26e44f38b3509c2 0x364a156c5670c8a 0x13c52742f38202 0x18bc34442fb89c2) (w 0xd5e1478e108697 0x4041cfc9d5027d 0x3aec3c6871688af 0x12a4082839e8977)) (q (w 0xca419a84ba873f 0x3aec1ce44bb8596 0x42403786b10976 0x1b0409f81450e72) (w 0x16043d5874b0dda 0x136c4668a0f073e 0x230424888c5116e 0x21422a5c8bf1162)))))) (q (q (q (q (q (w 0x152c41745dd8cbe 0x1ac478082d48a97 0x424037861d06fa 0x4fc0a286910d2e) (w 0x1e7c37686c113ce 0x283c2c0839f0f56 0x231445b84db119a 0x153c2aa8ae48bef)) (q (w 0x17bc24885f68cbf 0x162446488bf106e 0x152e41788b10a96 0x29e22fbcf770b01) (w 0xc1409f46d5895e 0x20323afc5810e27 0x21cc6748071143a 0x22fc24884db141e))) (q (q (w 0x152c45988b50d36 0xc0a2a5c8c9105e 0x16020e8c1d1039e 0xabc18341cb8396) (w 0x1e3e2318e768f1b 0xb2e1ce82cb0741 0x7444dd47b59d76 0x11bc06147c18c8a)) (q (w 0xeea3e3c0a30356 0x253a1ddc3b50eda 0x1db600384db18fa 0xb543c6c3730f19) (w 0x21ac7c5833716f6 0x82c3228321122e 0xb543c6839c900f 0x1d2c57389171336)))) (q (q (q (w 0x265a3c6c20b0c8a 0x1eac2be856715ce 0x201c33b867d0f1a 0x19de2ac85270202) (w 0x2e2a3c6c3211f15 0x4fc403c6ed0f56 0xbca33bc5270cee 0x279c30342f38c66)) (q (w 0x265c09f86e31372 0x1a243c682f30642 0xbce10586450696 0x88c727826303f9) (w 0xd2c12e83908697 0x74c2c4868b05fe 0x2b9c3df862f0c6e 0xd2e105864509b6))) (q (q (w 0x265a179c6a105e5 0xd2c17946079c42 0xbce2a5876d0cee 0xc1c1b980b3132d) (w 0xb54157862308ae 0x115e14182468697 0x18dc0e98e010626 0x2b9c11187bf04b6)) (q (w 0x3e2c1a546778416 0x19dc48b820b0c8a 0xbcc19382db03aa 0x4fa179c54b09b6) (w 0x2dda1a5cae70202 0x1bac515834b1f16 0xbce2a582f30e4e 0x224c72d8e1d0721))))) (q (q (q (q (w 0xbfc1b98c791036 0x2fec3df81010c6e 0x136c179896d121a 0xbce2a5820b0c8a) (w 0xd2e24885670ebd 0x236c5fd88e90202 0x152c10582f311ca 0x279c2f78a3685e7)) (q (w 0xfbc3cf849d1372 0x1d7e2b387210b02 0x1e36248876d8202 0x1ac43da84bb1a29) (w 0x33a43d5806f0e96 0x2dda40ac4910b02 0x20863d5881d8ace 0x23ec00481091029))) (q (q (w 0xe7e4818567073e 0xd2a40ac6ed1041 0x23d44758903073e 0x135a179c2f3119e) (w 0x1234307434b87c6 0xe46548220873f 0xb0452c850b09aa 0xbfc0948f690c72)) (q (w 0x1914537838d186e 0x253c26d88a70416 0x2dca410c0071582 0x208447f88698d36) (w 0x3aea179c54b05e6 0x1f462448218532 0x16240f686a89247 0x12744e98b549257)))) (q (q (q (w 0x26b434883730bde 0x19142b382ad0c36 0x202a156c9e71372 0x37124c7c3cd0792) (w 0x4a44c7839103ca 0xd5c730499b825e 0xcac19d871686af 0xe7441083a29377)) (q (w 0x106c2e8839e9043 0xd0438b439f9746 0xf6453949d5865e 0x1daa50ec1dd059a) (w 0x138445c84a708be 0x26e42b384651497 0x20841168f00949f 0x1ed6358822d8f6a))) (q (q (w 0xdcc2dc86371c01 0x28dc4d683ef0bde 0x26e44f384e109ca 0x2e4c26f4a738c8a) (w 0x2a1634b89ad0bde 0x21323afc4910ebd 0x2124573883f0f1a 0x152c17988330416)) (q (w 0x152e2548db485e7 0x18942dbc5b7146d 0xe042a5478d9cde 0x26e470a862509c2) (w 0x152e08582e70012 0x28da543c10b027d 0x24342b38e6f0726 0x279c1778b9f03fe))))))) (q (q (q (q (q (q (w 0x2a1c37189bd1372 0x2a3617982b10216 0x160c1f9843b081d 0x298c384848b0402) (w 0x2afe2b085651646 0xcd416d824b0745 0x39c455f88b895cb 0x2c8c38482010002)) (q (w 0x2afe08582e70012 0x42c1778ae51322 0x397c1bc83750562 0x2f443a487ab12e2) (w 0x1bb454089bd1372 0x1b9437186e90dd6 0x246c1798a8d150e 0x279c3c64a8d951a))) (q (q (w 0x1e362b3810b1372 0x2cfe39a88030d29 0x11bc1498f230351 0x2d9624c8b5588e2) (w 0x25b4543878d0dc5 0xbcc5468869132e 0x1b8c3c688e8951b 0x42c54688db027e)) (q (w 0xa6413d4a8d85e6 0x2a344244b93866a 0xb343bc8b34977f 0x9e424e8db507de) (w 0x2da462c810f03fe 0xac41738009173e 0x1ac23bcc5ef06f6 0xb34711810f021a)))) (q (q (q (w 0x1cb43998a81165a 0x2e4c38b88410ef2 0x1a5c32e85f3178e 0xb9c0048a43135a) (w 0xdec2b382b1108a 0x28ac5bb883e8ef3 0x20fc2b387791002 0xbcc5df8831106a)) (q (w 0x21345df8869151a 0x194c29842f3951a 0x2772298c6270c5e 0x156453c84d910b6) (w 0x6c00f83c68ef3 0x216e1f383e1085e 0x337c00f83cb09ad 0x10be217801b002a))) (q (q (w 0x2c544eec20b0559 0x2a364b6856711fe 0x134a452c1b11149 0x2a344644bbf8a16) (w 0x3b408487b4951b 0xf4c7684bc781ba 0x35425efc4150826 0x4a44c74bfb87d6)) (q (w 0xf041e184de982f 0x312603082fc986f 0x1d0c4dc89af1495 0xfcc4d94c598e82) (w 0x17cc4dd49b380d6 0x26ca410c39f1042 0x42c71149b38212 0x152c0288e6e98fb))))) (q (q (q (q (w 0x159c08589b90c4a 0x1cd440186068a97 0x159c0858e5f13b2 0x36d402381428c0f) (w 0x2d0424f8bbe93b3 0x1b8c303838113b2 0x2408584db0a96 0x25b42b382b105ce)) (q (w 0x21ac003894f0ab2 0x37407680e9151a 0x2182303c8e505e6 0x266a4ecc85713ba) (w 0x18dc64f8e010072 0x82c72d812f16d6 0x136c47a889315ce 0x31641f987b4951b))) (q (q (w 0x307423188f70f6b 0x139451b800911d6 0x2a342b389dd194a 0x27764f389b910d2) (w 0x23d45e385671459 0x2b9c00488fb11d6 0x37407689dd0202 0x19dc6d349dd90d2)) (q (w 0x164c2cb85cd03aa 0x327c4b283cf0b76 0x1efc31785850b12 0x207447a886115ce) (w 0x136c4ee879f0f66 0x165e30382f301d2 0x276433bc5670d55 0x165c293855910c2)))) (q (q (q (w 0x31ea2cbc2f301d2 0x205c11488e3052a 0x1e7c0a18ba900ce 0x4042b387410dc6) (w 0x82c5738945055a 0x165c47889091116 0x181c434863d000e 0x23022cbc8bf055b)) (q (w 0xf042b388b50f6a 0x118c65280dd01da 0x159c27289e7146e 0x28dc2f78d671372) (w 0xf064f389b90ace 0x22dc45a8a2d178d 0x159c4f38ca50ace 0x159c58a43c18782))) (q (q (w 0x181c17983c108c7 0x181c4348597055a 0x2ad44f78e3c855b 0x6c44b483271e02) (w 0x6c4792826d1586 0x3740768c791036 0x156444982e70012 0x24341bd80e910c2)) (q (w 0x181c156810b10d2 0x152c58a43c185e6 0x2ac22cbc0ed0ace 0xdec5cf8d8f160a) (w 0x152c50646ab8ace 0xbcc2cb83c08f6b 0x1c4a243c1855a 0x21a448445978782)))))) (q (q (q (q (q (w 0x42c30385970d56 0xab600383c1055a 0x9c46e85bb1619 0x12a407f858b005e) (w 0x1c8427083f30c36 0x1e7c4f389b911a6 0x12442c087a315fa 0x2b9c45840ff8ace)) (q (w 0x236c07f83c18202 0x33f451b4597800e 0x159c46988e1149e 0xf0440ec9e71372) (w 0x16043d0879f135e 0x165c07385670922 0x3fc46d459791b6 0x165c467810b000e))) (q (q (w 0x1e7c4d7881c81ff 0x159c24885810f42 0x233c08580ff01ce 0xbcc30388db0b2e) (w 0x2445fd40ff855a 0x15640c28ab50bd6 0x165e0358db4855b 0x37122f5c0ff132d)) (q (w 0x1ebc64f803f0072 0x2b9c09487bf025e 0x21bc2ac84db119a 0x3fc17985eb01d2) (w 0x2441b98b648c0f 0x81c78080bb1586 0x8ec136829f038a 0x209c0d88f250142)))) (q (q (q (w 0x19c03580710d62 0x71649f8991115e 0xdd41bc8d9b157d 0x1d243d58e5f05de) (w 0x1bb44de89b917a2 0x50c37186e90dd6 0xac40858991038a 0x1564434891b12e2)) (q (w 0x17ac06e80ed119a 0x240c17980e910de 0x1c4a980ff0c0e 0x155477441c581fe) (w 0x71447442f38a9e 0x17ae42480ff81fe 0x15ac303c4a709c1 0x1a8c36980fc903b))) (q (q (w 0x12a473940fd838e 0x222e0d88f248da7 0x32ac2c08c611939 0x27660ec8b2291c7) (w 0x1244573820b0ed9 0x17ac426882f107e 0xe4c59a476d81fe 0x2b6c4d6869703fe)) (q (w 0x159c4de89b913ce 0x21a441a8a0d06f6 0x20fc248884d0ace 0x20c43b688330562) (w 0x203207fc5eb01fe 0x1fc7c143938536 0x38407986b08bd7 0x99409f476d93aa))))) (q (q (q (q (w 0x42c07488fc84cb 0x26e469648fd8562 0x4fc37286e31502 0x15d40d549dd81d2) (w 0x15d605087c70346 0x3912516c1e305b9 0x14143264a4f87b2 0x2ac63208d68951b)) (q (w 0x209a3c3c7870825 0x14143284abf8552 0x18cc61e86868ca3 0x2ed42aa82df05ca) (w 0xadc6f64ac386be 0x8441fd85b8856f 0x141453342118bf2 0x122c29e858287f7))) (q (q (w 0x2ed614b89ba96cb 0xe8c1ce82991dd9 0x2f1e6f0854c977f 0x369a5fdc0750295) (w 0x72a451c5591146 0x1ada0e5c9e71372 0xaf46b74c3d866a 0x15f42968c4498b3)) (q (w 0x3cc50e4c7b8b02 0x32361bc8f66943b 0x1c7464ecbbf1376 0x33f61f88a4a99bf) (w 0x183a68ac10d1d81 0x2efa68cc5bd0b7e 0x3c045df4d1f9376 0x2d9466f4d2d8e3a)))) (q (q (q (w 0x35660858d889a6f 0x210a691c1291a45 0x110c2ce4d6981fe 0x26ea221c499088e) (w 0x1bc6654d6d8d62 0x267e254899e9997 0x35be09f88951a3d 0x1ac267eccfd09c9)) (q (w 0x3f244ac8951842 0xa1411240c98192 0xdec19b8b7a9843 0x22fc50788cd10a6) (w 0x35ce26d85270ab2 0x19464648651105d 0x18ac52a868109a5 0xaaa327c5050c9e))) (q (q (w 0x16043d586ed174e 0xe7451c8a428557 0x1eac3cf874b13ce 0x20540a14a3986f6) (w 0x3fc2828778902b 0x28e42c047799132 0x22c445984911ae6 0x230c46480ff07f6)) (q (w 0x20821fdc8cd0ace 0x1ac03786b1012e 0x267c63e88b30556 0x26e44f384650f9e) (w 0x1eac3cf87a50e96 0x214c24885bb0b02 0x230445b88730ca2 0x1de42b3863d118a)))))))) (q (q (q (q (q (q (q (w 0xdcc70046519186 0x233432883fa8ef3 0x31aa1fdc8bf1192 0x18e4328c4d51b7a) (w 0xbfc10786ac9043 0x3fc31e82bb0bca 0x1ab412788cc8d5b 0x2052127c8c306e6)) (q (w 0x1ab646688b30216 0x233450787b51165 0x20bc356806f0922 0xa5c6b646ad89b6) (w 0x26e41d0839d133e 0x1bc3d5879f0e96 0x1244155858100d6 0x21cc429882f141e))) (q (q (w 0x1ab426d88c5116e 0x18f407f8d63049e 0x6d40a7424f9186 0x287452583930202) (w 0x26bc4dc84650746 0x1e843cf874b0d82 0x141419b85810f56 0x283c4628139038e)) (q (w 0x124446085bb09b6 0x352c69d42ab919a 0x136478b86ad82aa 0xaac42985590daa) (w 0x93c32785051162 0x93e46483fb117e 0xaae1278b1f1191 0x93c07f8ac31169)))) (q (q (q (w 0x22d2155c8c30556 0x232431e82ab151a 0xca127c24f1186 0xf64079808900da) (w 0xdfc34a403383ba 0xf5467740898cba 0x124468c42ab8b76 0x23ec741898887f7)) (q (w 0x19761ea8cb08c9f 0x25fa3dac5391295 0x256c46281331b26 0x3d7c18148158576) (w 0x202c4bf48738c8e 0x231409988730c6e 0xbf4034897e90e7 0x28764c08913071a))) (q (q (w 0x25fa51ccaf30989 0x25d44628e2b1c22 0x16ec0714a4b9806 0xe2a071c5c10b7a) (w 0x38c4ba88c51c56 0x292c293853910ce 0x252c50e898d0922 0x22842af81330ee2)) (q (w 0xbf2071c3ef11c2 0x25fc105835709da 0xfea1c5c8c51b92 0x12442dd858117fa) (w 0x21cc071838b12ea 0x3c409f40e39312 0x25a440a80e28717 0x23ec4ad864f108a))))) (q (q (q (q (w 0x17062e78e0681c7 0x3f2327c6411535 0x2edc3b587950a66 0x330434940fd838e) (w 0x1c7c36089e70fea 0x195415882d504f6 0x205629f88ac84f7 0x16c42d780630429)) (q (w 0x189c3168aa680c7 0x3dc6cc8ad2842b 0x22861438b4890e7 0x51250ecf8d0c25) (w 0xa3c1ca4a4b808a 0xd8e1b1868c951b 0x1a3646b800711b1 0x8a240bc071102d))) (q (q (w 0x22f2561ce4f0106 0x257a569c8bb000e 0x17c434b4b1f800e 0xac2654b498ad2) (w 0x1eac37680ef028a 0x23f25d3c7a11436 0x9c09f4bfd868a 0x325c5914c6b8286)) (q (w 0x11464d4c95992a 0x32c6694813f028a 0x7b42d080390449 0x18f42c485ae9983) (w 0x14561c6851499df 0x346633083531109 0x34a60fa8c0d0d51 0x1b2269dc52b0835)))) (q (q (q (w 0x132c26280450056 0x13ca6b6c13f028a 0x1e726b9c3c90796 0x35de2938537194e) (w 0x3626479800711e1 0x177e38c87c30bbd 0x9423e1cccf0e81 0x8ec10787e1051e)) (q (w 0x47c57388ba999f 0x196432b8b3a9b17 0x362e6c589489b33 0x17126cdcae90769) (w 0xffc1b84da58072 0x37160168db49b63 0x74c0e7801916d5 0x20b44538a7b1136))) (q (q (w 0x229e6de83ea9137 0xac407280f90dbd 0x374e25281128dbf 0x24e26f0c0e51d91) (w 0x28ac4764ded8a06 0x37e67c48e2c91db 0x13926fecce31d75 0xaac5444e1587e2)) (q (w 0x15e270bc4910a6e 0xdfc6594cfb99f6 0xf442ea89a89c37 0x26bc4f882cc9c3b) (w 0xbb24f8c1dd1502 0x73c7b84a5f94be 0x1f4431e823f03a6 0x73e00c8013003a)))))) (q (q (q (q (q (w 0x24e20e9c29b0745 0x740098019039e 0x6609987828027 0x211a0e7c63f1271) (w 0xcf4776423f9bda 0xac46df4783977e 0xaac58889769b7f 0x13fc3ce8b8b0f42)) (q (w 0x10ac20f8425079a 0x1eb400983c71aee 0x4c4c787d09aef 0x31ac2cb4ded8f22) (w 0x30147a382f10286 0x187415c89bd13ce 0xe8452f87410e8a 0x1ac15b42b986f6))) (q (q (w 0x50c6358c5b05da 0x3cba15bcc050e5e 0x2e2c01085270362 0xadc3a287a31a6e) (w 0x35dc15c8299052e 0x31e44e187df0fba 0x13fc2b185690f3a 0x13f46b98e410202)) (q (w 0x10ac1de876f0abe 0xf2c20f84250792 0x1ebc1bd863f0026 0x863c88ded0f8a) (w 0x1a5c2f785af0fa1 0xef600983c9079a 0x20045158b771c81 0x1f141bd8021077a)))) (q (q (q (w 0x1094215863f1bda 0x24e43d78013083e 0xef62a08e1c8043 0x109420f8021047d) (w 0x13e211fc0130856 0x211c1e583c90242 0x10ac212841f0042 0x860e7823f0026)) (q (w 0x73e06f80ef0d61 0x17fa11fc74d07e9 0x107e2da85af0516 0x2ba2215c4ff09a9) (w 0x76477d44d58142 0x107a2cbc2450686 0x10941e483cd0c7a 0x3e821e6c7d10026))) (q (q (w 0x2fd2397c4910556 0x271474d8599059e 0x1d361ea8a1b135e 0x1dbe31e808501fd) (w 0x24e23efce0b14c5 0x186c2714a5f879a 0x1d2c3768d6e89c7 0x186c30c8b609aef)) (q (w 0x14dc63b895296c3 0x2d843364ded8a4e 0x3b640248cb89c17 0x14a424887d7161a) (w 0x1ec265cc3d50a6a 0x1a9a70ec07900fe 0x27147824e2181ba 0xd144394e259502))))) (q (q (q (q (w 0x2a3c5bf86d290e7 0x1c29b899896ff 0x258c0e289869c57 0x23a428284ff109a) (w 0x258c281884c9c5f 0x38bc4a9800701e2 0x19e416f4e2f91d2 0x3b1c26146798c66)) (q (w 0x2c8271aca1b135e 0xf12453c505114e 0x38f64a98b218a0a 0x14ce299854714c5) (w 0x347e08188951a3d 0x14ca720cd230605 0x24f2299c333068e 0x348c7cb4e4b8a7e))) (q (q (w 0x396e4818e59915e 0xaa4730c1230d3d 0x399e4578229053e 0x21ba730cdb11cc1) (w 0x28541ae893d0a7e 0x1a044974e699236 0x39a41cb869f1992 0x124408589710b76)) (q (w 0x258c4cb8b7312e2 0x2aae03b8aaa925f 0x2dac0338635125d 0xa7c1038aab1cce) (w 0x25f40ea88af1cc2 0x21341e284ff03d6 0x24be413899716e6 0x1ebc03b820d1ccd)))) (q (q (q (w 0x7a4413892f14d2 0xdc2497c99716e6 0x2fa411482df1c4e 0xdc43d78637040e) (w 0x39a21b8ca6905be 0x1c41b883270d7e 0x2dcc72d810b125e 0x25c44b189871c66)) (q (w 0x78c4be83c509fe 0x254c0ea81eb03d2 0x265c71e884d11d2 0x122c29d858286e3) (w 0xdc61b888cc878b 0x1afe06284730175 0x302c0a1492f837e 0x2ba2713c10b165e))) (q (q (w 0xce43f54e3d8542 0x2c8659089969cb7 0x22bc72089e905fd 0x1594241872093d3) (w 0x26f45ff89de9c83 0x389c0a183430dc6 0x240c03882b10216 0x209c10a8963046e)) (q (w 0xeac52c83a7063e 0x264445782a90436 0x2f9c48d884d03aa 0x614293893c842b) (w 0x27e40f3826112fa 0x25c40ea88af0762 0x39c475042618366 0x389c2b2813f18d6))))))) (q (q (q (q (q (q (w 0x14ac6f689630216 0x12445c58d7d0b02 0x26e44de893f1322 0x1c9c51586eb0e3e) (w 0xdc1144bff965e 0x2ffc4818e590406 0x984193825f15d2 0x21340ea88af042a)) (q (w 0x25f210ac91b12e2 0x75472c81ed127a 0x2ffe1a28bfe84c3 0x2a6a130c26112e1) (w 0x79469187af0586 0x240c3208a6f04c2 0x854437853f17fe 0x246c4b8884d03aa))) (q (q (w 0x23345908be7142a 0x12ac2154215932e 0x10ae07f898684c3 0xfc1308a6f92c6) (w 0x8541cb869f0592 0x265c1b88b2117ce 0xb242154a9b92a6 0x1dc42af8c7a8857)) (q (w 0x1b54095871910de 0x21e448187af06ea 0x24fc4c889871b92 0xa6414b87271456) (w 0x2a6c215896309fe 0xe8c1ce81d3104e 0xe5c34f8a810e86 0x2c845f3821512e2)))) (q (q (q (w 0x254c4cb8371119a 0x29bc2ac8c7683a7 0x1a7c0e9833710de 0x8545f383970592) (w 0xdc44a989971642 0x4ac09887ae83a7 0x82451287ae86eb 0xabc19b830310de)) (q (w 0x27a2215c2d705b6 0x1ebc1698209055e 0x21bc4cc8a250672 0x372421580e91c5e) (w 0x10ae16481d50c82 0x26644378e2f14f1 0x2cbc16b8339066e 0x10aa4f4c2c90562))) (q (q (w 0x7544f489031a46 0x22bc691891e8857 0x26646d3886e923f 0x240c5978339066e) (w 0x10ac31884af123e 0x7540fe826304be 0x156426c425f8592 0xcdc4cc886f1c5e)) (q (w 0xac459782d70672 0x156426e442b8592 0xce419b899910de 0x280417f44dd864e) (w 0x2d9c26e82d3055e 0x10ac48186410722 0x97c01f803b03ca 0x21340ea88af03a6))))) (q (q (q (q (w 0xdc44668b21042a 0x2efa01dc953132e 0x31ac06e8e710d62 0x1d0c0e9c13f0286) (w 0x2a044de89b90dd6 0x258c597871f0e4e 0x24fc4c8810106ea 0x42c0e9425f909a)) (q (w 0x1bac38f89b9137a 0x74e54087430e4e 0x36f428c85731325 0x13fc2558c770ee2) (w 0x26440e98b2e8857 0x258a0e9c84d127e 0x75412f81d30856 0x39644818b21042a))) (q (q (w 0x233401d81ed03ce 0x74e4cb895306e2 0x2d0c268857310b5 0x13fc25583750ee2) (w 0x26644378a6f0ab2 0x7b40e98339066e 0xb244cb82150076 0x254c1b88b21119a)) (q (w 0x3b5416082468077 0x146423a885a83a7 0x190c25584f709f2 0x16bc23d84f2842b) (w 0x1340a1425f8c86 0x24bc00a437180d6 0x521bac5570aa2 0x5ea215c5570aa2)))) (q (q (q (w 0xd1416d40cf819e 0x6bc7a4447581d2 0x5f418b818489bb 0x18c62b8885a862f) (w 0x2bb42ba82811dc1 0x14140a7491f813e 0x24fe1af8dfe925f 0x16247198d2b19dd)) (q (w 0xac40748b889327 0x2914233869293d3 0x38402689e701fa 0x33cc2a38741005a) (w 0x1b6c1ce8e5b1712 0x27a432a82b115c2 0x1572070c33f06f6 0x337207ec41d084e))) (q (q (w 0x4ac3b845478ace 0x233c1bd89050abe 0x395c6e487dd11d2 0x17bc46888d909fe) (w 0x1624495886901fe 0x22c447288df1ace 0x157624885bb11ba 0x85477484f104bd)) (q (w 0x9841f084d30a32 0x162443b84ab09fe 0x2d8474c42159256 0x1a343b788de89e3) (w 0x1eaa346c8e709b6 0x215414b806b1aee 0x156415c87871716 0x4cc26988cf0a4e)))))) (q (q (q (q (q (w 0x1dc4279810107de 0x238446989050abe 0x13fc31f88e911ce 0x124434688d90956) (w 0x12742e488dc8db7 0x1dbe46b84911ace 0x250403381011991 0x10262048b868fbb)) (q (w 0x5146c683cf1786 0x1e943768a1b0f9e 0x14e45c587ab0f42 0x215424888df1e16) (w 0xfdc67a4a018272 0x18fc47384d105e6 0x34da179c4ab09fe 0x1d2c4f387a5153e))) (q (q (w 0x10343b2875b17a2 0xbcc1e78cf907de 0x233c1bd86db0be2 0x13fc255855d1b92) (w 0x234c09c8a0111ae 0x2344474863f11c2 0x236447388df10d2 0x20c442a84910d1a)) (q (w 0x1a3446c88df1506 0x333c57d825085e7 0x4cc6c9455d89da 0x82c2ae880b0c6e) (w 0x157c3ee82288db7 0x16ec6fc8905052a 0x127446e8bc30bde 0x21a446888e915ba)))) (q (q (q (w 0x237c541883111ce 0x1f76248868d11b2 0x160c2478b491941 0x1bac5158803027e) (w 0x1ccc39a806b00de 0x315c24882f119ca 0x123c673485586f6 0xa5c1a64a018b02)) (q (w 0xe841ce88a90532 0x103a512c74b0e6a 0x310c77883f500de 0x200c5008b490ea2) (w 0x40c51287650f56 0x23844698855020e 0x21561bd8c570922 0xa3c14880d50359))) (q (q (w 0x1dbc2988afb111a 0x1a3446c87651006 0x21a446888cf06f6 0x223647488e711be) (w 0xa5c6da806f0dad 0x1bb41d08c5b06e2 0x139c446874b0e6a 0x7fc3ee84eb09da)) (q (w 0x1b6c467837b10aa 0x23a446984ff11ae 0x20c4473886911a2 0x1a3446c88df1506) (w 0xab236bc2f302ce 0x13dc0d888d7042a 0x31ac0a2810101de 0xc9c6da802300de))))) (q (q (q (q (w 0x316c1b8880f052e 0x28947a583a1073a 0x21dc3a587350dda 0x2a0c41888e111a6) (w 0x1a3446c82f302ce 0x1b5c6e488cf06f6 0x239c46f886911a2 0x4ac6b9421591d2)) (q (w 0x33ca156c4f70262 0x32cc349861d069a 0x17bc3b744f786f6 0xa6414b84f703fe) (w 0x21540118c430572 0x29ac46b8a01055a 0x16042c1855f0a4e 0x8543b287ab1006))) (q (q (w 0x59c36b8dc9119e 0x2384469887705e6 0x21a446888e90c7e 0x237c541883111ce) (w 0x856248868d11b2 0x22c215cc70319cd 0x7f210ac8db042a 0x11346d242f38546)) (q (w 0x13de0f6859f0b42 0x23743cf89e70b15 0x195429b8e170af2 0x2372346c491042a) (w 0x27144f388c70b16 0x3a3436bc7a10f3e 0x105236dc2150caa 0x23741ec806f0b76)))) (q (q (q (w 0x119457e858b19aa 0x1e7c3d189b913ce 0x124432a88e111a6 0x85436d852b0a76) (w 0x236441885810b17 0x1a3446b831f010a 0x1b6e24888df0c7a 0x1b5e10a86550dad)) (q (w 0x15e23b7c56713f5 0x203e29b87dd964e 0xd2242ac2ab17d5 0x31721a4c37f0702) (w 0x1a3446b48778c82 0x223611d8f588d1b 0x2394473caf911bd 0x20e641c89a29403))) (q (q (w 0x85432a83550d25 0x23642b386da86ab 0x23a44728a0109fe 0x235c29b8bf08db7) (w 0x234c59d86550db6 0xdfc47282150702 0x1b5c69846db91d2 0x239410a852b0ac6)) (q (w 0x20c41f88e6e8daf 0x235c27f850511b2 0x2bd451585790a6e 0x15a451887fd1002) (w 0x239410a85f1090e 0x289436b86da944b 0x20e236bc8e91402 0x20c436dc5670216))))))))) (q (q (q (q (q (q (q (q (w 0x85427f850511b2 0xd5446388dc944b 0x1ddc54c89e70fe6 0x334a535c2150caa) (w 0x2eb44638a6f8c3e 0x23745e185cf0b76 0x2004515858294f3 0x19542488a7906aa)) (q (w 0x289446b853714d6 0x23a436b82151402 0x3d14458435591ca 0xf0427283ef0daf) (w 0x268c46f87fd15ea 0x239410a88d90ace 0xf064748355119e 0x109c23c81ef0355))) (q (q (w 0xbf427e80690802 0x21dc1c681330c72 0x23a427f868d0abe 0xd5446786411402) (w 0xf061e081ef91ca 0xbf44e9812f16a1 0x1006320806905fe 0x1b5a500c41d083d)) (q (w 0x233c1e083730802 0x23940f788df06aa 0xd562f78a3083df 0xf065af8e3d124d) (w 0x5ea0f7c1ef11b5 0xb1406c440182ba 0x249e38985828daf 0x2896099864709f9)))) (q (q (q (w 0x29ae037806b176d 0x6a253cc6471a81 0xd2226ac3b109aa 0x12ac279434986f6) (w 0x3b2a54dc63f09fe 0xbe427e4b218c36 0x1241fa4b278c72 0x625a8c40d082a)) (q (w 0x120c2bc40198362 0x79c4fc4b5f8ad2 0x8a4179822696cf 0x2e1e2c48e5685e7) (w 0x191c161812d0605 0x2f0e34f8648977f 0x199c32481ef0d3d 0x58c6254be7842a))) (q (q (w 0x2fc62a88c0682c7 0x6925f3cbe711c9 0x27c44e8f371e46 0x26aa44ec1b10262) (w 0x24d41ca49ab8aa2 0x6940d5815d13f2 0x339c47149358362 0xa9c5748be491c7)) (q (w 0xf9c6534be58542 0x301e0988de897ff 0x2dba62eca6b0ed5 0x1b0407b8af395e6) (w 0x31ee3d08a1b0f56 0x2fd2659cd5f09a5 0x17fa669c9af138a 0x16246ca4cdd851e))))) (q (q (q (q (w 0xf422783e899df 0xf542e78a3a99eb 0x1c7251dc9af1436 0x19c42b68ebb0882) (w 0x2e8c51886930cde 0x1c7c36089e70fea 0x3b471044418caa 0x54e09081529747)) (q (w 0x115a0e5c5670395 0x13e222bc31304b6 0x3b3a67ccdb31a72 0x348e0d882a70712) (w 0x236441e80e910bd 0x34e630f86f49a57 0x83c119828f060d 0xc4c16f42338c8a))) (q (q (w 0x34c61543078576 0xc6453e40d3860e 0x162432280d30c76 0x99c17140d38576) (w 0x8ca0f8c1f10b3e 0x34c0f882470252 0x7615d8589003a 0x16243228213161d)) (q (w 0x263c3c840d38576 0xaec612801d01a6 0xff4769401d8026 0x12c45b640d38c8a) (w 0x8ce09483c883e3 0x99e2e584270bfd 0x217a183c85b0b39 0x250c46c89610e46)))) (q (q (q (w 0x1e4658f894e8793 0x113e22a844f1ac1 0x115657d82410b95 0x5124c7c2c114fd) (w 0x179c1b14a7f81d2 0x2c3e08e8bfa86c7 0x15f42c0852b1a89 0x3cfc1774b1f9956)) (q (w 0x129474d4b6d85da 0x1c0438286a3039e 0x28c20e7c06b00de 0x6a25fdc9a304fa) (w 0x19043264c2582ba 0x32ae34d8d2e9857 0x76a0b1c2c502c5 0xd6c5164d418592))) (q (q (w 0x35160db8df2945b 0x346228ac1330a29 0x12b45f84d198712 0x177e2de85de97e3) (w 0xab212fc3f704bd 0xfc472042ad8c86 0x35de1ea8e349ae7 0x22e25f2c1bf17c9)) (q (w 0x11cc5aa48b9986e 0xefe1df87e288e7 0x33f23f1c7371929 0x71c36f4b55986e) (w 0xe7e2dd839e8dbf 0x3be471285cd1239 0xce44e283cf0982 0x1d541348316923b)))))) (q (q (q (q (q (w 0x30de00a8a5e8eab 0x162478d81eb1c75 0x50c0838eb6992b 0x106c5358cfd828a) (w 0x4fa6cac56919ce 0x1bc0358c431942 0x14dc3b5841b19fa 0x3a7a650c5350a52)) (q (w 0x1bc03580971d6e 0x42c69e4da599fa 0x185c12585949b4f 0x1fc43e787ef0f6e) (w 0x1954463424b8c3e 0x37a609c8ee69b7b 0xbb24f6c34513d9 0x15ba186c30d0616))) (q (q (w 0x35fc72f84e108c2 0x118608589bd1372 0x17f22b7ca6b1645 0xfe40d5847f051e) (w 0x327c2d045fd8262 0x37b657c89849aff 0x2d2a6f9c1d514b5 0x2e5c27a4e218536)) (q (w 0x2e5e5c0841e89eb 0x38961148aaf0b8d 0x3992713c2c312b9 0x202c4f984770aba) (w 0x18dc16089d31b92 0x16ec4bd4e2f8416 0x26147178b011c22 0x1845764e118c82)))) (q (q (q (w 0x11dc052828f1702 0x3c7c740a595f6 0x162420f8cf7083a 0x249624889249c67) (w 0x232c4ca898d0869 0x1c442634435930a 0x269408784650806 0x1e7c50d89b9170a)) (q (w 0x28542b385810f42 0x26341cb8e111202 0x26544b784a11276 0x79c18b44039196) (w 0x1d546b0859f19ea 0x100c34f43178b12 0x124421a899513a2 0x4e4284440392de))) (q (q (w 0x26146ec897a886b 0x265410a84b90b76 0x2634465840303b6 0x25442828dec83b7) (w 0x1eb2201c99503b6 0x2e0a08dc1250236 0x1c464658155154a 0x1d56090840312c1)) (q (w 0x22ac0a88d9709e9 0x146407e8bd50eaa 0x1c440d784ab196a 0x100e20189611b22) (w 0x100e20185051329 0x6dc0a78d850235 0x265469785030d3e 0x100c4a881db12c2))))) (q (q (q (q (w 0x100e15d8aba8237 0x343208dc11b1195 0x3ac6b644f59d6e 0x1d562b38bfa8e23) (w 0x24ee29b8be711ad 0x36f24e8c5671d29 0x1bb46d24aa59762 0x1f8c3c18f669577)) (q (w 0x37c0358a6b0d62 0x1bb44e2813f0286 0x2e2c3d587a10e96 0x236c49d821481bf) (w 0x1d2451581ca8f07 0xcfc40a41cb8e82 0x236c2b3868c867f 0x239c28188d90a0a))) (q (q (w 0x162c5bb47e391d2 0x2b9a2c5c8db0ace 0x233c45887bf8f7e 0x85446c88e913a2) (w 0x7bc46888db1062 0x1a3634688da902b 0x235a458cda50835 0x13fc3c1821510aa)) (q (w 0x36523c1c8db11ce 0x1bb45158c5b091e 0x3b2c40188010e6a 0x234c47088cf06f6) (w 0x85432a81ef11a2 0xc8242ac8db0ac6 0x359c2f788550d3e 0x23a4346878311ba)))) (q (q (q (w 0x7bc10a88db0cce 0x205427f88d71062 0x323459141ef91ce 0x1dec5d380df1886) (w 0x271464b87ab0e96 0x23a206fcb8b0f42 0x20c43c188d90b16 0x1f8c0f7858911ba)) (q (w 0x120c1f88b0283df 0x15842538a28842b 0x7be0f788de8b17 0x10543ac845b07e9) (w 0x116e09d8eb70822 0x1bc0e7861f1a4d 0x1602346c1451d36 0x19c0a2477b8906))) (q (q (w 0x15e421b866c8f07 0x188c6e944378a76 0x20566878ca08fc7 0x3d1a418c1071229) (w 0x239242aca6319b2 0x1b245d641ef83de 0xffe1ff81ee919f 0x7ba468cb1703dd)) (q (w 0x10ec5e4435f86be 0x81c4558db091a7 0x17623c805c9157 0x3c7a23cc53912a1) (w 0x1af246bcae917ca 0x247c3c946bd823a 0x29440ae815b048e 0x23c35e81b1112e))))))) (q (q (q (q (q (q (w 0x23dc6f2897c91b3 0x225c4fc8391121e 0x12b418a80d891b7 0x27c4bb82470f26) (w 0x225c0d180a30142 0x2fc418c8246862b 0x28c0cf80a112ee 0x67e048808f112e)) (q (w 0xc66752812f0f25 0xa9c14981ff1cd9 0x31f44878ae906a2 0x298a46ec8971372) (w 0x19bc21b84a704aa 0xb4c32a8b410112 0x7bc4bd81ff0562 0xd44153826d0526))) (q (q (w 0x25d4574835d06ca 0x1fa41938929112e 0xd4646e879f0e3e 0xd444878d8f1c45) (w 0x138424f8c6c86a3 0x11ec1a8443795ea 0x31b4256897708b2 0x4040bc84370ffa)) (q (w 0xc6447b86bd1082 0x67c0d4897d0abe 0x6c4047808d062a 0x34920cfc09102ea) (w 0x67c4ab83518262 0x23c0d8831512ca 0x67e0ba808d0122 0xc562b9857112ed)))) (q (q (q (w 0xf2c4bb821112e5 0x18ac31a84ad095e 0x33ca108c89718da 0xf2e6c7856713b6) (w 0xe4418982110729 0x225c0bc819f13f2 0x67e0468091011e 0x19405cc0b908fd)) (q (w 0x6ac1fc8287051e 0x1e4c0af81310036 0x2340d889ef02fe 0x24418a80a1033e) (w 0x5dc1a881a48423 0x2440d883150422 0x23da108c0a1011a 0xd46420831393a2))) (q (q (w 0x69435e831912fa 0x15640bb897b12ca 0x3a1414a88ee82ef 0x25944be8395816a) (w 0xc6402f884111ee 0x27bc3c981930d7a 0x67c0d880a102ee 0x16405c43f9811a)) (q (w 0x19423680c28173 0xa1c14782830172 0x57c00d83f90356 0x5dc4f7817f0f26) (w 0x67c04680910362 0x5de10889570142 0xc64420839511ed 0xa0c140891f11b2))))) (q (q (q (q (w 0x255c050808d0362 0x1caa140c96512fa 0x15c14943958aa2 0x66c0ca891f016e) (w 0x2e8418941958142 0x1d405b80571082 0x2dc14080c2816f 0x6540bf855912f6)) (q (w 0x25f410889570142 0x25dc237847b12ca 0x2440d8819f072a 0x229c42040b782ee) (w 0x15644bd897913a2 0x3a944f784af11ee 0x25f44b280b70f26 0x2340d8821112ae))) (q (q (w 0x58c65b40b7833e 0x23dc42089d112ae 0x30940d283910d7a 0x1e4a0b1c15d112e) (w 0x53403a8cd7095e 0x27444bc88410a0a 0x225c1c881a111ee 0x1af418c8350829b)) (q (w 0xc544ab814d0346 0x25ec4b2897d02c6 0x91c0ae817f0ab2 0x2340478897016e) (w 0x67c1ca89770146 0x230205bc0910362 0x67c0d883b10552 0x23c05b890f13f2)))) (q (q (q (w 0x11cc06140b7912e 0x17e3c9805500be 0x25ec29b84a11b4d 0x11a40fd414d800e) (w 0x58e44b8f0d06ba 0x2ba2058c0b11a45 0xec40d881751a86 0x6c44fd81010162)) (q (w 0x23c44b83910abe 0x2594003897b0a6e 0xc544ab80b7128e 0x23dc09c81630122) (w 0x259418a8957029a 0x2dc4a3855f0122 0x25e2058c08f011a 0x7bc69e81010cca))) (q (q (w 0xe44058890f1302 0x23c44b814d11ee 0x25ec29b84a10abe 0x259418a8957000e) (w 0x2c605b89470122 0xbf43c9805711b1 0x25e42ec8e270142 0xc5404788970722)) (q (w 0x2c442086bd0122 0x1d43c94057811a 0x6c40d188d902b6 0x210435e8091062a) (w 0x1b5a03ac08d0162 0x25dc12387930a36 0x28c050809f0332 0x1af4048808f112e)))))) (q (q (q (q (q (w 0x2c604680b11082 0x19c44d2833901f5 0x59c494805711ee 0x27144be86550abe) (w 0x130c01787fd15ea 0x236c3fd8a1b098a 0x14dc04780b100ea 0x2594250800712f6)) (q (w 0xc544ab80b7128e 0x27e448740578122 0x225c058807500ae 0x17c4bb4057811e) (w 0x6ac0af815b054e 0x2440d881a9184a 0x23c4fc8057011a 0xb14553405f912e))) (q (q (w 0x91c57487930cc6 0x28c050809f12ee 0x23c44b89f900be 0x2a9a02fc08d0122) (w 0x198c55682c502f2 0x27c4bb82470f26 0x23c44b80a30142 0x1d602b808d0122)) (q (w 0x255c4b28f8712f9 0x1e4c097813111ee 0x6a40d5815b0202 0x251c04681b100ea) (w 0x17c4878057016e 0x2104744895680eb 0x2c64b286bd0262 0x2e4061846d00ca)))) (q (q (q (w 0x91c54682870506 0x25f41c888f7121e 0x3a244b240b9912e 0x90405886d081f7) (w 0xe4447b890f0172 0x243a058c89712fa 0x251c02f80b981f6 0x25f41c888f7016e)) (q (w 0x255c44b808f00ea 0x69435e81311082 0x6c4058897702be 0x2dc4a3808d0122) (w 0x23c03a805f00ae 0x23dc05c88408163 0x1af4095895712fa 0x2c43c9815b034a))) (q (q (w 0x23405b89470362 0x1d41c8805f00ae 0x36202bc897011e 0x91c3c984b50636) (w 0x28404f819712ee 0x1d402b819d0146 0x225c0478091011a 0x119c7a38a6280af)) (q (w 0x255a02fc9a30d26 0x1fa462589e71cc6 0x1d61b98b7513c2 0x26044208bc51181) (w 0x259403a897c8163 0x2ba45a7852712f6 0x2840bd817d064e 0x56c02b81b1112e))))) (q (q (q (q (w 0x1114237897680eb 0x5f422b85190182 0x1d40d2889702f6 0x1d60ad80570362) (w 0x2ba205bcb791715 0xf2c4be40b9871e 0x259405c890f01b3 0x33c47b8957064e)) (q (w 0x1d408081290256 0x15c0d8889706e6 0x33e19380d880eb 0x2594067837b12f9) (w 0x4a409588f712ae 0x2c44b240cf8202 0x14644bb8557128e 0xd9c0f780a3034e))) (q (q (w 0x68c0508b4f12f6 0x5f444b81b102b6 0x56c02b81b1019e 0x11144bb40a380ea) (w 0x304237817d0a32 0x2ba405082a10352 0x6c444b80a3121e 0x1d603a815b00ae)) (q (w 0x28e4d68a0519b1 0x6c40ad807502f5 0x180c544405780ae 0x14dc2628bf31436) (w 0x2c64f38a3080eb 0x33e10583571c01 0xd145b7861b1651 0x14dc2c187a11436)))) (q (q (q (w 0x3ee08b8a5e81b3 0x4be4b081db12a1 0x5361ae8c5905bd 0x2b5a0afc2a90455) (w 0x3c443841638caa 0xbbc76b838482ef 0x42c72f83430ede 0x128429b82b11b06)) (q (w 0x1ddc3c086c10e6a 0x4ba0bcc0f1045e 0x15a466c417d95a6 0x27b46058a7e832b) (w 0x6666218ce6832f 0x2d8a0cdc2870431 0x6762b38d3d0c36 0x297a0cfcc750e1d))) (q (q (w 0x336c65841a19a96 0x7ee6c3894c834b 0x4b609a812d14bd 0x3942108c12914bd) (w 0x298a140c1ef175e 0x33340f742839d5a 0xc4e08d884a854f 0xc5629b853f10b9)) (q (w 0x37ec2cf83e10bd9 0x23b439343198b12 0xabc06a82d71546 0x19d433e86af0c76) (w 0xc621a8c1ef0bc2 0x11f43b0435783ee 0xd9e11d8d090bfe 0x9643e28be9017d)))))))) (q (q (q (q (q (q (w 0x29a404e81c11bb6 0x11f4415824705ca 0xa2c649841d08e2 0x2cd41f785b5083e) (w 0x28dc72181010c36 0x16043cf89b913ce 0x358c69489030ace 0x17bc43d863d072e)) (q (w 0x3fc7188491106e 0x2be428284ff11e6 0x108c475409d8b12 0x7c204ec63d013a) (w 0x1abc12080bf858e 0x3c67b8a3d15f6 0x36242c489b70022 0x17fc11d8e0884b3))) (q (q (w 0x96420e85e1070b 0x2c2454b42598b12 0x2aa21c7c5270cfa 0x12cc31d8351058a) (w 0x19d40ea81ed0f8a 0x3bdc43d8d611bf6 0x395c677849111e2 0x20dc2818b7304b2)) (q (w 0x36242c4863d15f2 0x5742e34351813a 0xfa40c18039044e 0x33bc2f0867f0b36) (w 0x6c4060439599ea 0xa141488ac30886 0xe5466382070bf2 0xf3c67a8b9d10ae)))) (q (q (q (w 0x33bc72b838f06a2 0x3bdc5b982590922 0x162441b887b0c7a 0x3624281883311e2) (w 0x22ca04ecaf9013a 0x192c04e85891632 0x287a04ec8f50c7a 0x96629b83cf1c26)) (q (w 0x9646b085cd1aa5 0x325424881ef0672 0x13dc47a89010a6e 0x23ac4788589013a) (w 0x2eec2818ef686a3 0xfbc4f980671cca 0x17fc20f8241040e 0xf3c24885370c7a))) (q (q (w 0x20dc64a83e9083a 0x2be427b890111ea 0xe3e2c4809d11e2 0x358432a85cd0d69) (w 0x12441a8838f1206 0x27448088f10a6e 0xa2c574435191ea 0x2aac1b3809b16d6)) (q (w 0x204462888570552 0x20045158ba91d62 0x21ec4818e4d0ace 0x20dc2f7809d1202) (w 0x23cc495858911ea 0x26e57c835109fe 0x26e04d809d0d3d 0x2dca04eca1d0745))))) (q (q (q (q (w 0x10742ff409b8136 0x382401f823b07d2 0x26c45943518b3a 0x84c6248d648137) (w 0xd9e6c5883a8427 0xf9c1c7c4511ac1 0xe562c487f71656 0xf2e16a80dd0a91)) (q (w 0xe5c1fcc69f16e5 0x18f41338a22886f 0xd5c11e823b0b12 0x17b47044357803a) (w 0x1b0450d8c10888b 0x1efa233c7d50f96 0x82c6e48e0d0aba 0x85c2ae44738b12))) (q (q (w 0x213c27487c0842f 0x167c27784ad8cea 0x14240698b731952 0x744db801115f2) (w 0x12d62c4843708e6 0x12d46b085e30959 0x107c20e847b164e 0x2dcc28482170b6a)) (q (w 0x162441b863d15f2 0x12b604d8473086e 0x3724281847315a5 0x12b604d8437095a) (w 0x297a25ac4731179 0x19d433e8a230fee 0x97c2ff823b1c12 0x13fc32480d30956)))) (q (q (q (w 0x18f42c4801d08e6 0x10dc07f84b484bf 0x12b46e1825f003a 0x26c21b8589106e) (w 0x12b6078822e84bf 0x97c04d84731169 0x2cac1ab842484bf 0x17fc57d841d1aca)) (q (w 0x2dcc34d80130b12 0x2b741098b8086af 0xd5c10785f9051e 0x3932107caf909fe) (w 0x38bc067421393ce 0x21dc25b864e819f 0x111411e82670c76 0x309c2ff841d084e))) (q (q (w 0x33c107801d0c7a 0x2dcc34d8589106e 0x10740078b96847b 0x37ec588826303ee) (w 0x7de2c4863d1ac2 0x16d417c82f514c9 0x2bec213847b08fa 0xf94222823b0bfe)) (q (w 0x162441b801d0c7a 0xb0c0678b730d36 0x333c2ff42678582 0x99c7c787ed083a) (w 0x4c00e850903ee 0x20dc067820f15f2 0x8f45b9869b0b12 0x107c23d8b2683ef)))))) (q (q (q (q (q (w 0x8f40fb82170b6a 0x20dc12f8af9019e 0x33e04d85890c7a 0x22fa00ac3e50029) (w 0x3fc34f40cf819e 0x2552107c95503ef 0x11cc0674217800e 0x13b43df409b8136)) (q (w 0xbfc17e86371016 0x33e6e4820b0c7a 0x337423d820b148d 0x8f6067828f15f6) (w 0x255c48585bb1bf1 0x48c34f820f01fe 0x8dc14a80130d3e 0xc8410580130c7a))) (q (q (w 0x33c14785ef06e6 0x305a107c23d0136 0x83c727822900aa 0x18dc6c9820b0026) (w 0x33c1478afb1016 0x202c31b8d93023e 0x83e067828f15f6 0x8f641e8d2b1825)) (q (w 0x16ec07484950279 0x20d448788591026 0x1a7c07f823c827b 0x62c0bd81ef027a) (w 0x2bbc033807d006a 0x64c0c6899b0722 0xa5411b84570252 0xdcc190820b0026)))) (q (q (q (w 0x13b408f810107de 0x33e31e8dc9019e 0x4c0678e4f0465 0x1b82067c0610416) (w 0x274c06741298b76 0x82c1078a9104a2 0x2e3c27240cf8136 0xa54088822a827b)) (q (w 0xaac60a81d50eba 0x124468583d50a6e 0x173c27f88f10b76 0x14fc23488568223) (w 0x23cc2b384911392 0x240c34f86550222 0x173c009863d0c96 0x23d4480809b11ee))) (q (q (w 0x1d5438b4111819e 0x27144f382451d5a 0x160438e87a10f3e 0x12442b386551ae6) (w 0x2ad44f78a5e8317 0x81c5f08516831b 0x2aac0c6836115d2 0x64e009869f0552)) (q (w 0x2724295853b0315 0x173c47d80090922 0x4440f7809b11ee 0x23d42b389010caa) (w 0x2eaa0c5c0cf1206 0x23c477b8537154a 0x62c47984ff0a06 0x23d404d88f71206))))) (w 0x44608880cf1202 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(3,16979255381),(4,1491011),(5,8707894651364618895557),(6,1805979735667294212),(9,163),(10,1031444175261311109),(12,67103315912816914985099409),(13,119860593524871),(14,127008962437301),(15,119860593524883),(16,968354193227153473),(25,15385039450175134900229),(29,11073994836),(32,9298190445227428348037),(43,1026907036569444452),(45,113260906021007),(46,14362927247),(47,519972560685230347577418159904106148741164),(49,74357719596934550942761128),(52,1121523314164293729),(58,309521886154457400124736421908),(66,136905708183705),(67,9298190461721243885704),(68,1720444882952609847),(73,3579082725447514095624),(75,1842008532686258180),(77,136904701681718),(78,4058770128960685047856),(81,63473212927221098099349964316182241324),(82,74357756490422700509552800),(85,549707644132965457773498335366),(87,4686035998007800537158),(88,1860056473481887838),(89,38386863053418398359134228),(90,38386973832963681350451225),(91,436899745752399932),(92,869299744127860893),(94,124807321936022),(95,5132058764535590474860924780314770),(100,25388475337674377253666820),(102,12544200348019135275027),(103,1121523313090568246),(105,1040455773166428295),(106,100067639189659),(107,116010960257179),(108,4612122914325856165917),(111,2535563673064633013018261641945113),(112,38388006936200202005422109),(113,7181353014),(122,1842030526073356337),(125,84122774061188),(126,138553297854620),(127,1139537711398584407),(136,76171514154721167639232534),(137,767606847874518221259964350482),(141,138550613057660),(145,1139510223205376162),(148,454916894852956168),(150,118209782145156),(151,138552828133500),(158,3579091739247999762454),(163,4686036000207494955037),(166,7121298995897762554001),(169,972895729965277320),(175,869287647822094472),(177,4686036004055584063548),(180,4686035998007800537143),(181,11806335077677747380245),(182,47193029724323313617874886896212115460),(187,4612122914324513988633),(188,309514329482587033464119664665),(190,117661972627580),(198,8117414157133615865990),(201,42706561103807757676923490669784440977),(202,21103644608692609489748739391427633196),(203,4611924736697375596552),(204,21103644608692608973194863281422131204),(205,1035932929870848134),(206,4685909894469454905366),(207,70622985924103462496388182473861021710),(208,972865490711101572),(210,58492928527080002236423596970835386388),(225,623996137076612135549507182747),(226,76473081297118850762317849),(227,548888),(228,9482387620504831451221),(229,1445725305884565583),(231,102769504914180969685262345),(232,135252212474006),(233,74356059173766546995822742),(237,138546787311701),(239,1315079681447600149),(240,1315106069726666756),(247,1474612),(248,9335160511064878801074),(249,11363577184513824161817),(251,9482666890965829222487),(252,92919739514929),(253,7969961830873017262214),(254,1026919682631049348),(256,161631296610310),(264,100615448477828),(265,15237582630763625193559),(266,3837359668178327298056),(267,139102582997077),(268,1035927981531652230),(278,14906410433264178700341),(279,12544348973408069525524),(284,307041168638461097597651427356),(287,1751947539282190342),(289,959372835650085017),(290,1711436586065240109),(291,102266259734690),(293,115154169283443242308337709),(295,1139536064345866327),(299,13577272056596035665965),(300,7268580168327003504700),(304,136903627808964),(306,2029367048981818032148),(308,1067474069577007261),(315,1396146124410445839),(317,314474551308705532734266056724),(319,129359121261711106125381646),(320,954862087518232597),(321,517249969098023311461261407400700556984364),(324,14094442976435948740702),(339,106115154288692),(342,8523395679932774629508),(347,8539156906375245416729863998611478),(348,88558502237201202464522306),(355,837769598330101906),(357,14906410421716555120693),(358,11363649242107861958661),(360,227799103071384261606796066828),(372,31435465893740974772355080),(377,68915892971987167645597828),(379,14093884496541143916583),(381,6936816843473419098913175859511300),(382,104465886920854),(386,2892057),(387,8707894651365021622478),(390,1396149423549374486),(392,155039394127890),(393,138550612819992),(394,954848891298914397),(395,41875367670886330267405102070979887261),(396,9298199470571913576612),(398,9445602263833613959323),(399,16711868629),(401,1108009767241474203),(415,563005485268607005),(420,314468808837270880602240155676),(421,990909030104408197),(422,307041168527758110209454997532),(424,591806673851395750358162931877),(426,1720506457818898526),(431,139101174472756),(433,9445872497405053116589),(435,1121512867729408024),(439,436899745752399889),(440,153934245339143),(442,4482939943200919493154118489407621),(450,72242025616625457404739752),(451,869299743725289634),(453,1261054628464893974),(455,1040457422836703428),(456,105015642783906),(457,92368640942129),(458,9298199470572115239045),(460,29319919473864323361112112),(463,67798376576661560823769888034120122434),(466,68916667879346301945258068),(477,77380587498735597725696160),(478,1711554783766814797),(479,51177306289150289321057413483997577222),(480,77378373722796522057474193),(482,193522435891277),(483,887298196832829572),(484,76170222797047273213313074),(485,6247229765882061438279230744109062),(486,136898996650116),(495,11953940565911115702276),(500,116561924366468),(501,125358017388676),(502,6235476935654773530689),(506,1468220762757849094),(508,138555177099456),(509,202317321011297),(511,869298643609600052),(512,846779545021554828),(513,968374537346662550),(516,7464543298107294409678940698877961),(525,15053020595190753755202),(527,1108012517094441158),(529,139104933036225),(530,932334193106534532),(532,1031448573240713380),(533,995412629462950021),(534,4686035998007800537108),(535,8412706209390640349388),(538,119311374647321),(539,138555177099329),(542,59152755433121046056936128967443071012),(544,51344007512730298545539453113579569196),(545,125909249695950),(548,7600851279873414643848),(549,1153060606586691772),(551,127008962617485),(553,9445602263832808669337),(554,1135045110847455431),(555,105016045478050),(557,54500457410731709502586843483584241670),(558,4103799921153790677331060822628139486268325908),(559,195719848419405),(560,4605248179172709738345306038479912446600773657),(561,226507918942295),(562,227057674674255),(563,13614079969752927993876),(564,869294245227544733),(565,128452427041132916653998094),(570,11363757328497979400217),(572,9298113844446847803421),(583,193520556744781),(589,1712272),(590,130857387475110),(598,102763306790158905553362969),(605,122106193731505510781788213),(612,227806659927749087301724176396),(618,4503172834296305406182343509754001),(622,999920074092650643),(625,1540298698364862486),(631,1139536614974136484),(632,37782916828106975731163218),(634,212951379308764085510406840326),(635,1135033015346733189),(637,37783433354957087375491120),(647,633901773748872709502720655520),(648,1585320401255923739),(650,118210453495986),(651,1040427732532756625),(654,815249400767201437),(656,2150173130585465956269840052797468),(657,1139548704904274066),(664,14094443002825301549118),(665,309517049787010571166800003101),(673,1076456529551736968),(675,4686035998008136097852),(676,6247229765882061438279230744051718),(677,124826276785102180816461828),(695,262463237744553761984097697801),(698,529895767284616584394173456520),(703,2629943),(707,15386372553602752987186),(709,436899747497435206),(712,114852565098902885035974693),(715,14020912673430744506413),(721,1139536611954204808),(729,125358822826131),(731,7748727289401961281181636551303190),(736,4686036000207494955093),(738,1135037411916849288),(739,1040433780048076967),(740,1477290085963178064),(741,138555311210682),(749,17181909046),(750,9445872501804106473676),(751,37480722248663321169739820),(754,1121500773102297223),(756,138554371768524),(757,1116985626589282441),(758,138554371571884),(763,4058752123909970722864),(765,16040902862),(766,569519521387300352600585650311),(767,16040706222),(771,1540282755714834454),(773,1585328098240086065),(776,226505905651729),(786,15237433991081509568534),(792,8449613206687674122437),(804,140754200223957),(806,1139547611432943809),(808,1026939476592181413),(814,1603340298196131925),(815,1139532216055480488),(818,1121500773102297238),(820,314474552489432276284576596023),(827,1855552871975321687),(828,141304224768181),(838,484618588364569441975596128628288545562644),(839,4058770142156972343376),(849,1751936540138848260),(850,1121523314164293758),(851,1769950938648330244),(852,1031448573777313925),(853,38386973832963681350492182),(854,7969880741338833690770),(856,1823994134176776196),(857,209463475404880),(859,1769972931565568044),(860,15385147558008749203476),(861,136904701567189),(863,7637744768020833730696),(864,3547445),(865,292766962805800977),(868,32039670540121858879045636),(871,3318029),(872,67102467358087024095707278),(873,1540282755446136851),(874,1139529467276009619),(876,3186967),(877,38388006895679900456771609),(878,3252503),(879,6287759928510736227634058669236230),(883,153933305774097),(885,3514649),(886,3547417),(887,3219739),(890,257522057164172478927826354196),(892,1261037034399662085),(894,3514653),(895,3547421),(897,3252517),(900,3252519),(902,3350823),(904,6896712543703496560642099014508569),(905,194065480204308),(906,14499618272979467206722),(907,1819512527466643500),(908,1842030525603495980),(909,1130507972356915350),(910,14942340130748496445506),(912,3579091736498750930966),(913,562996686222671901),(916,436899747094626324),(919,563005485268770886),(922,3547447),(923,208915598762076),(924,11363649248705133256724),(926,1950091627557437476),(927,4612235510914549817373),(933,3547457),(934,1032479775680835256241130979381),(935,3252549),(936,3252551),(939,3318087),(943,8523143429417454985238),(945,3514697),(947,1724939137671037008),(948,124826092304153396034289690),(949,14610298737421724516418),(950,262463237855265752723526688774),(952,1121518367436087446),(953,9445872502901805752473),(954,1896082519909613618),(956,1040432131183263807),(957,193520556818511),(959,9150148057246965604377),(961,153940822007828),(963,3837283093786361249800),(964,837764099563708551),(965,1441187619047702545),(966,124830113842983000930181145),(967,2251609936497299083896645445173292),(968,139104865665236),(969,1026900988382969956),(970,119688268305299409180672066),(971,2576140874392338483305826174320684),(973,9187514498681872752846),(974,954843394345042004),(979,436899745752383505),(980,67102504206532578171371670),(982,1134987379439861884),(983,80273342496894),(984,963850593599782998),(986,954821951384952861),(987,3449189),(988,3481957),(992,127005875339414),(993,1445725307562344510),(995,62568921720526574835605640),(999,3481969),(1000,126453636186244),(1003,1477236208819634246),(1004,684627416702812184),(1005,80273342496864),(1006,37783433305411993916276796),(1007,34897455101275552120306189277820489666574837825580),(1008,1040435979809554582),(1009,767606847874621819445362221080),(1010,1657381842846081063),(1011,136354073264332),(1013,2398355985748044693540),(1020,1116993323170717828),(1027,18858385500),(1028,193520556802065),(1031,37783433305411993446514748),(1034,3925377651931919989585241046131240626026897433),(1035,954842291477094409),(1038,1540300897656692758),(1040,1026939476591927461),(1048,1261038133911388167),(1051,1121527164602957921),(1052,38388006882169101574660118),(1059,981897982155882520),(1063,9224493560170953719986),(1064,9445872513899271258316),(1066,519972560624343499849060016147181626384428),(1069,1031444175731146949),(1076,139104932913345),(1081,4612068869479248314397),(1082,968374537145360519),(1084,1040449722765156487),(1086,8117436686676624883865),(1087,1860118046267359326),(1088,1657393389127606289),(1089,12148048019),(1090,9224227824150620029075),(1091,125906229469331),(1092,4612140928723358785553),(1093,9335043388883439165585),(1094,8412526042313250906278),(1096,123314344747336099095494722),(1098,122414069709916001290829830),(1100,1153060607123431581),(1101,1335320),(1102,4503227306075627347725015414014087),(1103,2398355985746165415956),(1104,1153027619224346784),(1105,76473782489599975722582173),(1106,77380587534779238151594129),(1108,1396149423549374502),(1109,76170849900777937046921340),(1110,563005485268828220),(1112,5679337159514763458467752835473433),(1116,14648255077280829849604),(1123,1711436586065633372),(1127,6896281739058667973788147650707460),(1128,1031430430090666036),(1129,1711436586065436741),(1130,125352781979717),(1131,4462608014786254092587878518456456),(1137,980554901272097694701622673437),(1150,3210003715043230982169),(1154,4685968444013859700798),(1155,100617462030469),(1166,1032511208379248949119349596181),(1168,125906363785385),(1169,76472675419212386325897349),(1170,3726679203736405581906),(1171,3579082725447514112020),(1173,1040457422299537541),(1175,1121513415942283414),(1176,1711436586065338413),(1177,1441220604597878837),(1178,36889768707479620879916270182416351368),(1180,136349240836228),(1182,563005485268828196),(1183,1067465274826399925),(1184,8523395679381877997718),(1198,1121500773102272665),(1205,118208238657672),(1216,4612122914324849532953),(1221,968378385771577497),(1223,860288146155643045),(1225,1121527164602982526),(1230,99517413433477),(1231,1540282755445891091),(1232,103366241099909),(1233,1720444885033271358),(1235,7896134314484145922214),(1236,114860497212369227316109380),(1237,986405427121201292),(1238,1720444882952806462),(1239,3416421),(1240,3023205),(1241,51682885181447),(1242,11363577188362450542617),(1243,626466879220458553219195666564),(1244,3383639),(1245,14905446628856040898589),(1246,3383607),(1247,2547993),(1248,2287643992258225815572),(1249,3136225745947647483926),(1250,3416445),(1251,3121505),(1252,37783433354953239219109968),(1253,4612235516962065334364),(1254,4612235513113774637133),(1255,30225580658762184805892100),(1256,38388006895679900658098201),(1257,130857387319462),(1258,14905446626656480772125),(1259,13023973324872827199510),(1260,119687567306487366479626277),(1261,1540282755446104086),(1262,28412966764657727714304022),(1263,1396149973036736534),(1265,7121289985950399873177),(1266,154485746286640),(1267,3383679),(1268,19647332235249081842376729),(1269,84122774044758),(1270,11363757328498918924313),(1271,990895282853224595),(1272,126034501659974902866935813),(1273,869296994006646920),(1274,1157562001754161216),(1275,1153060609405583580),(1276,106115691282594),(1278,2531613),(1279,1860053722890649650),(1280,1108012517094432966),(1281,16644866153),(1282,1720444882952806479),(1283,3137889),(1284,210562987049040),(1285,3449141),(1286,226505905651792),(1287,117659019255903),(1288,235851754487888),(1289,176478126587984),(1290,141295700901952),(1291,15906668685),(1292,13134550210373355077668),(1293,3416405),(1295,228704928890960),(1296,3394583752915957235732),(1297,9224480046622218576019),(1298,999917328870719671),(1299,314470321581096005162735452204),(1301,3514721),(1302,869294245831614633),(1303,2629941),(1304,1720444885033402462),(1305,3449173),(1306,25692699239112873404039188),(1307,115465033918161135642271766),(1308,102770058275970783923052564),(1309,15385147564608570695700),(1310,8523373159735077953688),(1311,1720444885033402430),(1312,3579091732649453518896),(1313,14093884496543291547703),(1314,14093884498192558989367),(1316,3137857),(1317,1261021641102753799),(1318,4685968442362645954608),(1319,2150185509078721687470102641000454),(1321,7121298999746992775313),(1322,16577429685),(1323,1153027619626958993),(1324,869296994543542434),(1325,11363577185613537116185),(1326,3137905),(1327,9798992004),(1328,99517480640669),(1329,262470492037476332793191841836),(1331,140754200232119),(1332,12617949331),(1333,1787965337627672585),(1334,1153060604975915181),(1335,14056905430107817664580),(1336,1107989974219931795),(1337,1022608294668062850242652594198),(1338,9445872513898734067869),(1339,77380587498732848208527522),(1340,8191327264458147291289),(1341,16711868569),(1342,12617965749),(1343,1261037034668236808),(1344,3416373),(1345,136904701567129),(1346,63477573991950504935607605853692813374),(1347,1261055728110739476),(1349,16643776599),(1351,1396277518533058579),(1353,139100369076381),(1354,77380587539282836839481501),(1355,3579082728199984545812),(1356,3514709),(1357,1121518367436087494),(1358,1040457420286337199),(1359,1720444883154198590),(1360,116010759012502),(1361,9335052421375286984858),(1363,9224227824150620029085),(1365,1040428282288414855),(1367,869294245496037512),(1368,16712130614),(1369,15237582613719651172374),(1370,8117414157133615865989),(1371,972883632921452680),(1372,85838345315539249942134796),(1373,15976722386813740048409),(1374,118208439959606),(1375,869292046203994128),(1376,139104932602039),(1377,6494015113552454615174),(1378,1860016886029533206),(1379,3121461),(1380,37783433305389451108917273),(1381,9445602253386978402457),(1382,14020097521897922011165),(1383,77682671352606235182931997),(1384,1445688469291941908),(1385,139102583947432),(1386,911155303937126173494917251076),(1388,314474552304843223513463930918),(1389,11437553318590417354790),(1390,1121523316177813670),(1391,869298093920936096),(1392,4685765761687045423142),(1393,126034501659974905484714052),(1394,11807303351597028188180),(1396,869298643609600157),(1397,762659319474357768217977626628),(1398,7896102784337878106254),(1400,12617949221),(1401,841892317581220102634742194196),(1402,3449175),(1403,3137879),(1404,16711999704),(1405,16040648878),(1406,3449161),(1407,3837359668177857445896),(1408,9076667379610442653865),(1410,3137847),(1411,38387896201690914952200230),(1413,12544240884268098887705),(1414,1477237858892283912),(1415,87971199066247),(1416,1135033015347019972),(1417,135252212621462),(1418,27649646686),(1420,9482765990501683732649),(1421,1139514621721690274),(1422,9482765981703577444516),(1423,7139717697535322645810782765695020),(1424,14093884489945483583543),(1425,1783483730447679532),(1426,38388006895683748747452445),(1428,4612235510914415722556),(1430,3514711),(1431,1387141674270367780),(1432,940942028867007175288410308644),(1433,12282405028),(1434,12618144956902162448454),(1435,960734561463297070718536327172),(1436,17181909088),(1437,37782953658532082238308398),(1438,74356059200793093166407842),(1439,1400689311288639550),(1441,139102919516317),(1442,972895727750684819),(1443,762659319474267695125717221380),(1444,1720444883154100286),(1445,1441221704109449264),(1446,1139536614974398628),(1447,1139514621251829917),(1448,99143944953957296569434180),(1449,4685765758937930792998),(1450,881516675039932465394288345092),(1451,12148162621),(1452,118761551708253),(1453,1396149973036736550),(1454,139100368961693),(1455,1585336894333091919),(1456,4538385488073689104469),(1457,4686022487209388245054),(1458,193520556679197),(1459,8449478085501760348322),(1460,11437553318590417379366),(1461,9187519004480455884934),(1462,11438305414230294315014),(1463,12544222866021097578525),(1464,9445872513899338244253),(1465,17181909223),(1466,1711437685778513980),(1468,194068164886588),(1469,3579091739246523301948),(1470,1026926273861558336),(1471,6937351639313341500753323632287763),(1472,117661570228358),(1475,1040457422433755271),(1476,2398355985748044693524),(1477,23623114844),(1478,4612235510914550038588),(1480,1711436586065633340),(1481,4685765758938132094996),(1482,4612235516959917588540),(1484,107598382910851809831845897),(1485,1765458338164301830),(1486,3579051200253008257049),(1487,11437553318590417379350),(1489,14499438108649850052614),(1490,1153027619291414685),(1491,1589821251701121029),(1492,193520556818449),(1493,1531279404817883156),(1494,1531279404817883218),(1496,3121493),(1497,567044848352607465658708041748),(1498,14905446628856040923165),(1499,1787965337157812228),(1500,4612100396326377136148),(1502,3837359667078345818120),(1503,118209782268051),(1504,69822144565298025548980369),(1505,1135044009725173952),(1506,92919001407633),(1507,2515281262251981731506388558430236),(1509,127005875388591),(1510,3394583752915957219336),(1511,1121523315170803797),(1512,3481929),(1513,3579051193653321211912),(1514,118211795779737),(1515,103366375415972),(1516,13134969046789176180772),(1517,103366240837765),(1518,1108012517094375535),(1519,3657466509564609364549745593785629328673931268),(1520,68915413338628502156787877),(1521,136904700829761),(1524,1108012517093875847),(1525,27918082140),(1526,1031448570488758405),(1527,25569271900),(1528,1126021967331893405),(1529,37783433354950489835978772),(1530,940942028867007175288410374204),(1531,92917859672101),(1532,124807187701924),(1533,1720444885033271343),(1534,4612077861835095908377),(1535,1031445275377049733),(1536,3984965147614998298672),(1537,454916894853079110),(1538,3449113),(1539,9076798001593970188423),(1540,2398346971949840891912),(1541,2531609),(1542,15235195044),(1543,2924873),(1545,2398355979149095649300),(1548,4685909894469455069254),(1549,871612556682188538033276657684),(1550,9187509973085032554550),(1551,6715317457704702353462),(1552,8818331890087829471368),(1553,153935184863237),(1556,1139516821281816738),(1557,1139547609419489463),(1558,999899734335553686),(1559,9445602261084432236694),(1560,13134824931601100324932),(1561,63478101351928034480901809468806398031),(1562,9113664467040757555333),(1563,981897982155833478),(1564,1135032458745126981),(1565,126037453485805520191979605),(1566,118780872779648457616302126),(1567,9445872512250003554485),(1568,9076766473646993752159),(1569,14647012062339038109700),(1570,15053020599039849799746),(1571,1139540462862303411),(1574,118209647976595),(1575,25994340335139282386731012),(1577,1010197459362789713817104908354),(1578,4686035998008270356542),(1579,572010485097603134),(1581,1396149973036507155),(1582,262470492037476332790977019913),(1583,1531277205727518788),(1584,1585336894333083677),(1585,1585336894333083733),(1586,130307430523052),(1587,38386973864499874327928857),(1588,88514981232656),(1589,153933305790469),(1591,136354408882380),(1592,74962477587087005037723798),(1593,4612172460518827065373),(1594,14094708658021262041135),(1595,136903963369685),(1596,292768062317445137),(1597,13023838211936069525533),(1599,32946955232168386186657838),(1600,1585335794821406800),(1601,1711437685778587708),(1602,1711436584052031547),(1603,136353871487108),(1604,1720444884831576111),(1605,2576128491667288936085707345477676),(1607,210015244607550),(1608,139100368904339),(1610,8523427202928861323396),(1612,940942028867007175288410570820),(1613,6896281739058667973788143892611076),(1614,14906410421716555063325),(1615,124809335447748),(1616,5679337161630678822224830147256345),(1617,9445872497403912167588),(1618,210015244607582),(1619,120960709206212),(1620,108312969494662),(1621,1139547609352380569),(1622,58337681342873122077122715),(1623,562167573797991605099480959979389916266540),(1624,6896712543703828633564471602913300),(1625,990909030103433240),(1628,500950144646211311687383373817160844091458),(1629,8191210148874046062737),(1630,120960709206085),(1631,544758604907153010367893471240),(1632,8449626696043126374533),(1633,13134550210374361849892),(1634,1139547059999326365),(1635,76473265944715673285705885),(1636,3837283092686849622024),(1637,12101532542244747419653),(1640,136354073264205),(1641,126035128867289459990233148),(1642,56826646987983072070380302455355416580),(1643,1026939476592181380),(1644,2576128490155799620174094440783916),(1646,16040706239),(1647,6490633543660572011995914073202717),(1648,8412697201091874013390),(1649,122408425186410819356295234),(1650,2287643984011888607240),(1651,119688342092277903713206338),(1652,3579091732646768836616),(1653,572014333119815688),(1654,9297978721614351212598),(1655,1139537714687090857),(1656,106115020128413),(1657,2398355985748178911254),(1658,14228693133),(1659,74357461319984127709347974),(1660,74357424381469331744276617),(1661,29319919527918515213860884),(1662,123622995615119366364012552),(1663,16040706225),(1664,4686022494356415168604),(1665,8117490733720645378193),(1666,7674638264415596716172),(1667,6493974569610130817159),(1669,563005485268770852),(1671,12987985065750416711748),(1672,153933305790471),(1673,569517405508739995735025655944),(1674,14647106643980540108804),(1675,130307430326404),(1676,1139516821147631763),(1677,812187197062818173496804802585),(1678,626466879220458553219195666567),(1679,435607954788752551008007783661828038647814),(1680,7674638256168252850309),(1683,881501563393400308432514744324),(1684,125908377051269),(1686,53171269989667405922270528087676854318),(1687,140754200223897),(1688,193520556818524),(1689,4612235516962065334301),(1690,67102983767830900373586054),(1691,58492522448082075042694697135748079645),(1692,257522056610770156716539805716),(1693,1010196854899879905402200621122),(1694,3579091739247999860758),(1695,309516445619338755318233964597),(1696,6678482521300979605589),(1698,106114214731911),(1699,3984965147614998175761),(1700,4058752123909836505136),(1701,118757994471559),(1702,37782510954696409709248534),(1703,118761685516441),(1704,138003474981060),(1705,4612172460519632535612),(1706,9335178527112722612397),(1707,14020097521897586565173),(1708,10330568524685056909337),(1709,609138438938087858917432942761),(1710,9076766467046702309459),(1711,119311306506264),(1712,129757876101316),(1713,139102516584605),(1715,1121527164602982497),(1716,1139509671972495384),(1717,16711876662),(1718,6896712543703496560642099014475796),(1719,435607954788752551008007783661828038639622),(1720,1477237856945774609),(1721,53332153065494),(1722,837766848812695697),(1723,15385052987366524493860),(1724,3579091739248268337174),(1725,563003285842878486),(1726,68725986926652),(1727,1031445275242692772),(1728,9224480049372071608498),(1729,1387141674270367764),(1730,972870438983245957),(1732,1139528367697477686),(1733,1121512867729973332),(1734,12544222866020157857817),(1736,120960709206169),(1739,972885831676248197),(1740,4612240021110173220910),(1741,77378373754328316653076637),(1742,125906699329705),(1743,11363577191111095369757),(1744,118760209064086),(1745,13134568226422340206669),(1746,15090697706923750776857),(1748,118757793144968),(1749,1108005919353659542),(1750,136903627374745),(1751,1121515609998917656),(1752,869294245563146402),(1753,9076770979996205965462),(1754,2435177404754204606468),(1755,13023838211936606199833),(1756,92919001432209),(1757,11843246591219194896409),(1758,1711437685778587740),(1759,4611978786491718869014),(1760,972883632921452694),(1761,136903493345433),(1762,19948973299756890503397382),(1763,16711876823),(1764,16711876791),(1765,762645420148287538240942415892),(1766,1950087779065298964),(1767,1130525566757953671),(1768,999917878962151559),(1770,9076838537839242788999),(1771,202864257892400),(1772,9298199470571846541481),(1774,1607845547359404112),(1775,33249445004552116728627268),(1776,14647097636781151133702),(1777,153933305790481),(1778,115457101809195093984813111),(1779,792726454291079303),(1780,106113677860960),(1781,1139528917520195737),(1783,1153060607593439420),(1784,15385134050509878386741),(1785,11363937490076535529497),(1786,752184710319382660),(1787,120960776315027),(1788,4058752123908024418352),(1789,127008962543780),(1790,2576128492272046993798201755557932),(1791,138554371571901),(1792,1040435979809603750),(1793,8781690634858308878470),(1794,25692072022796618007199769),(1795,4686036004055785652309),(1796,8707894651362471149736),(1797,114852565035854140124397653),(1799,4686036005155297280085),(1801,15385147560759206117436),(1802,1540282755446333462),(1803,563005485268844629),(1804,2793783),(1805,1720444884026351671),(1806,7895967656007152246870),(1807,15385147558008279416877),(1808,1441221704109449233),(1810,69822587363726335031976072),(1812,869295345141883030),(1813,567506885604466773),(1814,1657385142991986736),(1817,623996137261165161173405319336),(1819,9482765991601396687017),(1820,11474446838077608960055),(1823,136903627808861),(1826,262470492037476332790507159556),(1827,16577372324),(1828,1121513417351659673),(1829,563005485268369437),(1830,14093884498193632993367),(1831,96768366002309),(1833,8781690619463803961513),(1834,436900845264027665),(1835,1040455773166313607),(1838,1022421581635739802),(1839,11437373172956055117849),(1842,117661570228361),(1850,462799306899207946952516221462738133770261),(1852,15089914069593136472110),(1855,135802303979684),(1856,454916894853079060),(1857,136903627563161),(1858,38387453493357689371549721),(1861,12987079838376689066064),(1862,1585336894333091927),(1863,15384967400829514850329),(1864,32644834507279763107266628),(1867,63473212966826715842528976156623970310),(1868,37783433354955438108090450),(1869,1531279404348096532),(1870,12544240880419607060505),(1873,15385039467769401614361),(1874,117110270566547),(1875,1720444884026400827),(1876,1711436585126060123),(1877,15089828501747556081668),(1878,1711436585125765173),(1879,14610393324560650289196),(1880,1585335794821480477),(1881,36266966164659857396906763469619957039424327589892),(1882,3910970977696532979718),(1884,1477237858758156356),(1885,14905541226988472623148),(1886,8117454704923626414213),(1893,14093884496544365289527),(1900,1657384043480211527),(1904,7305658333200229924999),(1907,106113677393944),(1909,104465886920839),(1910,14905446628856175190060),(1912,32039855016569794759639046),(1915,6715425574331791884309),(1918,9076838540038198575241),(1920,14905446628856040955950),(1923,1540278906819895303),(1931,92369782513692),(1932,13134644787616005259300),(1933,1040457421158785193),(1935,6494042131851214160008),(1936,136349105725449),(1940,1031427681043259561),(1943,9335043392732199649437),(1946,819734303528853558),(1948,11363649248705133297709),(1950,22884917340),(1953,136349710737540),(1955,1720444884831682607),(1957,175926223028241),(1962,32038895686787773938122796),(1963,68915413338628502156787844),(1966,1315106070867517444),(1969,824258249289384093),(1970,12282257460),(1976,1108012517094178982),(1977,1116978479696093205),(1981,702645111196655637),(1984,2435177404754204631044),(1986,454916894383292445),(1987,38386973832974677137874966),(1989,136345952182359),(1991,9298190461723324547204),(1998,135805055565988),(1999,84122774044798),(2002,761194658957279365),(2003,1035927981732978822)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2711032 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2eac0c5cbb11c15 0x173c2dd84f0841f 0x2c3211bc4a10467 0xf6407689f10eba) (w 0x23ca11ec5bb00de 0x21428188f107da 0x14dc11b425191f6 0x140c47888f3046f)) (q (w 0x293c57f425f810a 0x64c408807119d6 0x14ec42b84690366 0x2724293853f0a56) (w 0x192c48186550ace 0x2400981050212 0xfe408885cf11f6 0x18f4480825f1066))) (q (q (w 0x124404d88f70b76 0x35720c9c0cf11ea 0x1cbc70b823307de 0x23cc27f88f10a6e) (w 0x26c47b863d0326 0x40406788f51202 0x81c09141118222 0x183c0c9c5ef093a)) (q (w 0xe7c753871884bf 0x99e2e982970c0a 0x97c13381930bed 0x279c2dd88fb0012) (w 0x1e943e7879f08ca 0x64e24885670b02 0x4a42c5845f18b9 0x11943d089af1832)))) (q (q (q (w 0x16043cf89b9133e 0x139212fc5670922 0xf4c296841b1d56 0xfbc665840d04be) (w 0x26e42328afd0326 0x159c2c0879f0f46 0x36246b1890310ae 0x2400984db01fe)) (q (w 0x26c47b85bb11f6 0x21a447588330922 0x26840104193819e 0x8b2010cc9106d6) (w 0x186c7a3425f99c6 0x1ce474d8f011d76 0x279c5408a1b1d1e 0x97c67187410e86))) (q (q (w 0xf542488a970a6a 0x3a6c25286b084cf 0x1bc3a58a1b045a 0x2bfc3d587a100d6) (w 0x12442dd82670b02 0x3bdc481826787aa 0x23ac47d800903de 0x26c47b883310d2)) (q (w 0x395c31b82de8557 0xaac161c36b0042 0x23c41ea8b9d10ae 0x20cc0c988f309fe) (w 0x23ac2dd849104a2 0x18f447a811110d2 0x35ac067809b11ee 0x157c24f84f2819f))))) (q (q (q (q (w 0x1cbc70b823307de 0x14dc11941118a6e 0x9462558cd68327 0x26c1288d9704c1) (w 0x1d9c72642518a0a 0xaae06788b284c3 0x2c2a17ac33d0e31 0x62e2e785450316)) (q (w 0xbe642e800710bd 0xaec0098bcb1ec5 0xaac09382508643 0x29ac6b9876a84a3) (w 0x13f209dc0dd0276 0x22dc13343578ae6 0x99e46088bb119a 0x157c1f7849f1449))) (q (q (w 0x230470b872f0326 0x157c099877086c3 0x195426985271392 0x13fc25588cd0922) (w 0x232c2e783611176 0x4cc6d943619182 0x13fc25584d30cbe 0x6cc287439f8c7a)) (q (w 0x99c45a869b071a 0x214c19081ef01e2 0x4cc3e0823b173a 0x12441cf88bb07aa) (w 0x99e460863d06c2 0xbf431c806909f1 0x49c281863d12ba 0x29e40c7814e80d3)))) (q (q (q (w 0x3c5c0a7418f824e 0x1a40c7849f1f0a 0x9441b381270a06 0x26c4608267105e) (w 0x136c07182ab019e 0x64c1ea8a6e80d3 0x21042e785371c16 0x46403d8a5e831f)) (q (w 0x6ec49781551a96 0xe34775407b8a0a 0x1ddc03a82128233 0x159c25084ad01e2) (w 0x93c56940758caa 0x1ab426c4213917a 0x14fc42981bd1bee 0x233432a89c90a4e))) (q (q (w 0x2202128c505141e 0x1ec40683931bae 0x22d419f833910a6 0x1ee24885cf04a2) (w 0x23342c089c71905 0x3352128c491141e 0x273429589b908ca 0x160432a879f1392)) (q (w 0x22dc4628a0f119a 0x8f445e84910b9e 0x173c155807b105e 0x230403482131196) (w 0x22ea03dc0cf0136 0x84c465807b046e 0x33c04d88c1117a 0x2d5c128407b80d2)))))) (q (q (q (q (q (w 0x22f4460824f1196 0x22ec2e088ca8427 0x283c466821315a6 0x1ec0f782bb1182) (w 0xaac067809b00d2 0x26bc4e28b3080d3 0x26bc5ec407b8b9e 0x33c03488be8137)) (q (w 0x24cc52489a280d3 0x84e5f487ae819f 0x1c0ed898102f1 0x16ec6ec897c82f3) (w 0x1c25c89911a82 0x247446a423792c6 0x2db2127c3391c26 0x209c3838db90202))) (q (q (w 0x1e8478388090d4e 0x3e4127872d0f0a 0x2419c8bb901ca 0x128400381db05ce) (w 0x107a127ce2b0562 0x3e3c0db841d014a 0x25f42c4899309ee 0x1424127891b0326)) (q (w 0x18f411b81ef12e2 0x76c25084b900d2 0x8de57c8963000e 0x93e003822f03b5) (w 0x2fa11bc2371199 0x107468e40bf8022 0x162457d85ff19ee 0x1a940df8ac284a3)))) (q (q (q (w 0x337420f8cff0762 0x2e1c27b8f8f083a 0x12e431e85891326 0x2d8427d4267846e) (w 0x99c4be85bb0b9e 0x1c8c48d832710de 0x140c426898102ee 0x8dc4cc853715f2)) (q (w 0x124446680690562 0x28ac40a42ab92e2 0x1f343e986ed15fa 0xc8617380090faa) (w 0x2d3c28b86c3104d 0x1bd434581d5064e 0x173441b85850c5e 0xc8471686170bde))) (q (q (w 0x2a5c5ce852710de 0x264445783d50b76 0x3c403484910562 0x246c11b8a83109a) (w 0x24d4413436190d2 0x1bac20786e700ce 0xfbc27684eb17a2 0x296c56e87250e4e)) (q (w 0x33d40ea82070522 0x35842cf8cc7079e 0x1a417384b9115e 0x8dc541884d01e2) (w 0x233467789930b12 0xde4081856e86cf 0x1bb41d0813f028a 0x1f5419483350e96))))) (q (q (q (q (w 0xb9c0048613013a 0xd9c437409d8922 0xf3c54b8b9d0a4e 0x17bc04e85cd1ac2) (w 0x26441b0897d1326 0x213407880690922 0x246c4b882371506 0x2be446682ab10d2)) (q (w 0x1eec3b18cb8813b 0x16ec54b85930642 0x20dc4be88d50b0a 0x264417380091ace) (w 0x1244034823709b6 0xc8430742ab81e2 0x12441ea85bb152e 0x337465d85fe8643))) (q (q (w 0x160408084590abe 0x1bac515813f1942 0x21bc4c882e70012 0x33041f443618a72) (w 0x107c6fd8b4d0d4a 0x34b452d845903aa 0x14a41b087490e4e 0xb9c004863d0a6a)) (q (w 0xa5c14a88cd0972 0x124404e829b104e 0x25f42c489811332 0x3c415585ef0642) (w 0x37ea1b3c0691322 0x1eac1e786c11be6 0x25f41b38b8b152e 0x264415585ef0642)))) (q (q (q (w 0xaae078849100d2 0xc861e78d6111a9 0x310c11280671991 0x177c5918207059a) (w 0x11640ea83290bfe 0x1c9c6968a5b05aa 0xb9c00483610e92 0x14d44c082b11322)) (q (w 0x12440788a970a52 0x394c3ae85c8844b 0xc9c1ac836d1d46 0x20dc4be862f0d16) (w 0x149c43782251ace 0x18341908a97173a 0x26044cc82ab0b9a 0x1a414a88cd01e2))) (q (q (w 0xa6c4138299052e 0x213204ec491013a 0x25c411b809d1506 0x16ec2e7820e813b) (w 0x21bc193826712fa 0x2134078872302ee 0x25c457c85370a06 0x27448d88691332)) (q (w 0x233403482b1046e 0x83e5418236813b 0x342c72b81d517f1 0x2684534897d079a) (w 0x246c50a835d1b3a 0x7bc3258971046e 0x896466863d013a 0x192c11b82c30d3d))))))) (q (q (q (q (q (q (w 0x233431e809d03de 0x21a112c225072e 0x325478d8b190072 0x21e2c4863d0c96) (w 0x2740f784b9119a 0x25f479e8b0a813b 0x8944378539013a 0x2764b8820f109a)) (q (w 0x7da107c2bf05c5 0xe410941f78592 0x8ac12d85c68427 0xaf415f8213044e) (w 0x7bc60682e105ca 0x18f4042803b03ee 0x2334325809d12a6 0x254c63b89630c7a))) (q (q (w 0x15843034213813a 0x2fa40df8082844b 0xf8418c85c504d2 0x2142c4892b0b3e) (w 0x8aa11bc8690c7a 0x96e0338071157e 0x25c424883cf1991 0xec109884d04b6)) (q (w 0x2744a9863d010a 0x21bc1a28c7284cf 0x16242cf82370b9a 0xec13385bb12fa) (w 0x25c424888691332 0x8de109809d12a6 0x99e103829d0445 0x42c11b81ef1b62)))) (q (q (q (w 0x18f44668085109a 0x254c01d88af00d2 0x258a109c213013a 0x2744a982130d76) (w 0xfdc2b98a9a8427 0x26bc4e28c98846f 0x133c57c42ab8b9e 0x84e04e89530426)) (q (w 0xb0e25584ff09a1 0x254a171ccf103dd 0x1a7a18cc09d0d76 0xe5c0fb81ef163a) (w 0x14145b9803b0426 0x258c04e895315f2 0x14fc40341f78632 0xc86678886f0286))) (q (q (w 0x26e45e88b7f17bd 0x1b8c37483d3137a 0x35cc6bd81431992 0xd8608582e70012) (w 0x264419081ef047a 0x1a418c89630216 0x2334282884d04b6 0x2be44b884910b76)) (q (w 0x285448d85cf12a6 0x37ec4be8b7303ee 0x27604e803b0426 0xf840fbcdff05c9) (w 0x84e2c4859f1bf6 0x81c28b829f17c1 0x385466a425b8476 0x4fc4df8b6c8633))))) (q (q (q (q (w 0x2438e813b0e16 0x42c6b982b105ce 0xce46c1413b80d6 0x84e0f582128643) (w 0x29021b3c2751f01 0xfcc27243938536 0x195c3ee439f821e 0x199c1fc43cd8a56)) (q (w 0x1a4439e880287cb 0x359c2cf85ef03aa 0x17342e788410b12 0x159c03482b10caa) (w 0x19bc50887f287db 0x124432a856707da 0xec414a861287db 0x11942f881b30f92))) (q (q (w 0xb9c004837319b2 0x28244d14427908a 0x2724295853b084e 0x27432a856700d2) (w 0x1e7a213c8290922 0x21042bc8d6710fe 0xd1421385cf0cd6 0x159c1f683270686)) (q (w 0xfb6248809d0caa 0x1a444008a2b1d19 0x19ac4208d670bde 0x109e32a85670b9e) (w 0x1f6431b8be913e5 0x268416f8241040e 0x272429f882914c2 0xf941f681ef14d2)))) (q (q (q (w 0x18f419384270922 0x109e04e86550ace 0x272429f84691051 0x159c32a84910b9e) (w 0x20b4434809d0626 0x111641f831f107a 0x26b42c28da3195d 0x26bc4f38837153e)) (q (w 0x1e7c14c85ef0c0a 0x16041cc89050f42 0x16ec04e856706f6 0x1a417380090922) (w 0x20fc18f883d108a 0xe6641d8445106a 0xf842cf867f1bfd 0x162478d81eb1b3a))) (q (q (w 0x20ec5b983991082 0x20f41f683e48733 0x212c41d883f063e 0x20f41cc81ef01fe) (w 0x3b2a1ccc83b063e 0x7fc4f385b10bde 0x19545ba8ad90fd2 0x2a7c0ea843c87db)) (q (w 0x26bc4f3858517f2 0x17c43d0879f106e 0x24142c085ef0be6 0x12442dd88290656) (w 0x358c1bd85671082 0x3fc04e883f1b3a 0xe64425883d064e 0x2431e8085063e)))))) (q (q (q (q (q (w 0x11165f1806905ce 0x164c20283d917bd 0x26b42dd8c7f166a 0x16143698a9f0112) (w 0x26e44f38afd128e 0x1e8c6b38837135e 0x17cc2f887a10f3e 0x2448285810bde)) (q (w 0xdec248894b05ce 0x25146d7856700d2 0x10162228af9013a 0x13dc0528a011f1d) (w 0x111631e85891ace 0x28a141c2450505 0x1fa44f389ff0496 0x17c441b85850506))) (q (q (w 0x14ec13085ef0be6 0x12442dd89c90a56 0x1a415882e70012 0x92e2e785670caa) (w 0x6f44a58445128e 0x25144a1809d03de 0x242443489511076 0x252c1254473880a)) (q (w 0x24244a2886912a2 0x1e72125c09d03de 0x2684103829d1bce 0x11cc1ae8a6114d2) (w 0x1014484883b1506 0x25446ec83a488e7 0x251a24ac94510d2 0x39342f78d670496)))) (q (q (q (w 0x7bc56687e913ce 0x21744a1809d092a 0x2514434895108e6 0x20ec54184051212) (w 0x20fc213884a8497 0xe6441a883d10d2 0x10141258085063e 0x5a404e424b8c7a)) (q (w 0x4bc034883d0733 0x101612584b910d2 0x92c1ccc39900d1 0x36f42dd8a6e884f) (w 0x255c0c983d50b9e 0x14dc04e81b7088a 0x109c25c8869025e 0x92c25c8869025e))) (q (q (w 0x2b2c4304193880a 0x16ec74c81c90a8a 0x173c4b486550942 0x20fc125801312ca) (w 0x2946ad41c9813a 0x3e3c6f4841d083e 0x20fc0e4858909ee 0x12e4434812f0c7a)) (q (w 0x64e0c989550496 0x85c4b741c987ca 0x35d20e4c24b0392 0x7a4170822b057a) (w 0x36e4587811714be 0x72210bc081036a 0xce43d343e5884e 0x255c2c484f6880b))))) (q (q (q (q (w 0xe3a213c6670466 0x16247c7831704b2 0xf24119842712ae 0x1a433384b90562) (w 0x14dc48581ef0672 0x2fdc59742598922 0x1fd439686c105de 0x186c25f86711c26)) (q (w 0x96429b8bb90562 0x2040dd814b0202 0xce41e484051032 0x12e403481ef0562) (w 0x96648585370cce 0x75442f8bc11031 0x16ec685833f1a8e 0x12e46ec89570b9e))) (q (q (w 0x242c12c85370cce 0x64c44d824b07ca 0x16ec61d42598392 0x168c4438e1c862f) (w 0x324429c82f8867f 0x12e40338e1d177a 0x286c467438f800e 0x17442f8806d0092)) (q (w 0x30046a48bbd0f42 0x16ec24888091806 0x274a036c29b07aa 0x298416f82070a86) (w 0x1b429c82f906d6 0x12444ad84b9071e 0xcfc4ab83d50b76 0x85c40c429b800e)))) (q (q (q (w 0x2e2210bc0070536 0x1b7a14dc0f7159e 0x2da416b804d809a 0xdec39a86c1173e) (w 0x2344f5433f8562 0x5ee0dd814b02f6 0x8a46ba835902ba 0x2ea1acc0070102)) (q (w 0x5ec0ae81911aea 0x2d3c3d8808d1f4a 0x2f141ac8207041a 0xdbc40c80810376) (w 0x7bc158829b05f2 0x2741bd889b042e 0x2dcc0c9890b00d2 0x96409781c9000e))) (q (q (w 0x27aa05dc24b0972 0x6bc040814b1246 0x39474d8b4682f7 0x1b7408987e30006) (w 0x26f45408a1b0e0a 0x1d043a18ce319ce 0x5ec40c8f4b1caa 0xac414d82f912b6)) (q (w 0x2444d821703de 0x1a404e837b05ce 0x1c5b981931216 0x149c25c8259025e) (w 0x72412580bb0a6a 0x2ee19a8a268007 0x286c7c38e75045d 0x379433487fb0672)))))))) (q (q (q (q (q (q (q (w 0x14dc25082e70012 0xc5e7824a825f 0x5ee2dd818e8007 0x12e40438841107e) (w 0x63e125800314f6 0x9c02486a71735 0x2ef454b84a50ad2 0x20a47c28c0316c6)) (q (w 0xb9c00488790042 0x16ec24883d509b6 0x1b4402806906f6 0x21040c7884b013a) (w 0x20fc42284b9010e 0x64e0018a7b0496 0x19c01083fd1139 0x249417488290abe))) (q (q (w 0x20140c9861b1f0a 0xf54422889b00da 0x16ec41f8491013a 0x21c420818f1096) (w 0xc53d824b0972 0x17346ee8cc280db 0x2fe42f7868b03aa 0x395c24e862f0b0a)) (q (w 0xdac01083fd041a 0x1b429385391052 0x63c42584910b76 0x29ec043883f1082) (w 0x1b6001824b0972 0x2d3c1b682851ead 0x17bc6ef85cd0d16 0x395c24e862f0b0a)))) (q (q (q (w 0x163400783fd041a 0xa1412d8ac2831f 0x1d2c1ce4193840e 0x7261f7840d0eca) (w 0xdec1038193093a 0xc9c5a7809d00d2 0x1244293862f0d16 0x7242da41938b9a)) (q (w 0x7261938b4f040e 0x12943eb804f15a9 0x1f3c5cf8b6903ba 0x1cd419f8df115fa) (w 0x200c3fd87fd0ffe 0x72434586531d96 0x226c173800906f6 0x16ec24883d50a4e))) (q (q (w 0xdec31e81c8842f 0xcfc40141c980d2 0x194c2c78ecb045f 0x7242f7868b042e) (w 0x173404e8193106e 0x163403484db0c7a 0xf5424885bb031e 0x14dc42585391052)) (q (w 0x1b412581ef0a4e 0x3b2a0c7c0031136 0x183c30c87c913ce 0x13c5cf41939bbe) (w 0x3a443de83f50e6a 0x1c542c287530b26 0x64c2f785f1106e 0x124403482e70012))))) (q (q (q (q (w 0x136c1ea818f0b76 0x14d4422806d03de 0xc125809d0a52 0x64e5a18846831f) (w 0x211c5a681d50fd5 0xc9c5a785f91686 0x14c20e4c5891136 0x2d3434581d5045e)) (q (w 0x64c2c4837b0bc2 0x72426d85ff040e 0x8b20c9c2b106f6 0x7fc5b489bd0e82) (w 0x11641fb871d15ba 0x63c4208d670326 0x14a44258829013a 0x2429b85390a6a))) (q (q (w 0x7bc001824b05ce 0x149c422806900da 0x182469f418f907e 0x279c25f839b1d96) (w 0x1fbc3ba88410e96 0x16142c487f50fd2 0x19541bd83ed16ea 0x2ee4158863d013a)) (q (w 0x1b40f783390496 0xbaa0c9c18f00d2 0x13615882ed009a 0xb1442741c98e6a) (w 0x2c8426142178cc2 0xcfc3c0822f9006 0x85c2e385b10bde 0x7541e78ca90966)))) (q (q (q (w 0x18f42f08b4d1ac2 0x1b40f784db00d2 0x2e1c2c4818f0496 0x212c04e8cef0006) (w 0x157c0d642598326 0x7c434b80d501a2 0x17bc19f88471006 0x16c414782910bf2)) (q (w 0x12cc10b85c7048e 0x18f40ea81ed0fb2 0x7bc26d824b05ce 0x33bc0018b870b12) (w 0x1a444d809d06f6 0xa6e00883e884b7 0x171c1238c210b61 0x17bc6b3883e85d3))) (q (q (w 0x200c261861b1d96 0x2da439687351436 0xba41208f7103fe 0xf3c14d87d90072) (w 0x27412c825b1bf6 0x18f42c48b8719de 0x92c44d80030972 0x63c034806d03de)) (q (w 0x8ba0c9c1931096 0x2da439687351436 0x286c0268baa845f 0x1f5c3b2875d0e6a) (w 0x7243d542598922 0x7261ea857919f6 0x2da408081ff1281 0x124364425b973e)))))) (q (q (q (q (q (w 0x2eb422f81dd161a 0x286c4d78d7717a2 0x15a412d872d0e62 0x9641f781c90abe) (w 0x136c1ea85bb0922 0x64c420809d06f6 0x1a403681ef0496 0xc41f818f108a)) (q (w 0x33fc2d6888c80db 0x2a0c036418f95f6 0x5ec420406d8006 0x20fc434884b0496) (w 0x6aa0bdc06d106a 0x16b41488ac30372 0x33fc66e84ed09d6 0x3e3c20e841f0bfe))) (q (q (w 0x16245c38d6709ee 0x20fc25c863d02f6 0x1b441a88690496 0x107a036c00315f2) (w 0x12f43a6417b831e 0x16ec2e782ab1476 0xc541806c831f 0x20ba036c8bf0007)) (q (w 0x17fc03141938006 0x173c1ea8cd28393 0x164c30f82328497 0x7ba119c7ef0f6e) (w 0xc45a41fb83f6 0x96e0db8d4e84b3 0x2f6c0d0429b8a06 0x6f455b835d168a)))) (q (q (q (w 0x18f432688ca8343 0x22ea175c2590006 0xbae00182eb0a0a 0xc17584b902f9) (w 0x22f2175c2590536 0x1b217cc29b0006 0xbe400188bb0732 0x2be412c82eb0a0a)) (q (w 0x18f42fc825080db 0x20ba128c06905ce 0x1b621b800300da 0x1b212cc4291bf5) (w 0xb7c0f7406d8cce 0xc53d882e85d7 0xc036817c85f3 0x64c31e82f9010a))) (q (q (w 0x1b64eb860a8007 0x3020bec15b0359 0x30667f85ff0522 0x19da0c9c37b0339) (w 0x6c61b42f98f1a 0x64e08581928037 0x13d219fc9c71b79 0x7c00d4359890a)) (q (w 0x173c1198dbc8037 0x121476c840c803f 0x37a119c7cb0eba 0x90403140df8a6e) (w 0x108442784550b96 0x162452f8f8f057e 0x18f403482e71c66 0xdb62dd88c080c7))))) (q (q (q (q (w 0x1dac1c7c5f11209 0x162412c439999ce 0xe6e21a800284b3 0x21c45f43c995f2) (w 0x14467243e583de 0xdec001810700d6 0x5021f4c069013a 0x3b2a1acc41506b2)) (q (w 0x349c30c858517ba 0x200c1ac806f039e 0x1ccc39a89af0dd6 0xb9c00482f10e5a) (w 0xfbc1bd85bb07aa 0xfb66208b06839f 0x3a6c311861b093e 0x240e7810108b6))) (q (q (w 0x16ec1ea84db05ce 0x1e0a0e7c3ef06f6 0x33fc40182290dda 0x25042af847b0d2e) (w 0xb9c004810108b6 0x1a404e837b09b6 0x12742f7800307d2 0x38e417643f587de)) (q (w 0x10161bd86230c36 0x10142638a931ef5 0x127431b85ef07ea 0x18f40e781ff0b6a) (w 0xc03483d50272 0xfbc0f7809d0b76 0x187474b41cf87d2 0x2417882ed06b2)))) (q (q (q (w 0xb72178cc5b05ce 0x2c6c15786211862 0xfd40ff820715b6 0x1bb44f387b905e2) (w 0x1e043bb877d0e6a 0xf5444984db039e 0x2741bd85bb0006 0x73e1f4806903de)) (q (w 0xf5409c8f7b0d19 0x26bc50d87650dda 0x30c45fc42f18eba 0xdac0108e570b0a) (w 0x243ae89af05e2 0xc03483d505ce 0x2ed2178c1ef0b76 0xe841ce8c5b112a))) (q (q (w 0x1e043a587350dda 0x247bd88611d36 0xd664b4813905ce 0x1b241ac88790041) (w 0x332c035848d090a 0x73c40d84110fae 0x2741bd82f11ae2 0xc03485bb117e)) (q (w 0xf54486896903de 0x861f28965128a 0x297c53081e90a2d 0x206c0f78c4d10f2) (w 0x218445f80031112 0x844b785bb0316 0xc4a2890d12ca 0x2bc2010c3c907ca))))))) (q (q (q (q (q (q (w 0x26bc1258f19064e 0x48a0e7c5bb07aa 0xa7c091424b8a2e 0x161404d87428247) (w 0x1a0431d839d193e 0x12bc5348679064e 0x48c5558a5f057e 0x16ec12581d503d2)) (q (w 0x31e440d8e3712ca 0x22fc325809d06f6 0x243444981ef0c7a 0x8427f89550216) (w 0xfe4034800315f2 0x4c23488be8043 0x16c204dc1ef0042 0x7ba052c5b5014a))) (q (q (w 0x4c6d841238426 0x36f2125c2670427 0xbc632a8b910a66 0x1edc2ca85851df9) (w 0x19c67582f10fde 0x9b4103829d1c4a 0x92c0ea82130482 0x48c4b285bb0b9e)) (q (w 0x21a44fa809d117e 0x18f404d88610c96 0xe5c03482e70012 0x136c0f7802112d2) (w 0xc09c84db0a12 0x298445f409b95f2 0x16452f421383de 0xa3c0618d21093a)))) (q (q (q (w 0x2b7c1d88481051a 0x1d440df82a11a36 0x8cc6b887951036 0x173c0e7801f0eba) (w 0x192c10989f5013a 0x2431e835d14d2 0xe5c001806905ce 0x13fc4a283d512d2)) (q (w 0x2be404d89550b76 0x27d20e7c1ef0042 0x21845b985bb0316 0x841cb8003039e) (w 0x26c4aa84ff128a 0x7dc2cf418b95f2 0xff403181f504b2 0x1a6c031ce3309ce))) (q (q (w 0x259459c8589010e 0x26c4aa84ff0316 0x2be403482e70c7a 0x1422010c1ef0042) (w 0x1a4173863d00c6 0x162457c80030272 0x18e0f78b730d36 0x2744658537003d)) (q (w 0x8431e864b0d36 0x22ec460836d07aa 0x2be445e84ff00c6 0xf542dd801e80c7) (w 0xd22043c537003f 0x383c34a85f10e22 0x106a04dc5370caa 0x175c04d85690ac6))))) (q (q (q (q (w 0x279c6d283bd0cda 0x1e7c3768a1b138a 0x320459487ab0f42 0x195424882e70012) (w 0x37742ca409b8a6e 0x2fe424e81d50bde 0x83472b83fd0b0a 0xd7453489a114be)) (q (w 0xc543598dbc8317 0x12442dd85cf0316 0x820c5c94712a2 0x2e720e7c09d010e) (w 0x84e43681f78922 0x8400183d5039e 0x65405141cf90d2 0x279c26284a300be))) (q (q (w 0x1e7c1a383331436 0x320459483d10f42 0x195429b80eb173a 0x25d44bd88630922) (w 0x1a41738009039e 0x4e42848dd90316 0x2be40108869013a 0x296202fc00303de)) (q (w 0x6cc4fc83b1154e 0x18bc31b8a2d0317 0x29a44d08a5f1cae 0x4e4284805f06ba) (w 0x7bc0098af90006 0x18dc5f48e2480bf 0xb7c52f8241053a 0x4c1ae8a691b62)))) (q (q (q (w 0x65631e824b03d2 0x7540ca8e4b10bd 0x48c125896112ae 0x18c434805f09fe) (w 0x17e0f7802115f2 0x16142ca878d0f65 0x173c13085ef106e 0x1a400184910b76)) (q (w 0x92c0ea809d0042 0x1d7a031c1ef00be 0x2cec4e441cf9156 0x35cc0ce838106fe) (w 0x218c248853f1af6 0x159c0e7865500c6 0x21a404e8123032a 0x42c0f782e70012))) (q (q (w 0x17c26d850900d2 0x8457c80030272 0x214c0a6880c80c7 0x1e7c1b98de31d62) (w 0x159c3c688390dc6 0x4c434809d1196 0x8402f810b03de 0x17e034800300c6)) (q (w 0x136c2848d6307f2 0x7bc57c80030272 0x182470d834c80c7 0x2d2c68d82970532) (w 0x1e8c1e8874b15fa 0x2dc3ac841b0f56 0x246508da51716 0x2d242488c5705ce)))))) (q (q (q (q (q (w 0x41c10040b786f6 0x298c386830d1152 0x123c14b82990836 0x1d243d58b4b073a) (w 0x2d2405b86eb0dda 0xb9c00489bd13ce 0x160205bc37b18ae 0x1e7c6d2848f18a6)) (q (w 0x315c24880b70dc6 0xb9c00488c51176 0x84034800306f6 0x7bc3338d63116a) (w 0x22ea091c05f02ce 0x231446584ff0136 0x8457c8123117a 0x18e034800300c6))) (q (q (w 0x26e173800901bd 0x1a7a031c0630139 0x324452f40df86d6 0x8a4732869f07fa) (w 0xa142fc8e4f0b6a 0xb7a091ca61040e 0x48c06fc63701be 0x18f40f7864b00be)) (q (w 0x1ec3d0406380c6 0x18c06f883680f7 0x7bc325805f0042 0x2469b40638c7a) (w 0x1d2446288b505ce 0x50c37687ab0dd6 0x244de8a8f14d6 0xc085802105ce)))) (q (q (q (w 0x18c429805f00d2 0x36c53540df8e12 0x37c3718a870286 0x42c17380090ed6) (w 0x214c46280690006 0x14b46bc40db80c6 0x64c04e40df8ac2 0x35cc06f80db0a7a)) (q (w 0x1a408588b510a6 0x84001805f00c6 0xf3c20440db917a 0x5145d584cb1182) (w 0x1e943768a1b0f9e 0x12445c587ab0f42 0x214c07580210a72 0x13fc45d800300c6))) (q (q (w 0x15f206dcaf901b6 0x1e84535865d19ce 0x40c245840b0f72 0x2f3454b877d1436) (w 0xb9c0048bab1442 0x1e34231412387aa 0x4fa0c9c90b029b 0xbe43a086e302d6)) (q (w 0x5ae1bd810b0f1a 0x1604630856919bd 0x243a0879f16ca 0x29ac5de419585ce) (w 0xcac29e83d31646 0xe7466f8299052e 0x16ec17380091696 0x2a7c5a489bd18b6))))) (q (q (q (q (w 0xdec248819513ce 0x50c1ec8c42833b 0x1d4453581cf9a36 0x30145158b650ed6) (w 0x6743a2874915fa 0x279c62d8b49153e 0x16ec2488195137a 0x240b5895712b6)) (q (w 0x217a0b5c37b05ce 0x5360c9816b029a 0x1e7c6878ca11715 0xf542dd86e30eb6) (w 0x21744338863016e 0x2e2a05bc2e70012 0x12443cf81950f6a 0x2bf460281ce82d7))) (q (q (w 0x16ec3a2875114d6 0x252c4a3819d0ed6 0x245c58b650a72 0x26f462d849105ce) (w 0x5ac4f38a9f1692 0x41c44a419386f6 0xb9c00482b71376 0xe7414c8297191e)) (q (w 0x1e8c3a586ed1696 0x279c62d81930f56 0x2dc1bd816b137a 0x13fc26d869f0cce) (w 0x18f4325809d029a 0xc010805f00c6 0x7da05bcaf900d2 0x2dc42c890916fa)))) (q (q (q (w 0xc034814d09fe 0x18c02f802115f2 0x17c34f8e37013a 0x36c31e81ef0c96) (w 0x17e04d89468043 0x17bc0348e1b0139 0x2de05f89b680c7 0x242a05fc5390349)) (q (w 0x7140348b9f10d2 0xc09c80210592 0x53619b89e881b7 0x1d1c0ee87cf15a9) (w 0x37e20b5c39d0fd6 0x3ad40c9c26f04f2 0x16ec0b583350652 0x242c1bd8adb0922))) (q (q (w 0x36c081810710d2 0x256c15882e70012 0xb240e2806912ae 0x255400181390042) (w 0xc09c82c9038a 0x7144aa40db8042 0xc09c80210592 0x67621d8d1a832b)) (q (w 0x2e2c5a48757178e 0x2a7c24885bb045a 0x24485837b029a 0x7144ad866705ce) (w 0x12e403480210592 0x21a400181390a12 0x28ac3a08803032a 0x1ccc4de873517a2))))))))) (q (q (q (q (q (q (q (q (w 0x7144ab80db0e62 0xc09c80210592 0x2c6b040db813a 0x19f45b9400b8b12) (w 0x107c14589a6832b 0x85a0d2c5ff19fe 0x91c1068425095e 0x69423b85f915ba)) (q (w 0x18f445e8cef03da 0x25546b38589111e 0xb240e2839b01b6 0x73e00181390042) (w 0x85c1e3820d1179 0x11dc2fc8add048e 0x7144aa8d67111e 0xc09c80210592))) (q (q (w 0x13342c484ef0d52 0xe6c06d81cf1bf6 0xb240e288bc83ef 0x92e00181390042) (w 0xba2142c2410bfd 0x92c14285c71dfa 0x359c0e784ef03ee 0x223c06d858912aa)) (q (w 0x8416481c50c7a 0x6b206dc0030272 0x337420f829109d6 0x35416380d10bfe) (w 0x8416482e70c7a 0x359c2c480db00d2 0x7cc765890881a3 0x1b943718a8113ce)))) (q (q (q (w 0x252c75a40d58562 0x7cc126832906e2 0x1b045a5839d15b6 0x3b2c401874b0e6a) (w 0x21620e7c2b106f6 0x2424248815b173a 0x194c06a81ad039e 0x13b42758a5f109e)) (q (w 0x2e1c136829109ce 0x17fc66e841f10d2 0x7541e78015013a 0x178412c8d61070a) (w 0x18f406881f10036 0x84164800300d2 0x16246b385ef09fe 0x156c00d401581b6))) (q (q (w 0x5f443040d18aa6 0x13b4275814d14be 0x107c148837b1982 0x380c04e8cff19ba) (w 0x2e1c2e3890d048e 0x1a431e886919de 0x5400985890006 0x6a00ac02101b6)) (q (w 0x8ec0e440b7816e 0x5405b85e11c12 0xb2403482e70c7a 0x162406d84ff0042) (w 0xb9c31e81c8802b 0x2de120858900d2 0x3441bd814d10c1 0x13ac6b38525121a))))) (q (q (q (q (w 0xc8c04e841f0bfe 0xc034863d0962 0x198412085890042 0x34606d801510d2) (w 0x7b41e384b3042d 0x6c2f082591ac2 0x5405b8b8701a2 0x131a00ac01301b6)) (q (w 0x24340788b691c32 0x7e45a940b7928a 0x7b46fd80390562 0x7fc5c384b314be) (w 0x944034809d15ba 0xc09c8a3d0b5e 0x36c27f85890c7a 0x34600a80210592))) (q (q (w 0x21645a7815d0305 0x3444848491173a 0x178c009828b048e 0x2dc67a841d0016) (w 0x297c0f68dfb079e 0x7fc24f8b870966 0x21a4034809d15ba 0x4e451e85af04a2)) (q (w 0x13fc2c4863d0006 0x5401082c901b6 0x13fc20e800b032a 0x205a05bc0db002a) (w 0x50c07882810362 0x6a439986eb027e 0x13f418d810105de 0x198405b8323109e)))) (q (q (q (w 0xa2c23d847d048e 0x2b742d785e303fe 0x5420e8a3d0016 0x4e431e85890026) (w 0x1a401082b10592 0x2e06d84ff0006 0x97c5a487590339 0x200c38c8b8b0b02)) (q (w 0xa5c5e88a2b0e82 0x26f439a8329066a 0x2b845a987310e66 0xac4173800916d2) (w 0x3ad200ac37b0922 0x3ce41b8839d0652 0x26f454086eb0e82 0x30f205bc72d0e66))) (q (q (w 0x8040b587070652 0x2dc5cf8c5b020e 0x24241bd80150326 0xac4173800910d2) (w 0x4e401082c9038a 0x12444a580690006 0x251400589470b76 0xb3200ac0db09fe)) (q (w 0x29ac05bc6f91816 0xe640818107176e 0xac417380091386 0x48c29485350922) (w 0x1bc05b40d181e2 0x764233860e816f 0x1dac59185f10ba6 0x1ac3998b6c81ab)))))) (q (q (q (q (q (w 0x310c1c58cc90dd6 0xe0405b80d50e12 0x14d429480d106fe 0xac417380090246) (w 0x3462dd849101e2 0x34206acd391469 0x36e489890f16fa 0x2c8c24185f51209)) (q (w 0x19720b5cce70ed6 0x5ac2dd83fb1362 0x48c05b85351886 0x315c4e182e70012) (w 0xdec5c483350652 0x97a091c2b101e2 0x1be467486eb0e92 0x240b58c4314d6))) (q (q (w 0x1244081837b05ce 0x14d41e88a9682fb 0x48c4ba849102fa 0x270c62b8329066a) (w 0x3c4158837b1712 0x2c00a886901b6 0x36e03480030042 0x1d1c50d87cf08b9)) (q (w 0x8b425d82970e86 0x41c62186b11646 0x2e244e183290206 0x3c415882e70012) (w 0x7740ec837b029a 0x16ec15880f101aa 0x25a4434890d07aa 0x8400a80db12ca)))) (q (q (q (w 0x2c333800300d2 0x3b405b400b813a 0x2e0058af8802b 0x6a05bc3291711) (w 0x3dc206dc54f0aaa 0x48e0ff8eb504da 0x2b220a6c2910345 0x9400686f30622)) (q (w 0x2ae40b88103020e 0x1bac37e8145027e 0x27b41a2853f0e4e 0x1a415882e70012) (w 0x60e001802101d2 0x1bac54c8a2b1835 0x57c41241938006 0xc03380711196))) (q (q (w 0x37ec61c415f8016 0x7540af8bd3079e 0x1c9c6cf8a5b1232 0x60c4a885390326) (w 0x3a400580690562 0x25ba0afc0210006 0xac4005815f032e 0x64e00180690042)) (q (w 0x8d41878db516b5 0x310c0b886f102b2 0x3a41738009020e 0x1bf438f89bd068a) (w 0x65615889ed0e4e 0x654177836713bd 0x132c25184a50056 0xb9c004854510e6))))) (q (q (q (q (w 0x2a6438f89bd01d2 0x8415889ed0e4e 0x64c4a2800300d2 0x57e005815f12de) (w 0xb0a0c9c5f119b1 0x19cc5fa83cf0a4e 0x1ee41a285cf0b76 0x27b436087f50e4a)) (q (w 0x84158800b12de 0xc1a0cac00300d2 0xe542e682ad0ae2 0x6544b2866f0b12) (w 0x224c36087f5068a 0x27b404e82370caa 0x1a4158800b12de 0x57c4aa80030042))) (q (q (w 0x65427f8954832b 0x60c4b0419582be 0x57c35d81950016 0x12ac27f8cd682bf) (w 0x30e4068809c8307 0x25444c6806912f6 0x1aec01080030016 0x17fc66e814c81a3)) (q (w 0x3e3c0ad812b083a 0x2c5c384f70f5a 0x69a0a6c1b30b12 0x13b42758cdd0386) (w 0x16247198a3d09ce 0xb9c31e81b3029a 0xb24001813900d2 0x1aec57c800b0042)))) (q (q (q (w 0x8ba0a6c0d11ace 0x48c0be8ef10a6a 0x40c08383290ad2 0x270c62b8e05120a) (w 0x18f404e837b1726 0x8407880690562 0x53448c84910006 0x3442c48d670bde)) (q (w 0x263443686bb12a2 0x1c4c64040d18016 0x53600583f88247 0x2db20bec3d119b1) (w 0x5f20cac6ed1a22 0x14dc70f84cb0e6e 0xac4173800901e2 0x6a20bec9c51436))) (q (q (w 0x65e42e8cad0366 0x28c41b9856302fa 0x1cb439a88030d26 0x32b40d6417d8caa) (w 0x16f4591419d90ba 0x14dc0bb8bf30686 0x8c621819d01e2 0x13f424f84b314be)) (q (w 0x4041b9838106fe 0x7fc0be82ef16b6 0x11ec23e85f90b6a 0x395c0bd8459147a) (w 0xb2409c82e70012 0x17bc00986550562 0x296c2c884ca82f7 0x2a0450d89c515d6))))))) (q (q (q (q (q (q (w 0x402381410dca 0x3c45918eb50e06 0x400f89748003 0x195429b81770686) (w 0xdcc1c0837f032e 0x5f408082ed05de 0x11ec23e85f91282 0x17bc00982b108b2)) (q (w 0x11e5f082668003 0x42ff8cff0476 0x18f40bd85a70b52 0x84164800300d2) (w 0x27457c86bb01a2 0x81c14e80468003 0x303c2ca40478476 0x173c24885bb0826))) (q (q (w 0x2d7c778417b928e 0x5042658737020e 0x2a6451587f50946 0x1c9c36089ff0dd6) (w 0x3c429b81f30e3e 0xaa411181d502f6 0x297c0338083018e 0xac4164813905e6)) (q (w 0xebc055417b8caa 0x5ec72782a9074e 0xfbc27684eb07fa 0x2ae1648047093a) (w 0x9ac2f4845104d1 0x34d204ac1e5012a 0x56c583812b0abe 0xdcc04a879300ae)))) (q (q (q (w 0x62c0d982a30762 0x18dc317801310c6 0xac40bb8327010e 0x4ac1f640578caa) (w 0x2541d88a5f06e6 0x2ba40d9818b0546 0x16ac106805710ba 0x195415880ab03fe)) (q (w 0x18bc16480470026 0x15e2c286350c6e 0x5041358ae90501 0x7941158067006a) (w 0xa046c140358026 0x256164832715d2 0x2541d881871cb9 0x1bac01a85c713f2))) (q (q (w 0x297c39687331502 0x13f4080812b05de 0x4c15882c90ae6 0xd610681ff0c6a) (w 0x126c72e819108fd 0xaa41d38a590756 0x12742b9803509fa 0x15c20e8a3d0bd2)) (q (w 0x18f400088370c6a 0x11c0098af90272 0x34403480210592 0x2c35d8003013a) (w 0x21c460400196e6 0x34404e80011176 0x1c463440018d76 0x167a01ac397028a))))) (q (q (q (q (w 0x162401082c906a2 0x7546e687f4808f 0x19542e68bb30cda 0x1a4158809d008e) (w 0xc0788d670b12 0xec2023c5370042 0x337467f86eb006a 0x3e3c16b841d0e4e)) (q (w 0x5dc27b81d5064e 0x27402386551766 0x1a415880f10a6e 0x1aec01080d10016) (w 0x46b385890006 0x3042758d34808f 0x4ac0ad8443083e 0x3e3c20e844f0366))) (q (q (w 0x2e1c57c84f714be 0x18f4023885d1176 0x359c2c486bb0016 0x60af814d0002) (w 0x7640ee8eb30ed5 0x1504297872d0466 0x173c00f818f01aa 0xb9c004809d0b76)) (q (w 0x2c4b780690562 0x25a4001802101e2 0x1ea2023c96507aa 0x1c9c375803502b6) (w 0x79c27684eb05ae 0x107412c841f03aa 0x218427b87db1f1e 0x18f45c3801315f2)))) (q (q (q (w 0x12e400580690562 0x1624001802101e2 0x251201ac8bf008e 0x9ea01ac0350d76) (w 0x11e1bd833901e2 0x274023831f1289 0x25bc0018069121a 0x401a80210016)) (q (w 0x2924499400182be 0x27432a837b1d96 0x2c4b08d670bde 0x44aa80690042) (w 0x11e00088bc806b 0x2ba43d884cf13dd 0x10742fc820d1622 0x13dc0d28509014a))) (q (q (w 0xc09c863d15f2 0x359c2c4888f0016 0x57c42f81b312aa 0x11c00080351216) (w 0x14ac29d816a806b 0xb3c38b893d0702 0xb9c00483430662 0x1fa42f880b0808f)) (q (w 0x19bc295876b19ce 0x2edc02388ad1afa 0xb9c00480dd0d62 0x11e32a85cf047a) (w 0x15e3378ac71b05 0xe042f987671e8d 0x3ad46218264812b 0x15c1a183311646)))))) (q (q (q (q (q (w 0xac41738009008e 0x173c32a8095047a 0x2b12023c4910b76 0x50c3c386e300a2) (w 0x11c028c10700d6 0x1a401082b1013a 0xc4ad800b12c2 0x255c2dd89550922)) (q (w 0x1c5a000c001006a 0x3ab4307861704e6 0x2a044e287cf0b2e 0xd62e7872d0e62) (w 0xac400a813b06c1 0x272023c10b1af6 0x15e00085bf04c2 0xf4c5c582ab0f41))) (q (q (w 0x11a052c5bb0a76 0x4010806900ae 0x29424885bb0b9e 0x101c66940478006) (w 0x1c1c5b6872d006a 0x4fc0358ba30d62 0x173c17380090286 0x15e15880150b76)) (q (w 0xf4c30d865708c1 0x271466985971722 0x2437286e31502 0x2962dd85cf05ce) (w 0x29409f80dd00ad 0x9d475a40578216 0x4fc37189bd05de 0xac400280dd1382)))) (q (q (q (w 0x117c2428282800b 0xfcc783805109c6 0x2d5413a8ea91b6a 0x26f44dc8e5f05de) (w 0x1b9437189af138a 0x173c08582e70012 0x14615880150b76 0x1cb401a89af1731)) (q (w 0x2e8c358870716da 0x50c09f806b059e 0xd0c198800500a2 0x54023896900ae) (w 0xac417380090b76 0x1a400180010216 0x2832023c5cf0042 0x1a404e878d0ace))) (q (q (w 0x14624880010006 0x360c03183430d6d 0x1b943718a8113ce 0x2db43838ba3027e) (w 0x9d45b585b10086 0x18f472f82ef03fe 0x8415882e70012 0xc000810b09b6)) (q (w 0xec202bc58900d2 0xaa40df822b16ce 0xc9c430881b121a 0x18e00980210672) (w 0x75412c85ed0b3d 0x18c2a48b2f0492 0x19c038806b01ba 0x1bac4f68143027e))))) (q (q (q (q (w 0x15c39687331502 0x2c15882e70012 0xc00080690216 0x840238051117e) (w 0x1444b489650b12 0x1444b74001808e 0x36fa000c00b0002 0xdec5c4400386f6)) (q (w 0xd740f7400b8562 0x11e00088c28043 0x1772028c85b09a1 0xe2455340578842) (w 0x2d6a031c35d057a 0x153c02b40698e6a 0x1bc076814080af 0x29623d8cdc813b))) (q (q (w 0x2ffc1f189ab085d 0x2c60788d6c8157 0x10ac04680ab194d 0x19940f740ab8362) (w 0x34615f81ee8183 0x3562f98c890c29 0x7ba095c0e915c9 0xb740f7413b83c6)) (q (w 0x57e17081ee829b 0x7ba0b5c99d03dd 0xd6c0f74177869e 0x5f617281ee82f7) (w 0x7ba0c5c1e903dd 0xaf40f7418f8576 0x65e0f581ee8323 0x7f20cec1f503dd)))) (q (q (q (w 0xdac0f741a58592 0x70e1b481ee8353 0x7ba0e2ca7503dd 0x2f5c0f741c9955e) (w 0x78e58981ee839f 0x7ba0f4cb3303dd 0x2c6c0f741eb94da 0x7d660681ee83e3)) (q (w 0x7ba0fbcc4d03dd 0x29f40f741f9987e 0x80665181ee83fb 0x7ba10bc51d03dd) (w 0x17940f7422f94ae 0x8d668981ee8467 0x7ba11bc31d03dd 0x24840f7423d90fa))) (q (q (w 0x92e44381ee8483 0x7ba128ca5503dd 0x90c0f742599c92 0x98644c81ee8487) (w 0x7ba132ce7f03dd 0x29a40f74267967a 0x9ce79481ee84d3 0x7ba13acf2f03dd)) (q (w 0x2d740f7427b9c8e 0xa166b181ee8503 0x35a2145cc9103dd 0x2d5c0f7428d8592) (w 0xa8669481ee851f 0x7ba07fc2c901fd 0x740f742ab927e 0xaee20181ee803b)))))))) (q (q (q (w 0x7ba08dc11b03dd 0xc4c0f742bd920e 0x83e10781ee857f 0x7ba161c31703dd) (w 0x220c0f741a18342 0x18e03181ee858f 0xa4263862303e5 0x44a441ef8056)) (q (w 0x366a164c94f03e7 0x1c453f42cf985e 0xb24003895885bb 0xb860fa85a085bf) (w 0x1392172c32d05e9 0x279c4dc86250b6e 0x76e00381da85d3 0xbc612382c10601))) (w 0xbce5408a1b1471 0x256217acce3163d 0xc364af82f98002 0x0))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,2040039),(1,4686035980413466746902),(2,262460819782265593480882602003),(3,16979255381),(4,1491011),(5,4685765761687045447700),(6,1805979735667294212),(9,163),(10,454892702778204165),(12,67103315912816914985099409),(13,14631420108),(14,127008962437172),(15,572025878931538005),(16,106115556941876),(25,15385039450175134900229),(26,1000349550337225756706098249781),(29,11073994836),(32,9298190445227428348037),(35,2039976),(38,767548819398283230912360677397),(40,69219120722233432773116110),(43,1153060608130375893),(45,113260906021007),(46,14362927247),(47,4624914313992080881010612069916697),(49,1126006022265348148),(52,1950092727203307558),(54,314470321249072618537153339414),(58,38388006895679902000259097),(61,13023964323173747884068),(66,136905708183705),(67,572025878931578965),(68,1720444882952609847),(73,3579082725447514095624),(74,38387896264764401157333039),(75,1842008532686258180),(77,37782843009596685596155929),(78,1261037034399776773),(81,63473212927221098099349964316182241324),(82,16040845503),(85,7933059331675972051077),(87,4686035998007800537158),(88,6896712543703496560642099014705177),(89,38386863053418398359134228),(90,38386973832963681350451225),(91,2398355985198288879636),(92,869299744127860893),(93,21103746043022036781409315179368759349),(94,124807321936022),(95,58492928527080002236423593118786592788),(96,1121500773102043188),(100,25388475337674377253666820),(102,12544200348019135275027),(103,4686035996357056512053),(104,12013690932),(105,1040455773166428295),(106,115465993148859566279753775),(107,116010960257179),(108,4612122914325856165917),(109,139103053717710),(111,436899197472710678),(112,38388006936200202005422109),(113,7181353014),(122,1842030526073356337),(125,84122774061188),(126,138553297854620),(127,1139537709519003701),(136,74356907868082182910910549),(137,767606847874518221259964350482),(140,106115154362503),(141,138548733771828),(145,37782510914157411832086548),(148,454916894852956168),(149,96725429056282854917644313),(150,118209782145156),(151,314474552489409757186928074780),(157,95119098552372),(158,3579091739247999762454),(163,4686036000207494955037),(166,103366039732276),(169,972895729965277320),(175,11946721332),(177,4686036004055584063548),(180,4686035998007800537143),(181,95118292983860),(182,47193029724323313617874886896212115460),(187,106115557187636),(188,3579060210200169848857),(189,106115557072948),(190,12617809972),(193,1121521665970970756),(197,92919806599220),(198,8117414157133615865990),(199,12282388532),(200,12550823988),(201,2576140874392338474293129160089644),(202,130877658278697838456283158),(203,125905424130100),(204,21103644608692608973194863281422131204),(205,1035932929870848134),(206,125905155432500),(207,70622985924103462496388182473861021710),(208,7969961819875820380212),(210,1026915284114505781),(212,139100905775156),(225,139100905906228),(226,9445872513898733871156),(227,548888),(228,869289847180820532),(229,1445725305884565583),(231,103366375276596),(232,135252212474006),(233,74356059173766546995822742),(237,8322211925),(239,1315079681447600149),(240,1315106069726666756),(241,135252212367412),(244,12282265652),(245,1153060604707446836),(247,841892317138354110433968857093),(248,1139514621251829812),(249,16711843924),(250,15235055668),(251,118208037281844),(252,9445872512250003554356),(253,7969961830873016877108),(254,12617965620),(256,9445872497403912028212),(263,103365100068916),(264,100615448477828),(265,76168082578372321199292441),(266,3837359668178327298056),(267,801736402056486964),(268,1035927981531652230),(274,1540284404982276118),(278,14906410433264178700341),(279,1153027618351751220),(281,1121500773101920308),(282,569517405508717467290722959412),(283,9445602263832204632116),(284,307041168638461097597651427356),(286,8117436673482284015668),(287,1751947539282190342),(288,125906363686964),(289,959372834844647476),(290,1711436586065240109),(291,102266259734690),(293,125905423982644),(295,1531277205459083284),(296,16577429556),(299,13577272056596035665965),(300,1121513416210718772),(301,118761685786777),(303,6490685541978626338274668043575349),(304,1153060607123234868),(306,135802303840308),(307,74356059200793092361044020),(308,12617670708),(313,1031427681043161140),(314,9335043386134525878324),(315,1396146124410445839),(317,16577232948),(319,129359121261711106125381646),(320,139099228053556),(321,517249969381982002508687944186045084901422),(322,139102516387892),(324,14094442976435948740702),(325,139098758209588),(326,1139494274447351832),(327,11945877556),(333,136903627645081),(336,125908376657972),(339,106115154288692),(341,1067465274826399796),(342,8523395679932774629508),(347,8539156906375245416729863998611478),(348,88558502237201202464522306),(349,968374536339898420),(350,100616656429108),(351,138546787024920),(353,15385431289735223615540),(355,11007057972),(356,1736788),(357,14906410421716555120693),(358,11363649242107861958661),(359,633883637795498102418650144918),(360,227799103071384261606796066828),(366,1261037034668236817),(367,139103657705684),(368,125907236061236),(369,106113879220276),(370,15089999660526313381934),(372,124830113842981351662739478),(373,12617924660),(376,74355948493302104738513046),(377,15384998935372755279892),(378,551315923019910383822771350907974771392556),(379,14093884496541143916583),(380,16711860310),(381,6936816843473419098913175859511300),(382,104465886920854),(386,2892057),(387,8707894651365021622478),(390,1753174),(392,155039394127890),(394,954848891298914397),(396,56826646987983072070371289755791048708),(399,16711868629),(400,11363757335096324431892),(415,1589840495839584348),(421,990909030104408197),(422,307041168527758110209454997532),(426,1720506457818898526),(427,9076766473647598125206),(431,139101174472756),(433,9445872497405053116589),(439,436899745752399889),(442,4482939943200919493154118489407621),(451,869299743725289634),(453,1261054628464893974),(455,4685909895568496910398),(456,105015642783906),(457,3579091732649453518865),(460,8032148671856153267978860698812478),(463,1540282755446136839),(466,68916667879346301945258068),(477,77380587498735597725696160),(479,51177306289150289321057413483997577222),(480,77378373722796522057474193),(482,193522435891277),(485,6247229765882061438279230744109062),(486,4612122919274396909628),(495,11953940565911115702276),(501,125358017388676),(509,202317321011297),(511,869298643609600052),(512,846779545021554828),(525,15053020595190753755202),(529,139104933036225),(530,932334193106534532),(534,4686035998007800537108),(538,119311374647321),(542,59152755433121046056936128967443071012),(544,51344007512730298545539453113579569196),(548,7600851279873414643848),(549,1153060606586691772),(553,9445602263832808669337),(555,105016045478050),(562,227057674674255),(565,128452427041132916653998094),(570,11363757328497979400217),(572,9298113844446847803421),(583,193520556744781),(589,1712272),(590,130857387475110),(612,227806659927749087301724176396),(618,4503172834296305406182343509754001),(622,999920074092650643),(631,1139536614974136484),(648,1585320401255923739),(650,118210453495986),(656,2150173130585465956269840052797468),(657,1139548704904274066),(675,4686035998008136097852),(677,124826276785102180816461828),(695,262463237744553761984097697801),(698,529895767284616584394173456520),(703,2629943),(707,15386372553602752987186),(729,125358822826131),(749,17181909046),(757,1116985626589282441),(763,4058752123909970722864),(765,16040902862),(766,569519521387300352600585650311),(776,226505905651729),(786,15237433991081509568534),(792,8449613206687674122437),(804,140754200223957),(806,1139547611432943809),(808,1026939476592181413),(839,4058770142156972343376),(849,1751936540138848260),(851,1769950938648330244),(852,1031448573777313925),(853,38386973832963681350492182),(856,1823994134176776196),(860,15385147558008749203476),(863,7637744768020833730696),(864,3547445),(865,292766962805800977),(868,32039670540121858879045636),(871,3318029),(872,67102467358087024095707278),(873,1540282755446136851),(874,1139529467276009619),(876,3186967),(877,38388006895679900456771609),(878,3252503),(885,3514649),(886,3547417),(887,3219739),(892,1261037034399662085),(895,3547421),(897,3252517),(900,3252519),(907,1819512527466643500),(909,1130507972356915350),(910,14942340130748496445506),(912,3579091736498750930966),(916,436899747094626324),(922,3547447),(927,4612235510914549817373),(933,3547457),(935,3252549),(936,3252551),(939,3318087),(948,124826092304153396034289690),(949,14610298737421724516418),(950,262463237855265752723526688774),(953,9445872502901805752473),(956,1040432131183263807),(957,193520556818511),(959,9150148057246965604377),(964,837764099563708551),(965,1441187619047702545),(966,124830113842983000930181145),(967,2251609936497299083896645445173292),(968,139104865665236),(971,2576140874392338483305826174320684),(973,9187514498681872752846),(988,3481957),(992,127005875339414),(993,1445725307562344510),(995,62568921720526574835605640),(999,3481969),(1000,126453636186244),(1003,1477236208819634246),(1007,34897455101275552120306189277820489666574837825580),(1008,1040435979809554582),(1010,1657381842846081063),(1011,136354073264332),(1020,1116993323170717828),(1028,193520556802065),(1031,37783433305411993446514748),(1038,1540300897656692758),(1040,1026939476591927461),(1048,1261038133911388167),(1052,38388006882169101574660118),(1064,9445872513899271258316),(1066,519972560624343499849060016147181626384428),(1069,1031444175731146949),(1082,968374537145360519),(1090,9224227824150620029075),(1093,9335043388883439165585),(1096,123314344747336099095494722),(1098,122414069709916001290829830),(1103,2398355985746165415956),(1104,1153027619224346784),(1105,76473782489599975722582173),(1106,77380587534779238151594129),(1112,5679337159514763458467752835473433),(1116,14648255077280829849604),(1123,1711436586065633372),(1128,1031430430090666036),(1129,1711436586065436741),(1131,4462608014786254092587878518456456),(1137,980554901272097694701622673437),(1150,3210003715043230982169),(1154,4685968444013859700798),(1171,3579082725447514112020),(1176,1711436586065338413),(1180,136349240836228),(1205,118208238657672),(1221,968378385771577497),(1223,860288146155643045),(1231,1540282755445891091),(1233,1720444885033271358),(1236,114860497212369227316109380),(1239,3416421),(1241,51682885181447),(1242,11363577188362450542617),(1244,3383639),(1246,3383607),(1250,3416445),(1251,3121505),(1253,4612235516962065334364),(1254,4612235513113774637133),(1255,30225580658762184805892100),(1256,38388006895679900658098201),(1257,130857387319462),(1258,14905446626656480772125),(1260,119687567306487366479626277),(1261,1540282755446104086),(1262,28412966764657727714304022),(1263,1396149973036736534),(1265,7121289985950399873177),(1266,154485746286640),(1267,3383679),(1270,11363757328498918924313),(1271,990895282853224595),(1275,1153060609405583580),(1276,106115691282594),(1278,2531613),(1281,16644866153),(1282,1720444882952806479),(1283,3137889),(1285,3449141),(1286,226505905651792),(1289,176478126587984),(1291,15906668685),(1292,13134550210373355077668),(1293,3416405),(1295,228704928890960),(1297,9224480046622218576019),(1298,999917328870719671),(1301,3514721),(1303,2629941),(1304,1720444885033402462),(1305,3449173),(1307,115465033918161135642271766),(1311,1720444885033402430),(1313,14093884496543291547703),(1314,14093884498192558989367),(1317,1261021641102753799),(1318,4685968442362645954608),(1321,7121298999746992775313),(1324,869296994543542434),(1326,3137905),(1327,9798992004),(1329,262470492037476332793191841836),(1331,140754200232119),(1333,1787965337627672585),(1336,1107989974219931795),(1337,1022608294668062850242652594198),(1339,77380587498732848208527522),(1341,16711868569),(1343,1261037034668236808),(1344,3416373),(1346,63477573991950504935607605853692813374),(1349,16643776599),(1351,1396277518533058579),(1354,77380587539282836839481501),(1355,3579082728199984545812),(1356,3514709),(1358,1040457420286337199),(1359,1720444883154198590),(1360,116010759012502),(1361,9335052421375286984858),(1368,16712130614),(1369,15237582613719651172374),(1370,8117414157133615865989),(1373,15976722386813740048409),(1374,118208439959606),(1376,139104932602039),(1382,14020097521897922011165),(1384,1445688469291941908),(1393,126034501659974905484714052),(1394,11807303351597028188180),(1396,869298643609600157),(1397,762659319474357768217977626628),(1398,7896102784337878106254),(1401,841892317581220102634742194196),(1402,3449175),(1403,3137879),(1406,3449161),(1407,3837359668177857445896),(1408,9076667379610442653865),(1410,3137847),(1413,12544240884268098887705),(1414,1477237858892283912),(1418,27649646686),(1425,1783483730447679532),(1426,38388006895683748747452445),(1428,4612235510914415722556),(1430,3514711),(1431,1387141674270367780),(1435,960734561463297070718536327172),(1439,1400689311288639550),(1441,139102919516317),(1444,1720444883154100286),(1445,1441221704109449264),(1447,1139514621251829917),(1448,99143944953957296569434180),(1450,881516675039932465394288345092),(1452,118761551708253),(1453,1396149973036736550),(1455,1585336894333091919),(1457,4686022487209388245054),(1458,193520556679197),(1463,12544222866021097578525),(1464,9445872513899338244253),(1466,1711437685778513980),(1468,194068164886588),(1469,3579091739246523301948),(1472,117661570228358),(1476,2398355985748044693524),(1477,23623114844),(1478,4612235510914550038588),(1480,1711436586065633340),(1481,4685765758938132094996),(1482,4612235516959917588540),(1486,3579051200253008257049),(1487,11437553318590417379350),(1490,1153027619291414685),(1491,1589821251701121029),(1492,193520556818449),(1493,1531279404817883156),(1499,1787965337157812228),(1503,118209782268051),(1505,1135044009725173952),(1507,2515281262251981731506388558430236),(1512,3481929),(1513,3579051193653321211912),(1514,118211795779737),(1525,27918082140),(1526,1031448570488758405),(1527,25569271900),(1528,1126021967331893405),(1533,1720444885033271343),(1534,4612077861835095908377),(1535,1031445275377049733),(1537,454916894853079110),(1538,3449113),(1539,9076798001593970188423),(1540,2398346971949840891912),(1541,2531609),(1545,2398355979149095649300),(1548,4685909894469455069254),(1550,9187509973085032554550),(1551,6715317457704702353462),(1553,153935184863237),(1556,1139516821281816738),(1557,1139547609419489463),(1558,999899734335553686),(1561,63478101351928034480901809468806398031),(1562,9113664467040757555333),(1564,1135032458745126981),(1569,14647012062339038109700),(1570,15053020599039849799746),(1571,1139540462862303411),(1575,25994340335139282386731012),(1578,4686035998008270356542),(1579,572010485097603134),(1581,1396149973036507155),(1583,1531277205727518788),(1584,1585336894333083677),(1585,1585336894333083733),(1586,130307430523052),(1587,38386973864499874327928857),(1589,153933305790469),(1591,136354408882380),(1592,74962477587087005037723798),(1594,14094708658021262041135),(1595,136903963369685),(1596,292768062317445137),(1597,13023838211936069525533),(1599,32946955232168386186657838),(1600,1585335794821406800),(1601,1711437685778587708),(1602,1711436584052031547),(1603,136353871487108),(1605,2576128491667288936085707345477676),(1613,6896281739058667973788143892611076),(1614,14906410421716555063325),(1618,210015244607582),(1619,120960709206212),(1621,1139547609352380569),(1624,6896712543703828633564471602913300),(1625,990909030103433240),(1630,120960709206085),(1631,544758604907153010367893471240),(1633,13134550210374361849892),(1634,1139547059999326365),(1640,136354073264205),(1642,56826646987983072070380302455355416580),(1643,1026939476592181380),(1644,2576128490155799620174094440783916),(1646,16040706239),(1648,8412697201091874013390),(1649,122408425186410819356295234),(1651,119688342092277903713206338),(1652,3579091732646768836616),(1654,9297978721614351212598),(1657,2398355985748178911254),(1660,74357424381469331744276617),(1662,123622995615119366364012552),(1663,16040706225),(1664,4686022494356415168604),(1665,8117490733720645378193),(1666,7674638264415596716172),(1667,6493974569610130817159),(1674,14647106643980540108804),(1675,130307430326404),(1676,1139516821147631763),(1679,435607954788752551008007783661828038647814),(1687,140754200223897),(1688,193520556818524),(1689,4612235516962065334301),(1693,1010196854899879905402200621122),(1694,3579091739247999860758),(1698,106114214731911),(1701,118757994471559),(1702,37782510954696409709248534),(1703,118761685516441),(1704,138003474981060),(1705,4612172460519632535612),(1706,9335178527112722612397),(1707,14020097521897586565173),(1708,10330568524685056909337),(1711,119311306506264),(1718,6896712543703496560642099014475796),(1719,435607954788752551008007783661828038639622),(1723,15385052987366524493860),(1727,1031445275242692772),(1728,9224480049372071608498),(1730,972870438983245957),(1733,1121512867729973332),(1734,12544222866020157857817),(1736,120960709206169),(1739,972885831676248197),(1740,4612240021110173220910),(1744,118760209064086),(1746,15090697706923750776857),(1748,118757793144968),(1749,1108005919353659542),(1750,136903627374745),(1753,9076770979996205965462),(1755,13023838211936606199833),(1757,11843246591219194896409),(1758,1711437685778587740),(1760,972883632921452694),(1761,136903493345433),(1762,19948973299756890503397382),(1763,16711876823),(1764,16711876791),(1765,762645420148287538240942415892),(1767,1130525566757953671),(1768,999917878962151559),(1770,9076838537839242788999),(1776,14647097636781151133702),(1777,153933305790481),(1778,115457101809195093984813111),(1781,1139528917520195737),(1783,1153060607593439420),(1786,752184710319382660),(1788,4058752123908024418352),(1790,2576128492272046993798201755557932),(1791,138554371571901),(1792,1040435979809603750),(1794,25692072022796618007199769),(1795,4686036004055785652309),(1801,15385147560759206117436),(1808,1441221704109449233),(1812,869295345141883030),(1823,136903627808861),(1826,262470492037476332790507159556),(1834,436900845264027665),(1839,11437373172956055117849),(1852,15089914069593136472110),(1856,454916894853079060),(1857,136903627563161),(1858,38387453493357689371549721),(1861,12987079838376689066064),(1862,1585336894333091927),(1869,1531279404348096532),(1870,12544240880419607060505),(1874,117110270566547),(1879,14610393324560650289196),(1884,1477237858758156356),(1885,14905541226988472623148),(1886,8117454704923626414213),(1893,14093884496544365289527),(1904,7305658333200229924999),(1907,106113677393944),(1910,14905446628856175190060),(1935,6494042131851214160008),(1936,136349105725449),(1946,819734303528853558),(1953,136349710737540),(1957,175926223028241),(1962,32038895686787773938122796),(1966,1315106070867517444),(1970,12282257460),(1976,1108012517094178982),(1977,1116978479696093205),(1989,136345952182359),(1998,135805055565988),(1999,84122774044798),(2003,1035927981732978822)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2711032 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ae2189c6c91d39 0x28da18bc3450a7e 0x5f218dc9b913ce 0x159c51b431d9bfe) (w 0x25a191c9e71372 0x22438b43298092 0x124448243338d62 0x11043fa82448693)) (q (w 0x1321a7c6550d82 0xcdc005404d81e2 0xd661bd839c86a3 0x10cc6b6435b9b76) (w 0x4bc0ed435d8996 0x1bb450d8d6c825f 0x18e330806286c3 0x1b1c75c8ba900e5))) (q (q (w 0x3946f086a70ed6 0x2c3429a840d0092 0x1ca21b3c49118be 0x11c46443698a72) (w 0xdae22c801a808f 0x29fa14ec29d008d 0x62c0be436d9e42 0xdfe07f898286e3)) (q (w 0x1a221c2c00105bd 0x6021c4c68718ca 0xbdc5ad4181942e 0xbde1c089bd13ce) (w 0x24e21cac16903b5 0xe6e023807d00ee 0x11a120c241008d 0x2d6433841e783ce)))) (q (q (q (w 0x9ce1398046874f 0xca2105c20b008d 0x9e20a840d004e 0xca608181070d45) (w 0x21b21decced11e1 0x23c21e3c31508f2 0x1b0459b43c9983e 0x160c09187ab0652)) (q (w 0x48e07882e70012 0xf8e50d89c51351 0x238a040c081008d 0x4fc5b2806f1886) (w 0xf963758a2b028a 0x227c1ed83dd0331 0xfa61af82ea87bb 0x30611982110181))) (q (q (w 0x11a108c243008d 0x8ac02342338316 0xfd61b8804687db 0xc3412d850312d9) (w 0x100e09d804687f3 0x11a202c079008d 0x65c023420d841a 0x102e31c82ea8813)) (q (w 0xfa2206c1b712d5 0x6740be441181a2 0x6f411b823c833b 0x149c34e83c70042) (w 0x4c0e489e2846f 0x252203cc35f00f2 0x412189730222 0x25e2088c63f0a06))))) (q (q (q (q (w 0x4444a78997003e 0x44618683f90486 0x6dc22988a107fd 0x29ec34e85eb044e) (w 0x199c088824b032e 0x297a088c30d0026 0x23440ce8a5900f2 0x1e6208835f0026)) (q (w 0x1e44bc82c3143d 0xd7c655894f0922 0xfe412181110236 0x6f413a4079861a) (w 0x32ac4a7853910d6 0x682088c5270486 0x44411b83c70a06 0xfe4121830d00f2))) (q (q (w 0x8840234079808e 0x65e10380468223 0x54402c840b09f1 0x18cc1754059824a) (w 0x29640688884833b 0x35144fc89e314be 0x7340ce813b06e2 0x251209dc04702fa)) (q (w 0x11a0d0c0470486 0xc542a341c994b2 0xc9c03c821112a6 0x6841af811b0042) (w 0x27e40e483b88343 0x5dc0bd81391dce 0x3cd20bbc13b0026 0x19542b3880f02d2)))) (q (q (q (w 0x159468a8d3c82f7 0x175c127802f1646 0x286c70986591b32 0x125c3d08b291aa6) (w 0x264448188271012 0x12840bb853702f6 0x1e409c81c70342 0x9b41af811b064e)) (q (w 0x8bc09d801307fe 0x361407d402f8026 0x4ec01783ad1b42 0x62c11540fb9a8a) (w 0x52608b814914be 0x297c407824b0749 0x5240a5807f0922 0x11c1218d4501f6))) (q (q (w 0x1e426d86550ace 0xd7c08d8021064e 0x4ec01783ad0756 0x5260008986805f) (w 0x136c121850701f5 0xbc023814900f2 0x1e60008966805f 0xbe017896d005e)) (q (w 0x1fe207dc267008d 0x2c047148641057a 0x4ec7b283ff008e 0xbea017c02f031e) (w 0x1244745879f1372 0x10b407280f9015e 0x14dc25081390ace 0x1e4000802f130e)))))) (q (q (q (q (q (w 0x40b48986815f 0xc32057c079015e 0x2be057813b8536 0x2be05781db0275) (w 0x40908cf902a5 0x4ee255863f0a06 0x1dca0a9c0011309 0x11c0a9869b0002)) (q (w 0x2be05782c882d3 0x28ac746813b0619 0xbc566853f0fe6 0x21209dc0af02d2) (w 0x370408b87d1186a 0x4ec43281bd1a96 0x259c05785050002 0x3614023413b8002))) (q (q (w 0x45e08b811d14be 0x6dc057850502a9 0x1fc7cf8da0823b 0x2bc2828047023a) (w 0xeb434540af8276 0x89c023411d8d0a 0x5561a489968277 0x3220b4c53f1651)) (q (w 0x2cfc4ef402d805a 0x5de1fb801a8193 0x5ee0c78875008d 0x297c0c5c209008d) (w 0x72620181ce8343 0x34620e6c0011085 0x15cc6e841cf858a 0x826000879a840f)))) (q (q (q (w 0x76a108c1bf0781 0x7440e9407580ea 0x74e19c828e83a3 0xdd20c6c1b10319) (w 0x159410a4221811a 0x89e0dc88d6842b 0x1352115c4970725 0x29c2fe422f8372)) (q (w 0x3be07781ee814f 0x11a051c3c30145 0xa9402341ef8546 0x7960f28046846f) (w 0x11a11ec2a9008d 0xa7c023421b8436 0x87e10f80468487 0x11a03fc07f008d))) (q (q (w 0x1dc023407d80fa 0x80e101804680ef 0x11a102c205008d 0x87402341ed83da) (w 0x88e1118046843b 0x2fa023c229008d 0x40c00240bf81d6 0x3ae20485a0800b)) (q (w 0x8a6322820b0b69 0x92e1c6820b05f9 0xbf41d8820315d1 0xb9c099838d157a) (w 0x50401482d6849f 0x2efc52f414181da 0x288c0d0426780fe 0x2f632080bd05fa))))) (q (q (q (q (w 0x6861bc89e519f9 0x1bcc0ac84070a21 0x360658045001a 0x8c42bd84890115) (w 0x10fc364800d19ce 0x1c9c54c8d8d16de 0x1a8c5db89b50d96 0x1b940a28045189e)) (q (w 0x32c0788c7b05e6 0x5cc4fe89b4801b 0x514022800d189e 0x32c07882f30dca) (w 0xb4431184c8801b 0x96014802b004a 0x1bec5198a0b15e5 0x514012800d02e2))) (q (q (w 0x3607882f30dca 0x9e465885690d31 0x28cc5058b5b15d6 0x1bdc37d89bd13ce) (w 0xe62012c38101e2 0x25c6228b9d087e 0x2edc35889d50702 0xd04591838118ae)) (q (w 0x9e434c4029865e 0x1ddc39a89e716b6 0x105c28980b10f02 0xa40b781590832) (w 0xe0437880f1004a 0x9619783411646 0x339c04580ad0af5 0x10e42c140298d9a)))) (q (q (q (w 0x1bfc3d0816f0052 0xc4426287811436 0x3c40a280250c36 0x1a62012c6f10682) (w 0xf6c30d827919ce 0x36345b78b5b139e 0x286c4de89e705ae 0x9437286e31502)) (q (w 0xca459187010702 0x40c08382b11886 0x961a0832f01e2 0xa64c4800112fd) (w 0x2442006c0250019 0x960008843015e 0x253c015c4ab0695 0x1f82045c41d198a))) (q (q (w 0x8a41c38b8100c2 0xde01b8d7e80c3 0xe9a04bc2431a09 0x16242cf40ad8caa) (w 0xdcc31b8a848163 0x29cc08082fd0606 0x279c4dc86450416 0x62c09a82fc82b3)) (q (w 0x37415a82d6826b 0x54603f815082df 0x8a62c481ed0d51 0x57a118c3e717a9) (w 0x102412c42758812 0x99e105826684f3 0x9d62d980d104e9 0xa3e1f68fa70275))))))) (q (q (q (q (q (q (w 0xbf4181898f008d 0xa6e1018246808f 0x56c0ae878914bd 0x25b214fc1a70356) (w 0x1dc68342a380f2 0x11e023813a854b 0xaa617f84570445 0x91a054c0a90359)) (q (w 0x79c2cf42bd83de 0x297a161c5e303cf 0xfb2162c40500fe 0xb2a12ec25d04c6) (w 0x70c0e442638d62 0x3d607a841a8387 0x9a0e4c4c106cd 0x95a013c0e50982))) (q (q (w 0x316c13140e5849a 0x532126c2e70012 0xbb452f82af0466 0x8ce0fb81010262) (w 0x52a12bcdcf14bd 0x1f452f4263858a 0xb4611e8a52855f 0x1afc13584470931)) (q (w 0x11a047c08f018a 0x34c105812704ce 0x113418e40478b12 0x1624204859f0b42) (w 0xbb60c8814c818b 0x3ac2e683cf07c5 0xaac0be42f38b3e 0x10242cf85a1089a)))) (q (q (q (w 0x4c477042ab8b12 0xbee1fe820d00ee 0xc463848a8f176d 0x32120ddc1bb1a05) (w 0x1640fd43158662 0x7ee2808d910d02 0xa9203bc077055d 0x2ac00d8a5f0122)) (q (w 0x2ae0df84488123 0x329a0dfcd1f1add 0x29c452f42a590b6 0x3d740b7412d825a) (w 0x339c189870314d6 0x5be03580ef0ad2 0x9aa09ac38d0269 0x3b2c071426b8bce))) (q (q (w 0xb12157c5c30b7e 0x5fe206817f02b6 0x7bc14e813303a1 0xec41018c2883a3) (w 0xe446e5431d9316 0xd2e0098249066a 0xc76009838d0639 0xb5a1b3c2870da1)) (q (w 0x2da11cc2d50472 0xb0414d40b78566 0xa6e18082fd0492 0xd221b8c149132d) (w 0x298a1a4c5690be2 0x1d0c2f98a810696 0x1c7407a822d1bf2 0xd2c0808c128697))))) (q (q (q (q (w 0x24b405b834901ea 0x338c2f8868e86eb 0x9242e68ebb14c6 0x80c5a782470d16) (w 0xc0417e86330582 0x4c1be837706e6 0x1eac12f858086f3 0xe2c37586ed0e92)) (q (w 0x24b41ba83790202 0xe1e07884910002 0x1f046fc82490f2d 0x2dc1a4837501ea) (w 0xe1c49b813306f2 0xb9c071864701e2 0xe3a1bac49109b6 0x2dc1a543878ad2))) (q (q (w 0x8b43a28afd004e 0x14a41c388910e3a 0x38c32384910a6a 0x4cc0e384db05ce) (w 0x14d4294852706f2 0x136c17380e30c8e 0xdd409981c70922 0xdc429a85290a4e)) (q (w 0x298c2f3836a804f 0x91c5a782490d16 0xbf431982c10406 0xdcc1bb837d0602) (w 0xe1c3cb41c78026 0x121c07a434b920a 0x2cc05d8905149a 0x2d0c0e340b3816e)))) (q (q (q (w 0x6bc6d640bb8266 0x2bf451581c8838f 0x1d0c3a287491436 0x17cc6fc40f981f2) (w 0xaba0e4c0f514c6 0x23e21b5c3fb14ba 0x2e4c1bac8ff0002 0x241a480b70392)) (q (w 0xd241bd83748693 0x71c419434981e2 0x2dc5c981c8838f 0xe1c38e822d01f2) (w 0x3e624885350a52 0x3e40e3c1c711fd 0x14a429a83490012 0x3e41bd81c681f3))) (q (q (w 0x136c1b8836b0692 0x9e01385350a52 0x310c5408a1b01dd 0xb2c60981a10e86) (w 0x1c743b580f514c6 0x2dc29a85291122 0xac4702833501e2 0x2dc2b480b2816f)) (q (w 0xdec07885350a52 0x1d2c3608ae4816f 0xe742bf804c81df 0x9bc034404d86f6) (w 0x17d434b8a4d1006 0x292a034c37b0ad2 0xad43a28115180a 0x3e65c4839d113e)))))) (q (q (q (q (q (w 0x2dc2026c04d0015 0x23fc3f381330e36 0x39e402681159686 0x262426d83871122) (w 0xe5c3508491126e 0x6841bd81148343 0x16d42d883f719ba 0x265c3508a95032e)) (q (w 0x280c2c483970a4e 0x4c01389830c86 0x4c3508a94822b 0x68413681148343) (w 0x9c1cb85271406 0xe2c1668c42804f 0x3c415886ed0d82 0x71e53d8842822b))) (q (q (w 0x524000897f016e 0x2de00088f90012 0x286c602816f0289 0x3e43a187451502) (w 0xe6405986dd04be 0x124407185350a52 0x24b442180bb01e2 0x38c29a85290a4e)) (q (w 0x3a0c4c384db05ce 0x9c31f8001016e 0x160473c8b78804f 0x15a424180690f32) (w 0x1a61bd8bc70a9a 0x208c7908493197d 0x208c19388a48167 0x321c63c8cf30452)))) (q (q (q (w 0x6c1fb84fd0202 0x1a42188c6f1686 0x199c29382b106f6 0x12ac49b898902ce) (w 0x21241cb89970d42 0x190c013894f1bd6 0x2de0bb8a2480d3 0x15a405dc2fb0165)) (q (w 0x10c40458bc714be 0x26240b386670a4e 0x253c6f58849126e 0x22c63780b68117) (w 0x1a447f8b431d4a 0x9c4a784ab1306 0x32f45a84069932e 0x1d2c57e822d0eae))) (q (q (w 0x158c2c087ab0f46 0x136c24880690832 0x9c4a789890a4e 0x13ac5514069932e) (w 0x297c26982a502c2 0x65c2da83f707fa 0x8a42c481a10c86 0x12ac0348a031306)) (q (w 0x9c1cb8527129e 0x31dc01382c880d3 0x3022013c52700d2 0xad41598a6b01ea) (w 0x32c0b640698ed6 0x8b409f88950d9e 0x1d2c37686ff01de 0x33a43d5806b00de))))) (q (q (q (q (w 0xcdc07486c30b02 0x1a4568408b8922 0x3a4045856904be 0x24dc4c484db1abe) (w 0x265c269894f066e 0x14b44a784ab10d6 0x149c43585390a7a 0x14e443240b7804e)) (q (w 0x2dc01382c90002 0x38e1a888f8804f 0x149c05b8c77004d 0x12ac26d8cb2804f) (w 0x33c0768198816f 0xce41bd800b0006 0x2e01c8ca68007 0x297a067c02b0fcd))) (q (q (w 0x8ac015882305f6 0x297a015c55f18de 0x37545f883f7019e 0x12ac38d802b144a) (w 0x82c0998ea50c8e 0x25e42c481e68057 0xe445ca85cd0b9e 0x260c009802b06e6)) (q (w 0x265c32a800311fe 0xce449b8989016e 0x14fc29d886b129e 0x9c29389950a6e) (w 0xae1cb8bc28007 0xc01585370591 0x9c0018153004e 0xdcc14d8eba8007)))) (q (q (q (w 0xe4417840278026 0x15cc318402b8026 0x33e0018078816f 0x3e6009823b1115) (w 0x4420b0c7c30739 0x297c54e81ed17da 0x191c2c480d31ee2 0x23452f40d38416)) (q (w 0xc067896c82db 0x33e00089108007 0x18fc00184ff0c9a 0x5de1218f1e82df) (w 0x4c1b281b30775 0x149c164853910ca 0x5bc067869b0002 0x33e00089670006))) (q (q (w 0xe3409981b3059d 0x14dc4a4416f8026 0x1b0411c4199930a 0x160448287ab0702) (w 0x40cc41a18562 0x40678e3f12ce 0x34c1058bbe819f 0x7265ff8a5e81a7)) (q (w 0x15a46038cd1178d 0x24dc4c4855f0ac6 0x2420f3c4ab0972 0x3752115c9f90f8e) (w 0x149c4c18ca7016e 0x31bc14f42398956 0x1a2c6aa85e113f2 0x3c09882390c4e)))))))) (q (q (q (q (q (q (q (w 0x149c0d989ef0392 0xc48b801306ca 0x1dc07c822a8473 0xd944f78b43047a) (w 0x1f9a115c0130366 0x2f1c3218431014e 0x157c2b1856903ce 0x2cc25c89371312)) (q (w 0x149c098822b0936 0x6cc0b3866712da 0x3af465340a79686 0x280c05341e794be) (w 0xd940d989ef03ce 0x8e400189170a4e 0x103c01883de814f 0x1ba44ea8bd105b6))) (q (q (w 0x29ac123814504da 0x297c1f780c7039e 0x339c6ea84fd0e9e 0x12ac25c855f19c6) (w 0x8ae009864301d2 0x297c05081cf048d 0x8f417d87c70892 0x33a40338f210372)) (q (w 0x321c16189f90456 0x1c9c4c182290b12 0x24dc4c4891707ca 0x25b4248858d01d2) (w 0x30a46aa422b8026 0x18cc1608203048e 0xe34099851505fa 0x8ac47f42398026)))) (q (q (q (w 0x29c435853d0472 0x149c001891712da 0x9dc3f2827e8457 0x298c66c85f318ea) (w 0x9be40087d30e66 0xcbc13785691865 0xb5c16a81d9064e 0xf943e988010e4e)) (q (w 0x24dc4c48a030922 0x766158897901d2 0xac623800b04b9 0xbf409682031852) (w 0xe340998515026a 0x76447f800b8c8e 0xc48b85270026 0x29c435852d0a7a))) (q (q (w 0x33c4b688490456 0x2e009800a814f 0x265a096c20b1305 0x2baa053c0cf014e) (w 0x1c140118da51816 0x15a467182ad1122 0x4d600985350abe 0x17c43d58abb1121)) (q (w 0x260c09a81a10b02 0x199c49b89890006 0x12442c6853901e2 0x29c4a788490a1a) (w 0x23fa09ac0cf12da 0x245c29381350472 0x2d4209ac0cf0006 0x7664bc8a0307aa))))) (q (q (q (q (w 0x19840ae81810d15 0x4543b281d882bb 0x15dc2b48ce70ea2 0x14d449b898909b6) (w 0x4543b5418192f2 0x6842c085f10f56 0x26240c0849101e2 0x14d42948667126e)) (q (w 0x25e44b680030a72 0x57461682bc822b 0x157c0d98133049e 0xc4a0aec01306ca) (w 0x286c4f38e9b140a 0x1e843cf806f00d6 0x3c4248858119d2 0x5744bc894f1312))) (q (q (w 0x14d4293811511fe 0x25b44a7853910d6 0x212409a8003122e 0x33c4cb80cf014e) (w 0x27bc05c81a6814f 0x8a40e48c8702b6 0x12ac3218dd50366 0x6543fa41158026)) (q (w 0x5404a82831886 0x25e450185cf006a 0x149c1588983022a 0x19542958003122e) (w 0x1c2c67385690aee 0x262449b853b19c6 0x14fc4358537129e 0x5bc47f40158abe)))) (q (q (q (w 0xc48b8015006b 0x268a00ac53f10d6 0x279c1228a310326 0x19543d0879f138a) (w 0x15cc2b882a4826b 0x245c2938983022a 0x21ac29b894f0006 0x279c1aa41158a7e)) (q (w 0x2840cb87e90526 0xc9c57480b91906 0x4c11e82fb031a 0x208c08a89791306) (w 0x245c29381351752 0x14ec49b89890006 0xd429f886b0a56 0x21ac0018917002a))) (q (q (w 0x212434e89950a7e 0x56067896d014e 0x50a01ac22914bd 0x2e653580a79886) (w 0x2ad4046807d044d 0x93a03ec0130366 0x190c6ea41158366 0x33c00a899682b7)) (q (w 0x253c2558cb2802b 0x5fa067c13909b6 0x14e443581bd06ca 0x245c4b68527019e) (w 0x33e4ca80150006 0x357c0de8d4f0029 0x14dc29f894f10d6 0x4e426d896d019e)))))) (q (q (q (q (q (w 0x940018917002a 0xe00180150272 0x2e2c3d586ed06d9 0x4fa00ac0030372) (w 0x1eac5d386ed001a 0x212400a886a801b 0x91c0508448802b 0x297c4fc81cf0f8e)) (q (w 0x8f42c482290586 0x1f940cf40cf8026 0x27542f9838104ee 0xbec0678a0305aa) (w 0x1bc08081030d62 0x4fc418882300ce 0x1c9c37682dd028a 0x1e9439987d31002))) (q (q (w 0x12445c583e50f56 0x24dc4c48003129e 0x265c00a82b101d2 0x564b6884910d6) (w 0x365c580e90019 0xc26d8997002a 0x25b443589371312 0xc5c5f540159092)) (q (w 0x25b40018015132a 0x56424886b01d2 0x286c585800b129d 0x34c4bc8b8b0f42) (w 0x2124435896d0006 0x2b32005c01511fe 0x26544cb800317de 0x2e435896d0016)))) (q (q (q (w 0x262400184db0019 0x260a006c997126e 0x4041ab400b8016 0x3a40018491124e) (w 0x36c1fb84ab0c86 0x34c7408978802b 0x544a7800d11fe 0x3a44b680031306)) (q (w 0x2e005884910d6 0xd1407486b917d5 0xc435800b132a 0x280a005c96d1092) (w 0x157c2b980b3054a 0x27bc0f38dd505f6 0x12ac1b281b31686 0x25b44c186430ab2))) (q (q (w 0x286c64d8b36801b 0x15a408383290d82 0x249c3d587a1174e 0x5607885830342) (w 0x1e842f883d106c1 0x2e2c00a8a970f56 0x253c248893701e2 0x59c3338849001a)) (q (w 0x26244b683970016 0xaa006c9970006 0x45200ac1ef053a 0x23fc015c64703a2) (w 0x36005800d00cf 0x2c8c53586f9014d 0xd0c37682f7000a 0x2ca43d5879f0662))))) (q (q (q (q (w 0x1632a84911716 0x2e9c4e28dbd0245 0x12053cc810f42 0x265400189371312) (w 0x265c424896d001a 0x2f4a002c00b00ce 0x24a005c3d700de 0x364118f210926)) (q (w 0x19e19883431645 0x1bc3588eed0595 0x3bc0a288310206 0x1bb43a58491124e) (w 0x932059cb8b0f56 0x265c1bd8b9f020e 0x1eac3a5873501da 0x25b448b80b31716))) (q (q (w 0x21240018989126e 0x32c2b740b3800a 0x249c0a28271061e 0xe7409581710746) (w 0x29da065c33701d2 0x15cc0488243169e 0x15645a180f90032 0x265200cc0130362)) (q (w 0x1ac406380191aae 0x24dc4c4822d0d42 0x1e844e287ab0e96 0xc48b896d1716) (w 0x514022806f132e 0x32c435800d124e 0x1d2c37686c10dfe 0x245c2488b8b0f56)))) (q (q (q (w 0xc4c4893712da 0x25e401a8982801b 0x50c02781291d4a 0x265a00cc04300d6) (w 0x37400c86b1045a 0x21ac47f800d01da 0x1bb436086ff0196 0x12445c587ab0e96)) (q (w 0x262449b896d122e 0x188c1df400d8006 0x2eac0a28045019a 0x3c454b838b098a) (w 0x1b0450d800d129e 0x2e2c3d587a10dda 0x25b448b80030922 0x1642480050166))) (q (q (w 0xe742be8b651bf9 0x2a043a487ab0256 0xcdc37286eb0dda 0x660098246801b) (w 0x2e9201ac01313f1 0x4c5a740458026 0x2460098ae8809f 0x7c2059c0131851)) (q (w 0x4c53b40c78026 0x33600984248197 0xe42067c013042d 0x4c44540d38026) (w 0x3b6009821081bb 0x182077c013045d 0x4c07d40618026 0x4e00982a881f3))))))) (q (q (q (q (q (q (w 0x96a07dc6431305 0x136c4a781159abe 0x48e00289170272 0x94c05182b903c1) (w 0x4a615882d902e6 0xcbc051856910a9 0x186c25181290682 0x1bfc50d89e7098a)) (q (w 0x1eac3d0879f0d82 0x2a5c2c183d707a2 0xc47f80f70922 0x25b443589371312) (w 0x5418e40a38b1a 0x143238127036e 0x540518996802b 0x1b12051c9170246))) (q (q (w 0x1240ee8073047e 0xcbc06a8c7e8093 0x330c16c85990c32 0x20245af85630092) (w 0x4e449b84db0af2 0x1e0436082b1000a 0x1f3c3dc877713ce 0x12443eb8a1b0f42)) (q (w 0x2eac3be8bd1161a 0xf5450180f70006 0x23fc051899712f2 0x245c4358123002a) (w 0x36c028401592da 0x1262558db31b56 0x190c6d98dab19c1 0x136c09c8d5f0956)))) (q (q (q (w 0x136c08a40518242 0x362039c0050272 0x253c4b689950922 0x54435891700e6) (w 0x357c0248050802b 0x1344ca894f0242 0x4e44c484db01c2 0x265c3218337000a)) (q (w 0x564c1801510d6 0x297c4a78d5f02a1 0x136c1f783fd1806 0x2942dc40498272) (w 0x2a8431b804909fa 0x25e45df82fd0606 0x23fc09380470416 0x25b40028003002a))) (q (q (w 0xed200ac9830c86 0x7bc0488047806a 0x12634e8045053a 0x13f425982c50819) (w 0x190c63787e707ee 0x13600289171306 0x2d0c026855b02fd 0x5448b81bd06ca)) (q (w 0x245c0de8049000a 0x140908005002a 0x13c20080188093 0x794047404d82ee) (w 0x5dc026804f046e 0xdec1b7404d811a 0x204133882311fe 0x260c0028003080a))))) (q (q (q (q (w 0x540d7814a809f 0x1244cb804f000a 0x16002812112da 0x4488863f0845) (w 0x6cc0f78046802b 0xd9434d8047808a 0x97c50240499222 0xabc42184c51ada)) (q (w 0x1d2c3768a1b13ce 0xf443d587a10f3e 0x12444968a970b06 0x1427f81f2809f) (w 0x210c078804e80a3 0x14400084db009f 0x44b380050006 0x400a8987000a))) (q (q (w 0x3644c24015800a 0x14000849110ca 0x1400084ff1292 0x29c01588f880a3) (w 0x448889850922 0x427f89491086 0xae002800300a2 0x124419c86551651)) (q (w 0x4027405192a2 0xc26d802b00a2 0x259c00a800509fe 0x44c380050002) (w 0xe0028dc7000a 0x252200ac5bb12e5 0xae4c38973003e 0xe0028a7b0005)))) (q (q (q (w 0x36ca002cd8b11e1 0xd62027c0cd024a 0x12bc0564051866e 0xc6c05587e900ee) (w 0x28414985ef0bf2 0xedc1938091032e 0x2ea40d98823047a 0x42c41c813506e6)) (q (w 0x253c2b38989126e 0xc4af898300ea 0x564308882280e7 0x21ac03988ff01da) (w 0x1a74295853b0a7e 0x142c4c180ff132a 0xc4af89970ace 0x5d407740739092))) (q (q (w 0x8ec2fc806080eb 0x19141058f710b62 0x1cc4b640618b12 0x2c1451f4073922e) (w 0xdfc4ca408d9cbe 0x27b2047c00312be 0x1a619c80e900d2 0x14840348a2f0459)) (q (w 0x2a2c4af40698e3a 0x284c11640a38006 0x1a638e80690922 0x25b2052c53b12d9) (w 0x28c05280690a56 0x23c4248989126e 0x21243bf899700e6 0xf2a034c073011e)))))) (q (q (q (q (q (w 0x139426f804b0c46 0x24dc1f8848508d6 0x24c45c8800312be 0x1ff43ff89c515ea) (w 0x15b41a78a310ff6 0xce432a80690be2 0x262449b8073011e 0xc4af89971092)) (q (w 0x1a603088fe8097 0x18447f810b05d1 0x25b2039c99712be 0x28e3f98a2b1d1a) (w 0x265c04786550ce2 0x296001895f0096 0x322c66c85f30119 0x2361a183310ada))) (q (q (w 0x19c45c8af71461 0x33641c0809d0be2 0x23403980c90dc6 0x24dc03088ff0216) (w 0x265c32a895f1312 0xd0c0018983122e 0x294047884912f2 0x11943e787de80c3)) (q (w 0x231c3f487f113ce 0x24dc03085bb0b9e 0x1954025895f1312 0xd0c1988003132e) (w 0x19b2030c08f014a 0x265c32a85d50146 0x23c025800312be 0x75c23a406180c2)))) (q (q (q (w 0x1cec37786a702ae 0x42c08483831eaa 0x267c4d18bfb061e 0x26e44f38769103a) (w 0x24dc3fa87e90d82 0x129c2b586551312 0x19a039c00312be 0x20741c087850b0e)) (q (w 0x1954158810b0192 0x25e403484a70ad6 0x26240398dbd0ce2 0x23c32a804b1092) (w 0x1844cb8983122e 0x25b2030c00312be 0x2dd43f98a2b1716 0x23c02589970672))) (q (q (w 0x50418c404b80c2 0x1ccc54086eb165a 0xcdc4ee40618e5a 0x378c1828ba880cf) (w 0x6cc04883b080d3 0x12a46e2862480e7 0x23fc2f982d505a6 0x56418d89db09c2)) (q (w 0x1eac3cf86c11372 0x260c390858107e6 0x257c49b89970ace 0x297a046c4910006) (w 0x65c1068019039e 0x8a42c4849d09de 0x25e40ee8b54811f 0x257c4c481d5011e))))) (q (q (q (q (w 0x52a04ec0030f22 0x23c24e8f43043a 0x10f2047c1b70452 0x2bb2051c9791406) (w 0xea4065405d80ba 0x34c2052c3af053a 0x29e29f8acd138e 0x114023829d0121)) (q (w 0x1a74053886b008b 0xc4af86670ace 0x2460f78018808f 0x2ca023c047132d) (w 0x29e1da83b9053a 0x6ac0d1851f060d 0x2cc33f82910bf2 0x11ec0d540ab8b12))) (q (q (w 0x2ac1d88cff08fa 0xd402e808f014e 0x6dc3c885890586 0xc4404489d880bb) (w 0x1b0401989e7165e 0x1eac3d0879f0e6a 0x2042ba40ab9752 0x2b40558822815b)) (q (w 0x24dc1d880b304da 0x26547c581011312 0x257c0db810f132e 0x1c5a055c04b0006) (w 0x17cc35886170ba6 0x1e942fb80330f9e 0x645d483090f42 0x8f414e81ef1046)))) (q (q (q (w 0x12444c48937052a 0x326040814a815b 0xcc4f385f30665 0x2ea43d0879f120a) (w 0xd412480c91046 0x21ac05680ab06e6 0x12447c58989126e 0x25e40db810f021a)) (q (w 0x265c4c1805d1406 0x12c080899512be 0x27bc13140ab8006 0x6dc05583650ab2) (w 0x26543c881010096 0x92c47f40ab8006 0x245c08089830156 0x23648b8047011a))) (q (q (w 0x160438e84650f3d 0x159c4ea853d0a5a 0xe041a540ab8922 0xd04055853d0a5a) (w 0x2ae2488567065e 0x8a401e8d511145 0x3d0c131403d830a 0xf601e804b13de)) (q (w 0x149c055886b037a 0x245c0258989126e 0xe544a7808d064e 0x265c001895f1306) (w 0x27404780a28157 0xe042f7861f07de 0xc8c11284e109ca 0x253c02589371566))))))))) (q (q (q (q (q (q (q (q (w 0x2242328983072a 0xc4af89e70ace 0x3454757408f9372 0x208c1b980330d2e) (w 0x21ac05680c90762 0x1b4c1938989126e 0x6dc2b38089073e 0x17450180e512f2)) (q (w 0x1e844d7808f0202 0x260c3cf89b913ce 0x234248804b122e 0x2ac74687a50f9e) (w 0xce001895f132e 0x6dc01985590079 0x23419389170096 0x257c4c18395129e))) (q (q (w 0x2652019c9970006 0xce48b8033008e 0x12444c181591419 0x257c01ec9970ace) (w 0xce001803311fe 0x297a023ca1300a1 0x11b42378ee109ba 0x90c0cb80c30892)) (q (w 0x2840da8081009a 0x11c435855901ba 0x39544c181011046 0x159c02584910d56) (w 0x26543c8899706f6 0x136019800312be 0x122c079865b1c89 0x11c1a881610396)))) (q (q (q (w 0xdec2b3833700a2 0x146355810f021a 0xc84169810f0059 0x200c09786c10d56) (w 0x13419c8de5164a 0x12c09c82b106f6 0x257c4cb85670066 0xf447f402d8006)) (q (w 0x25b4001895f005a 0xfb46fa8222805b 0x27dc26b83e70b36 0x1a6c052864b0c56) (w 0x21941a281688067 0x424881530caa 0x12e151803d805a 0x258c4378bfd1205))) (q (q (w 0xc025884d1332 0xb4c3b682d68097 0x9f460e810b1052 0x279c5b18d01194a) (w 0x1c84311861b0d82 0x159c60c87ab0f3e 0xa8c00484910b06 0x624021806507de)) (q (w 0x73c1928a5f030e 0xa7410f821b0032 0x7b401d80350766 0x3e74161868303aa) (w 0x189c314862d0b3a 0xcc3258527099e 0xc17c85090972 0xb40e0804b0d36))))) (q (q (q (q (w 0x35c09b81ac8067 0x2cc10284d7095e 0x16c01a83b306a6 0x2142021c41d06c6) (w 0x1a6c00180431aa2 0x42c47c4043805a 0x127c2708001004a 0x16043cf89b909ae)) (q (w 0x10c088803b0ace 0xc17c83970972 0x2a201dc02d0922 0x59409b82190336) (w 0xfac3308011001e 0x23e2008c8510036 0x1bb400080251ab2 0x159c2c080438f56))) (q (q (w 0x213202dc397009b 0x16c02ec90311fa 0x4008844b064e 0xb434d800305f2) (w 0xfac1b181a48023 0xec0088111007e 0xb4052869b00ae 0xb400088650922)) (q (w 0xc02682f88023 0x37bc193805d005a 0xb400182f909ae 0xd429181ac8077) (w 0x47400b805500a6 0xfac68b808306c6 0x2194008803b0072 0x1a6c1cb80010922)))) (q (q (q (w 0x10c2c14011805a 0x14240198010802f 0x124443280170a4e 0x12c17c80010546) (w 0xb40e083970006 0x5e560802c8023 0x5c019c03d130d 0x44151802d0002)) (q (w 0x3a467440118382 0x1244026884d00e2 0xe5c17c82a310ca 0xb4000881f0382) (w 0x46008855f0006 0xe601680010065 0x704008801712ce 0x6e4008c02d0002))) (q (q (w 0xee07480e2802f 0xec42280511065 0x21944c380091222 0x400182f90546) (w 0x5e00b803b805a 0x345bd8895004d 0x24b44bf808b0a7a 0x40419b86410002)) (q (w 0x159c0338109020a 0x4488800d9086 0x21940dc8027930e 0xbe400b80110002) (w 0xb403c802d0006 0x2194248804c8023 0xe5c000800305f2 0x261c008802d1856)))))) (q (q (q (q (q (w 0x32008c02d0002 0x9c01d400d8002 0xbe400088650022 0xb403c802d0006) (w 0x4401c82a28023 0x428289488023 0xdcc0a880bc802f 0x1d2c4f3878b0512)) (q (w 0x1eac3cf881f023e 0x11c2c081b511f2 0xcdc2b3849105be 0x443280af1222) (w 0xc341518007002e 0x1e01680110006 0xe400381490059 0xe3405340078546))) (q (q (w 0x23e400689110d36 0x16043d586ed1ab2 0x159c0008491051a 0x1c016800305f2) (w 0x261c016800110ca 0xb2003c02d0002 0x1c151400d80f2 0xa8c01680010066)) (q (w 0x11c6e188f8800f 0xb4000849105be 0x2444001830d0ace 0x52401680af0002) (w 0xe4016800110ca 0x2562003c0070546 0x4601680010006 0x1c00080491309)))) (q (q (q (w 0x308c3584017805a 0x1bb44dc822d133e 0x16043d5879f0e96 0x261c24885671366) (w 0x9e000897f125a 0x141436a82c51b51 0x259c4c280271086 0xb417c80070002)) (q (w 0x53a00bc0170006 0xce28281af022e 0xbe40ed838512a1 0x5c001802d0073) (w 0xf9c01b8040802f 0x1d404b403783da 0xa4c2fd847108f6 0x14ec03082ef03fe))) (q (q (w 0xc9c05083cd1a9a 0x6cc11e82d100e6 0x1b6c0348373103e 0x25fc49682b10216) (w 0x46201dc4910ace 0xf67528a5f0316 0x3d5466a852b0629 0x9144698bfb1346)) (q (w 0x1e7c4e289b913ce 0x2ea410a8aff0f42 0x12442b3865500e2 0x1f403b8220807f) (w 0x18044e54041847a 0x279c01b8a310a4e 0x2ea401f879f002a 0xf40118041103e))))) (q (q (q (q (w 0x159c01d88f91d4a 0x24b44bf89671222 0x199c003802d0002 0x52400b86550022) (w 0x9c0164023805a 0x3600680230022 0xb400080331085 0x23e2006c007001a)) (q (w 0x259c4a481791b92 0x4e4284802d0002 0x94008800d0006 0x1a7c2ed4011805a) (w 0x25244c38397025e 0x1c0b3802d0002 0x5c008800d0cce 0xe001830d0546))) (q (q (w 0xf92002c0051075 0x2c32003c2e70012 0x301a006c06f0062 0xa7404840118ae6) (w 0x8e0ad8a5e802f 0x3184671877b0e39 0x14ec69d402796ca 0x9d413d804e805b)) (q (w 0x8c425585010812 0x46c6c880db0006 0x18fc0fd40318006 0x9e2019c0031a5e) (w 0x65c4e940378006 0xdec48289830bde 0x31c4cb84910ace 0xdc47f896d0006)))) (q (q (q (w 0x10240f4815f02fa 0x245a01bc30d0006 0x46c0188037004a 0x960018139005e) (w 0x344107867b1b01 0x2dc01140318006 0x2652011c4ab07ce 0xc7c4c14037863e)) (q (w 0x3ac01880228077 0x3ec01d85890162 0xc7c01b84090956 0x1e3458a40238006) (w 0x159c4c1801d11fe 0x94424896d0006 0x764cb802312be 0x72018c40902f9))) (q (q (w 0x940e6403782a6 0xa1c0094025803a 0x63c13980c1018e 0x4e00184090c82) (w 0x1e7c3768c6b0a95 0x42c24885810f56 0x4c4b3856711f2 0xbe401280010542)) (q (w 0xc01b801d0046 0x4e00e8001130e 0xc1af82650845 0x8e00182e2803b) (w 0x7d42cf83e11bfd 0xc009866705c2 0x4e001840902fa 0x9652f807f051d))))))) (q (q (q (q (q (q (w 0x81406382ed0031 0x10141f6813b03d6 0x65c06340378006 0x9403f83f50276) (w 0xc163803714be 0xe5c3508409057e 0x3144c140258006 0x212400180250cce)) (q (w 0x21240178916804b 0x802012c003004a 0x18a01bc0030352 0x318c458403b8006) (w 0x14dc01b8994807b 0x4c4a786a10a4e 0xfe00182f2806f 0xdec5b8823318e1))) (q (q (w 0x76c4af89970d42 0x6a448b8013129e 0x18cc31c8003132a 0x1eac39a814d0c5a) (w 0x23fc0d480371716 0x265401281390a1a 0xde00184090026 0x1eac358874b1939)) (q (w 0x249c5c5806b0206 0x3dcc29c800b0126 0x2448b803710d6 0x4c4a780250272) (w 0x2e24888ff1312 0xc01bc2ab1305 0xdc48b400b8016 0x4c4a789890136)))) (q (q (q (w 0x9447f800b0006 0x28ac247803c8017 0x963a28749180a 0x5f201bc0130591) (w 0x7d42cf403d8006 0x1024325803d0cfe 0x76c186863f057e 0x10600580370006)) (q (w 0x160c3d081f5007d 0x14dc204803f8922 0xde01b80410006 0x92018c0030061) (w 0x1d044f382af1692 0x261c193837b073a 0xa404d81db0062 0x2400080131292))) (q (q (w 0x36da014c0370016 0xf242d28b8b079e 0xdc0d4867f10ae 0x192c018802911e2) (w 0x2c009840904f6 0xef401f40378006 0x23c420480371202 0x4e00180290026)) (q (w 0x2614432865502d1 0x244400e80210922 0x102401883270292 0xc00580130002) (w 0x4e001816a8017 0x63a00ec00305d5 0xc0c840298006 0xde001835e8063))))) (q (q (q (q (w 0x71201fc0030351 0xc0f140418006 0x11e00181e88087 0x7da024c003018d) (w 0xc0fc404b8006 0x13e00181fc809b 0x33a028c0030699 0xc11a40538006)) (q (w 0x15e001825080ab 0x98202dc00304b1 0xc134405d8006 0x18e001828080c3) (w 0xa12032c0030515 0xc15d40678006 0x1ae00182be80d3 0x82037c003054d))) (q (q (w 0xc01740218006 0x1c600183e8805f 0x162039c0030339 0xc20140598006) (w 0x1e6001824080eb 0x70a03ec00307e9 0xc0ef407f8006 0x20e001817a8103)) (q (w 0x72001c00301f1 0x2c151408b8042 0xd742c1400b80f2 0x1e637187770f3e) (w 0x14040908d9719ad 0x212400584ab17aa 0xf1417a8716811b 0x39c05c88e2811f)))) (q (q (q (w 0x316c515800716ca 0x4cc3238042800f 0x6fc18280268087 0x30140034091993a) (w 0x1d043a28749137a 0x1e8c08382b6800f 0xa6414b80270122 0xdec0038b4b193a)) (q (w 0xb419f808e800f 0x254172832d067a 0x265432a85cf172a 0xe1c003886b00ba) (w 0xdec0468a030922 0x1a8447f898912f2 0x257c4a7800b0012 0x257c021891712da))) (q (q (w 0x44c36c8700804f 0x188c25282550102 0x130c2658ae31aee 0x1e8439a83d51436) (w 0x1d41c4402d8f56 0x2c01f806300e6 0x14e4016858280bb 0x1a84035805d10d6)) (q (w 0x9c04384910b76 0x25b447f837b12f2 0x281c044402d8016 0x2ad412b405d8b02) (w 0x1afa020c03f0082 0x104662820702da 0xe6c0d8805d0abe 0xa6414b882300a2)))))) (q (q (q (q (q (w 0xe841ce8f4b052a 0x26541c380250096 0x143404384910d42 0x262400484b902ce) (w 0x23fc09c837b12f2 0xd6a020c00b12da 0x1461bd8c6707ba 0x286c6028a2b017d)) (q (w 0x18e3a187450e92 0x31d453183db06d1 0xcac19d80630742 0x1e44de89e700a2) (w 0x3dcc29c8c670ad2 0x4e462b804110d6 0x25e44b6837b005a 0x2401388ff1312))) (q (q (w 0x34a013c9170016 0x12c1808a5f0026 0x1a2009c0290266 0x257c0138133025a) (w 0x6cc01a83b0804f 0x6414e802d8042 0x8403a801d0062 0x1f452f40198046)) (q (w 0x1c2025c0610083 0x2fbc46340318062 0x1a74022886b0a7e 0x25b44ca865512f2) (w 0x9aa022c0270016 0x6c016809900ea 0xec5a18207002e 0x104033802f0a1a)))) (q (q (q (w 0x9c4af803700ca 0x15c008401b808a 0x260a008c4ab01b6 0x4602580110176) (w 0x442af815b1305 0xdc255804b1406 0x46005802f1092 0x1244016c3d51739)) (q (w 0x25b44bc8011129e 0x114017884912be 0x2c00d886b004e 0x18fc04180128023) (w 0x2e34193801c8027 0x17a00dc0290caa 0xb22013c00b12ea 0x7344888027010e))) (q (q (w 0x34bc47c8001130a 0xbe400080130c92 0x254461c8212804f 0x4015800b00d6) (w 0x9c324800b078e 0x259c008869f05f2 0x732013c0110002 0x1c43240338066)) (q (w 0x19c000803312fe 0xbe4004800111f2 0x402189110022 0x1e008802705f2) (w 0xce31f850300b1 0xee005800112e5 0x11bc3e383671dc1 0x27c02a844908da))))) (q (q (q (q (w 0x207c14a80770362 0x947108b4b0262 0x25241bd8491070e 0x44bf88f91086) (w 0x10401980130012 0x9c17c803f00ca 0x448880070022 0x40e340138022)) (q (w 0x2522012c01105f2 0x942488865005a 0x44003803b0002 0x4400089670026) (w 0x31dc07e8208800f 0x9600581828027 0x6644b9801f1309 0x10400780250592))) (q (q (w 0x1c000802100c2 0x2192007c00b0022 0x157c4b98985028e 0x3c00880010026) (w 0xbc0e640138016 0x30e45ce886c803f 0x7c015800b12a2 0x3c00983c70922)) (q (w 0x2c00880070002 0x3e008800112ce 0xecc01a80750079 0x1a6c01b8031002e) (w 0xbe40038011001e 0x2c4bc40078022 0x62c024804a801f 0x34c70040118406)))) (q (q (q (w 0x34c17f40139306 0x194200bc01100fe 0x1414042805b0c56 0x6c47c401f8016) (w 0x1429b80010ace 0x6e0178848800b 0x4f418583470f1d 0x35344e68c551a02)) (q (w 0x19542b3853f01be 0x8c410808a8043 0xf4c07a40238016 0x186463f86170b26) (w 0x279c3e78a43153e 0x1e843cf87a5135e 0xe1c2c0805d0be6 0x262424885bb02aa))) (q (q (w 0xb9c0048567001e 0x96003891706f6 0x42c05a806d1d09 0x9e1bd80070ace) (w 0x2654008807f0025 0x4e01288ff0052 0x208c26b81bb07d5 0x2ea403e86390a4e)) (q (w 0x28ac19381d31b7a 0x20040b1886b138a 0x29141bd873f0ff6 0x212400785cf122e) (w 0x9600586550ace 0x1c01289d1122d 0x1de44c140258026 0x80c00e832702c6)))))))) (q (q (q (q (w 0x1cfc014886b00a6 0x3c2e7891711fe 0x19540038567004a 0x381c4a740258026) (w 0x94015c00f0b9e 0x4e00385670026 0x4c000801f1085 0x7c0138910803f)) (q (w 0x5a00fc0130002 0x455888f90052 0x5e009801f02a6 0x960008a6711f1) (w 0x7542c0832700f5 0x11c2488015003a 0x159c01d88f90052 0x5c00f800b0002))) (q (q (w 0x4a00ac013000e 0x5400384db0072 0x1c1ca82c8802f 0x10d4002401d802a) (w 0x1c26d801d004a 0x199c34f80150026 0xf6450c4005802e 0x2bf45aa84e1001a)) (q (w 0x1e7c3d189af1372 0x124450185810f42 0x2c4c485670216 0x23fc0088118801b) (w 0x265401b804b001a 0xbc0038849001e 0x134211400d800a 0x44c280370d36)))) (q (q (q (w 0x2e002800d0016 0x3c4c4802110d5 0xbc26d850b0046 0x14005801b0216) (w 0x261738009000e 0x23fc0378d3310d5 0x159c004800f0b9e 0x2c32a8005000e)) (q (w 0x34cc00c88648013 0x19542b3803b0b9e 0x1c00580090002 0x159c0154009800a) (w 0x2e00380090016 0x13a006c3951291 0x3455888f90006 0x14004800b0002))) (w 0x1b882a3000e 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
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
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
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
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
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
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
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
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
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
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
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
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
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
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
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
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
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
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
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
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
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
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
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
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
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
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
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
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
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
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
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
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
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
  intro h16 h20 h28 h36 h44 h51 h56 h58 h59 h64 h74 h79 h92 h100 h112 h116 h120 h122 h127 h188
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2711032 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3885,(R u1 Z3 1),(R u1 Z3 1)⟩,(R (R Z959 u20 20) u51 51),(R Z1814 u100 100),(R u56 Z2860 56)⟩,⟨⟨Z184,Z3989,Z184,Z184⟩,(R u85 Z1156 85),Z2011,Z3200⟩,⟨⟨Z512,Z4063,Z512,Z512⟩,(R Z1390 u92 92),Z2253,Z3488⟩,⟨⟨Z721,(R Z4149 u51 51),Z721,Z721⟩,Z1571,(R (R (R Z2460 u16 16) u44 44) u64 64),Z3715⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3913,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R Z1036 u92 92),(R u101 Z1891 101),(R u57 Z2927 57)⟩,⟨⟨(R u79 Z334 79),Z4007,(R u79 Z334 79),(R u79 Z334 79)⟩,Z1216,(R u57 Z2067 57),(R (R (R Z3315 u112 112) u120 120) u127 127)⟩,⟨⟨(R u79 Z545 79),Z4083,(R u79 Z545 79),(R u79 Z545 79)⟩,(R u85 Z1490 85),(R u101 Z2320 101),Z3564⟩,⟨(R u79 Z769 79),(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R Z2591 u116 116) u122 122),Z3759⟩⟩,⟨⟨⟨(R Z87 u74 74),Z3932,(R Z87 u74 74),(R Z87 u74 74)⟩,(R u85 Z1066 85),(R u37 Z1913 37),(R u121 Z3029 121)⟩,⟨⟨Z403,(R Z4026 u20 20),Z403,Z403⟩,(R u121 Z1274 121),Z2135,Z3339⟩,⟨⟨(R (R Z589 u28 28) u44 44),(R Z4102 u127 127),(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,Z1517,Z2346,Z3614⟩,⟨(R Z829 u112 112),(R u37 (R u1 Z1672 1) 37),(R u37 (R u21 Z2719 21) 37),Z3816⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z3952 u112 112),(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1108 85),(R u37 Z1969 37),(R u121 Z3138 121)⟩,⟨⟨Z465,Z4044,Z465,Z465⟩,(R (R (R Z1338 u74 74) u92 92) u122 122),(R (R Z2193 u44 44) u59 59),Z3430⟩,⟨⟨Z651,Z4131,Z651,Z651⟩,Z1540,Z2383,Z3656⟩,⟨(R Z906 u20 20),Z1755,Z2796,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3898,(R u1 Z11 1),(R u1 Z11 1)⟩,Z970,(R u36 Z1834 36),(R u56 Z2866 56)⟩,⟨⟨Z258,Z3995,Z258,Z258⟩,(R u85 Z1167 85),Z2020,(R Z3207 u122 122)⟩,⟨⟨Z521,Z4068,Z521,Z521⟩,Z1447,(R (R Z2271 u100 100) u112 112),Z3501⟩,⟨⟨(R u79 Z752 79),(R Z4156 u60 60),(R u79 Z752 79),(R u79 Z752 79)⟩,(R u79 Z1582 79),(R u121 Z2516 121),Z3721⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3918,(R u1 Z38 1),(R u1 Z38 1)⟩,(R (R Z1040 u92 92) u116 116),(R u101 Z1896 101),(R u121 Z2936 121)⟩,⟨⟨(R u79 Z346 79),Z4013,(R u79 Z346 79),(R u79 Z346 79)⟩,Z1225,(R u57 Z2080 57),Z3320⟩,⟨⟨(R u79 Z550 79),Z4087,(R u79 Z550 79),(R u79 Z550 79)⟩,Z1501,Z2330,Z3570⟩,⟨(R u79 Z774 79),Z1646,Z2633,Z3763⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z3937 u60 60),(R u1 Z92 1),(R u1 Z92 1)⟩,Z1076,(R u101 Z1935 101),(R (R Z3099 u116 116) u122 122)⟩,⟨⟨(R u1 Z408 1),(R (R Z4031 u20 20) u60 60),(R u1 Z408 1),(R u1 Z408 1)⟩,Z1288,(R Z2142 u58 58),Z3359⟩,⟨⟨Z600,(R Z4117 u51 51),Z600,Z600⟩,Z1521,Z2351,Z3618⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 (R u65 Z1698 65) 101),(R u101 (R u85 Z2745 85) 101),Z3826⟩⟩,⟨⟨⟨(R u36 Z148 36),Z3956,(R u36 Z148 36),(R u36 Z148 36)⟩,(R u85 Z1112 85),(R u37 Z1974 37),Z3167⟩,⟨⟨Z471,(R Z4049 u127 127),Z471,Z471⟩,Z1353,Z2200,Z3436⟩,⟨⟨Z677,(R Z4135 u112 112),Z677,Z677⟩,Z1544,Z2390,Z3663⟩,⟨Z923,(R Z1760 u100 100),(R Z2800 u120 120),Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3902,(R u65 Z21 65),(R u65 Z21 65)⟩,Z981,(R (R u36 Z1842 36) u44 44),(R (R u56 Z2881 56) u64 64)⟩,⟨⟨Z288,(R Z3999 u112 112),Z288,Z288⟩,(R u85 Z1171 85),(R u56 (R u36 Z2028 36) 56),(R (R Z3232 u59 59) u64 64)⟩,⟨⟨(R Z533 u15 15),(R Z4072 u51 51),(R Z533 u15 15),(R Z533 u15 15)⟩,(R u21 Z1467 21),(R u37 Z2285 37),Z3519⟩,⟨⟨(R u79 Z761 79),(R Z4160 u127 127),(R u79 Z761 79),(R u79 Z761 79)⟩,(R u79 Z1591 79),Z2560,Z3737⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3923,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u21 Z1046 21),Z1905,(R u121 Z2940 121)⟩,⟨⟨Z382,(R Z4017 u20 20),Z382,Z382⟩,(R u57 Z1239 57),(R u121 Z2102 121),Z3325⟩,⟨⟨(R u79 Z556 79),Z4091,(R u79 Z556 79),(R u79 Z556 79)⟩,Z1507,Z2336,Z3577⟩,⟨(R u79 Z805 79),(R Z1653 u92 92),(R Z2642 u116 116),Z3774⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3942,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u21 Z1081 21),(R u101 Z1939 101),(R (R (R Z3104 u92 92) u116 116) u122 122)⟩,⟨⟨(R u65 Z446 65),Z4035,(R u65 Z446 65),(R u65 Z446 65)⟩,(R Z1309 u28 28),(R Z2164 u122 122),Z3395⟩,⟨⟨(R (R Z615 u74 74) u92 92),Z4122,(R (R Z615 u74 74) u92 92),(R (R Z615 u74 74) u92 92)⟩,Z1529,Z2362,Z3642⟩,⟨(R u85 (R u65 Z873 65) 85),(R u36 Z1723 36),(R u56 Z2765 56),Z3830⟩⟩,⟨⟨⟨(R u36 Z159 36),(R Z3981 u20 20),(R u36 Z159 36),(R u36 Z159 36)⟩,(R u21 Z1131 21),(R u101 Z1987 101),(R (R Z3181 u58 58) u64 64)⟩,⟨⟨Z475,Z4054,Z475,Z475⟩,(R (R Z1366 u28 28) u59 59),Z2214,Z3445⟩,⟨⟨(R Z694 u16 16),(R (R Z4140 u112 112) u127 127),(R Z694 u16 16),(R Z694 u16 16)⟩,Z1550,(R u79 Z2421 79),Z3670⟩,⟨Z927,(R u36 Z1770 36),(R u56 Z2814 56),Z3877⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3908,(R u65 Z26 65),(R u65 Z26 65)⟩,Z988,(R u37 Z1879 37),(R u57 Z2923 57)⟩,⟨⟨Z293,(R Z4003 u51 51),Z293,Z293⟩,(R u56 Z1197 56),(R (R (R Z2058 u100 100) u112 112) u120 120),(R Z3237 u59 59)⟩,⟨⟨Z541,Z4077,Z541,Z541⟩,(R u85 Z1482 85),(R u101 Z2304 101),Z3525⟩,⟨⟨(R u79 Z765 79),(R Z4167 u127 127),(R u79 Z765 79),(R u79 Z765 79)⟩,(R (R Z1627 u16 16) u28 28),(R Z2567 u58 58),Z3749⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3927,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u21 (R Z1059 u5 5) 21),(R u37 Z1909 37),(R u121 Z2944 121)⟩,⟨⟨Z392,(R Z4021 u20 20),Z392,Z392⟩,(R u57 Z1251 57),Z2117,Z3331⟩,⟨⟨Z565,(R Z4098 u60 60),Z565,Z565⟩,Z1513,Z2342,Z3602⟩,⟨(R u79 Z811 79),(R Z1657 u92 92),Z2646,Z3780⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3946,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1103 85),Z1958,(R u57 Z3112 57)⟩,⟨⟨(R Z455 u74 74),Z4040,(R Z455 u74 74),(R Z455 u74 74)⟩,(R Z1313 u58 58),(R (R Z2169 u74 74) u122 122),Z3422⟩,⟨⟨(R (R Z644 u5 5) u15 15),(R Z4126 u51 51),(R (R Z644 u5 5) u15 15),(R (R Z644 u5 5) u15 15)⟩,Z1536,Z2374,Z3651⟩,⟨Z901,(R u36 Z1728 36),(R u56 Z2769 56),Z3835⟩⟩,⟨⟨⟨Z175,Z3985,Z175,Z175⟩,(R u21 Z1142 21),(R u101 Z1997 101),Z3188⟩,⟨⟨Z479,(R Z4058 u51 51),Z479,Z479⟩,Z1381,Z2220,Z3452⟩,⟨⟨Z717,(R Z4145 u60 60),Z717,Z717⟩,Z1558,(R (R Z2456 u44 44) u64 64),Z3708⟩,⟨Z931,Z1809,Z2851,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3886,(R u1 Z5 1),(R u1 Z5 1)⟩,Z967,(R u36 Z1821 36),(R u56 Z2862 56)⟩,⟨⟨(R Z189 u100 100),Z3990,(R Z189 u100 100),(R Z189 u100 100)⟩,(R u85 Z1157 85),(R u36 Z2016 36),Z3204⟩,⟨⟨Z515,(R Z4064 u127 127),Z515,Z515⟩,(R Z1391 u92 92),Z2259,Z3491⟩,⟨⟨(R Z722 u74 74),(R (R Z4151 u51 51) u60 60),(R Z722 u74 74),(R Z722 u74 74)⟩,(R Z1574 u15 15),(R (R (R Z2461 u16 16) u44 44) u64 64),Z3716⟩⟩,⟨⟨⟨Z35,(R Z3915 u60 60),Z35,Z35⟩,(R (R Z1037 u92 92) u116 116),(R u101 Z1892 101),(R u57 Z2928 57)⟩,⟨⟨(R u79 Z335 79),Z4008,(R u79 Z335 79),(R u79 Z335 79)⟩,Z1219,(R u57 Z2070 57),Z3317⟩,⟨⟨Z546,Z4084,Z546,Z546⟩,(R u85 Z1493 85),(R u101 Z2322 101),Z3566⟩,⟨(R u79 Z771 79),(R (R (R Z1632 u16 16) u28 28) u64 64),(R Z2592 u122 122),Z3760⟩⟩,⟨⟨⟨Z88,(R Z3933 u51 51),Z88,Z88⟩,(R u85 Z1068 85),(R u101 Z1932 101),(R u121 Z3039 121)⟩,⟨⟨Z404,(R (R Z4027 u20 20) u51 51),Z404,Z404⟩,(R u121 Z1277 121),(R (R Z2138 u44 44) u58 58),Z3341⟩,⟨⟨(R (R (R Z590 u16 16) u28 28) u44 44),Z4114,(R (R (R Z590 u16 16) u28 28) u44 44),(R (R (R Z590 u16 16) u28 28) u44 44)⟩,Z1518,Z2347,Z3615⟩,⟨Z830,(R u37 (R u1 Z1677 1) 37),(R u37 (R u21 Z2720 21) 37),Z3817⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3953,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1109 85),(R u37 Z1970 37),(R u121 Z3150 121)⟩,⟨⟨Z466,Z4045,Z466,Z466⟩,(R (R Z1339 u74 74) u122 122),(R (R Z2194 u44 44) u59 59),Z3432⟩,⟨⟨(R u79 Z656 79),(R Z4132 u127 127),(R u79 Z656 79),(R u79 Z656 79)⟩,Z1541,Z2385,Z3658⟩,⟨Z920,Z1756,Z2797,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3899,(R u1 Z15 1),(R u1 Z15 1)⟩,Z971,(R u36 Z1837 36),(R u56 Z2869 56)⟩,⟨⟨(R Z270 u5 5),Z3996,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u85 Z1168 85),(R u36 Z2022 36),(R Z3209 u122 122)⟩,⟨⟨Z522,Z4069,Z522,Z522⟩,(R u21 Z1449 21),(R (R Z2274 u100 100) u112 112),Z3505⟩,⟨⟨(R u79 Z753 79),(R Z4157 u60 60),(R u79 Z753 79),(R u79 Z753 79)⟩,Z1584,Z2537,Z3722⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3920,(R u1 Z39 1),(R u1 Z39 1)⟩,(R (R Z1041 u92 92) u116 116),(R u101 Z1898 101),(R u121 Z2937 121)⟩,⟨⟨(R Z349 u69 69),Z4014,(R Z349 u69 69),(R Z349 u69 69)⟩,(R Z1230 u120 120),(R u121 Z2093 121),Z3321⟩,⟨⟨(R u79 Z551 79),Z4088,(R u79 Z551 79),(R u79 Z551 79)⟩,Z1503,Z2332,Z3572⟩,⟨(R u79 Z775 79),Z1647,Z2636,Z3764⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3938,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u21 Z1077 21),(R u101 Z1936 101),(R (R (R Z3100 u92 92) u116 116) u122 122)⟩,⟨⟨(R u1 Z417 1),(R Z4032 u20 20),(R u1 Z417 1),(R u1 Z417 1)⟩,Z1293,(R (R Z2143 u44 44) u58 58),Z3372⟩,⟨⟨(R (R Z612 u74 74) u92 92),Z4118,(R (R Z612 u74 74) u92 92),(R (R Z612 u74 74) u92 92)⟩,Z1524,Z2353,Z3619⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 (R u65 Z1703 65) 101),(R u101 (R u85 Z2746 85) 101),Z3827⟩⟩,⟨⟨⟨(R u36 Z150 36),(R Z3958 u60 60),(R u36 Z150 36),(R u36 Z150 36)⟩,Z1128,Z1983,Z3178⟩,⟨⟨Z472,Z4050,Z472,Z472⟩,(R (R Z1363 u28 28) u59 59),Z2201,Z3437⟩,⟨⟨Z690,(R Z4136 u112 112),Z690,Z690⟩,Z1545,Z2394,Z3665⟩,⟨Z924,(R Z1761 u100 100),(R Z2802 u120 120),Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3903,(R u65 Z22 65),(R u65 Z22 65)⟩,Z982,(R (R u36 Z1843 36) u44 44),(R (R u56 Z2883 56) u64 64)⟩,⟨⟨Z289,(R Z4000 u112 112),Z289,Z289⟩,Z1180,(R u36 Z2029 36),(R (R Z3233 u59 59) u64 64)⟩,⟨⟨(R Z534 u15 15),Z4073,(R Z534 u15 15),(R Z534 u15 15)⟩,(R u85 Z1475 85),(R u37 Z2291 37),Z3521⟩,⟨⟨(R u79 Z762 79),(R Z4161 u127 127),(R u79 Z762 79),(R u79 Z762 79)⟩,(R u79 Z1596 79),(R Z2562 u58 58),Z3739⟩⟩,⟨⟨⟨Z61,Z3924,Z61,Z61⟩,(R u21 Z1049 21),(R u37 Z1906 37),(R u121 Z2941 121)⟩,⟨⟨Z384,(R Z4018 u20 20),Z384,Z384⟩,(R u57 Z1242 57),(R u121 Z2106 121),Z3327⟩,⟨⟨(R u79 Z557 79),Z4092,(R u79 Z557 79),(R u79 Z557 79)⟩,Z1510,Z2339,Z3578⟩,⟨(R u79 Z806 79),(R Z1654 u92 92),(R Z2643 u116 116),Z3775⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z3943 u20 20),(R u65 Z115 65),(R u65 Z115 65)⟩,(R u21 Z1082 21),(R u101 Z1940 101),Z3105⟩,⟨⟨(R u65 Z447 65),Z4036,(R u65 Z447 65),(R u65 Z447 65)⟩,(R (R Z1310 u28 28) u58 58),(R (R Z2166 u74 74) u122 122),Z3412⟩,⟨⟨(R Z616 u92 92),(R Z4123 u127 127),(R Z616 u92 92),(R Z616 u92 92)⟩,Z1530,Z2365,Z3644⟩,⟨(R u85 (R u65 Z875 65) 85),(R u36 Z1724 36),(R u56 Z2766 56),Z3831⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z3982 u20 20),(R Z162 u20 20),(R Z162 u20 20)⟩,(R u21 Z1133 21),(R u101 Z1988 101),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z476,Z4055,Z476,Z476⟩,(R Z1367 u59 59),Z2217,Z3446⟩,⟨⟨(R Z697 u16 16),(R Z4141 u51 51),(R Z697 u16 16),(R Z697 u16 16)⟩,Z1553,(R u79 Z2426 79),Z3680⟩,⟨Z928,(R u36 Z1774 36),(R u56 Z2815 56),Z3878⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z3909 u112 112),(R u65 Z27 65),(R u65 Z27 65)⟩,Z1016,(R u37 (R Z1888 u5 5) 37),(R u57 Z2924 57)⟩,⟨⟨(R Z296 u69 69),(R Z4004 u51 51),(R Z296 u69 69),(R Z296 u69 69)⟩,(R u56 Z1202 56),(R (R (R Z2062 u100 100) u112 112) u120 120),Z3303⟩,⟨⟨Z542,(R Z4078 u127 127),Z542,Z542⟩,(R u85 Z1484 85),(R u101 Z2313 101),Z3540⟩,⟨(R u79 Z766 79),(R (R Z1628 u28 28) u64 64),Z2586,Z3752⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3929,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1060 85),(R u37 Z1910 37),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨Z400,(R Z4023 u20 20),Z400,Z400⟩,(R u121 Z1265 121),Z2122,Z3333⟩,⟨⟨Z567,Z4099,Z567,Z567⟩,Z1514,Z2343,Z3608⟩,⟨Z814,(R Z1658 u92 92),(R u56 (R u36 Z2659 36) 56),Z3782⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3948,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1104 85),(R u37 Z1959 37),(R u57 Z3117 57)⟩,⟨⟨Z460,(R Z4041 u112 112),Z460,Z460⟩,(R (R Z1314 u28 28) u58 58),Z2170,Z3424⟩,⟨⟨(R u79 Z645 79),Z4127,(R u79 Z645 79),(R u79 Z645 79)⟩,Z1537,Z2375,Z3652⟩,⟨Z902,Z1729,Z2770,Z3837⟩⟩,⟨⟨⟨Z178,Z3986,Z178,Z178⟩,(R u21 Z1143 21),(R u101 Z1998 101),Z3193⟩,⟨⟨Z480,Z4059,Z480,Z480⟩,Z1384,Z2221,Z3454⟩,⟨⟨(R Z718 u74 74),Z4146,(R Z718 u74 74),(R Z718 u74 74)⟩,Z1560,(R (R Z2457 u16 16) u44 44),Z3710⟩,⟨Z932,Z1810,(R (R Z2853 u120 120) u127 127),Z3882⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3895,(R u1 Z9 1),(R u1 Z9 1)⟩,Z968,(R u36 Z1822 36),(R u56 Z2863 56)⟩,⟨⟨(R Z191 u100 100),Z3991,(R Z191 u100 100),(R Z191 u100 100)⟩,(R u85 Z1159 85),(R u56 (R u36 Z2017 36) 56),(R Z3205 u122 122)⟩,⟨⟨Z516,Z4065,Z516,Z516⟩,(R Z1392 u92 92),Z2265,Z3495⟩,⟨⟨(R Z723 u74 74),(R Z4152 u51 51),(R Z723 u74 74),(R Z723 u74 74)⟩,(R Z1577 u15 15),Z2488,Z3718⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3916,(R u1 Z36 1),(R u1 Z36 1)⟩,(R Z1038 u116 116),(R u101 Z1894 101),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨(R u79 Z343 79),(R Z4011 u60 60),(R u79 Z343 79),(R u79 Z343 79)⟩,Z1220,(R u57 Z2074 57),Z3318⟩,⟨⟨Z547,(R Z4085 u112 112),Z547,Z547⟩,Z1496,Z2325,Z3568⟩,⟨(R u79 Z772 79),Z1636,(R (R Z2593 u116 116) u122 122),Z3761⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3934,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u85 Z1073 85),(R u101 Z1933 101),(R u121 Z3040 121)⟩,⟨⟨Z405,(R Z4028 u20 20),Z405,Z405⟩,(R u121 Z1280 121),(R (R Z2140 u44 44) u58 58),Z3351⟩,⟨⟨(R (R (R Z591 u16 16) u28 28) u44 44),(R Z4115 u112 112),(R (R (R Z591 u16 16) u28 28) u44 44),(R (R (R Z591 u16 16) u28 28) u44 44)⟩,Z1519,Z2348,Z3616⟩,⟨(R u21 (R u1 Z836 1) 21),(R u37 (R u1 Z1678 1) 37),(R u101 (R u85 Z2736 85) 101),Z3823⟩⟩,⟨⟨⟨Z139,(R Z3954 u51 51),Z139,Z139⟩,(R u85 Z1110 85),(R u37 Z1971 37),(R Z3155 u127 127)⟩,⟨⟨Z469,(R Z4047 u60 60),Z469,Z469⟩,(R (R (R Z1340 u74 74) u92 92) u122 122),(R (R Z2195 u44 44) u59 59),Z3433⟩,⟨⟨(R Z669 u69 69),(R Z4133 u112 112),(R Z669 u69 69),(R Z669 u69 69)⟩,Z1542,Z2387,Z3660⟩,⟨Z921,Z1757,Z2798,Z3866⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z3900 u20 20),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z972,(R (R u36 Z1839 36) u44 44),(R u56 Z2872 56)⟩,⟨⟨Z284,Z3997,Z284,Z284⟩,(R u85 Z1169 85),(R u56 (R u36 Z2023 36) 56),(R Z3210 u122 122)⟩,⟨⟨Z528,(R Z4070 u112 112),Z528,Z528⟩,(R u21 Z1452 21),(R (R Z2275 u100 100) u112 112),Z3506⟩,⟨⟨(R u79 Z756 79),Z4158,(R u79 Z756 79),(R u79 Z756 79)⟩,(R u79 Z1585 79),Z2541,Z3724⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3921,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u21 Z1044 21),(R u101 Z1901 101),(R u121 Z2938 121)⟩,⟨⟨Z366,(R Z4015 u127 127),Z366,Z366⟩,(R Z1232 u120 120),(R u121 Z2096 121),Z3322⟩,⟨⟨Z554,(R Z4089 u51 51),Z554,Z554⟩,Z1504,Z2333,Z3574⟩,⟨(R u79 Z776 79),Z1648,Z2639,Z3769⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z3939 u127 127),(R u1 Z102 1),(R u1 Z102 1)⟩,(R u21 Z1078 21),(R u101 Z1937 101),(R (R Z3101 u92 92) u122 122)⟩,⟨⟨(R u1 Z421 1),(R (R Z4033 u20 20) u127 127),(R u1 Z421 1),(R u1 Z421 1)⟩,Z1294,Z2145,Z3375⟩,⟨⟨(R Z613 u74 74),Z4119,(R Z613 u74 74),(R Z613 u74 74)⟩,Z1525,Z2354,Z3620⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 (R u65 Z1704 65) 101),Z2753,Z3828⟩⟩,⟨⟨⟨(R u36 Z154 36),Z3959,(R u36 Z154 36),(R u36 Z154 36)⟩,Z1129,(R u101 Z1985 101),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z473,Z4051,Z473,Z473⟩,(R (R Z1364 u28 28) u59 59),Z2205,Z3439⟩,⟨⟨(R Z692 u16 16),(R (R Z4138 u60 60) u112 112),(R Z692 u16 16),(R Z692 u16 16)⟩,Z1546,Z2399,Z3666⟩,⟨Z925,(R Z1762 u100 100),(R Z2803 u120 120),Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3905,(R u65 Z23 65),(R u65 Z23 65)⟩,Z983,(R (R u36 Z1844 36) u44 44),(R (R u56 Z2884 56) u64 64)⟩,⟨⟨Z290,Z4001,Z290,Z290⟩,Z1182,(R u56 (R u36 Z2030 36) 56),(R (R Z3234 u59 59) u64 64)⟩,⟨⟨(R Z538 u15 15),Z4074,(R Z538 u15 15),(R Z538 u15 15)⟩,(R u85 Z1478 85),(R u37 Z2296 37),Z3522⟩,⟨⟨(R u79 Z763 79),(R Z4165 u60 60),(R u79 Z763 79),(R u79 Z763 79)⟩,(R Z1601 u127 127),(R Z2563 u58 58),Z3742⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3925,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u21 Z1050 21),(R u37 Z1907 37),(R u121 Z2942 121)⟩,⟨⟨Z387,(R Z4019 u20 20),Z387,Z387⟩,(R u57 Z1245 57),(R u121 Z2109 121),Z3328⟩,⟨⟨Z558,Z4093,Z558,Z558⟩,Z1511,Z2340,Z3579⟩,⟨(R u79 Z808 79),(R Z1655 u92 92),(R Z2644 u116 116),Z3776⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3944,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u21 Z1083 21),(R u101 Z1941 101),(R u57 Z3106 57)⟩,⟨⟨(R u65 Z449 65),Z4037,(R u65 Z449 65),(R u65 Z449 65)⟩,(R (R Z1311 u28 28) u58 58),(R (R Z2167 u74 74) u122 122),Z3415⟩,⟨⟨(R (R Z617 u74 74) u92 92),(R Z4124 u112 112),(R (R Z617 u74 74) u92 92),(R (R Z617 u74 74) u92 92)⟩,Z1532,Z2372,Z3645⟩,⟨Z883,(R u36 Z1726 36),(R u56 Z2767 56),Z3832⟩⟩,⟨⟨⟨Z172,Z3983,Z172,Z172⟩,(R u21 Z1140 21),(R u101 Z1995 101),Z3186⟩,⟨⟨Z477,(R Z4056 u112 112),Z477,Z477⟩,Z1378,Z2218,Z3447⟩,⟨⟨Z705,Z4142,Z705,Z705⟩,Z1554,(R (R Z2429 u112 112) u127 127),Z3684⟩,⟨Z929,(R Z1791 u51 51),Z2826,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3910,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1018,(R u101 Z1889 101),(R u57 Z2925 57)⟩,⟨⟨(R Z298 u69 69),Z4005,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1213,(R (R (R Z2063 u100 100) u112 112) u120 120),(R (R (R Z3311 u112 112) u120 120) u127 127)⟩,⟨⟨(R u79 Z543 79),Z4081,(R u79 Z543 79),(R u79 Z543 79)⟩,(R u85 Z1487 85),(R u101 Z2316 101),Z3542⟩,⟨(R u79 Z767 79),(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R Z2588 u116 116) u122 122),Z3756⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3930,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1062 85),(R u37 Z1911 37),(R u121 Z3027 121)⟩,⟨⟨Z401,(R Z4024 u20 20),Z401,Z401⟩,(R u121 Z1268 121),Z2124,Z3335⟩,⟨⟨(R (R Z587 u16 16) u44 44),Z4100,(R (R Z587 u16 16) u44 44),(R (R Z587 u16 16) u44 44)⟩,Z1515,Z2344,Z3610⟩,⟨Z815,Z1659,(R u37 (R u21 Z2710 21) 37),Z3783⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3950,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1106 85),(R u37 Z1960 37),(R u57 Z3118 57)⟩,⟨⟨Z462,Z4042,Z462,Z462⟩,(R (R Z1336 u92 92) u122 122),Z2188,Z3425⟩,⟨⟨(R u79 Z647 79),Z4128,(R u79 Z647 79),(R u79 Z647 79)⟩,Z1538,(R Z2379 u112 112),Z3653⟩,⟨Z903,Z1732,Z2771,Z3840⟩⟩,⟨⟨⟨Z179,Z3987,Z179,Z179⟩,(R u21 Z1144 21),(R u101 Z2000 101),Z3198⟩,⟨⟨Z481,Z4060,Z481,Z481⟩,(R Z1388 u92 92),Z2222,Z3456⟩,⟨⟨(R Z719 u74 74),(R Z4147 u127 127),(R Z719 u74 74),(R Z719 u74 74)⟩,Z1562,(R (R (R Z2458 u16 16) u44 44) u64 64),Z3712⟩,⟨Z934,Z1811,(R (R Z2854 u120 120) u127 127),Z3883⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3896,(R u1 Z10 1),(R u1 Z10 1)⟩,Z969,(R u36 Z1831 36),(R u56 Z2865 56)⟩,⟨⟨Z247,Z3992,Z247,Z247⟩,(R u85 Z1166 85),(R u56 Z2019 56),(R Z3206 u122 122)⟩,⟨⟨Z520,Z4066,Z520,Z520⟩,Z1393,(R (R Z2270 u100 100) u112 112),Z3500⟩,⟨⟨(R u79 Z751 79),(R (R Z4153 u51 51) u127 127),(R u79 Z751 79),(R u79 Z751 79)⟩,Z1580,(R Z2511 u51 51),Z3719⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z3917 u127 127),(R u1 Z37 1),(R u1 Z37 1)⟩,(R (R Z1039 u92 92) u116 116),(R u101 Z1895 101),(R u121 Z2935 121)⟩,⟨⟨(R u79 Z344 79),(R Z4012 u60 60),(R u79 Z344 79),(R u79 Z344 79)⟩,Z1222,(R u57 Z2076 57),Z3319⟩,⟨⟨Z548,(R Z4086 u112 112),Z548,Z548⟩,Z1500,Z2329,Z3569⟩,⟨(R u79 Z773 79),Z1641,Z2632,Z3762⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3935,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u85 (R Z1075 u69 69) 85),(R u101 Z1934 101),(R u121 Z3041 121)⟩,⟨⟨Z406,(R Z4029 u20 20),Z406,Z406⟩,Z1282,(R (R Z2141 u44 44) u58 58),Z3352⟩,⟨⟨Z598,Z4116,Z598,Z598⟩,Z1520,Z2349,Z3617⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 (R u65 Z1692 65) 101),(R u101 (R u85 Z2742 85) 101),Z3825⟩⟩,⟨⟨⟨Z141,Z3955,Z141,Z141⟩,(R u85 Z1111 85),(R u37 Z1972 37),Z3158⟩,⟨⟨Z470,Z4048,Z470,Z470⟩,Z1341,Z2198,Z3434⟩,⟨⟨Z671,(R (R Z4134 u51 51) u112 112),Z671,Z671⟩,Z1543,Z2388,Z3661⟩,⟨Z922,Z1758,Z2799,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3901,(R u65 Z19 65),(R u65 Z19 65)⟩,Z980,(R (R u36 Z1840 36) u44 44),(R (R u56 Z2880 56) u64 64)⟩,⟨⟨Z287,Z3998,Z287,Z287⟩,(R u85 Z1170 85),(R u56 Z2025 56),Z3225⟩,⟨⟨Z532,Z4071,Z532,Z532⟩,(R u21 Z1461 21),(R u37 Z2278 37),Z3517⟩,⟨⟨(R u79 Z760 79),Z4159,(R u79 Z760 79),(R u79 Z760 79)⟩,(R u79 Z1587 79),Z2548,Z3733⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z3922 u20 20),(R u1 Z44 1),(R u1 Z44 1)⟩,(R u21 Z1045 21),(R u101 (R Z1904 u69 69) 101),(R u121 Z2939 121)⟩,⟨⟨(R Z379 u16 16),(R Z4016 u127 127),(R Z379 u16 16),(R Z379 u16 16)⟩,Z1235,(R u121 Z2100 121),Z3323⟩,⟨⟨(R u79 Z555 79),(R Z4090 u51 51),(R u79 Z555 79),(R u79 Z555 79)⟩,Z1506,Z2335,Z3575⟩,⟨(R u79 Z804 79),Z1652,(R Z2641 u116 116),Z3773⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3941,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u21 Z1080 21),(R u101 Z1938 101),(R (R (R Z3102 u92 92) u116 116) u122 122)⟩,⟨⟨(R u65 Z443 65),Z4034,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1305,Z2154,Z3378⟩,⟨⟨(R (R Z614 u74 74) u92 92),(R Z4121 u60 60),(R (R Z614 u74 74) u92 92),(R (R Z614 u74 74) u92 92)⟩,Z1527,Z2361,Z3635⟩,⟨(R u85 (R u65 Z868 65) 85),Z1712,(R u56 Z2764 56),Z3829⟩⟩,⟨⟨⟨(R u36 Z156 36),(R Z3960 u127 127),(R u36 Z156 36),(R u36 Z156 36)⟩,(R u21 Z1130 21),(R u101 Z1986 101),(R (R Z3180 u58 58) u64 64)⟩,⟨⟨Z474,Z4052,Z474,Z474⟩,(R (R Z1365 u28 28) u59 59),Z2211,Z3443⟩,⟨⟨(R Z693 u16 16),(R Z4139 u112 112),(R Z693 u16 16),(R Z693 u16 16)⟩,Z1548,(R Z2406 u15 15),Z3668⟩,⟨Z926,Z1765,Z2806,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3907,(R u65 Z25 65),(R u65 Z25 65)⟩,Z985,(R u37 Z1875 37),(R (R u56 Z2885 56) u64 64)⟩,⟨⟨Z292,Z4002,Z292,Z292⟩,(R u56 Z1191 56),(R u56 Z2031 56),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R u79 Z539 79),(R Z4076 u60 60),(R u79 Z539 79),(R u79 Z539 79)⟩,(R u85 Z1481 85),Z2299,Z3524⟩,⟨⟨(R u79 Z764 79),(R (R Z4166 u60 60) u127 127),(R u79 Z764 79),(R u79 Z764 79)⟩,Z1606,(R Z2565 u58 58),Z3746⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3926,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 Z1053 21),(R u37 Z1908 37),(R u121 Z2943 121)⟩,⟨⟨Z391,(R Z4020 u20 20),Z391,Z391⟩,(R u57 Z1248 57),Z2112,Z3330⟩,⟨⟨Z562,(R Z4097 u60 60),Z562,Z562⟩,Z1512,Z2341,Z3598⟩,⟨(R u79 Z809 79),Z1656,(R Z2645 u116 116),Z3778⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3945,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u21 Z1085 21),Z1957,(R u57 Z3111 57)⟩,⟨⟨(R u65 Z450 65),Z4039,(R u65 Z450 65),(R u65 Z450 65)⟩,(R (R Z1312 u28 28) u58 58),(R (R Z2168 u74 74) u122 122),Z3417⟩,⟨⟨(R (R Z639 u5 5) u15 15),Z4125,(R (R Z639 u5 5) u15 15),(R (R Z639 u5 5) u15 15)⟩,Z1533,Z2373,Z3649⟩,⟨Z900,(R u36 Z1727 36),(R u56 Z2768 56),Z3833⟩⟩,⟨⟨⟨Z173,Z3984,Z173,Z173⟩,(R u21 Z1141 21),(R u101 Z1996 101),Z3187⟩,⟨⟨Z478,Z4057,Z478,Z478⟩,Z1379,Z2219,Z3451⟩,⟨⟨Z706,Z4143,Z706,Z706⟩,Z1557,Z2437,Z3707⟩,⟨Z930,Z1808,(R Z2832 u51 51),Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z3911 u51 51),(R u65 Z32 65),(R u65 Z32 65)⟩,Z1027,(R u101 Z1890 101),(R u57 Z2926 57)⟩,⟨⟨(R u79 Z331 79),Z4006,(R u79 Z331 79),(R u79 Z331 79)⟩,Z1214,Z2064,(R (R (R Z3314 u112 112) u120 120) u127 127)⟩,⟨⟨(R u79 Z544 79),Z4082,(R u79 Z544 79),(R u79 Z544 79)⟩,(R u85 Z1488 85),(R u101 Z2317 101),Z3563⟩,⟨(R u79 Z768 79),(R (R Z1630 u16 16) u64 64),(R (R Z2589 u116 116) u122 122),Z3758⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z3931 u112 112),(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1065 85),(R u37 Z1912 37),(R u121 Z3028 121)⟩,⟨⟨Z402,(R (R Z4025 u20 20) u112 112),Z402,Z402⟩,(R u121 Z1271 121),Z2126,Z3337⟩,⟨⟨(R (R (R Z588 u16 16) u28 28) u44 44),(R Z4101 u127 127),(R (R (R Z588 u16 16) u28 28) u44 44),(R (R (R Z588 u16 16) u28 28) u44 44)⟩,Z1516,Z2345,Z3613⟩,⟨Z817,(R u37 (R u1 Z1666 1) 37),(R u37 (R u21 Z2716 21) 37),Z3810⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3951,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1107 85),(R u37 Z1961 37),(R u121 Z3137 121)⟩,⟨⟨Z463,(R Z4043 u51 51),Z463,Z463⟩,(R (R (R Z1337 u74 74) u92 92) u122 122),(R (R Z2191 u44 44) u59 59),Z3427⟩,⟨⟨(R u79 Z648 79),(R Z4130 u60 60),(R u79 Z648 79),(R u79 Z648 79)⟩,Z1539,Z2382,Z3654⟩,⟨(R Z904 u20 20),Z1737,Z2778,Z3841⟩⟩,⟨⟨⟨Z181,Z3988,Z181,Z181⟩,Z1154,Z2009,Z3199⟩,⟨⟨Z484,(R Z4062 u60 60),Z484,Z484⟩,(R Z1389 u92 92),Z2252,Z3458⟩,⟨⟨(R Z720 u74 74),(R Z4148 u51 51),(R Z720 u74 74),(R Z720 u74 74)⟩,Z1566,(R (R Z2459 u16 16) u64 64),Z3713⟩,⟨Z936,(R Z1813 u100 100),(R (R Z2856 u120 120) u127 127),Z3884⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
