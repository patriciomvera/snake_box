import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s2732746 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 442403) (lf 155653) (lf 155653)) (lf 1035923583015338118) (lf 7449862223) (lf 16980599003)) (node (node (lf 110510650499207) (lf 15436636262) (lf 110510650499207) (lf 110510650499207)) (lf 3288719377) (lf 6376104027) (lf 3457297)) (node (lf 1237015) (lf 139100906021045) (lf 14967038159) (lf 3227973)) (node (lf 14966841499) (lf 127008023060679) (lf 68726792233005) (lf 3252619))) (node (node (node (lf 2483101701) (lf 2031779) (lf 2483101701) (lf 2483101701)) (lf 792726454291169416) (lf 53331750395921) (lf 1153060609606910140)) (node (node (lf 42333143965709) (lf 139651399532616) (lf 42333143965709) (lf 42333143965709)) (lf 3557187603) (lf 68725987057755) (lf 3293467)) (node (lf 14429642899) (lf 69823216705591) (lf 1153045214564941984) (lf 3342667)) (node (lf 303139) (lf 1477224663142154248) (lf 17114718439) (lf 3539327))) (node (node (node (lf 2617319431) (lf 16644374568) (lf 2617319431) (lf 2617319431)) (lf 3288702989) (lf 1728595) (lf 1153061709118423230)) (node (node (lf 13892722831) (lf 126459138850916) (lf 13892722831) (lf 13892722831)) (lf 103916265447589) (lf 16980386013) (lf 3522857)) (node (lf 101165808427144) (lf 1630403) (lf 130307497435301) (lf 3293535)) (node (lf 55528894275589) (lf 1794253) (lf 140753462198448) (lf 92369177608216))) (node (node (node (lf 22541129293831) (lf 14362001462) (lf 22541129293831) (lf 22541129293831)) (lf 3288719399) (lf 1802436) (lf 3227907)) (node (node (lf 3422724115) (lf 16913465468) (lf 3422724115) (lf 3422724115)) (lf 136901614182553) (lf 69825364418639) (lf 3424567)) (node (lf 1279072873654419468) (lf 15369543813) (lf 130857387704518) (lf 3424615)) (node (lf 8412526040113556504708) (lf 100344827939109294114897932) (lf 1859763) (lf 92369446043676)))) (node (node (node (node (lf 1204357) (lf 13422362659) (lf 1204357) (lf 1204357)) (lf 26940786647049) (lf 14027448463) (lf 16846119099)) (node (node (lf 84122371432581) (lf 16912449603) (lf 84122371432581) (lf 84122371432581)) (lf 11215841098488869093392) (lf 104576584825608357357961242) (lf 3293461)) (node (lf 47830433718279) (lf 139100905971869) (lf 1843297) (lf 3227975)) (node (lf 999903581619568782) (lf 118211393151111) (lf 15906676941) (lf 3375485))) (node (node (node (lf 4630683653) (lf 17046986878) (lf 4630683653) (lf 4630683653)) (lf 385069) (lf 14027448521) (lf 2089087)) (node (node (lf 95117487743109) (lf 14362173526) (lf 95117487743109) (lf 95117487743109)) (lf 12148170899) (lf 53332555702301) (lf 3490077)) (node (lf 13745439023113) (lf 139650796044462) (lf 1859683) (lf 3277139)) (node (lf 1351843) (lf 114912455614601) (lf 17114718383) (lf 92368640737296))) (node (node (node (lf 4764917767) (lf 12080144436) (lf 4764917767) (lf 4764917767)) (lf 11879686309) (lf 12470404365078690807826) (lf 17249067261)) (node (node (lf 927837190414786694) (lf 139653278580836) (lf 927837190414786694) (lf 927837190414786694)) (lf 103366442524836) (lf 139103322218653) (lf 3309867)) (node (lf 1270064576834265106) (lf 55530505183301) (lf 1062975421309026468) (lf 3440993)) (node (lf 99517413531813) (lf 1925327) (lf 140753327751344) (lf 13087473688))) (node (node (node (lf 13745036271621) (lf 876598) (lf 13745036271621) (lf 13745036271621)) (lf 7449468967) (lf 1540282755446358086) (lf 3318163)) (node (lf 12013756563) (lf 136351858360472) (lf 140202833862875) (lf 3359035)) (node (lf 990879889489084556) (lf 56630151028807) (lf 1071983720075411622) (lf 3178861)) (node (lf 56628540153895) (lf 14832738501) (lf 17181909176) (lf 109961632350236)))) (node (node (node (node (lf 1335431) (lf 15033172003) (lf 1335431) (lf 1335431)) (lf 1333091880732491784) (lf 16040845519) (lf 208915598884972)) (node (node (lf 110511187370117) (lf 117661166649416) (lf 110511187370117) (lf 110511187370117)) (lf 97318390276241) (lf 14832853147) (lf 3293463)) (node (lf 10256632912558071889926) (lf 1135011022429847708) (lf 1585320401457348688) (lf 3457353)) (node (lf 10805813393) (lf 8486430125394151096454) (lf 15906480301) (lf 3473789))) (node (node (node (lf 11074084997) (lf 13087604776) (lf 11074084997) (lf 11074084997)) (lf 1532077) (lf 123709085556937) (lf 1720444884831944766)) (node (node (lf 112711552868493) (lf 139652339056726) (lf 112711552868493) (lf 112711552868493)) (lf 1387137825643986964) (lf 12839492372788972978204) (lf 3309861)) (node (lf 153933305774088) (lf 21475344432) (lf 1876069) (lf 3473751)) (node (lf 1351717) (lf 936859236700815496) (lf 131407143362735) (lf 123154966773776))) (node (node (node (lf 13355786375) (lf 123157382692916) (lf 13355786375) (lf 13355786375)) (lf 12684992677) (lf 14698602707) (lf 17249050873)) (node (node (lf 6493974569610265067656) (lf 138553901154406) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 1396149973036711974) (lf 9298167940976811278492) (lf 3375413)) (node (lf 12550627475) (lf 13758963909) (lf 1612349146651181126) (lf 3375461)) (node (lf 125906229469349) (lf 5436448837) (lf 811091) (lf 125354526933016))) (node (node (node (lf 22541666230281) (lf 17046683702) (lf 22541666230281) (lf 22541666230281)) (lf 12819226791) (lf 12617996332616565440534) (lf 3449251)) (node (lf 29138736029715) (lf 12819341499) (lf 15101321431) (lf 3375425)) (node (lf 10805764239) (lf 56630687948871) (lf 1007723) (lf 3285391)) (node (lf 88858040197222780681601030) (lf 14832738445) (lf 2056315) (lf 15771861020)))) (node (node (node (node (lf 873787397950718084) (lf 15435874339) (lf 873787397950718084) (lf 873787397950718084)) (lf 101716168335497) (lf 53331750412361) (lf 141304224653533)) (node (node (lf 110512261177481) (lf 13422649416) (lf 110512261177481) (lf 110512261177481)) (lf 797232803100295312) (lf 14698569883) (lf 3473689)) (node (lf 118207768879251) (lf 8523341883) (lf 141302345474257) (lf 3195211)) (node (lf 15100813457) (lf 44535120453641) (lf 69826438291535) (lf 3383707))) (node (node (node (lf 13221798021) (lf 125355600674856) (lf 13221798021) (lf 13221798021)) (lf 1532067) (lf 14027432081) (lf 141304358887615)) (node (node (lf 918828892453707908) (lf 15772418144) (lf 918828892453707908) (lf 918828892453707908)) (lf 169328347742228) (lf 16980353243) (lf 3408169)) (node (lf 87971199107208) (lf 581699) (lf 1603336999258325028) (lf 3391835)) (node (lf 29139809902597) (lf 745549) (lf 17248936113) (lf 139647641436176))) (node (node (node (lf 13356032135) (lf 139650057355316) (lf 13356032135) (lf 13356032135)) (lf 15906349229) (lf 14765670596) (lf 1157564759124410592)) (node (node (lf 7674638256168252850312) (lf 16912449643) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 11437260579116744491030) (lf 53332690001999) (lf 3506485)) (node (lf 1286173) (lf 13490495621) (lf 13208364209366475784230) (lf 3506533)) (node (lf 125906229436549) (lf 6241755205) (lf 2056419) (lf 16644243480))) (node (node (node (lf 79791760605864921497911300) (lf 15033172035) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 16040452239) (lf 118211594469526) (lf 3383707)) (node (lf 29138736029701) (lf 12819325083) (lf 140202699612375) (lf 3506497)) (node (lf 14966595727) (lf 98531217821735768159698950) (lf 2056427) (lf 3359091)) (node (lf 127004935774343) (lf 6376005711) (lf 8523833435) (lf 11274616867))))) (node (node (node (node (node (lf 155655) (lf 1335350) (lf 155655) (lf 155655)) (lf 1384489) (lf 14027448519) (lf 16980598971)) (node (node (lf 92919001325703) (lf 1925187) (lf 92919001325703) (lf 92919001325703)) (lf 3288703017) (lf 6376087635) (lf 3178773)) (node (lf 30238247673875) (lf 139100906021021) (lf 17114587351) (lf 3293509)) (node (lf 855771900466610318) (lf 118210990497927) (lf 13429720636300764741676) (lf 3449251))) (node (node (node (lf 4630585349) (lf 16912449571) (lf 4630585349) (lf 4630585349)) (lf 828755251310133384) (lf 53331750363153) (lf 1153060609606779068)) (node (node (lf 9887797121270329483268) (lf 123159664394326) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 3959873587) (lf 53332555816989) (lf 3326235)) (node (lf 14429642887) (lf 69823216672815) (lf 9445746397716005126304) (lf 3391821)) (node (lf 319523) (lf 1477224663142137864) (lf 16040911055) (lf 83572547584016))) (node (node (node (lf 4764803079) (lf 138549740404776) (lf 4764803079) (lf 4764803079)) (lf 7315267629) (lf 6107619411) (lf 1153061708313116862)) (node (node (lf 11745222791) (lf 15772450916) (lf 11745222791) (lf 11745222791)) (lf 103366442524850) (lf 15101304989) (lf 3162411)) (node (lf 1269787) (lf 1728707) (lf 129757741859012) (lf 3318163)) (node (lf 88253503491431971867082756) (lf 1925325) (lf 130857723101360) (lf 98966247473176))) (node (node (node (lf 22541666164743) (lf 15033172022) (lf 22541666164743) (lf 22541666164743)) (lf 4228259887) (lf 1761367) (lf 3252619)) (node (node (lf 5570207763) (lf 17047683198) (lf 5570207763) (lf 5570207763)) (lf 101716906541208) (lf 12913153249393756520526) (lf 3473719)) (node (lf 121508719730843) (lf 8412634141899923931268) (lf 130857387704486) (lf 3457383)) (node (lf 1368103) (lf 14027432133) (lf 1728691) (lf 98966515908636)))) (node (node (node (node (lf 1335429) (lf 13423108168) (lf 1335429) (lf 1335429)) (lf 1333091880732508196) (lf 14966972615) (lf 9372081034554964132026)) (node (node (lf 92918464454789) (lf 16913031292) (lf 92918464454789) (lf 92918464454789)) (lf 97318524493969) (lf 14967087323) (lf 3211543)) (node (lf 47832447000599) (lf 139100905906333) (lf 53332690051153) (lf 3375433)) (node (lf 999903581619536014) (lf 127007486173319) (lf 15906676909) (lf 3391869))) (node (node (node (lf 4630814725) (lf 98967321215016) (lf 4630814725) (lf 4630814725)) (lf 483373) (lf 114912858284177) (lf 69826438225983)) (node (node (lf 112709673787525) (lf 15772336214) (lf 112709673787525) (lf 112709673787525)) (lf 12550824083) (lf 68725987057693) (lf 3522845)) (node (lf 1261021641035644936) (lf 21475344432) (lf 6913040483) (lf 3359063)) (node (lf 1368227) (lf 114912455598217) (lf 16040714415) (lf 9664118800))) (node (node (node (lf 4765048839) (lf 13087703092) (lf 4765048839) (lf 4765048839)) (lf 12685025453) (lf 1761491) (lf 17249067257)) (node (node (lf 1187857) (lf 15435915366) (lf 1187857) (lf 1187857)) (lf 30239992635415) (lf 16980353229) (lf 3326251)) (node (lf 10537361555) (lf 55530236715013) (lf 129757741613220) (lf 3490145)) (node (lf 95119098552453) (lf 1794243) (lf 1007715) (lf 109961363914776))) (node (node (node (lf 22541666164741) (lf 1925174) (lf 22541666164741) (lf 22541666164741)) (lf 7449600047) (lf 1540282755446358038) (lf 3326211)) (node (lf 14161240211) (lf 4228341787) (lf 15101321435) (lf 3391803)) (node (lf 990895282853224602) (lf 56630687899719) (lf 893035) (lf 3309933)) (node (lf 56627600613383) (lf 15906480325) (lf 17181909176) (lf 117658213859356)))) (node (node (node (node (lf 1597575) (lf 15033720928) (lf 1597575) (lf 1597575)) (lf 101716168335525) (lf 16040714383) (lf 208915598884956)) (node (node (lf 110512261111941) (lf 123158724870216) (lf 110512261111941) (lf 110512261111941)) (lf 11879686313) (lf 14967070931) (lf 3375385)) (node (lf 10256777027746147745798) (lf 1135011022027194524) (lf 193520556818512) (lf 3490121)) (node (lf 15100813469) (lf 8486466157489704943750) (lf 130307497500845) (lf 3506557))) (node (node (node (lf 13221568645) (lf 109962437656616) (lf 13221568645) (lf 13221568645)) (lf 1925293) (lf 14027432137) (lf 1720444884026638398)) (node (node (lf 95118293049477) (lf 125359358771296) (lf 95118293049477) (lf 95118293049477)) (lf 169328347856932) (lf 15101305051) (lf 3227943)) (node (lf 101715094462601) (lf 21475344432) (lf 55531981545509) (lf 3490135)) (node (lf 29140078370853) (lf 110514207752328) (lf 9372022478413690945710) (lf 125353990062096))) (node (node (node (lf 13355835527) (lf 15772057652) (lf 13355835527) (lf 13355835527)) (lf 11611185293) (lf 14430134419) (lf 141304224751841)) (node (node (lf 7674566190327676371080) (lf 139653412798566) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 1396149973036711958) (lf 1826911) (lf 3391797)) (node (lf 14698111123) (lf 125907840344261) (lf 1612349146651181094) (lf 3391845)) (node (lf 125905424130181) (lf 6241787981) (lf 811059) (lf 126454038577176))) (node (node (node (lf 40133852274697) (lf 13422362691) (lf 40133852274697) (lf 40133852274697)) (lf 11745419407) (lf 122609976631495) (lf 3457285)) (node (lf 29139004465171) (lf 12685107379) (lf 140202833862863) (lf 3408193)) (node (lf 12819112087) (lf 56630687883271) (lf 1941739) (lf 3309935)) (node (lf 88859811084653856798556166) (lf 15906480269) (lf 8523849851) (lf 16644276252)))) (node (node (node (node (lf 1089541) (lf 15436374118) (lf 1089541) (lf 1089541)) (lf 97318121808009) (lf 53331750412305) (lf 141304224522429)) (node (node (lf 110512261243017) (lf 15772221512) (lf 110512261243017) (lf 110512261243017)) (lf 1466419) (lf 16846119067) (lf 3490073)) (node (lf 10268893319) (lf 4228309039) (lf 141302345474209) (lf 3244363)) (node (lf 88521223381137) (lf 1477224663142154308) (lf 69826438291503) (lf 3408255))) (node (node (node (lf 882795696314450053) (lf 126455112319016) (lf 882795696314450053) (lf 882795696314450053)) (lf 1053944579064430754) (lf 15101206729) (lf 140204578693311)) (node (node (lf 1171471) (lf 16644833376) (lf 1171471) (lf 1171471)) (lf 103916265447603) (lf 14832853149) (lf 3424553)) (node (lf 101165808427158) (lf 680003) (lf 13134568224772871192612) (lf 3178845)) (node (lf 55528894308389) (lf 12175328519692063703106) (lf 17248919761) (lf 85772107743256))) (node (node (node (lf 7305658333200028598407) (lf 548918) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 15906218125) (lf 1802450) (lf 3162371)) (node (node (lf 7674638256168252833928) (lf 16913358972) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 101716973658265) (lf 69825498701911) (lf 3522869)) (node (lf 1279038238836817932) (lf 125907571875973) (lf 131407143526599) (lf 3539301)) (node (lf 6641602578041397330052) (lf 7315497029) (lf 2056403) (lf 138548666662936))) (node (node (node (lf 79791760605869319544422404) (lf 15033983072) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (lf 8781505959783715618958) (lf 122060220711062) (lf 3178761)) (node (lf 29139004465157) (lf 16845889723) (lf 14967070935) (lf 3522881)) (node (lf 14966841505) (lf 118211393167559) (lf 1941613) (lf 3391859)) (node (lf 127005338427527) (lf 7449747535) (lf 8523833403) (lf 11275624488))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 1335363) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 26940786663461) (lf 14966989007) (lf 17114816731)) (node (node (lf 110511187370119) (lf 2031683) (lf 110511187370119) (lf 110511187370119)) (lf 3288702993) (lf 6376087579) (lf 3227925)) (node (lf 47830433718291) (lf 103915996946589) (lf 17114587343) (lf 3342661)) (node (lf 999887088542466190) (lf 127007083520135) (lf 13429788191944845393964) (lf 3187075))) (node (node (node (lf 2483134469) (lf 16912769148) (lf 2483134469) (lf 2483134469)) (lf 828759099802173576) (lf 12396576851988690042896) (lf 1139548160517701820)) (node (node (lf 9887797121271134789636) (lf 125358687682646) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 3691405331) (lf 68725718605853) (lf 3391773)) (node (lf 963853893275631750) (lf 17114325179) (lf 1153045214564843680) (lf 3178833)) (node (lf 417827) (lf 114912455614661) (lf 16040911023) (lf 85771570872336))) (node (node (node (lf 2617368583) (lf 139649252048936) (lf 2617368583) (lf 2617368583)) (lf 7315234853) (lf 5839151123) (lf 1148555359906676926)) (node (node (lf 13892706439) (lf 16644866148) (lf 13892706439) (lf 13892706439)) (lf 101167217918116) (lf 139103322218701) (lf 3195179)) (node (lf 1270046982634954770) (lf 1859779) (lf 129757741858980) (lf 3375457)) (node (lf 88255274378863047984037892) (lf 1695939) (lf 1153052362329948336) (lf 10200989720))) (node (node (node (lf 40133852209159) (lf 15301640246) (lf 40133852209159) (lf 40133852209159)) (lf 7449485359) (lf 52232641470487) (lf 3260675)) (node (node (lf 1812127763) (lf 139654889193596) (lf 1812127763) (lf 1812127763)) (lf 136351858458792) (lf 12913288357382577635406) (lf 3506487)) (node (lf 121508719763613) (lf 1630279) (lf 127008761233574) (lf 3506535)) (node (lf 30239724216359) (lf 14832771277) (lf 137454121795762) (lf 10469425180)))) (node (node (node (node (lf 1597573) (lf 14362001443) (lf 1597573) (lf 1597573)) (lf 1333088032240467976) (lf 16040714439) (lf 2072701)) (node (node (lf 110510650499205) (lf 17046683715) (lf 110510650499205) (lf 110510650499205)) (lf 11879702697) (lf 14832853203) (lf 3227927)) (node (lf 47832446984211) (lf 1135011022429913260) (lf 1585320401457348688) (lf 3408201)) (node (lf 999903581216882830) (lf 127008023044231) (lf 16980484301) (lf 3416479))) (node (node (node (lf 78582687194285503361908741) (lf 11274731560) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 10994736881380318609442) (lf 15101206735) (lf 1720444884832075870)) (node (node (lf 95118293082253) (lf 16644751446) (lf 95118293082253) (lf 95118293082253)) (lf 837768498751226002) (lf 68725718491165) (lf 3178789)) (node (lf 153933305790484) (lf 21475344432) (lf 15504023779) (lf 3408215)) (node (lf 1466531) (lf 114362699792580) (lf 140203773452495) (lf 109960827043856))) (node (node (node (lf 10134560903) (lf 109963242962996) (lf 10134560903) (lf 10134560903)) (lf 11879686285) (lf 1794259) (lf 141304358969569)) (node (node (lf 10035244958226898321416) (lf 15772467302) (lf 10035244958226898321416) (lf 10035244958226898321416)) (lf 34638307581975) (lf 14832738461) (lf 3178801)) (node (lf 12550643867) (lf 11953832472922519257092) (lf 1892455) (lf 3514795)) (node (lf 125905692598437) (lf 1053962173398220994) (lf 1007699) (lf 117657945423896))) (node (node (node (lf 40133852209157) (lf 2031670) (lf 40133852209157) (lf 40133852209157)) (lf 11879702695) (lf 1540278906820018198) (lf 3350935)) (node (lf 945853788618670227) (lf 8254873627) (lf 123710025162959) (lf 3522875)) (node (lf 990895282853224588) (lf 47833655336967) (lf 909419) (lf 3211631)) (node (lf 56628540203047) (lf 13758931085) (lf 2039992) (lf 123155772080156)))) (node (node (node (node (lf 1335443) (lf 15301640227) (lf 1335443) (lf 1335443)) (lf 92919941079177) (lf 8781650092566125265038) (lf 208915598770268)) (node (node (lf 92919001391241) (lf 125357748158536) (lf 92919001391241) (lf 92919001391241)) (lf 11879686289) (lf 16846151899) (lf 3408153)) (node (lf 10256777044238822162438) (lf 1564735) (lf 193520556802128) (lf 3539273)) (node (lf 10805780625) (lf 1646665) (lf 9298226494919463764140) (lf 3539325))) (node (node (node (lf 11074117765) (lf 117659019165736) (lf 11074117765) (lf 11074117765)) (lf 1532079) (lf 114912724066449) (lf 141304358985951)) (node (node (lf 112710479093893) (lf 126458870415456) (lf 112710479093893) (lf 112710479093893)) (lf 169328347856916) (lf 139103322218715) (lf 3309863)) (node (lf 101715631349897) (lf 2621488) (lf 1603340847750594628) (lf 3539287)) (node (lf 24741763391493) (lf 114362699792520) (lf 17248936173) (lf 16644177936))) (node (node (node (lf 11208417415) (lf 16644472884) (lf 11208417415) (lf 11208417415)) (lf 15906218149) (lf 14698569875) (lf 17249050849)) (node (node (lf 7674638247921714299016) (lf 2031723) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 1396146124410372118) (lf 53332690034775) (lf 3424565)) (node (lf 14698373275) (lf 112713432342661) (lf 1612345298024710182) (lf 3424613)) (node (lf 99517413499013) (lf 7315529805) (lf 679987) (lf 10201423896))) (node (node (node (lf 40134926016521) (lf 14362001475) (lf 40134926016521) (lf 40134926016521)) (lf 16040452263) (lf 122060220809414) (lf 3514795)) (node (lf 15944596496389) (lf 12685107355) (lf 15101321423) (lf 3440961)) (node (lf 14966595735) (lf 98530627489893313900199942) (lf 1958123) (lf 3342703)) (node (lf 96218610196615) (lf 1695823) (lf 8389615707) (lf 138548935098396)))) (node (node (node (node (lf 872488965) (lf 1925283) (lf 872488965) (lf 872488965)) (lf 6789194545579406164104) (lf 53331750395977) (lf 139104127525053)) (node (node (lf 7379454317793297612932) (lf 16644636744) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 3691421747) (lf 9224371956933029675162) (lf 3522841)) (node (lf 14429659287) (lf 8523341879) (lf 1153045214564942032) (lf 3260747)) (node (lf 123705863938201) (lf 12101424440460528091144) (lf 13503516619794991923246) (lf 3441023))) (node (node (node (lf 1105927) (lf 11275165736) (lf 1105927) (lf 1105927)) (lf 1417261) (lf 14027399313) (lf 1153061709118554334)) (node (node (lf 9731956871) (lf 138553498501216) (lf 9731956871) (lf 9731956871)) (lf 101716973740197) (lf 139103053766813) (lf 3457321)) (node (lf 101165338640520) (lf 811075) (lf 1603340847750348836) (lf 3277149)) (node (lf 55528088969221) (lf 1695949) (lf 17248690353) (lf 10200834072))) (node (node (node (lf 1122313) (lf 1597494) (lf 1122313) (lf 1122313)) (lf 8707709976289488437388) (lf 1720516) (lf 3187075)) (node (node (lf 1204243) (lf 17046683755) (lf 1204243) (lf 1204243)) (lf 136901614280873) (lf 69825498701903) (lf 3359031)) (node (lf 1279072873654468628) (lf 15369609413) (lf 127008828350631) (lf 3359079)) (node (lf 8412490009117514285188) (lf 7315628109) (lf 2056371) (lf 139648178307096))) (node (node (node (lf 84122371432583) (lf 15302418532) (lf 84122371432583) (lf 84122371432583)) (lf 1450033) (lf 999917328870719638) (lf 3211529)) (node (lf 10182728842672787832836) (lf 9224227824150620029082) (lf 17114587355) (lf 3547567)) (node (lf 10403111055) (lf 127007486189767) (lf 68726792429645) (lf 3424627)) (node (lf 783718705347707014) (lf 6375989319) (lf 8255135803) (lf 12080021539))))) (node (node (node (node (node (lf 1106053) (lf 1597603) (lf 1106053) (lf 1106053)) (lf 26940786663433) (lf 16040730831) (lf 17114816699)) (node (node (lf 110512261111943) (lf 2031811) (lf 110512261111943) (lf 110512261111943)) (lf 3288670225) (lf 8255135771) (lf 3277077)) (node (lf 30238247673863) (lf 139100905971885) (lf 9371954918371161194702) (lf 3211591)) (node (lf 999903581619568790) (lf 127008023109831) (lf 16980484325) (lf 3219847))) (node (node (node (lf 2483200005) (lf 17046683683) (lf 2483200005) (lf 2483200005)) (lf 828759099802157192) (lf 123709085573321) (lf 1153060608667254972)) (node (node (lf 86321394720901) (lf 126458199326806) (lf 86321394720901) (lf 86321394720901)) (lf 12550840499) (lf 68725987057741) (lf 3440925)) (node (lf 1253401) (lf 17114325167) (lf 1153045214430625952) (lf 3211601)) (node (lf 811043) (lf 110514274869385) (lf 17114718415) (lf 9663963152))) (node (node (node (lf 2617434119) (lf 12080037940) (lf 2617434119) (lf 2617434119)) (lf 7315234829) (lf 6107586579) (lf 141304359002361)) (node (node (lf 13892968591) (lf 138553766936676) (lf 13892968591) (lf 13892968591)) (lf 103366241173668) (lf 123709890863261) (lf 3244331)) (node (lf 1270064574820999186) (lf 1613893) (lf 125909249589412) (lf 3408225)) (node (lf 88255274414894044026257412) (lf 1794255) (lf 140753461969072) (lf 10201096216))) (node (node (node (lf 40134925950983) (lf 15435874358) (lf 40134925950983) (lf 40134925950983)) (lf 4228243495) (lf 52232641372183) (lf 3293443)) (node (lf 12013723795) (lf 136351858458776) (lf 123710025195735) (lf 3522871)) (node (lf 846764701413228684) (lf 47834058006599) (lf 130857387475110) (lf 3539303)) (node (lf 30239321546759) (lf 15906513101) (lf 2097401) (lf 13087506460)))) (node (node (node (node (lf 1204359) (lf 14362632278) (lf 1204359) (lf 1204359)) (lf 1333091880732508168) (lf 13893165199) (lf 1711436586065690716)) (node (node (lf 92919001325701) (lf 17047249022) (lf 92919001325701) (lf 92919001325701)) (lf 11879702673) (lf 16846135515) (lf 3277079)) (node (lf 47832446984199) (lf 1135011022429913244) (lf 193520556818524) (lf 3424585)) (node (lf 10805813401) (lf 7896134315035445444742) (lf 16980484269) (lf 3441021))) (node (node (node (lf 9463472261) (lf 11274838056) (lf 9463472261) (lf 9463472261)) (lf 1433773) (lf 14027448465) (lf 1720444884832075838)) (node (node (lf 112710479126669) (lf 138552827412566) (lf 112710479126669) (lf 112710479126669)) (lf 1482805) (lf 12839366271999406604316) (lf 3227941)) (node (lf 153933305790472) (lf 2621502) (lf 8634112179769926238370) (lf 3424599)) (node (lf 1859747) (lf 936859236700815496) (lf 140203773452463) (lf 117657408552976))) (node (node (node (lf 11208302727) (lf 117659824472116) (lf 11208302727) (lf 11208302727)) (lf 15906250925) (lf 1728659) (lf 17249067233)) (node (node (lf 10035389090457605750792) (lf 16644882534) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 11437260579116744491030) (lf 16980353181) (lf 3211569)) (node (lf 14698127515) (lf 11953940561512599404548) (lf 61029808136231) (lf 3539297)) (node (lf 99517145063557) (lf 1679437) (lf 1007667) (lf 123155503644696))) (node (node (node (lf 40134925950981) (lf 16912449590) (lf 40134925950981) (lf 40134925950981)) (lf 12819243183) (lf 1540282755446259734) (lf 3416479)) (node (lf 15944596496403) (lf 11585104751532957909018) (lf 140202833862871) (lf 3350935)) (node (lf 12819112091) (lf 56629748359175) (lf 876643) (lf 3244399)) (node (lf 56628540137479) (lf 15906611405) (lf 17181909176) (lf 126454307012636)))) (node (node (node (node (lf 1597587) (lf 15302156388) (lf 1597587) (lf 1597587)) (lf 101716705222823) (lf 1712209) (lf 141304224768221)) (node (node (lf 110511187435657) (lf 126457259802696) (lf 110511187435657) (lf 110511187435657)) (lf 11879653521) (lf 14967070875) (lf 3424537)) (node (lf 10268893331) (lf 4228341815) (lf 123710025212065) (lf 3162443)) (node (lf 15100813465) (lf 40136939708425) (lf 1957999) (lf 3359103))) (node (node (node (lf 13221601413) (lf 123156577386536) (lf 13221601413) (lf 13221601413)) (lf 1925295) (lf 15101206733) (lf 141304358985919)) (node (node (lf 918828892453732493) (lf 15033262176) (lf 918828892453732493) (lf 918828892453732493)) (lf 1387137825643986964) (lf 123709890977949) (lf 3375401)) (node (lf 828750302635278472) (lf 565315) (lf 1603340847750594596) (lf 3359067)) (node (lf 55528357437477) (lf 114362699776136) (lf 17248936145) (lf 138548129792016))) (node (node (node (lf 13355901063) (lf 138550545711156) (lf 13355901063) (lf 13355901063)) (lf 12684992653) (lf 14832787653) (lf 17249018081)) (node (node (lf 7674638256168252850316) (lf 2031851) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 1396149973036613654) (lf 69825498701915) (lf 3473717)) (node (lf 981886983818403986) (lf 15369576645) (lf 1612349146650951718) (lf 3457381)) (node (lf 125906229502117) (lf 5436448781) (lf 1666398938913718322) (lf 15771828248))) (node (node (node (lf 40134926082057) (lf 14362894422) (lf 40134926082057) (lf 40134926082057)) (lf 16040583343) (lf 122060220809366) (lf 3547567)) (node (lf 29139004497941) (lf 12819325107) (lf 17114603743) (lf 3473729)) (node (lf 12819112079) (lf 98531217785703672605851654) (lf 1925347) (lf 3482023)) (node (lf 127005338443943) (lf 5436465223) (lf 8389615675) (lf 139648446742556)))) (node (node (node (node (lf 1409359877) (lf 2031651) (lf 1409359877) (lf 1409359877)) (lf 828759099802173604) (lf 44535388905489) (lf 1153060609606910172)) (node (node (lf 1155085) (lf 138551887888456) (lf 1155085) (lf 1155085)) (lf 3959857203) (lf 1810525) (lf 3277083)) (node (lf 118207768879239) (lf 8523341871) (lf 1013431976714698912) (lf 3293515)) (node (lf 1008894837687255184) (lf 1477220814650114056) (lf 13503584176538449985582) (lf 3506559))) (node (node (node (lf 1543577607) (lf 15771959336) (lf 1543577607) (lf 1543577607)) (lf 3288703013) (lf 15101206673) (lf 1153061709118554302)) (node (node (lf 11745239183) (lf 139653010145376) (lf 11745239183) (lf 11745239183)) (lf 103915996995749) (lf 15101305037) (lf 3506473)) (node (lf 828750302635278472) (lf 1614019) (lf 125909316706469) (lf 3211615)) (node (lf 55528894341157) (lf 1679555) (lf 140753462198480) (lf 10939990040))) (node (node (node (lf 13745036271623) (lf 13422362678) (lf 13745036271623) (lf 13745036271623)) (lf 1433647) (lf 14765670596) (lf 3195139)) (node (node (lf 1543675923) (lf 17047576702) (lf 1543675923) (lf 1543675923)) (lf 136901614280857) (lf 69825364451415) (lf 3408183)) (node (lf 1279072873654468620) (lf 13758931077) (lf 131407143297191) (lf 3408231)) (node (lf 8412526037914533249156) (lf 7315496973) (lf 1859795) (lf 10940022812))) (node (node (node (lf 92918464454791) (lf 15435874371) (lf 92918464454791) (lf 92918464454791)) (lf 3288719401) (lf 1794139) (lf 3293453)) (node (lf 10182836931262867980292) (lf 103916399665309) (lf 140202699579599) (lf 3178821)) (node (lf 14966546583) (lf 113812943986823) (lf 68726792429613) (lf 3539315)) (node (lf 1035920284480454790) (lf 7449731143) (lf 17114833147) (lf 12080930868))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x11a2473c36b08d1 0x1d22474c37109b2 0x23b634b88eb8f06 0xc1416448ef8a1e) (w 0x17cc31841d583aa 0x23ce2e6863091e3 0x23d604280910031 0x11ba3a9c78d0ea5)) (q (w 0x23de34986790e56 0x13fc23a48f9825e 0x23f63cc872a91f7 0xe7c23788ff8e16) (w 0x1e6436e490186d6 0x1e2a482c6931207 0x24263a389078f1a 0x129c287890b8c1e))) (q (q (w 0x1ac002490d8afa 0x9e4064490f80c6 0x24462f0856284f3 0x116a489c5db0c79) (w 0x23f43494915889a 0x173c169491788d6 0x1e7437289198c62 0x1cbc39986710cea)) (q (w 0x1ed414388409237 0x11aa48ec07d0106 0x176c22d491f8baa 0x187a491c61f1243) (w 0x47423b49258bfe 0x24a63cc8796924f 0x52c0b3492b8f12 0x45c08d8018925b)))) (q (q (q (w 0x24c61ac845c925f 0x1754499c0f70569 0x24de16e85ec926b 0x154249cc197027d) (w 0x1e34352493b8a56 0x1a9a49fc747127b 0x1bca353c6d50f06 0x1a9635289418f1a)) (q (w 0x188a4a1c7870e31 0x1e643a249458bfe 0x144c4a4c797128f 0x19e43bc85d69297) (w 0xb6c16f88408ef3 0x253e193823a929b 0x1b524a8c6470bcd 0x140c23b46d58f06))) (q (q (w 0x1cc24aac44b12a7 0x1b424abc7630eee 0x174429c49599206 0x251e4a3872a92b7) (w 0x1d343a5495d88d2 0x144c4b0c6f912bf 0x250436943318662 0x5224b2c32b12c7)) (q (w 0x11e2176c48705da 0x13c423b44878702 0x25a62e6862c92cf 0x11624b5c78d0e8d) (w 0xb8442a496d86a2 0x1882415c94d1056 0xe0c23d494d8bfe 0x18c24b8c50312df))))) (q (q (q (q (w 0x1e643784973863a 0x25de345811092eb 0x11824bcc9030de1 0x1b74168497b86a2) (w 0xac614e82b092fb 0x1a424bfc5870c4d 0x25e419946698cd2 0x1aa633a86a88d23)) (q (w 0xeec36487430e3d 0x16a411d4981845a 0xaa416149838aea 0x8b433686ca930b) (w 0x261e225845a8d97 0x14e24c4c8f308d1 0xc24311498b8ba6 0x249e2818926931b))) (q (q (w 0x1a324c7c18f0271 0x133c22d468d8f02 0x12ec26683cc9323 0xecc1f183b49327) (w 0x265e3c686d2932b 0x221e41088870031 0x11e24ccc74d0db1 0x1334230499b8706)) (q (w 0x25d43cb499d86a2 0xcd24cfc33312eb 0x6ac11149a192c6 0x67409c42238352) (w 0x26963cc875c9347 0x16fa4d3c5f90c61 0x1b2411649a98b0e 0x65c27b85248d93)))) (q (q (q (w 0x26b620685b29357 0x26be24583e90799 0x624d8c8f308d5 0x5824d9c11f0232) (w 0x9542e049b58956 0xe1c1be8890936f 0x1b7418e82d69373 0x1b4432286791142)) (q (w 0xab407b82b505ee 0xbde14d885f109a 0xb544ddc979065d 0x9c432288a1063a) (w 0x39c17b82dd03fa 0x123c3f485e50536 0x11741f483cd0976 0x226c0f181ab08b6))) (q (q (w 0xb5217bc85f0202 0x11da4dec6790dba 0xbde2f6844b05ee 0xad436ac6d50f1d) (w 0x26fe07b84ab0c26 0x1e3a4c9c99308b5 0x1b5430949c18f06 0x270e1f4845c8dab)) (q (w 0x226c225848b079a 0xe3c22582f708b6 0x15742af80590682 0xedc01882c685ef) (w 0x118426583e50622 0x113c1e6801906a2 0x17924e2c5e3089a 0xf3415489c7891e)))))) (q (q (q (q (q (w 0x116c1ac83510032 0xf324e2c9c508ba 0x27264c9844d133a 0x272e1db83e508c1) (w 0xf3447a89cd86a2 0x170a47ac44d089e 0xf3425c89cf8b2a 0x116c1a88357074a)) (q (w 0xe961a088f508ba 0x134247ac0970271 0x116c4c9835f091e 0xab42f289d188ba) (w 0x112c23b49b39366 0x26ce08c89b293a7 0x26be22e89af08b5 0x8d424a86350c15))) (q (q (w 0x24ac3084495846e 0xd841af89ce8c6b 0xd04090801908ba 0x8dc4d749d58896) (w 0x2766481878893af 0x17cc18e8613059e 0x644e886450fba 0x11dc25581010242)) (q (w 0x112c4c989d70f76 0xb3e11b85090fb6 0x274622589af08ed 0xc7430989d905a1) (w 0x192c3ee49d78be6 0x1f1416f884693b3 0xab430b85e493b7 0x112c4e8811908b6)))) (q (q (q (w 0x7f411a823713bb 0x278618e82d093bf 0xb424f1c6f1065d 0x27644f2c31d1376) (w 0xb743e287c3053a 0x27662f681e30f82 0xcbc4a0c9410f15 0x1b4c3c686b893cf)) (q (w 0x1aec3c186f493d3 0x141a4f6c33513d7 0x60c20589ef892e 0x185c22d49f18316) (w 0xdf41d246178bca 0x151a1d2c55f0356 0x18242f249f386ae 0x184c33b879493eb))) (q (q (w 0x8d44e489c493ef 0xaca4e2c1fd045e 0x27ee25589f98daa 0x27124fec20305c5) (w 0x27162f681ab05ba 0x179a4ffc48f08b5 0x112c4ff4a018ca2 0x17b44fe89d893ff)) (q (w 0x250c3b649d98bce 0xc7c4fec59d0776 0xe3c22589929407 0x17b2502c0590682) (w 0x1ccc4c44a0785c6 0x1b9433886750f3a 0xc7426d82d10dc2 0x262632585e68ceb))))) (q (q (q (q (w 0x1e74397c7830e5d 0x17544b984691413 0x19d626d86750b9e 0xa6c2f289ff0c15) (w 0xe1c2258651059e 0x26243ee86750f9a 0x276c0fe823504e2 0x179c4ec82af05ba)) (q (w 0x6ac1b283410bda 0x15742af805903c6 0x1e0c38742cf8fae 0xe844ecc7490e1f) (w 0x18f2505c51313ff 0x1e0c3704a0d8bfe 0x18c416886e18f3a 0x284603a87a2941f))) (q (q (w 0x1b1c509c7810cc1 0x182c2f24a15800a 0x2866183823a942f 0x286250dc7830d75) (w 0x284c38d4a198602 0x184a509c3bb000a 0x184a50ec66f0f16 0x288628a8a1f9212)) (q (w 0x14da511c29d0565 0x136c2344a258b96 0x53c25e849c944f 0x28a614e82d0897b) (w 0xc0e181830b0475 0x18c2515c1bb0a71 0xbe41944a2d9292 0x19aa517c18b030a)))) (q (q (q (w 0xaa4076466b8cda 0x28c63a3850e8cdb 0x1b94399c74d0e65 0x28d60dd820a9467) (w 0x28a251bc4990bc9 0xc745074a39863a 0x28f630085e49477 0x1b4a51fc5f30c25)) (q (w 0x242428a496b92d6 0x29063c486129213 0x143c521c961065d 0x25764ae850e948b) (w 0xcba523c9e70c25 0x292615a896392c6 0x170420185910799 0x143a525c3410b8e))) (q (q (w 0x93c2df4a1f943e 0x16fc2ca824f8b8e 0x9b410b81fc949b 0x2946303823a949f) (w 0xcd4529c9410c21 0x295e14e89e494ab 0x11bc52cca3305a9 0x296e26d810b053a)) (q (w 0xe8435f874d0e25 0x19dc34e4a5d841e 0x198c33080048d3b 0x25f633c897c94bf) (w 0x1652477c8ef0261 0x29862e085c707ce 0x4ba531c14d030d 0x11444fa4a6580e2))))))) (q (q (q (q (q (q (w 0x299e03b839e93eb 0x170a534c6cb0ee9 0x29b620b8a6b8af6 0x170a537c3db0c1d) (w 0x23ac35d4a71882e 0x1b0633b86c08d77 0x8ea373c6770dcd 0x19dc36d48eb83ee)) (q (w 0x1b6e50a822c8cef 0x8b250ac9d90a29 0x174c16846c78d8e 0x29d62e5853494e7) (w 0x8ea38dc71b0775 0x185253bc30505fe 0x192c46f4a799282 0x192c32888e494f7))) (q (q (w 0x29fe0a7849c94fb 0x1a52540c60509fa 0x36a541c6d30f1a 0x1d4c35c4a858322) (w 0x2a2612882c2950f 0x1a4618e869113c1 0x1a64388c7770e21 0x3a607482ac9517)) (q (w 0x1e5c4f085cf12e5 0x2a3e33c8a8d8dba 0xcca548c5130e8a 0x1cc3d44a938dea) (w 0x23b428a4a9580ee 0x2a662e78630952f 0x24140974a9b93c2 0x197432d8004953b)))) (q (q (q (w 0x197637983348cb7 0x1af254fc8fd0da1 0x2a8634c86bd8eee 0xa7452cca5908d9) (w 0x15e45284aa38216 0x181427e864494a3 0x19bc2698a30954b 0x2a9e083812e9463)) (q (w 0x198c330890f000a 0x198e3c186968cc3 0x2aa6096890f8dea 0x293a555c5ff0c7d) (w 0xc645344a4f8356 0x18b4318826b0b3a 0x4c454182b694d3 0x2abe0368130955b))) (q (q (w 0x116a558ca5710c1 0x19e44f14ab3893e 0x2712546c31d151a 0x157402c834106fa) (w 0x2ad63a2850e938b 0x2ade23685d505a9 0x20d433a864b1089 0x27944224ab986ca)) (q (w 0x123c2f286450536 0x116c22e83e9079a 0xd041c3844b135e 0x20fc2ae855f03c6) (w 0x5940b181889577 0x2ae255ec5db08b6 0x7f441682711576 0x6ac02c81e30bce))))) (q (q (q (q (w 0x102c55e4ab9926e 0x2aee02c8341071e 0x273c55ec3610a8d 0x17942278abf8032) (w 0xaec16083111576 0x28040d5855d0abe 0x9c41398235045e 0xe3c20183bd04da)) (q (w 0x16411b89c50682 0x2aee1548abe8577 0xe3c20183bd058a 0x7644e74abf8682) (w 0x113c560c019139f 0xe3c20183bd0bca 0xaec55f82bf0682 0x8bc11b826d138a))) (q (q (w 0x1642af855d1402 0x17542364abf8356 0x1b743958ab69587 0x2afc325860a956f) (w 0x8d450082bb0bd2 0x27141a0838f078e 0xc4215dc059046e 0xaec1c3844b1326)) (q (w 0x8d41178a010682 0x105c4ea42bb846e 0x1a5c33887490a2a 0x1dc24f8101025e) (w 0x26bc17b845b08ee 0xb3c2af83870896 0xd040d580591402 0x2714136822f1572)))) (q (q (q (w 0xaa456042f7846e 0x2aea338c2c30592 0x15042e14697857a 0x774227845d13ab) (w 0x1a5c16389cf0032 0x6ac2ae855f0ce2 0x9b41178a01126e 0xe3c20183bd0576)) (q (w 0x8dc4e2834105ee 0x243c09742bb80b2 0x1dc09742f7866a 0x24dc15d81fc8ce3) (w 0x1bea15dc0590356 0xc74523469793ee 0x3e4098490f8be6 0x184413e8a6c938b))) (q (q (w 0x1d143c483350a26 0x6ec10649cf8de2 0x29b64dd8a2893ef 0x143c08084d308ed) (w 0x1a543a3812d1573 0x12ac309878b0cde 0x21ac4c987e501ee 0xd0452b844b10de)) (q (w 0x2794437499383c6 0xe1c4c985cf0be6 0x264e50082cf03c6 0x296e4578a5b10dd) (w 0x1641a089c9071d 0x2aee0f18a569393 0x53430580e90bc9 0xf1c207840b031a)))))) (q (q (q (q (q (w 0xc544df87e51392 0x23c422085d50202 0x1cac3cb8a2708de 0x218426d89cf0cf2) (w 0x296c2f98abb10d6 0x6ac1b286291326 0xb3c2ae855f03c6 0x35a3cbc2bb1402)) (q (w 0x173c3094993815a 0x1e2c52dc2b5139f 0xcba3c5c66f0da6 0x191433783150de6) (w 0x26fc15a85f10da6 0x28c43694abf81ee 0x12ac07b82b5157e 0x27241c08a049463))) (q (q (w 0x1e5c32588709393 0x2afe53d89c8940b 0xcd4308827d14d5 0x2adc33c86f10f12) (w 0x22c4551810b0b9a 0x2afc20183870c96 0x1e5c2af81e306ca 0x1fda535c2cf140a)) (q (w 0x29ae53587970c96 0x1d1c2258ab905a9 0x19e433788b10dba 0x173436886d31546) (w 0x12ac51889bf056a 0x78c1b28a6b01ee 0x281414e87970abe 0x266415a42cf859e)))) (q (q (q (w 0xb3c53e466f8d36 0x251c28942cf8f2e 0x2a2c097467988de 0x1b7614a80d68da7) (w 0x21123cbc36108c1 0x23224ccc83509b6 0x17cc50f4a059456 0x52c0764a3189b6)) (q (w 0x216433a884694d7 0x78c167884f0c96 0x2a2e1c382bb06ca 0x216255bc3250c89) (w 0x2afe33a8ab98c96 0x2ae2545ca8b0bcd 0x211c42b84ab121e 0xb3c42989c90fc6))) (q (q (w 0x2a2c2f382bb1402 0x1e4c36c8a5a8577 0x1f8e24f8460859f 0x19d4427838713b9) (w 0x7f4323823510b2 0xb7c170885710a6 0x78c2f685e713b6 0x1641a083650356)) (q (w 0x272615d81270aba 0xccc4eec9610a29 0x2a2e04480d294b7 0x277a55cc7990d6d) (w 0xe1c2f685e705c2 0x157402c83410356 0x277e4e482af0576 0xaec560c2e10bd9))))) (q (q (q (q (w 0x9b432885c6958b 0x157c0d58ac503fa 0xd044ef838f0806 0x29f42f349df80b2) (w 0x2b1e0a7816a958b 0x7f411782370749 0x277c2f682e1149e 0x277e15d80590356)) (q (w 0x179255dcabb10dd 0x29f2075c15701d6 0x179c4ef89c91576 0x258e4b182b29393) (w 0x28da075c60b01d5 0x3a40c780eb0936 0x9cc138818d0316 0xb840fe8235046e))) (q (q (w 0xabc02c81ab0bda 0x141c24989ae81d7 0x102c284834113a2 0x8dc56081fc8927) (w 0x6ac07584930937 0x183415d855d00b2 0xe1c4e840eb9392 0xab450b44938682)) (q (w 0x118424f860e935f 0x24bc3cc83610f12 0x6ac26d846f0e56 0x4042f9834106ca) (w 0x170c2bd85951562 0x78c1c783bd0806 0x164527860d0682 0xe1c22589b28e57)))) (q (q (q (w 0x8bc11a83a50e56 0x17b41708a4f03fa 0x157402c83410356 0x183415d85090abe) (w 0x126c07582af1392 0x3ae15d80590356 0x1d34211874b0a29 0xcd41d286f91142)) (q (w 0x1fdc3dc84ab050e 0x126e46f818f032a 0x22c44f8810114b1 0x12542f2455f86ca) (w 0x60c0c580e908e6 0xe3a074c235023a 0x11041d289af078e 0x3a44f8855f022e))) (q (q (w 0x1641a081ab03c6 0x237c15785090aba 0x8d41178871053a 0x8bc24d827104e6) (w 0xb8452781fd108a 0x183415d80590356 0x3a62f680eb1392 0x3ae1dd89430e7d)) (q (w 0x29c54543a589ca 0x12563038ab688e7 0x11b224dc2870669 0x3a216cc2d91466) (w 0xb7c2f640e98c96 0x214c08e84928abb 0x124e07482bb0aba 0x276c16f8abf109d)))))))) (q (q (q (q (q (q (q (w 0xaec093836503c6 0x3a62f6849301d2 0xaee18782310625 0xad2074c0e90bcd) (w 0x25e416b430f92b2 0xfac2a243138666 0x157e1a384608927 0x179c0748657117d)) (q (w 0xcd2395c5e70c96 0x112c22e473f9552 0x171c1f385c08e97 0x250e03b820e925f) (w 0x256623685d10aa1 0x1e724bcc0bf01b1 0x195c2f449af8f06 0x26ce29685648bd3))) (q (q (w 0x18444e0c9c10ea9 0x274627684749393 0x4aa4efc44b08f1 0x1c43d6412b8202) (w 0x13dc32049f180ee 0x16642cd8980942f 0x28de2e885549467 0x1d52218c4310a4d)) (q (w 0x26bc3b047558f06 0x1d8e3bb8762935f 0x1492545c42d0a49 0x13b42924aa989e2) (w 0x131c2934ab1885a 0x1d7655c875c956f 0x1d5a55cc3650ad1 0xcc23047578eee)))) (q (q (q (w 0xbf60a682fc9577 0x188255fc3470a71 0x1442b24ac98b0e 0x1d3438983a09597) (w 0x2b362ec863e8e27 0x12567c5e10589 0xd406d466b8cd6 0x2b4e05e80d895a3)) (q (w 0x154a56ac2350621 0xe141da4ad78a56 0x2a2654482c495b3 0x5b237dc6fd0df5) (w 0x14ac2aa4adb806a 0xd5c0ee4add86d6 0x1d8256fc2c508ba 0x130422d47618f06))) (q (q (w 0x16241a9854295c3 0x2b96296856095c7 0x18ba31ac63511e1 0x16a45284ae78be6) (w 0x253c574c6430c82 0x19024a7c5a1092a 0x2bae528823b064a 0x2bb601a825303b9)) (q (w 0x2bb213cc41304f1 0x6ac0ff4aed8352 0xab60d682ac83ff 0x16ca305c5790c15) (w 0xd041c945b38aea 0xe461a083908727 0xe3a297c3450a5d 0xcfc1b1438f8682))))) (q (q (q (q (w 0x7f60d581fc86c7 0x1652100c1ab0401 0x6a40ee45958ae6 0x76e0d481da83bb) (w 0x7820efc1a903bd 0x15d44d641e18352 0x16162b58584935b 0x7c22c1c56b0b05)) (q (w 0x68c0f941f18346 0x112619d844883e7 0xdd21a7c337069d 0xce41bc43758672) (w 0xdde19c837686f3 0x167a0e1c1a10385 0xcdc1a6459f8ada 0x16762b6859c869b))) (q (q (w 0x71a0e2c1a10389 0x48c4b841c78342 0x11ce0cd847292e3 0x292a577c6530bd5) (w 0x15b45194a4b8466 0x199e33380049467 0x1232fc65f0009 0x19cc01640058cca)) (q (w 0x1996361822c805b 0xbba116c6c50459 0x1bac17746738dd2 0xbbe37682ee8d87) (w 0xeea362c7170775 0x1c741dd46e98e32 0x1bb638f83ba8dd7 0xf821ddc7210775)))) (q (q (q (w 0x1ca422443e18e46 0x1c5e39b84888893 0x175a244c7390911 0x1df42eb47198ef6) (w 0x175e3bf85d68e3b 0x1c5a339c7990ce5 0x1e3436147178f32 0xf863c683e08d87)) (q (w 0x1c62244c78d0911 0x1ddc34047198f1a 0xb63bb802c8d03 0x1a6a38ec7830e39) (w 0x1bf4355469b8e9a 0xbbe37e82ee8d57 0x1b12332c7850cc9 0x1e1c32f46c58f0a))) (q (q (w 0x8b63c3822c8cbf 0x1a12374c7870dd1 0x1e0435746858f02 0x1ace3c086b28d5f) (w 0x1c2237ec7810e01 0x1dc400247018f02 0x1bae3b886ea800b 0x1a2233fc7430cfd)) (q (w 0x1d0c35046898e86 0x1c0e3a187028d43 0x199a384c7430e81 0x1d0c37646678e86) (w 0x1a8e37786a28ddb 0x621e2c3c50031 0xcfc00c43438686 0xd061a08018867f)))))) (q (q (q (q (q (w 0x621a2c3450031 0xf2c00c43bf877e 0x1bbe41880188797 0x6238fc87d0031) (w 0x223c00c47219116 0x1ca643b80188e47 0x6239bc85d0031 0x1f2400c47399102)) (q (w 0x1d0e43d80188e83 0x623a6c84b0031 0x5c1e640198fce 0x1dc640383cc802f) (w 0xf32006c00d0799 0x20743b840138026 0x14be0d7852e879b 0x1bba1a2c1af0689))) (q (q (w 0x205c38f46ef8ff6 0x1c8641287208e3f 0x1ca2391c8290e45 0x200c39b4729901e) (w 0x1ce640d87388e6f 0x1d0a3a0c7bf0e81 0x1ffc3a647439026 0x663ef80188e9b)) (q (w 0x1dc60dd898b0565 0x1dde150829f0db5 0x1dee15c82b50372 0x10ec3bec357076d) (w 0x265c3a987708eff 0x4c00b88868ee3 0xb4a3c0c8d7001a 0x4a3c1c7a10dce)))) (q (q (q (w 0x188a3c2c4e909e6 0xc44161478784b2 0x1e362ee86071512 0x15ac12183db1301) (w 0x297a3ccc5370a72 0x11ac237844506da 0x28420f83e08f93 0xf862be84ad0692)) (q (w 0x107e279842d0a39 0x116c3efc44f067d 0x133c31347e788c2 0x20764d082b2900f) (w 0x183a418c10108f1 0x1d4c48385370b96 0x217650a83a29097 0xb0a43bc5ff0c81))) (q (q (w 0x40c52f487b854e 0x220626b89a690fb 0x4c2445c0e5028d 0x7a456b488f81ea) (w 0xbf615382fc934f 0x285609782cd041d 0x1b6a509c1031425 0x83416881bd0546)) (q (w 0x68c0d0820a8db7 0x13ec22884bc95e3 0x48407644bd8c02 0x52c1548af388a6) (w 0x1b0434e8a1495eb 0x454002868e942b 0x2bde083866a822b 0x2be603580630cd5))))) (q (q (q (q (w 0xb4a57dc9490a1d 0x1b2c33582a30206 0x6f40db81e703ca 0xb4a57ec211041e) (w 0x2c060818aff854a 0x2be65808af915f9 0x1c6257ec4d70a1d 0x84410782cb0a66)) (q (w 0x13e43c042cb825e 0x2c0e2ea82d28a67 0x1a1a582c6030c45 0x3fc0838b07800a) (w 0x4bc1088b01004e 0x1a743738a150262 0x128c57e4b098d82 0x2c2e01c836295fb))) (q (q (w 0x4b2586c44b1321 0xcd2587c10301de 0x7a42aa4b118df6 0x2c5657c83ba9627) (w 0x2c5e37386c115f1 0x11e426981011231 0x26443f94b1988ea 0xfbc3114b1b8896)) (q (w 0x23ee1bd88fa963b 0x1e024b6c4cb12d9 0x11dc58fc50109f6 0x2c8e07786669643) (w 0x1c8a592c1e705a9 0x2c9e46f800d0026 0x2ca6053808d01b5 0x2052569c08115a5)))) (q (q (q (w 0x20560d081a70a6e 0x25ba43ec10710f9 0x2bda4b7c8870246 0x4c4587812f01ea) (w 0x2466494891895ef 0x2cae3a787450dce 0x15ac2b8861111b1 0xfb401b8362965b)) (q (w 0x183a597c16d08be 0x17d41d24b318ae2 0x48c4cd4b338c26 0x2cd6280847a9337) (w 0x221a59bc5f70c25 0x261a569cb2915a6 0x13343c04b39893e 0x116c47d84bb1677))) (q (q (w 0x48c4434b3d8896 0x9943174b3f8242 0x11c1064b4184c6 0x1b0434e8063025e) (w 0x1b143b485849687 0x15ac12183d50b0b 0x90c2b58584968b 0x2d1e014853c8b0b)) (q (w 0x1c9621286c50e49 0x1c125a4c38108e9 0x28325a5c34d0cd6 0x81c16a4b4d8c92) (w 0x81e34e86e7025e 0x14da5a7c0290261 0x174c2aa4b518ade 0x2d560de820c96a7))))))) (q (q (q (q (q (q (w 0x1852598c56b1661 0x29d43074b578afe 0x3fa5acc57d07a2 0x1242aa4b07960e) (w 0x9941308ad68093 0x2d76200855096b7 0x1ac5a74b5f87fa 0x4bc06f866a969f)) (q (w 0x2d8610481bd0262 0x2392024c0470091 0xc541684b638a06 0x2d9e2d085c696cb) (w 0x2d1a5b4c52b0a69 0x106438d4b47837a 0xf641ee853c96d7 0x1cf407784b096db))) (q (q (w 0x2dbe38d86eb14be 0x15bc5a78a13040d 0x205429b853d0ba6 0x1a745a18b6d0b0a) (w 0x15c42b6862c840f 0xc642fd86308b0b 0x284e2958048902b 0xd1c5a1c44b08bd)) (q (w 0x2dc618a832e96db 0x18b25b9c0770741 0x2dd626e851307f6 0x18425a8c56b16a1) (w 0xc641974b778afe 0x29d653a861096f3 0xcfa583c0df160d 0xb341974b7b8072)))) (q (q (q (w 0x2dfe21183a296fb 0x2e062bf8a2516ed 0x832553c063154d 0x4c38f4b83804e) (w 0x185238fc00d002e 0x16843224b858486 0x6f40358210970f 0x2e2e22584869713)) (q (w 0x4bc0988047160d 0x159a578caf1041e 0x172c5ba4b8d8b42 0x2dee0d48b7a971f) (w 0x1672578cb8915e1 0x13743184b918ede 0x2e562fd862e9727 0x2e5e22e83e909a1))) (q (q (w 0xc1c5ccc58f1299 0x29605280cc9737 0x35a066c87b0475 0x251243dc0c1085e) (w 0x5c1a049458c92 0x1bb43b58582973b 0x1dd63ba859c973f 0x2e8613f82830d91)) (q (w 0x1ca25d1c6491735 0x22ac00b800d0026 0x144c4ec83a2974b 0x198c50d8af093b3) (w 0x2de2578c3350dea 0x24a43184ba78df6 0x6445694ba98de2 0x2d3c06f80fe95a7))))) (q (q (q (q (w 0x1dc42e812f0262 0xabc0ac8b3d113a 0x2e84344874f0d3a 0x14543a38907166e) (w 0x2e825d5c81f11aa 0x57c17584e50e12 0x1e5437d86ab065e 0xee42be83d70c2a)) (q (w 0x25045bc43b987f2 0x27ac10744e5966e 0x2df410647098666 0x4bc0988b07037a) (w 0x1bec34e86c1154e 0xd1c03b83a30e2a 0x1fcc59e8b43113a 0xabc24f84ab0a16))) (q (q (w 0x5725bec885103e 0x1a84333814901ea 0x2cdc3098ba10bea 0x1aac4838aa7161e) (w 0x2c3e3a787470d3a 0x1e5418b82a305dd 0x12143938613045a 0xee41d284250bea)) (q (w 0x1fcc587851507f2 0x235440f889d167a 0xa1c47188ad110a 0x1fca177c28304fe) (w 0x207c28a8bab161e 0x297a1dcc88511aa 0x40c16686c716aa 0xcbc553812f062e)))) (q (q (q (w 0x1e5437d869d0d82 0x10741d285f50c26 0xbbc03b83b907f2 0x235440f827f0506) (w 0x21b44718b7d110a 0x1d3a177c8c5115a 0x2d645994b559622 0xcd43798753120e)) (q (w 0x23545aa851507f2 0x22b44718b7d110a 0x2df65aa85149667 0x2eae0f2831b0e11) (w 0x21b446282ef1665 0x4bc081814685df 0x1bc437a86730cc6 0x17dc18b82a3065e))) (q (q (w 0x51c5d08af0828f 0x106437683bb0d46 0x22741a3807713b2 0x12843f98b3d1686) (w 0xabc24f84ab094e 0x2bc644288d5103e 0x6f45a7895b0911 0x40c2fa8a5f028a)) (q (w 0x1dc20c812f0dda 0x1a843f98b3d113a 0x2e8458786c716b2 0x207c13f82830772) (w 0x2a9c3a9888511aa 0x241c59b874f0d3a 0x2d54578850f0e8e 0x238c1778af10a1e)))))) (q (q (q (q (q (w 0xbbe43688ad118a 0x1c540a38ba1162d 0x1bb41dd83a30d46 0x12ac18e84dd0a16) (w 0xee603b84a1094e 0x2c243768b791741 0x27643d084190df6 0x2d1c016448992e6)) (q (w 0xf441eb81bd00d6 0x2c04553851514be 0x1b9c34e875512be 0x1e543c787910f26) (w 0x1b1c4c0857d0c1e 0xeea016c27f0506 0x286c3078af90afa 0x1bcc37a8903120e))) (q (q (w 0x135c01683330de2 0x139418e85f309ba 0xb457d8972805b 0xbbc2f98b3907af) (w 0x221446a881f10da 0x1912177c8ad118a 0x2a2456f44e58bb2 0x25bc3c8c9310552)) (q (w 0x24c441084d305d2 0x26543c0495b8896 0x11d423c84f9009a 0x25be1c1844b11f6) (w 0x11f256fc6fb065d 0x27fc28a4af18896 0x2be65d4832e93ff 0x260418c8afb8bf6)))) (q (q (q (w 0x2cce2518b1a961f 0x2dba5a3cb6d13b1 0x4c45c4820f008e 0x1bd43318a1b025e) (w 0x26025a7c077066a 0x28640664815902a 0x17141f2861e819b 0x13fc13787810b1a)) (q (w 0x16a4506863f09f2 0x17fc3248b9b019a 0x33647088d71042 0x2d5633186f5065d) (w 0x12a41dd8af795ee 0x221446a881f1636 0x137418e88e100ee 0x2c043304b6d89ae))) (q (q (w 0xd24373869d0e36 0x145442e874f0696 0x2bdc58d466180ee 0x23541dd8077103e) (w 0x2db4330841d110a 0x235440f84dd09ae 0xc7446288e1110a 0xa0c13f8b0e95ef)) (q (w 0x221446a881f1666 0x2c3e06688e311c2 0x22044818a1b1629 0xccc3d086f10dea) (w 0xf4c20c8b0f1622 0x235440f849f168e 0xc7403b88c5110a 0xba406688e315ee))))) (q (q (q (q (w 0x2bdc5228203024e 0xba406688e3063a 0x80c093889d10da 0x33257bc2ef115a) (w 0x49c4ad40cd85d2 0x24a458c495b8406 0x143c3a787450dce 0x24c444383831672)) (q (w 0x2084101844b0f22 0x21b4174895b063a 0xbbc06688e315ee 0x3360938203115a) (w 0xbbe59f8b1f08f5 0x83a3c8c9031231 0x1c441d1475d8eba 0x176c22c49198d32))) (q (q (w 0x14e4543820c92b7 0xde4543c52b03d2 0x2a9c1bc4af7873e 0x1a744d289a70e02) (w 0x1d3c3a2862b0e36 0x217428a86610692 0x135c26e807713fe 0x2c3e26587808cc3)) (q (w 0x155254eca9d05ad 0x7a429589a707fe 0x2c562258b489623 0x5c606d817101a9) (w 0x1e0258cc3810769 0xd8a58dc4290866 0x2c7e22d845d07d2 0x6440694b338012)))) (q (q (q (w 0xf1c060842f09a2 0x279e4f38a3e9693 0x179c325890f1141 0x180c3104b6d893e) (w 0x2db4500889e96df 0x2db642f844b08b6 0x332482c9051601 0x159a5b6c07716da)) (q (w 0x163c3104b898b4a 0xe7a310c23b1432 0x1a64388845d068e 0x11d40808365025e) (w 0x217c5cdc44b08ee 0x4c5bd4ba996da 0x2ebe2558a1e975b 0x341b14bb18fca))) (q (q (w 0x116c22e83e91767 0x2ede27d8501176b 0x2ea65d4886b0896 0x1e625dccb9b1141) (w 0x8145ba8539066e 0x173c2e982a303ca 0xb5c4408333034a 0x1d4c5dc831d05a6)) (q (w 0x1a4c49489030d2a 0x4bc33187490dea 0xcde22584770202 0x262419b8b9b1129) (w 0x18f42ec8562866f 0x15823ccc64b0b42 0x3a45cdc63d0bb2 0x1e6632587990b42))))))))) (q (q (q (q (q (q (q (q (w 0x2ba25dcc6e70ecd 0x12ac5234bbb864e 0x294e529832e948f 0x2ef626e84d70dd9) (w 0x832016c3b90059 0x1b0458b8aa716c2 0x9fc5d543b98d3a 0x137426b871a96c3)) (q (w 0x1b045d082ca9757 0x1e6c2ea82a30d3a 0x17e44408a0f0f42 0x2eac54884190e36) (w 0xd2c1a4887d0cce 0xc7454e81070206 0x1b0414186da8597 0x12a438a8b090dce))) (q (q (w 0x2d8420e86610746 0xc7454e81070206 0x1c5457b4a918596 0x1c0443e83b9037a) (w 0x135c5488bab0776 0xc7454e810709ba 0x6dc36d43b98596 0x1b9c36087530a72)) (q (w 0x283c3d0879b0ba6 0x173c4f246db8c62 0x41c16583b90db6 0x2d8418e8a9d0206) (w 0x297c482812e8773 0x2b7c3d046db90fa 0xffc20c8a0a920b 0x241444086330e36)))) (q (q (q (w 0xd2c1a486db1756 0x2e545d046db863a 0x1c543858b171252 0x1c042ce837914ce) (w 0x2ef45d583bb0ee6 0x2a4626b84dd063a 0x2c243a98205040d 0xe8c25487150e1a)) (q (w 0x135c548841d0cc2 0x1b6c0f48b6109ba 0x332103c3b903ce 0xcde5d48b6d066e) (w 0x19862d189b90acd 0x2c9a4dcc97d0d6d 0x2eda548c8df002e 0x2bde225850311be))) (q (q (w 0x13ec5da4b09863a 0x140c23c88df0816 0x24a454d4b178896 0x2ce42874a9b9206) (w 0x2c5c54d8745164f 0x134c5848a9d0202 0x20c61b288309537 0x2eda58bc5f3148d)) (q (w 0x18ca44dc44b1136 0x4bc34e859d0f42 0x11e438081010ede 0x1c521bcc36506f2) (w 0x10641bc8a6715be 0x1d2c44d834713b2 0x79c57b84d30896 0x2a6c0f48b0903ca))))) (q (q (q (q (w 0xcde19b8ba916da 0x15521bcc9610a1d 0x1d7629581e90eba 0x83c44dcaa1025d) (w 0x2a8624f850e9537 0x145257bc40d0c89 0x12ac2874b098842 0x2e56476851296db)) (q (w 0x48c5d4c38d08f1 0xf5e2f983d6976f 0xe0e1bd83831739 0x2e762f9831d148d) (w 0x59e1638aed02cd 0x2efe378890305a5 0x291c5e0c32f0b9e 0x2f1622589309787))) (q (q (w 0xcd21aac355076d 0x250419a4a7994f2 0xdec2808474978f 0x125c1a883829793) (w 0x3b422e89d308f2 0x2f1422582a90242 0x2f2c4cd87369797 0x200c435844b178a)) (q (w 0x2f3e04083b4979b 0x11741a883cd067d 0x11d423c84fb0242 0x2f462258bc9178a) (w 0x641a084bb0799 0x2bd43f88bca97a7 0xd445e947f1802a 0x2f145e8845d130e)))) (q (q (q (w 0x1fc63f8844b1792 0x1c8c18e879113c5 0x11e426981010242 0x2e743904bd188ea) (w 0xf0c2684bd38e46 0x2f2c4c389d3092e 0x54154812101da 0x5645e2850917a6)) (q (w 0xf0e225899b0fe2 0xd040d68a3d0799 0x15dc30b4497868a 0x125c00a82a91796) (w 0x266c5e883c312da 0xf0e2258bc51792 0x7f224bc31d0f21 0x1e462b2856104ea))) (q (q (w 0xed23f8c6631525 0x2a4e0408a3d887a 0xeb2297c5770a5d 0xf0a5e5c3b50066) (w 0xcca1e1cbcd0c96 0xc7424b8bcd8de2 0x1aee35d820e97a3 0xcde06683c3066d)) (q (w 0x179a1e1c1e90e11 0x182a19bc0cd066e 0x114c1a14bd3891e 0x143c4a4862c97ab) (w 0x2f66091872297af 0x29325edc5f30c59 0x2bc0b64bdd8b4e 0x2f8625083a497bf)))))) (q (q (q (q (q (w 0x2f8e2c684cb1249 0x35a5f2c9890199 0x18fa5f3c28f017e 0xb0a5f4c5a9064e) (w 0xb42444beb94ee 0x17cc18e8a4700ee 0xb61eb84a1094e 0xb416581e70db5)) (q (w 0x21d440682af10c2 0x229444880771152 0xb619b8be51162 0x20542878283169d) (w 0x1be4494895f1102 0x106420e832f0de2 0xee40f386db13b2 0x22a443a880d040e))) (q (q (w 0xc74452807716c2 0x2244157802d10c2 0xb619b8be51162 0x2182103c6510bd5) (w 0x2f406842cb866e 0x2bb42f182c68773 0xd441fa8ba48913 0x116c23083bb089a)) (q (w 0x21d424f84a70942 0xdfc5d246db9152 0x203c227844d0686 0x116c24f83d6969f) (w 0xed41a88359169e 0x1c43d7843d076e 0x22a443a880d00ba 0x19843ae88a696c3)))) (q (q (q (w 0x1c1c5d0804f06ea 0x10a437486ed076a 0x2e945a7803d07ea 0xd441ac81470e52) (w 0x1184351844f089a 0x129c25086db08b6 0x22a443a880d093e 0x20345b083d7072a)) (q (w 0x291c01688a910ea 0xb2c18e88a50be6 0x22bc5f288b1066e 0x2804066402d866e) (w 0x1cc5bf40cd805a 0xb2e1b48b5c828f 0xcde1a4857d0a69 0x8821bac3eb06c5))) (q (q (w 0x2d7c28943d783f2 0x19862cf85508a6b 0x1b6e18d81ed05a1 0x21f4383c1ef05a9) (w 0x2d3e36486c70cce 0x14d41fd83f70aa1 0x14d61b2839a87f7 0x35a5aec76d0b3d)) (q (w 0x170a5afc0d9005e 0xa1419a4b618b42 0x2f9627c847496ff 0x158a5f6c5a10ac1) (w 0x18a42b08bef8e56 0x18dc17d860a97e3 0x18de3b4858285f7 0x4425f9c35703b9))))) (q (q (q (q (w 0x108c2894bf58d1e 0x36401780b897ef 0x2440a0402f81ae 0x1c6638c879a97f3) (w 0x11825fdc6550c3d 0x161c30f4bfd8982 0x2b2e0278aca97ff 0x11aa600c36b1415)) (q (w 0x251c2354c038b9a 0x28743cd49478a1e 0x287625588f10be6 0x17ba602c0890281) (w 0x2141a14c078c96 0x11dc20583909813 0x46c09f4c0b88f2 0x50209fc07d032a))) (q (q (w 0x251a606c13b009a 0x2fca607ca1f0b9a 0x242430a4bf386b2 0x304605680da9213) (w 0x239a609c44d08bd 0x75c2a24a37946e 0x3a42b14c158b16 0x14b42a24c178ac2)) (q (w 0x306e04481369833 0x118260ec52d0a85 0xdac2374c1f97e6 0x28b6516850e9843) (w 0x19aa611c52d182d 0xeec3e481050212 0x255c2a84c258e36 0x255c2aa4c2788de)))) (q (q (q (w 0x30a61c083ac92af 0x2562615cc1f0589 0x18ba4acc8fd134a 0x14ac29b4c2d935e) (w 0x5d40bf8168985f 0x5fe221894682eb 0xcd2618c4a109aa 0x10ec2924b85970a)) (q (w 0x30ce085846c8a4b 0x2dea61ac52d0bc9 0x30de16482c30552 0xb740978077105d) (w 0x124424c845a9873 0x136c18e891a8933 0x30f62cb8c229877 0x289a61fc5a90c85))) (q (q (w 0x10ec28e4c4191fa 0x31161ac84609887 0x278a623c43f0a45 0xdf42b04c498ef2) (w 0x18f2626c5ad1897 0x112c4934c4f8b42 0xa743bc8a40924f 0x190a3bcc33d0676)) (q (w 0x31462d38a4189e6 0x76a4d5c64f1355 0xce45894c5384aa 0xd5c22e4c55867a) (w 0x316627b864298af 0x190a62dc3810765 0x189262ec5a70a0a 0x17fc5f44c5f899e))))))) (q (q (q (q (q (q (w 0x11dc205847898c3 0x3196265898698c7 0x57247ac19511e9 0x21da353c2b50d4e) (w 0x270c22d48778c8e 0x2e5e5cb845a9387 0x78c0d8827d0441 0xa7455182b3066a)) (q (w 0x17b44178c391092 0x17433b86fb00ee 0x30cc39a869d025e 0x2a8e08583390676) (w 0x24ba61ccbbf065d 0xa1c1994c678526 0x31ae1c0899498d3 0xe7a636c5f312e5))) (q (q (w 0x1c646364c6f8e22 0x195c2f347198be6 0x31ce24f890e98e3 0x118263ac31d0c5d) (w 0x19342f34c77897e 0x31e622584748c9b 0x15e23a805708ed 0x31ee091838908f5)) (q (w 0x222263ec44b00ad 0x11440094c7f9402 0x265423c847b080a 0x32060278055076a) (w 0x2eda641c12308f9 0x161c2a24c858bbe 0x159402a89de990f 0x11e2642c38d190a)))) (q (q (q (w 0x164c0ed4c8980aa 0xe7c47f8c329917 0x19dc15948ff80ee 0x323e27a851c991b) (w 0x2782648c073025d 0x30ca649c7670dce 0x31b264ac33b0672 0x192c4468c9789b6)) (q (w 0x22344448a271412 0xcec19c864b0ca2 0x326614e82b49413 0xeda64dc44b12d9) (w 0x13bc28e4c9d8852 0x327e227845a8a3b 0x16fa5b7c58716dd 0x9bc2e24ca18b42))) (q (q (w 0x328e08081388b8b 0x147a652c44f18ad 0x112c4e84ca789ea 0x1de62f987789953) (w 0xf9c22c85db0c3d 0xc7416943e787c6 0x42c656c29d1957 0x1de63bc888c995f)) (q (w 0x221432b85e71109 0x32ce22880569963 0x17aa1f3c3e507cd 0x114c24345eb85be) (w 0x1e44640856488a7 0x252c3194c818702 0x32de2258c56996b 0x1f1c16e882f019a))))) (q (q (q (q (w 0x32c443c855d0bda 0x192c3bc4cb988c6 0x194444487799672 0x216c65c88490bce) (w 0xcec26d87189973 0xa746588879067a 0x2624446471990b6 0x1c6665c88750e32)) (q (w 0x1cbc64a855d0f8d 0x223426d8c6d0f3a 0x21e438c88491312 0x216c65c88751962) (w 0x1de4424471998fe 0x1944444885b0aba 0x1de450488748ef3 0x179c658887910b6))) (q (q (w 0x19d60f486748ef3 0x282621c80af01b5 0x1de43e38aa310b5 0x281a38cc71910e6) (w 0x30f443f4aa38ef2 0x1d9c3d08c550c5e 0x194444485f3063a 0x2a8c066864b111a)) (q (w 0x32c443c82030bce 0x216c3bc87c70e32 0x192c446831d15be 0x312238cc85b0bce) (w 0x212418e85f3053a 0x192c16e8889111a 0xcec2f385ed0ca2 0x1c64417885b067a)))) (q (q (q (w 0x1c663248c60867b 0x11d219ec33d1109 0x114423b47798722 0x21262ef85428f8f) (w 0x177c2a38c530a85 0x21fe32a897e90b7 0x17fc2c386490c3d 0x25fe26084589113)) (q (w 0x76a551c0330279 0x2341d74adf84a6 0xef42168bdc875f 0x247c16a4bdd8c9e) (w 0xbf619282fc987b 0xa3c11d8a5114ee 0xe345ea4c49852a 0x17025eac47b08ee))) (q (q (w 0x189c18185a5051a 0x315601c81da98a7 0x7c2128c54304a2 0x7c62a8855504d2) (w 0x3400980170e81 0x113c3364c618fae 0x55e17c81568cdb 0x240c085891f05a5)) (q (w 0xbc411d42f991fa 0x31fe311861f04b2 0x2f923bbc7770569 0x46c4c74be588a2) (w 0x55e0ab8184931f 0x7122a4c5930a91 0x199c357810f164a 0x185264ac6c90d8e)))))) (q (q (q (q (q (w 0x241c4cb82b3048a 0x8bc11a830c9963 0xc7426d89b0861b 0x6840d282b29973) (w 0x32f648288f09977 0xeda55fcabf08bd 0x25a42354cbf887a 0x33062f182c492d3)) (q (w 0x207a661c5a11555 0x194440f4cc58bce 0x1bac2244cc5998a 0xd9451e88088893) (w 0x8342aa805d00ee 0xa1c35e87630f4e 0x209c4f086910dc6 0x6940d185e70c96))) (q (q (w 0xb7c3de81a70342 0x68640082dd0ff2 0xc740d3c6e10c5d 0x68c2f989e10d23) (w 0x33144118801034a 0x1e9c2d088268f4f 0x68440c8c230b2e 0x1ef46388811005a)) (q (w 0x331416e82df0ff2 0x176c23e402d88c6 0xb42f641a18c8a 0x17cc26d862c805b) (w 0x17cc26d8a3a8f4f 0x6940d18989104e 0x2044016880d1002 0x207c662882318e2)))) (q (q (q (w 0x6962118514805b 0xe3a3dec1f71711 0x265c65d47f9881a 0x207a404c02d0ffa) (w 0x1ff451c88271312 0x202436f8801005a 0x16845f8402d8346 0xd9420b83ac8347)) (q (w 0x200632985e68ffb 0x202636f89970565 0x149a406c09b0271 0x17345134811880a) (w 0x114a40ccb7507ee 0x17410644538232 0x163421b85c8903f 0x209e2258ae09047))) (q (q (w 0x107a51dc6491985 0x12e448a441f8c9e 0x1e362ff878c947b 0x2e021e4c3c917b9) (w 0xef45a44b81847e 0x2e265448c2a9693 0x2d62599c44f1665 0x2643da4b5987a6)) (q (w 0x14ac5154bdd9082 0xb407a8b229857 0x2eb600b8bac9647 0x263626789211319) (w 0x27c64f88a110f95 0x82a508c29d1919 0x7a45ad826b1372 0x37c33349b9934e))))) (q (q (q (q (w 0x14e416a80290092 0x265c3a98903056e 0xcf414e86b90d6e 0xb40f481bb0a56) (w 0xe5c1ed834c96b7 0x1d6c29c85370046 0x1c0c5ad820d1422 0x14ac0f485550d92)) (q (w 0x15b40dd829d1372 0x175a381c02d134e 0xd32223c5fd088e 0x175e1ed871b0dfa) (w 0x1c0c2eb84471695 0x14dc1cb83db0486 0xcf4508875b0a72 0x82c4d3856d1622))) (q (q (w 0x7a42aa820d0086 0x167a1cbc02d0a56 0x70415b44478ede 0x17f63278c468baf) (w 0x1dbe48188fd1879 0x26e6222810508d9 0x29cc2a94a1186d6 0x15461b5855094e7)) (q (w 0x230c38f4b118a56 0x163c18386268e3f 0x2d2e082846a860f 0xb525adc36b08d9) (w 0xb5261ecadd1772 0x71a623c10d054a 0x13f43c041c7847e 0x16bc3224c8d8a0a)))) (q (q (q (w 0x204640885209977 0x148a661c6471419 0xcb2263c437098e 0xc7414e8bbf977e) (w 0xb440238112998b 0xd641d74cc785a6 0x137c2708980875f 0x177c22f4cc9805a)) (q (w 0x144c1e9850e9997 0x29a60168a6887a7 0x1dea519c02d1465 0xb432d477b805a) (w 0x1601680048cb7 0x19aa32fc02d0cbd 0xb452f466b805a 0x199e016866694bf))) (q (q (w 0x1b2a364c02d0d91 0xb436346cb805a 0x199601686648d8f 0x1f22116c02d0459) (w 0xb408a47c9805a 0x20560168814822b 0x2e824c0c02d1301 0xb45834ba1805a)) (q (w 0x21f6016887c960f 0x30925a7c02d169d 0xb43bb4c25805a 0xb60168c948eef) (w 0xeca64ac4191301 0x1ad40f94ccd86b2 0x1bac39e4ccf8cce 0x334633386c88e7b)))))))) (q (q (q (q (q (q (q (w 0x334e39282851301 0x335644f84230f6d 0x170a66bc5b30b85 0x19ea66cc2550492) (w 0x1ac266dc0790cb6 0x18ca66ec1c50cce 0x4c3a14cdf89b6 0x338645c8017001a)) (q (w 0x2e82671c66b0775 0x33961978335062e 0x154a673c4b918c1 0x33a64d282d50ba6) (w 0x166c19181a71451 0x6ec15b41a783da 0x894018821e856f 0x23ae0d588ea99d7))) (q (q (w 0x12be362873b095d 0xacc15a802719b9 0x25de32f89768e77 0x33760fc838d0ac9) (w 0x33b626c84d50e35 0xb4a677c1e31571 0xe3a678c29d0216 0x1642b04cf380a2)) (q (w 0xe346414cf58ac6 0x33de0f48a289907 0x33e6086810f19c5 0x33ee63e844b0ef1) (w 0x1ae467ec9971445 0xaca67fc20b0376 0x6ec14e821113d2 0x3406085876e93d3)))) (q (q (q (w 0x30ca681c10b08dd 0x3382682c2d50baa 0x31542a14d07982e 0x15cc1198c558a8a) (w 0xd8401d4d098aee 0x4342354d0b814e 0x343e02a81fc9a1b 0x22e432b843f0b7d)) (q (w 0x15dc2b98575182e 0x344e261851e9a23 0x2f4626d810b17a1 0x345626d8c3b08dd) (w 0x8cc14c8d1111ad 0x2c0c6194233846e 0x158c10b85ec846f 0x8cc2bb857511ae))) (q (q (w 0x70e01381c2842f 0x239a119c98911ad 0xa6647e892911e6 0x259c2698b271171) (w 0x257c455844b13a6 0x331437c81010216 0xc7413e8853065a 0x8cc46f893710d6)) (q (w 0x2b043eb496791ae 0x21aa4b3c8d712ce 0x112c4554b27863a 0x195c45c8bd11a23) (w 0x33268bc5e70bca 0x179c32b88b917a2 0x20fc13e87d705c6 0x7a40dd8cfe97a3))))) (q (q (q (q (w 0x17b416f8bd099ff 0x9f44618cff10a6 0x85e41f8217119a 0xaf416f8d170fad) (w 0x85c2a28d090bda 0x9f42bb85730af2 0x1c2210bc96710d6 0x85c46b496780ee)) (q (w 0x28de1b58a36842f 0x85e10b823311bd 0xb42119c31518b1 0x27b41084b5396a6) (w 0x2f4602c8c8893db 0x28de47e89a5146d 0x32262bb85730a89 0x18ca684c9bb19e1))) (q (q (w 0xc7461d891f0f06 0x29ea68bc4db0216 0x20fc42981e914ae 0x17b417082df10d6) (w 0x15dc2ba8c17119a 0x31c445c483f8bce 0x199c35a483f907e 0x153c50741f183e2)) (q (w 0x136c61d8d15123e 0x1ad6085831d1a2e 0xcd45c08a330f4d 0x1d4c483892916f2) (w 0x1d1c3a284a10df6 0x144c4868a1f0e9e 0x23342f9888309b6 0x105c46f8577182e)))) (q (q (q (w 0x15d410b89890b86 0x85e50088db0ae6 0x15ce4358ab3121d 0x15ca441c4a11465) (w 0x236c10b88ab0896 0x85e4c48a0111be 0x21ac2f286b51a21 0x20fc3eb8579057a)) (q (w 0x280446d85f30bda 0x237c2ba8c17119a 0x230c64485771312 0xa744b14573842e) (w 0x15cc429886b164e 0x85c4618c890362 0x22e210bc98911be 0x85e2f382170cae))) (q (q (w 0x1d922b9c5e308b5 0x17442a845758e26 0x1e74397876111ce 0xcd22bbc4db0f4e) (w 0x6ec40e437986f2 0x246c48f87828af3 0xc74085871398da 0xa744048cf68f07)) (q (w 0x6ec15947d78376 0xf0e18e83c29013 0x340a41fc0530721 0x3c4671485389b6) (w 0x22ae15182d090d7 0x22e626e85990c59 0x11a2461c36516e5 0x23361b5844309be)))))) (q (q (q (q (q (w 0x8423b4c6650ed1 0x145246dc1b70506 0x237e20e83a307b2 0x246e36381e714bd) (w 0x19aa507c44514bd 0x184253dc1050212 0x1046824b278bee 0x1b22021c10b0086)) (q (w 0x235a5b9c31f0632 0x172c2a94217842e 0x235e0f48a368aa7 0x297a584c4a71611) (w 0xc5c3634b81821e 0x196c34180fc9913 0x28a410282b28d07 0x1bec3738677065a))) (q (q (w 0x331c002868e9a07 0x331e087866a8d1f 0x138423483ff17b5 0x17f627b85fc9a0b) (w 0x71e10681c7041d 0x2e0a688c1bf0571 0x6cc15c4b83803e 0x346e12182109a33)) (q (w 0x2b7a68ec5a115c9 0x16842b14adf806a 0xe7a690c52d1a3f 0x155a691c36d00ce) (w 0x43457f4d2583d2 0xdde0f4837695ff 0x298211dc2170475 0x85c1814a61842e)))) (q (q (q (w 0x29de10b8a768607 0x253a526c2171499 0x85c50c494f842e 0x2bae10b8aea9433) (w 0x4a006c2170019 0x85c00b4013842e 0x1e1610b8784802f 0x2ed2310c2170c41)) (q (w 0x85c5d94bb5842e 0x2fae10b8bea9767 0x31fa1c1c2170705 0x85c6404c7f842e) (w 0x314e10b8c529903 0x2eb2624c2171891 0x85c4754bad842e 0xcf406f8976842f))) (q (q (w 0x349e006874c91d7 0x1cda694c31b0d91 0x1c82695c00d002e 0x4c6934d2d802e) (w 0x162c2a24d27802e 0x5c37741cd839a 0x2fa45754d2f801a 0x30fe1938c3e9a63)) (q (w 0x2e8c6984d339432 0xc9c11d4d318bfe 0x3140ab818a9a6b 0x260c32241578236) (w 0xea2eec5dd054e 0x173c1594983814e 0x340098d2c9a6f 0x1cec11f832c9a5b))))) (q (q (q (q (w 0x34dc3094d398566 0x34c63248d309a6f 0x1e9265dc3271975 0x25123d2c18f032a) (w 0x3424a2c6491a66 0x5b40be83030516 0x342699c0a702d2 0x17c0974d3b817e)) (q (w 0xa34149823a9a7b 0x35060a6823a9a7f 0xc0c0b6816b015a 0x350e35681c482d7) (w 0x626a2c40d0c79 0x351e00680170026 0x34ba6a4c1bf0565 0x4c6954d2f8026))) (q (q (w 0x2bfc13381f29a57 0xc540c541f3988e 0x352e216852284cf 0x26025a0cb410659) (w 0x46c4434d4d847a 0x16942b14d4f822e 0x8ec52882fc9aa3 0x255e4ab8c3285fb)) (q (w 0x1e02619c10b0259 0x19545ff4d5389ea 0x11c647e84709aab 0x24e26abc1170e6d) (w 0xb2249cc0830236 0xdc433c4d5994ee 0x33262bf8cc89ab7 0x4ba6aec567119d)))) (q (q (q (w 0x246409747f18fe2 0x2eee5dd8aea9233 0x152a29ac4170a69 0x1e026afc58906a6) (w 0x35426b0c4e909e6 0x2d0210bc23b042e 0x100c1c94b41863e 0x159a6b1c3b3076e)) (q (w 0xdc46134d658b2e 0x19dc69c4c2789c2 0x46c6ab4d398df6 0x46c08b87229aaf) (w 0x2b5e6168ad69acf 0xb52616cd390f41 0x1da42c14d6983c6 0x298e1928a628ed3))) (q (q (w 0x325a6b5c42d0f01 0x149a495ca3f1256 0xb842f44d6d886e 0x35c60a781689adf) (w 0x35ce0d481ab043d 0x35d61b9837119c5 0xe7a6b2c3651ac9 0x30406c40218042)) (q (w 0x12d426287809aef 0x35e62038780896b 0x35ee0f7837314b1 0x334618b831b19a1) (w 0x2aaa694c3171a51 0x321a555c5af064e 0x25ca6becd550bb2 0xa745ff85f1185a))))))) (q (q (q (q (q (q (w 0x34cc6ab4c2d863a 0x321a699c0951006 0x26941cb4d7f8352 0x35ee0878d7a9b03) (w 0x360e0f3836d14b1 0x15840f1836514b1 0x104c5174d858ac6 0x36022d8c5b10822)) (q (w 0x14dc3ad87510d82 0x1d4614e852b0376 0x1dea3fcc7f90f21 0x168c2b3477b9a32) (w 0x30e061823a9b03 0x151a6c3c085110d 0x15926c4c35b03b2 0x26c1114d8b80aa))) (q (q (w 0xdf42b342239016 0x363654182b89017 0x2a426c0c37d1b01 0x8ea6c7c5a10b46) (w 0xc9411d4d918b1e 0x365614789789b27 0x361a620c3651881 0x168c6254d878122)) (q (w 0x365e13685c09897 0x365a6ccc5ab0b7d 0x25d454c427584ea 0x365e0f18d649533) (w 0x18c431683191465 0x34d61928d349b37 0x144a6cec36b0ce9 0x18c0974d9f8836)))) (q (q (q (w 0x188c55583029b43 0x36960d982b29b47 0x221a54cca991491 0x43c6c14da780fa) (w 0x208e32a88229b07 0x35fa2fec1990bf9 0xcf44bb4d7f835e 0xbf653b82fc92ef)) (q (w 0x16c20abc00f02ad 0xce46ba45b18b5a 0xe00181f29aeb 0x34ca0f9c1bb072d) (w 0x161453443978322 0x133c2b982c294d3 0x6b42ee45738612 0x55e1e381568bbb))) (q (q (w 0x1582310c3250c41 0x180c6c84d338806 0xc0e18186230c4e 0x7ca301c0730261) (w 0x354a313c9a50d7a 0x30fc1814d5389d6 0x36a604283b49b23 0x25122aacbb90aa9)) (q (w 0x188451d4dab89ee 0x188632485ff1556 0x1a4a4a6cb1d1299 0x2a6419749bd937a) (w 0x255c2e98a589533 0x1c43f849578216 0x16a41e68aea8fe3 0x2c763238a0d0b4e))))) (q (q (q (q (w 0x36b651d82711a41 0x2fc26d7c0890271 0x4ea6d8c52d0b5a 0x354c5454d579aae) (w 0x354a25ac4c5096a 0x12d42938521086e 0x354c29144b5832e 0x1d8c5a944c58326)) (q (w 0x148e39a87310dce 0x23f43318043025d 0x2d4e37886f51206 0x3062213c427194d) (w 0x314a128c52d04a2 0x19546bf85870992 0x2864582823a8993 0x6bc68f8828960b))) (q (q (w 0x341a24ca78356 0x22ea68fc013002e 0x28044104d7f9402 0x36d650087d89b67) (w 0x280a6c6cd8d0261 0x1614479862d16ea 0x17343a787a107a6 0x6ec556462d8676)) (q (w 0xb8c1034a0380ee 0x41448b812c955b 0x113c5354917888a 0x23de47b812c94d7) (w 0x344415c81c10eed 0x36de5b9832e9a23 0x150c12a8619183d 0x18661ab89f30bce)))) (q (q (q (w 0x21fa6dcc27f1301 0x21b2128c58704a2 0x1e1c492487f9402 0x206428947878bfe) (w 0x12e42658c609033 0x36ee060818a924b 0x3626dec52d13e5 0x36fe060818b080a)) (q (w 0x87c675825503c1 0x2c3e25c8b0e99d7 0x28ea137c26f0475 0x247c15a4dc198fe) (w 0x1a54349899711fa 0x20044364dc3825a 0x14b40e98abc9b8b 0x262e1a5898a9b8f))) (q (q (w 0x34aa6e4c3e306c5 0x176c5fd4dcb86a2 0xcca4b6c58d12da 0x365c4b44bfb8502) (w 0xcd23b7c8530ede 0x3262429c2b9047e 0x37366198695132e 0x133c6d14dcf90fe)) (q (w 0x23f4494876e9b47 0x6223b7c4db0216 0x101c202827b1a82 0x1dbc4a8885884f7) (w 0x2004428812d0d26 0x21fc0858dcf10aa 0x289a6e7c7d91a83 0x333c1b285d7153e)))))) (q (q (q (q (q (w 0x43c0f182690ace 0x15346568a3915fe 0x165c18e829d067a 0x165c61187d1061e) (w 0x136c14e88f30c66 0xcca187c203063a 0x15342eb8ccf04c2 0x30b43e84a9f867a)) (q (w 0x80c26d833d153e 0xc7457f86770df6 0x28e4656810f053a 0x2a8418787a10dce) (w 0x136c187879f12be 0x373c40087cf155a 0x194443f8d410f86 0x249463f430f9b9e))) (q (q (w 0x21dc66183270b5a 0x191c2ff87bf09a6 0x143c24f8dc0924b 0x1efc36c895f1556) (w 0x1f0c14e82b50bfe 0xc3c3ee89250c8e 0x373c43f88010f9e 0x177c22d430f9a82)) (q (w 0x4c00b833e8c8f 0x1f0e1b0835d079a 0x2ecc00b834308bd 0x24961e68013001a) (w 0x11a254fc28d19d5 0x2e4219cc3390676 0x11bc4b487c907fe 0x1941b688f887ff)))) (q (q (q (w 0x2a862af89d88f93 0x1f22555c1091b41 0x9ac47947c98212 0xffe1ff896908d6) (w 0x133c300844d14fd 0x314c0fb8a9e92d3 0x132632a84c90606 0x131253fc10b1971)) (q (w 0x20244624a9f9ad6 0x22ec264884104a2 0x265c39987a114fe 0x32b436f86e50dce) (w 0x3dc41087f3099e 0xb9c42a810b053a 0xb2128c86d061e 0x2ad2016c1bb0366))) (q (q (w 0xf341a042e789b6 0xd641a8844f089a 0xedc22d837d070a 0x6ac1a144c9876a) (w 0x177c22785651596 0x116c2308033074e 0x280412844c98992 0x29fe18e8d0884a3)) (q (w 0x32b461d86e11361 0xffa4d8c4db063a 0x2e821ffc8fd1252 0x2ab619a832f0632) (w 0xb255ac44d0f85 0x368a016c33d053a 0x238c3f986490bfe 0xc3c07b82511042))))) (q (q (q (q (w 0x2e54097430f9402 0x2e562828cc29723 0x13f428284cb1a4d 0x28ec6278be918fe) (w 0x1ffe2ff87ff0c92 0x946128830f10b2 0x7c187c33d0d05 0x2ece2228d0c8d07)) (q (w 0x2daa0b5c19102d5 0x2dae1e9851315fa 0x11aa128c2510fb1 0x23ae18788eb088a) (w 0x34a128ca0104a1 0x101c0094c2d817a 0x43c5924c5387c6 0xd0c19f897e964b))) (q (q (w 0x4c0068017079a 0x149c4088a3d086e 0x65c293c6550982 0x1dc24bfc2511023) (w 0x1b2c3ba455f8abe 0x1dd607d86668ee3 0x22ea65cc5871831 0x20224bfca0112fe)) (q (w 0xa74404496592ca 0xd5c4248c569987 0x3ec2eb48498b0e 0x343625c8c1299d7) (w 0x19be07b866f0259 0x2afa693c29d0216 0x62a55fc4410ba2 0x2fc6df818313de)))) (q (q (q (w 0x27be0858a648307 0x2272532c32518b9 0x8ea6a0c7b500e6 0x251461f8b0f14ca) (w 0x20845f18ba3191a 0x299622685e4928b 0x36860d681af079a 0x8ec1a182f30bc9)) (q (w 0xf3400b800d0026 0x28ec62e84fd0a5e 0xbce38c85ff10ee 0x36841e385051639) (w 0x1e1c31182f318fe 0x1c645f185ff1112 0x1c662d38b9485e7 0x1b0433b8b83056d))) (q (q (w 0x6ec3a88c2f0eb6 0xe823a8c1e9053a 0xa7433746d38da6 0xb542e885548cdf) (w 0x35a42b2455594b2 0x21de03987b88f0f 0x2f8c179871919cd 0xbce2f587dd0bd6)) (q (w 0x1c660d781a31035 0x255e4ab85d50aa9 0x2b7252cc4e9189d 0x141461f4b1d83d2) (w 0x2e2458582c4972b 0x248c5fe85e30b1a 0x14e2585c4c115c2 0x24925c4c1bd0696)))))))))) (q (q (q (q (q (q (w 0x30be51e89230b1a 0x7a44abc10b12ad 0x7a41b5895699cf 0x323e2168c8e9ad3) (w 0xd0a617c4c1185e 0x19dc66143cd879a 0x17545ad4da18ece 0x23f41b282369b47)) (q (w 0x78c34985671206 0x8de0858a9d025e 0x364a183c3071609 0x1ffa582cc5d172a) (w 0x107437446218c42 0x128c3768ce48fff 0x144c28783d30832 0x107425485149b27))) (q (q (w 0x370613f83329b7f 0x2d141084dcf8636 0x6f4037853d0746 0x1bb41a48d230cce) (w 0x4e42278c088747 0xba29ecc4508b6 0x45c19f4b458182 0x311429e84610236)) (q (w 0x374629583fa8a7b 0x37026e9c4cf0a79 0x95c0174dc1863e 0xa3c11d402f81ae) (w 0x95e5d9830e81af 0xeda6eac0c10311 0x12240b64dd7812e 0x1cf42584489965e)))) (q (q (q (w 0xce45d98cc68963 0x1ae035888e8673 0x1cf649488fd1031 0xfdc3ce872f144d) (w 0xfde26d851316ea 0x1bfa40cc2830669 0x63c6e946ff8cb6 0x2dd620e83ba911f)) (q (w 0x2e02663c027061d 0x2c444654b81821a 0x9a45ae4dd38ada 0x374c5888add0dd2) (w 0xe6c011834e9ba7 0x1bf46764dd98742 0x119c3c34dd99bb2 0x3c4335446786ca))) (q (q (w 0x10ac6bb478781f2 0x36463248d909bb7 0x1f4a1d8c3570761 0x6bc4f94ddd84a2) (w 0xdac5334ddf8352 0x25b6260896c94cf 0x2a02119c5970465 0x1441d64a81889a)) (q (w 0x2c0c5ad4de1876e 0x199c5c087069607 0x1c1e18b8d290d8e 0x378e21484330019) (w 0x7c25a5c4451695 0x155a0f8c36b1422 0x155e4d28959059a 0xe3a2a8c9af0aa1))))) (q (q (q (q (w 0x26be2b0856300b2 0x2abe5918aaf0ccd 0xb1a6f2c0df061d 0x368458e4de78a82) (w 0x234c3a888c89b43 0x233c6d088548ea3 0x37a644e88c51082 0x37a23ebc31d0fad)) (q (w 0x19244714de98bce 0x227442088cf1b3a 0x21fc6f486511176 0x37a624f8a4490ff) (w 0x26c26f5cd691125 0x26940f84ded8216 0x194036874511fa 0x7c61b58a0b0a26))) (q (q (w 0xa24366c6650d99 0x37c614c89e29bdf 0x195440885e70fb1 0x179c4204df390fe) (w 0x35a46e24df58caa 0x37166f9887f1bea 0x21fc6e28801119d 0x3714400889c9b8b)) (q (w 0x17ac3e0487f90fe 0x19d44364dc59082 0x22ec4a28df391c6 0x37d643f8dc506d6) (w 0x1f3c17986750f89 0xdac6e28df50bd6 0x339c43642f390fe 0xbce179836b1082)))) (q (q (q (w 0xbca33ac10b1a29 0x37cc42042f39402 0xdac32886491176 0x280446742f385e6) (w 0x371620c881490ff 0x300a179c2f310fd 0x136c08586b51876 0x21fe18c89808d6b)) (q (w 0xbcc601ca011139 0xbcc32a8c2f05e7 0x313c5f18c8c85e7 0xc744b14c2f8bfe) (w 0x6ec4368df3853a 0x238c46288551beb 0x30be42082f3185e 0x236a6fbc31d1485))) (q (q (w 0x286c51388150732 0x18b420c88fd1252 0xf4c37886f50df6 0x37dc6c98afd0a26) (w 0xe6626d830704be 0x43467288810745 0x1b043a989290e1e 0x1d143a48b2b0df6)) (q (w 0x143c1fa874f0e8e 0xc741cc849f161e 0x208446a88850c1a 0x21b426d898d0fe6) (w 0x23142a6894511c6 0x22741798c2f1082 0x17e440a43999176 0x37d446243a394d2)))))) (q (q (q (w 0x1d4550462d9082 0x12240c887b50846 0x227442084cf0612 0x37041d1474989b6) (w 0xd9c1d1c6fb1252 0x282c3a787450692 0xd2626d851313b2 0xe8e3a783a30e89)) (q (w 0x23f41ff833910d9 0xeec5b9832f0de2 0x10741d18afd0dda 0x6f40db83490832) (w 0x2354462884109b6 0x9fc6e241b7910a 0x236c6df851315fa 0x24a450d895f0422))) (q (q (w 0xce637886f50df2 0xe8c57e86ed1b6d 0x136c1a48419083a 0x22140db83391032) (w 0x136c42088c511aa 0x238c18e886c836f 0x257c5c08b6a8673 0xcbc37886f907fe)) (q (w 0x6dc037833910da 0x210446a88850a9a 0x1d243f988e309b6 0x2154471889d05e6) (w 0xe6432488e30c5a 0xdbca011176 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,93702598165064096694992915),(2,1805979735667294212),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,702641815212294172),(16,12101392913613734584325),(22,421967749017621098016838501415330152333316),(23,515044718533180521813973803150),(33,103374594950219900188172295),(36,1612345298024325127),(43,122060220809351),(53,1261030437598470149),(82,45199187730642313031055823870435065860),(97,837764099563708551),(102,8412530502476195242009),(107,837766849014022289),(116,1121523314164293729),(117,12950091770787864870978),(138,25994340335139282386731012),(149,1261090910469521416),(159,101165338599559),(163,12101501001654058819601),(171,8191286701821307068551),(179,564557484106178380711456907418),(181,9335043388883439165585),(184,7674638251220450508936),(186,1004423673720004748),(191,3579091739248268337174),(193,42207532655818064223487422742362464392),(208,77077802650529023699435670),(209,140204444541154),(210,1585320401322975249),(211,4686022490505305563183),(219,9335079445170799050839),(225,10773132750418941878293),(226,10773348923201055662084),(227,732948758531360015135107252228),(230,125909249401001),(234,828761848849604741),(237,810742502202318980),(238,1026915284316102788),(239,1026919682362613892),(240,1026919682631049348),(248,140212620182001502745039476981979731525657),(249,7261835529744121302002566739337220),(254,95668787273862),(255,126455112851590),(256,126455515504774),(259,16980582584),(267,8523413677835724071074),(273,828755251108716616),(278,1769972931565568044),(281,1153061707439792191),(283,71939609054679745840750600),(285,102266259734690),(295,140753461969069),(296,1139537711398584407),(299,6936816843472422781061918690951172),(307,999887088273965119),(311,860289795288826018),(314,140753327480999),(316,131401304367238),(317,34730280319139297086324912641604296846),(332,124826276812127629019258942),(342,102266662445202),(344,1387138925356941332),(347,11363649242107862130708),(349,138551150149788),(357,13208332681420103868489),(359,1927609366165757972),(364,215426352397781691466688806934),(371,1855552871975321687),(374,155039394127890),(375,1117010918779699332),(377,9335088454569077047383),(379,26389956968456),(380,15237433991081979469849),(381,1157563659545428159),(382,9408654724793481052317),(385,9445872497402972487837),(387,9445872497403442348194),(390,138551150149807),(391,1033125766064871882756),(393,279253416688271382),(408,436900846270660656),(411,13134644785966536564809),(414,67),(415,887298196832829572),(416,896305396087570564),(417,950348591616016516),(418,124804368744580),(422,1459208065542299652),(423,1459221259950268420),(426,936861435924906117),(433,1026932878649892996),(442,1067478469435760772),(443,807160482324201356930176049158),(444,53332622934064),(449,65894390187793823386845316),(455,963883583378350214),(456,1035941177416278150),(457,1035945575865442438),(459,626464157034187869881665462326),(466,311992929939422362203222278210),(471,936859236700397701),(472,1031438677367636104),(476,6493974569610130817159),(477,15053020595190753755202),(479,923326993851793540),(481,4685936895723636596744),(482,932334193106534532),(484,1148556458747240655),(485,986377388634980484),(486,65894242622850078675615876),(489,193520556818509),(491,8523188488507969568903),(496,126035128835749417312296977),(499,140754468610253),(507,106390158148574576292544591),(509,13209454080476299665487),(527,140202833838287),(531,1013430876330598560),(536,9445746396615486808224),(547,1783494729120989230),(548,262470492332655769768214151186),(553,1040449724912705683),(563,767592648161374726387134816306),(568,15237433991083321770006),(569,7674552683927042113669),(579,1040449725517078678),(580,564567156213756615689453699229),(585,1031448573240713380),(586,140203706269883),(587,1860056471401062422),(588,1794203),(589,21475172369),(599,262472305979671133941301526556),(600,307041169708493860410606764060),(602,1153060609472602265),(606,139102919516317),(610,77380403053827703516528797),(611,9445746397714998100125),(612,127008358662345),(626,1148548762098712766),(654,9445881507354093740240),(657,12654930343813439741990),(658,1153045214564786336),(659,16980385952),(663,15436906723),(665,9408956492909435797708),(666,1477295590097887300),(670,990902429813047449),(676,8449626711987856973988),(680,14130701413051953504329),(681,1612356293946564646),(682,31133049903827740552118294),(683,124825649622825273462874167),(686,16711590041),(687,1878121997670981673),(697,139100570427549),(698,1616836251590639624),(699,38388006954235494054682697),(700,454892702778392617),(705,1639370194458083372),(706,210015244607582),(714,1135037413527748780),(718,1648378493358686254),(719,1648386740299874350),(728,1076487318427402390),(729,1144045712428351662),(738,9445804952206936891567),(747,11363649242107861958661),(750,9408839381174900383916),(756,16711950520),(757,140754199945369),(766,140202833838225),(769,1261048029516038161),(773,1144052860663316666),(779,1157564207623454898),(780,9335174023513498001576),(784,1148557008703864884),(787,8621046651157975999391358970568708),(794,4686036011753105244222),(795,1747456585514975276),(803,1859804),(806,17114800353),(813,1751936540138848260),(814,3407920),(815,1769950938648330244),(816,906280312266797301755026128942),(817,3449113),(818,1751958533056086060),(819,1823994134176776196),(820,3318039),(821,1842008532686258180),(822,99516138307731),(823,247727118509875222),(824,1261048030589820950),(825,15237560078127449128986),(826,4685909891719534927897),(827,3547445),(828,3579091736498750930966),(831,3318029),(832,3481873),(833,1033125766064871907334),(834,3252501),(836,3318037),(838,3252503),(839,51509329287318229683920247373133037572),(840,1400689311288770615),(843,176480005865564),(845,3514649),(846,3547417),(848,3318043),(849,3350811),(850,2629917),(851,3394439627832545198100),(852,3514653),(853,3547421),(855,3252517),(857,3252519),(858,4685936918815998140441),(861,1589797059492626440),(862,3481897),(864,3547433),(865,15385134030717125541914),(866,14352044320389790793794),(867,1783483730447679532),(868,1819512527466643500),(869,1842030525603495980),(870,1373656164356964396),(873,2951807853050911178760),(874,169882936098908),(877,1396172513025081391),(878,7674624745369370738828),(880,3137847),(883,3547447),(884,14499618272979467206722),(885,14794766178158820032578),(886,14942340130748496445506),(887,756685010740740136),(893,3547457),(894,3252549),(895,1463706163987136516),(896,3252551),(897,886396201694690895436865437737),(899,3456759802611396243639982158753626492445540356),(900,279249567927812104),(903,3449161),(904,3481929),(905,38388006882169101574660118),(907,124826092304153396034289690),(908,140204443983974),(909,14610298737421724516418),(910,1896082519909613618),(911,1026940575633997924),(912,1134987379439861884),(913,1143994578694602878),(914,262470492148165809933201719312),(916,963850593599782998),(917,1121523314164293758),(919,3449175),(921,3514711),(923,80273342496822),(924,1035908187637710950),(925,6247229765881803170348101124898822),(926,124834577955048839111696463),(927,26389956968468),(928,684627416702812184),(929,1008886589873487968),(933,1761476),(934,810728206269186100),(936,628943061603883831368224251945),(937,3416421),(938,3449189),(939,3481957),(942,31133566412661804285370376),(944,3449191),(945,3481959),(948,32947139744644019507281964),(951,124830113842983000930181145),(952,33551602663459632861003820),(954,122406174444905658178486278),(955,6247244621162274576897000062631940),(956,69521425950599287018160262),(957,762603103169222970812420751366),(958,125908041670792),(959,125909182521480),(960,136354073264332),(961,4686035996358532849689),(962,1148541615004549255),(963,15089733919008555704326),(965,1878069770264682516),(966,1148555906038276252),(968,1040455772025454726),(971,15369732229),(972,1148554809681100897),(978,88520953921552),(979,14093884498193632993367),(990,127006881996969),(993,125908712800453),(995,122060489285782),(996,423386198627786759),(1003,4685936921012873895977),(1007,950367834143244420),(1009,1605725),(1011,120957151789188),(1016,2287612460463764455441),(1020,72241841135667323954593926),(1022,110514072592455),(1023,973052910991602402545413726274),(1024,16980582625),(1027,1153060608666992797),(1028,1387164214124494889),(1029,1071983718800367782),(1030,905316444572688534),(1032,16980385945),(1034,63473212927221098099327446318045315116),(1036,21475205161),(1038,29140413972516),(1039,1333140808999944228),(1041,139103322087600),(1043,16980386007),(1045,101715093651496),(1048,118211593429015),(1055,1035941177416278159),(1060,16980418761),(1061,15385147566807594008612),(1065,1441321209106374676),(1069,8449559153044570308740),(1070,3579082725450735714312),(1077,17614096554156082120614521895129235460),(1083,9371594577064925274121),(1085,932341890627543180),(1086,14647012062339038109700),(1087,2576128490155799620174094440710188),(1088,1720444883154198590),(1089,21104030009139818081447655068085469228),(1091,136349240836228),(1092,140204712960220),(1093,1270064574820999191),(1095,1139521217516249241),(1101,163279154626568),(1109,1396149973305188390),(1116,14093884496543895789647),(1121,12101960372664676982809),(1126,12618144960200965808201),(1131,124825391327875845084078121),(1133,1333121018059104264),(1135,12987985061900783788040),(1139,12618036868861838114889),(1140,12618036870511105556559),(1141,6936816843472385887573771271847940),(1142,2892057),(1143,3579091739243838603272),(1144,1720444885033271358),(1145,1720444882952806462),(1146,110511187476625),(1147,3468379737509561810964),(1148,3468379737509561810952),(1149,1148536116574019785),(1150,3383639),(1151,215426352508498191853126230041),(1152,31133308234815862963617800),(1153,3383607),(1154,3137598),(1155,3416445),(1156,563009333559525456),(1157,1589839396126687324),(1158,4612235513113774637133),(1159,69827377725495),(1160,130857387319462),(1161,1153061708313116883),(1162,1802459),(1163,423386195406520339),(1164,2951807851951399550984),(1165,17613609726801645310645872814238875652),(1166,1116976829422428209),(1167,1540282755446104086),(1168,2056412),(1169,140754468831452),(1170,8412706209390170570952),(1171,17114521753),(1172,3383679),(1173,4686035998008136097847),(1174,846764701413171340),(1175,140753461944496),(1176,14094508165),(1177,1387137825643929625),(1178,1387154318519672857),(1179,16711590057),(1180,1013411082570768519),(1181,1612349146651205702),(1182,3416349),(1183,2892061),(1184,3121473),(1185,10920801280799883444249),(1187,3579091739247999860758),(1188,3137889),(1189,210562987049040),(1190,9445881522749269713084),(1191,9445881510652762488994),(1192,17114833145),(1193,140202162667670),(1194,17114521750),(1195,3800421130838347137049),(1196,15237506057473788264470),(1197,16846127300),(1198,3579091739247999860806),(1199,3514721),(1200,2892097),(1201,34088417640484),(1202,3726521555206640369705),(1203,2693503884329522348057),(1204,139103120875677),(1205,2892085),(1206,139103322087625),(1207,1148554258851373191),(1208,140202162593927),(1209,1720444884831944759),(1210,3137857),(1211,1992356458997280194564),(1212,7674638264415596716168),(1213,14765629641),(1214,1860020734655873062),(1215,1139537711398125655),(1216,262470492037476332793191841836),(1217,7231862353554427674757),(1218,103366442524819),(1219,1802455),(1220,2089209),(1221,13134536684179162431493),(1222,140754468380829),(1223,86321931550855),(1224,16980263069),(1225,62870636653085369849487502),(1226,112713432350856),(1227,3416373),(1228,9371909852130196578344),(1229,118211594494087),(1230,13758963869),(1231,25703202864),(1232,2531376),(1233,1013396238090027144),(1234,3383655),(1235,13208364209366676987945),(1236,1153060608801546448),(1237,140202833739929),(1238,1144045712428294318),(1239,8781690634858846077128),(1240,4685909891718528278550),(1241,127008962560166),(1242,10478313637148706897932),(1243,1153052358303129765),(1244,1540278906014343187),(1245,2547774),(1246,1265541735216627734),(1247,37783433305389451108917273),(1248,3121509),(1249,1720525),(1250,1261037034399662085),(1251,1017935026519163058),(1252,196271215165548),(1253,112713432334472),(1254,13758963848),(1255,208915598639155),(1256,1013428127752904902),(1257,14899929238),(1258,8781681617762845589669),(1259,4686035995256873697318),(1260,3579091732649990455304),(1261,1121498015665127448),(1262,176478126571600),(1263,14430027926),(1264,1396185707164614694),(1265,3375166),(1266,69822679760934),(1267,69827377725502),(1268,3726490030009114501128),(1269,2629929),(1270,26391030824968),(1271,10330568524684251570193),(1272,900803498021822473),(1273,125909249630372),(1274,1017933926738911410),(1275,10920927384338228887560),(1276,4612235508163019161636),(1277,37783433305389451108974621),(1278,274854729019115366590001463342),(1279,3579082725450735730696),(1280,2072825),(1281,30528070408622419048865812),(1282,881490083173019089726008107049),(1283,136901278630040),(1284,7563957791726800871560),(1285,3579091732649990471688),(1286,1153061709319880926),(1287,14647106653327127003140),(1288,12618036865012607426579),(1289,1612345298225651719),(1290,130868544510761266101559304),(1291,1153061709118447806),(1292,1139514621721690274),(1293,3449129),(1294,4686035998008270110749),(1295,563017030140936284),(1296,563017030140919888),(1297,169328482099236),(1298,1603349094557589540),(1299,12618144956902162448454),(1300,1396149973036736550),(1301,13134536697924198768681),(1302,4686022487209388245054),(1303,9371945884229978734734),(1304,572025878663102551),(1305,314470321470415540720478142508),(1306,10920927384338698674214),(1307,15237474527328594370598),(1308,1396185707164639270),(1309,140204712976574),(1310,2072795),(1311,208915733127260),(1312,9445881514501254799550),(1313,2891838),(1314,53332622934078),(1315,563017030140674077),(1316,34088417640468),(1317,9445804942310728138925),(1318,9445868003702574022860),(1319,101716705206406),(1320,1148555905367113890),(1321,68727664902206),(1322,68727664902192),(1323,69822679785510),(1324,9445881521098727366875),(1325,436899746759032880),(1326,24181209932205710035435528),(1327,1787965337157812228),(1328,9445868003702573760684),(1329,9408839379524223475862),(1330,137454121869490),(1331,99135717629532080812924953),(1332,115457101795687044351639596),(1333,97867072192659),(1334,34088551882790),(1335,14020088513049064480837),(1336,130857722839121),(1337,108210298332287599078989862),(1338,14021128846213328445508),(1339,851279847053607069),(1340,68726725247024),(1341,15089828501747556081668),(1342,141303955308668),(1343,572004985123282969),(1344,140202498285725),(1345,2531609),(1346,7674638254518985392264),(1347,31133566403654604560826376),(1348,101167217918125),(1349,1153045214564835488),(1350,69825297047590),(1351,1860056471401062438),(1352,1144034165945630846),(1353,110514207334535),(1354,756683907134595081),(1355,154487894016080),(1356,572008833883742228),(1357,1771072099553237975048),(1358,2287643984011888607240),(1359,77380403053827704187617437),(1361,887310291930628229),(1362,140203706245310),(1363,1261038134985170951),(1364,1153045214095081632),(1365,1261055727171215367),(1366,1819630179841818665),(1367,1002816059322052934992117514246),(1368,1153045214095073440),(1369,1720413),(1370,125908243038405),(1371,9445746390018416705693),(1372,1071983720075149383),(1373,14765072517),(1374,125909249327237),(1375,1603402420401627172),(1376,16711491737),(1377,1540278906014556182),(1378,16711139452),(1379,990912327162527901),(1380,1153060609606852796),(1381,127008760733831),(1382,1153061708313157822),(1383,124806919266468),(1384,62870636617056572025143429),(1385,74961075566961964667256977),(1386,1135011021691650204),(1387,38387896273771052065603622),(1388,1040445876621869191),(1389,8117414159882596360325),(1390,13208332683068834390054),(1391,98967322140813),(1392,16980386002),(1393,125909249663177),(1394,130857387729094),(1395,1720444885033402430),(1396,9445881505702812680354),(1397,9445881505701738938530),(1398,125355601207437),(1399,139104932864184),(1400,122060220711062),(1401,118209446625427),(1402,118209647976595),(1403,9408965499558397796542),(1404,69827176415294),(1405,69825297104955),(1406,1585336894333083677),(1407,1396163717401862163),(1408,1396149973036507155),(1409,846844682422641374280125177878),(1410,1153061706232332450),(1411,19949194611138482535448580),(1412,1585335794821341201),(1413,77380587534781986662424744),(1414,16980304029),(1415,139104865722574),(1416,13208364209366677250121),(1417,13208332681418425950249),(1418,127008492937417),(1419,572025878662856733),(1420,1040449725382860936),(1421,136354073288905),(1422,108202661339699891323461673),(1423,125358420066436),(1424,1117010919182401686),(1425,14942159953224739758086),(1426,11437373169107428777991),(1427,208915598770235),(1428,62871559003799854209179781),(1430,25503432811),(1431,68916889231292180689322141),(1432,208915598762076),(1433,15302459539),(1434,118211393142934),(1435,208915598639163),(1436,1761373),(1437,1117014218254172317),(1438,1148554258851373213),(1439,136353871487108),(1440,1720550988039798831),(1441,14765711556),(1442,515045625780947561594479673489),(1443,66498852615657145986785288),(1444,76170591772475986719899784),(1445,1540282755445891091),(1446,140204713033950),(1447,3456759802610970293228846808983953707041439748),(1448,195720251220004),(1449,11843201538727361036295),(1450,2302014),(1451,1711436584656273453),(1452,14021128846212858519629),(1453,12618036865013211799574),(1454,1765480330611507246),(1455,7674638256168252850309),(1456,1148547662855405744),(1457,1135029716073300092),(1458,1396220891536703526),(1459,1153061707843240112),(1460,1603340847884836932),(1461,8032705751221024315005589015511069),(1462,1585335794821480477),(1463,1153060608197230779),(1464,2621631),(1465,1819524075560099884),(1466,1010191112170163810792387452994),(1467,1711436586065633325),(1468,21475876923),(1469,108312969494662),(1470,53332488618032),(1471,21475205137),(1472,14647106643980540108804),(1473,1333088032240345093),(1474,1711543788650594349),(1475,1148555359436914878),(1476,13134536697924534214661),(1477,127008023060630),(1478,140203236311206),(1479,14094897809208564785231),(1480,3579091732646768853000),(1481,14093884496543492988990),(1482,140754602811567),(1483,1135030266031128732),(1484,1153061709319471277),(1485,9445881514501657575622),(1486,572025878662799389),(1487,269902968788186869195566759980),(1488,1819512527466668073),(1489,140204712566957),(1490,981902380337037398),(1491,29059178555),(1492,1040449725516660871),(1493,119688342092277903713206338),(1494,981897982156251301),(1495,563017030140936221),(1496,5755947168027521040438),(1497,1540282755446136851),(1498,1026940575902449864),(1499,127008023134343),(1500,2941239),(1501,1153061707238965410),(1502,122408425186410819356295234),(1503,279253416822571030),(1504,67624126308374),(1505,4612122901679794528278),(1506,14430052485),(1507,3121200),(1508,118211594543305),(1509,114362699792517),(1510,27649359920),(1511,936859236700397703),(1512,118211594215559),(1513,1144052860663341242),(1514,8523395679379461947524),(1515,4686022494356415168604),(1516,9371914346387263750270),(1517,1720444885033402462),(1518,1117003217700716560),(1519,8117490733720645378193),(1520,20937876497285489741964483696322510914),(1521,140754603188429),(1522,140202431144134),(1523,936844940499099788),(1524,140754603163823),(1525,6789217068525882196125),(1526,140203236540614),(1527,9187550532427432124542),(1528,1148554810150936802),(1529,905331838540906661),(1530,14757638466543202484230),(1531,1585320401457192977),(1532,905324690909896837),(1533,175926021578769),(1534,16980385988),(1535,1153060609606852828),(1536,31133418946813199999639560),(1537,16980181064),(1538,828750302635237509),(1539,17114800312),(1540,63778253305456582278062212),(1541,8486470663288422318214),(1542,101165808427143),(1543,4612122919274464075798),(1544,62870636653085369849487496),(1545,14765744324),(1546,125909249466541),(1547,1121527164602957921),(1548,129757876101284),(1549,6789122479188201316485),(1550,129757876101316),(1551,990902430484201637),(1552,12618036868861838041110),(1553,1121527164602982497),(1554,465523892125557326400555437718122614956036),(1555,38387453520385335926317078),(1556,1040449725382860996),(1557,13134545706772720951337),(1558,7674566190327542120583),(1560,563003285842878486),(1561,1261055728110739476),(1562,1126026915805282482),(1563,887312493034512518),(1564,34088551858198),(1565,12655038445049581330454),(1566,255046176679795867854066466838),(1567,140754602934447),(1568,15237906891035434999890),(1569,1153045214564942025),(1570,14765596805),(1571,1396163716931960851),(1572,9408654726442077364369),(1573,127008761307337),(1574,1148544913740783817),(1575,1153061709118496990),(1576,1153061707440578750),(1577,1076480171736342663),(1578,8707894651362471149736),(1579,15369650377),(1580,1153061708313141438),(1581,1040449724913057928),(1582,140754602811582),(1583,1139548160517439645),(1584,981897982155882520),(1585,118211594543254),(1586,16980304077),(1587,1153052360249286825),(1588,175926021529617),(1589,1040449725181534344),(1590,1720444885033271351),(1591,1914069978505052168),(1592,2040033),(1593,121504558719031),(1594,1720444884832075831),(1595,15101173956),(1596,14899929286),(1597,122060220784775),(1598,14899929223),(1599,77380587633858430155210914),(1600,1040455773166575784),(1601,1040453574143393927),(1602,15503908999),(1603,139103590695076),(1604,14610298722576773791788),(1605,71637304344289428509073540),(1606,140204377366732),(1607,140752589652175),(1608,1261048029516054545),(1609,1616862088905768998),(1610,17614238560735380151456110419145769004),(1611,14093884498192760496183),(1612,169328482099220),(1613,139102650998985),(1614,113812943962248),(1615,1802387),(1616,1153061708178972880),(1617,87971198992407),(1618,15369576595),(1619,15503483006),(1620,123709488226502),(1621,1396185707164614678),(1622,1396185707164639254),(1623,11437553330685045284889),(1624,15385147558008279416877),(1625,122060489285767),(1626,4685968444013859700798),(1627,15369691337),(1628,139103724937380),(1629,1148555359436914863),(1630,69827377741886),(1631,110514073116808),(1632,116010826244260),(1633,1387164214258737193),(1634,571987392802979862),(1635,1365185175439622160390),(1636,172884213794315999365151217887529065201710),(1637,15235514564),(1638,110514207260805),(1639,252559716987521837668862312452),(1640,262463237929061735117369688068),(1641,17614096561584327188257083268694155310),(1642,9298059812248247607377),(1643,76775497444674020832575662),(1644,130855843766437),(1645,178283314408939000453610389508),(1646,1040455773166313607),(1647,14093884489946423287870),(1648,1008926177124515936),(1649,262470492037476332790507159556),(1650,1819630178432114729),(1651,3800421130838347161625),(1652,124833028351988749761298454),(1653,11363649242107862032389),(1654,119687567288493311217205314),(1655,1071983720074371111),(1656,11437373172956055117849),(1657,963883583378350217),(1658,130857387704455),(1659,11437445230550093045801),(1660,2150158273491163044391432973639684),(1661,1035949974515990728),(1662,229251865813028),(1663,3800484172986658979881),(1664,15237433991081509568537),(1665,15975159621249495613481),(1666,115465033918169381509677135),(1667,616566079173800146065191190732),(1668,391847256133115929),(1669,8449347462419258081413),(1670,16980336836),(1671,95668787273879),(1672,762603104460553606615871422470),(1673,1013431975908999325),(1674,4685909891719534927894),(1675,4685968444013389733913),(1676,1387137825308483604),(1677,10920963408737201324040),(1678,140203236565190),(1679,124809201172684),(1680,140203236565158),(1681,12101455965657785245703),(1682,13208364209364596613161),(1683,391843407708004377),(1684,1819512527802261548),(1685,119860593524790),(1686,1135026966690889852),(1687,981897982156013608),(1688,1148557008100040866),(1689,1071983720075501775),(1690,140200551743650),(1691,14020912673430140526628),(1692,8782530966338594028248931724574726),(1693,6494042131851214160008),(1694,1261021641035620359),(1695,102266461036706),(1696,1117002668414541833),(1697,14315123785353289572356),(1698,9445881521098123239623),(1699,981897982155915292),(1700,1387164214124494893),(1701,9445746397716005118112),(1702,428359293447726618612752400430),(1703,136349710737540),(1704,127008761045158),(1705,136354543165644),(1706,1139548160047980764),(1707,828750302635130934),(1708,6789217066326187851933),(1709,31133418946813199999688726),(1710,1117023562760503398),(1711,125907840344228),(1712,1148554259522642124),(1713,8486466154740724072582),(1714,127004733988935),(1715,1143998428126150782),(1716,3800421132487614603289),(1717,1117016417277452492),(1718,1153045214430601376),(1719,136904298537113),(1720,990912325283455116),(1721,101166882300067),(1722,262474421489161483201370275844),(1723,7674777876553801015432),(1724,1117024113858846924),(1725,3800421137435417001991),(1726,1139536614907412644),(1727,16980377696),(1728,127007486189734),(1729,26297162171439285639913479),(1730,589329282504243935254789111830),(1731,1117003218775326857),(1732,1031448572972146821),(1733,1040455772025315463),(1734,238710573137821704),(1735,1076487319165960318),(1736,9408979010358152020125),(1738,936844940499099784),(1739,127001042673703),(1740,1153051260939264175),(1741,7748194942240954539450896461873196),(1742,38387195238940657974698025),(1743,1585320401457242129),(1744,31133566489232894025179177),(1745,12618036865012607639574),(1746,1387137825644060713),(1747,9150274191577006022788),(1748,936859236700463239),(1749,9408979012007419617442),(1750,1148557008704413871),(1751,720660063086321797),(1752,1148554809681158351),(1753,2072739),(1754,16979787800),(1755,1819630179841818668),(1756,2150158270771006118241827769647145),(1757,8191286718314249896081),(1758,127008962584740),(1759,1585320400316342301),(1760,175930383654953),(1761,3468379728163712974868),(1763,127008962322565),(1764,1026935627428962436),(1765,981897981954924598),(1766,391843407707971604),(1767,175925551816745),(1768,13209454080476500992079),(1769,487322567291501352247799435107966036549698),(1770,8191286718314249928849),(1771,936859236566245521),(1772,446468079699696563647250176208109058965570),(1773,7637857366808617689224),(1774,9334863232799689334808),(1775,15369576611),(1776,114362699776135),(1777,119860794826885),(1778,1033125767164584837124),(1779,8744788123567508594866),(1780,121502545199166),(1781,554657587691292767194385293337),(1782,4685909891718528278553),(1783,32038674262801896899411984),(1784,4685936917166730846270),(1785,69822679785508),(1787,23690469431)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2732746,get4 s2732746 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2732746 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x144a19cc1bb1be5 0xc7441643499bee 0xba45854399908a 0x280417984b504a2) (w 0x6de0db8655036e 0xa7414289a11a91 0x17ec190863085e7 0x333c0e082b28747)) (q (w 0x28a457f82d3021e 0xffe14e86e70cee 0x2d4225ac3810ac9 0x15c42b581bb1392) (w 0x18b62d18ae48ae3 0x3362318cbcb067d 0x8bc1de84330b66 0x246e0f2891a8e93))) (q (q (w 0x297c38d84a5061d 0x195c45e4945867a 0x19dc01682b29343 0x28a016c29d0dce) (w 0x7b456b40a387be 0x1640fe43238646 0xca21efc5630ac2 0x6bc2f2432984ee)) (q (w 0x94c62a4aa1835a 0x177c2b44ad78a8a 0x2a0625d8a808ad3 0x2c2e2d683870ac1) (w 0x2cae5ed8d6508d1 0x2d46097801f0259 0x30be0f7837312ad 0x338a4f6c28313d9)))) (q (q (q (w 0x2d440978b090082 0x257c58082d709b2 0x1be448182f90cc6 0x30c419786f10dea) (w 0x2cdc36342f98216 0x34a45df4c55970a 0x347402c8d209acb 0x95e12b88ea9b27)) (q (w 0x23ae0ec8acf1579 0xc426e2c1510621 0x12841dd42f585ea 0xd041a184749be7) (w 0x168431787229beb 0x12ac5224df78b2e 0x2d6c2418dd29bf3 0x1d4c47e89a5066e))) (q (q (w 0x1b4c34a869307f2 0x14ac2a688f9025e 0xf8c66b4dfb86d6 0x24d45ad4cd7877a) (w 0x1a54349899711fa 0x20d26fec0f7025a 0x6bc2b24dff819a 0x2f443184e018356)) (q (w 0x18c61c08453075a 0x380e14e81bb12c5 0x88e11183390ddd 0x11c06f8027199d) (w 0x288c15a820504c2 0x1b9c33b832d195a 0x295c6fb87a10df6 0x2c00a831d053a))))) (q (q (q (q (w 0x206c2f988050022 0x2c00a87368673 0xce42b148058022 0x20a40d781ab1036) (w 0x7a456087fa9bef 0x1d344028df714ae 0x4400580150aba 0x1bba6fbc9271052)) (q (w 0xb7c16247d78fae 0x20920d6c1a9035a 0x37de6fb8e059402 0x2c7667b8bb91639) (w 0x9f426d82991799 0xb846b78d731026 0x2c7618e8b1d0ff6 0x4400580150445))) (q (q (w 0x88c17087d68447 0x440058015163a 0x37dc4078829100a 0x2c00881ad0e9a) (w 0x2092111c989002a 0x1c644148db30672 0x6ac0d788210ac6 0x1d3411188051036)) (q (w 0x2c0088821035a 0x16d42f34223802a 0x6a42a281ab0ac6 0x7a44f24339835e) (w 0x1bbc41487d7853a 0x5456089890e6e 0xce439c80110016 0x6b43a68223102e)))) (q (q (q (w 0x5400580111042 0xf7425741ad8f7e 0x3ae07584e28447 0x6a60d781a90a89) (w 0x6be2ff86491591 0x682075c59901d5 0x6860c5840f0826 0xce609d880d05c9)) (q (w 0xe42209c41d1301 0x12fc21844038806 0x12be5de8b728863 0xa7436886270dad) (w 0x189e261846089c7 0x14823a6c3e50a41 0x130c4c345218966 0x203614e8c38900b))) (q (q (w 0x129c25084d91301 0x119408581f0902f 0x65c0ab41f18ba2 0x1734236415789ea) (w 0x206e3028a6488cb 0x116c2db85df182d 0x35a443844c98992 0x241c4e7880894cb)) (q (w 0x241c69b49cf932e 0x172c3094ac9932e 0x98c18b8816963b 0xcd419785150a26) (w 0x2f362ae8858902f 0x33de471893710b1 0x34de26c836711f1 0x35be20e84a70a29)))))) (q (q (q (q (q (w 0x18b25c8c0771721 0x31f43914d73870e 0x2e5c3e18af50a02 0x179c2f28617091e) (w 0x112c0ec845d0a7e 0x211445880cd130e 0x6446ea46178a12 0x143c21184d30f72)) (q (w 0x1a740a6874f0a2a 0x182c5cb82fb0f86 0x179403b848f025e 0x2fcc29f84571142) (w 0xbee24f8509108a 0x31420a836519cd 0x162460b801311a6 0x1c8c26985bb0b6a))) (q (q (w 0x113c22689470a86 0xbec22e84410bbe 0xbee0858845093e 0x2d6c4698d8f1845) (w 0x1dc097869311fa 0x1104226835d1142 0xbec22d8461183e 0x42c42281d703b2)) (q (w 0x2f406a42fb8c2e 0x335c2118acb0f72 0x1dc1b1891907c6 0xed21f1c347072a) (w 0x2a1c214837f00ba 0x13241a888d3175a 0x92412a83e31142 0xe439181dd045e)))) (q (q (q (w 0x177c227844d068e 0x21140d8845b08c2 0x334a124caed1192 0x143c28a857d09b2) (w 0x241c3a7853b166e 0x1a5434e827f0ea6 0x42c618812f05ee 0x33642ad83b487c7)) (q (w 0x17403887b9087a 0x1794294852f07c6 0xd8c118839517a6 0xe41f4845703ba) (w 0x6c444688dd068e 0x127c46488e5108a 0xedc21e87b887c7 0x14521f4c05d00e2))) (q (q (w 0x23f43a7846d0ffa 0xfa409786930d3a 0x15f46dc821087d3 0x241c42586bd166e) (w 0x4bc4f686950d32 0x13641f488a100ee 0xf8c22e8441128e 0xbec4648249093e)) (q (w 0x21140d8888d11ba 0x21c4472810b1862 0x2282124c2bd0c2e 0x179a17dc8d31ad2) (w 0x183456242498492 0x21645e687dd0492 0x9264718cf70bda 0x9241f1cc71117d))))) (q (q (q (q (w 0xabc503424991c6 0xe423043e991c6 0x14a61ab885a8993 0x34a29fc2af05c5) (w 0x1d1a2ddc0c1085e 0x2a0c097460b9592 0x150a30bc10b1446 0x14a462b47fd8b12)) (q (w 0x212e0ca81388a53 0x126c08087b9103e 0x240c35e86f305aa 0x288c36886d7132e) (w 0x207e14e884503d2 0x33cc543c4fb0f8d 0x2b2c2d887910f86 0x4d61ab852d026a))) (q (q (w 0x1ee424d8cfd0de5 0x21c442281351096 0x234c60e8d671846 0x77c0ed8255103e) (w 0x17b443882af0362 0x108c4ee849a826b 0x207e0ca87b903bf 0x11b45ad846711a5)) (q (w 0x288a233c90311fa 0xa744a384670da2 0x119c40f8ca288cf 0x207e6f183b688cf) (w 0x127c43884671142 0x22c422685df0882 0x1552233c45d0896 0x21122aac1e906d6)))) (q (q (q (w 0xc401c84c908ce 0xfa41f181b1026a 0xa14694413591c6 0x4d456088e287d3) (w 0x1e54232860e88cf 0x212e368867711fa 0x25644af83fb088d 0x288c36886d9134a)) (q (w 0x30f461781ed14be 0xdac085829d0a56 0x136420c8678888f 0x7bc4de812e92b3) (w 0x9942ac49bd80ca 0x1b8c5df85d10ec6 0x7b436d831b05b2 0x48454342d98216))) (q (q (w 0x111c1798cda8ba3 0x2d4402180f10e0e 0xa740858617025a 0x80c44688dd10e2) (w 0x333a179c8fd1206 0xb545a8804301e2 0xa740858617025a 0x223445882f310e2)) (q (w 0xbce47e89030406 0x2282223c12117b1 0x274c24384d317ee 0x8b43678289088e) (w 0x112c46e81e1047a 0x112c01c845c93bb 0x26b45388512977f 0x9544e9847909a6))))))) (q (q (q (q (q (q (w 0x78422389dd045e 0x112c4388317177e 0x80c15781b105e6 0xcd4131827d1192) (w 0x1a6c4af86f3065e 0x1f7436886d9132e 0x92409a846707c6 0x288c43842f391c6)) (q (w 0xbce12482f30362 0x1e430885cd16b5 0x19f45bf824314fa 0x10c667865f0e0e) (w 0x2d4419a804381e2 0x1e5416a812d025e 0x240c47e869b0de6 0x1b4436c89970cee))) (q (q (w 0x22c4684831b1446 0x223446e8101088e 0x10a03cc29d0fba 0xb54096812f16a2) (w 0x23f4481829d0216 0x1e5436c869b0da2 0xcbc19a82630cee 0x2a42021c9970de6)) (q (w 0x274c4e1848b0a02 0x288a32fc44b130e 0x1f7444688dd0086 0x10c32f88b08087) (w 0x179c10181b100f2 0xbcc0e9887108ce 0x10e4718249026a 0x11e4245840b0f85)))) (q (q (q (w 0x11d203cc44b17aa 0x1fda09ac5610822 0x362c3c842498976 0x1dc44d89f685e7) (w 0x133425d800c88cf 0x19f61c389d08cbf 0x223606a817901b5 0xae244dc4bf1ad9)) (q (w 0x113c22e49ad81ee 0xa2418b86cc93a3 0x42469e82888d9b 0x1b2411686670d9e) (w 0xa2619a832f04c6 0xd3a367c14b02d1 0x14b42a3434f87a2 0x27de27d87c293bb))) (q (q (w 0x151a538c4bb08b5 0x2f361ab8c570bbe 0x2f662968bef15c9 0x29225f7c091076d) (w 0x18ba5f9c29d01ee 0x24a44a28c6d0802 0x1bc401380f3008e 0x258c5248c39095a)) (q (w 0xa744f2890f065e 0x251618e8bf30be6 0x50422d80330fbd 0x6742618627181a) (w 0x2d9e3278b668fbf 0x307e1de83c709a1 0xe0e1c1837b0019 0x294a617c35d18ed))))) (q (q (q (q (w 0x241c53a4bc19782 0x9dc11d4a758ea6 0x1d664af8758987b 0x16ca42bca0110ad) (w 0x2a5c30145b390f6 0x4846fa4a978846 0x1b4a5eacbd50246 0x274c23a810106ca)) (q (w 0x20c45054c778896 0x20c663b84d31722 0x29ca5c8c1e91519 0xb8a539c6e70ec2) (w 0x17cc52a4c77823a 0x171c12c8c3c94ab 0x305a61ec2f10b92 0x29cc3ce4acd959a))) (q (q (w 0x293a539c62f0f42 0x328e2b0856300b2 0x17924cfc99f11e1 0x1174247807901ce) (w 0x1e6296844b08b6 0x1f0c073c5891839 0x334e0048078891f 0xe465f28cb30721)) (q (w 0x196036806514bd 0x335e68e8d93071d 0x211a3e3c11d0f8d 0x28fa67bc49f121e) (w 0x23a44c04cfd893e 0x33de67b88569a7b 0x35b61e384e719f5 0x30226c5c11d11e9)))) (q (q (q (w 0x13fc5a64c098122 0x1f46164b4d8b4e 0x2f8e3248be29b73 0x112266ec52d19b9) (w 0xec2071c48301c6 0x1c6a1d8c08706fe 0x136c2cc88e7141e 0x120e143875c8893)) (q (w 0x1d762258cf708b5 0x2152507c2690d91 0x12ec6b8475d8eba 0x35c65d58b6a99ef) (w 0x2d0a579c15315e5 0x9dc5064dd586c2 0x19242ff864118fe 0x2836032871a84ef))) (q (q (w 0x21543ae898910b1 0x31fe18e8c688ebb 0x37de42182e10fb5 0x9ba39ec4db0e79) (w 0x374a137c2f10496 0x284c22442f18a9a 0x239c237834b0886 0x1cbc3b083370a72)) (q (w 0x136c3cd879d0ea6 0x14e62bb836b0a56 0x110c224834b0041 0x2c442378337008e) (w 0xdac29c8add11ce 0x1cbc3cd875309b6 0x14ac3ce87610e1e 0xd2e011834c8043)))))) (q (q (q (q (q (w 0xd361c7840b15ed 0x116a205c455138d 0x75c2a4444997a6 0x16b440d80128a73) (w 0x206e3e185428a93 0x113422e45938b26 0x206c64589dc91cf 0xeca4e3c52d0f86)) (q (w 0x2602509c341067e 0xcbc30a826307aa 0x2b765c28b37066a 0x2bde1de83c10a0d) (w 0x2c460358aab14bd 0x143c28984a11929 0x35bc4c04c8b87a6 0xcb41218610992b))) (q (q (w 0x23c41358bda9ba7 0x12cc25f878084d7 0xcb44a08a3e9c0f 0x9cc0fe4941863a) (w 0x28e12380a284e7 0x2e62123c4fb0f8d 0x14140d047c78c92 0x4d61c381348343)) (q (w 0x1dc25ccc26f1879 0xa740f947718ada 0x309e2cc8c2683e7 0x25620d5c1ab0c61) (w 0xa1c3f8463186ce 0x9ee204827a8fe3 0x3152204c1071379 0xcec0f849599662)))) (q (q (q (w 0x26f65988adc83e3 0x2b76085829d1b09 0x2962073c35301cd 0x158a52cc64f0c0a) (w 0x9b62ec8a5104da 0x2b52598c42d0829 0x12043094ad5845e 0x42c4a34c3d8bea)) (q (w 0x382611f853698ab 0x2f344518deb1169 0x7641b0874b13ba 0x4c1c5862c9bd7) (w 0x17aa316c52d0ffa 0x15a426c84d0cae 0x241463a405789de 0x1d345544e0b863a))) (q (q (w 0xd3c1cf474d89e2 0x13ac290434f8742 0x2aa610c83b48a43 0x23924d0c9a10bcd) (w 0x1c454d4e0d9312 0x1bfe37f834e9c1f 0x1272708c4c31889 0x1cf224ec14f096e)) (q (w 0x12de349869d0e9e 0x1c1a709c38f0f21 0xa1c38447078db6 0x192c2d08acc9c2b) (w 0x181427e8640959b 0x269447482f09c2f 0xb7c4704e1991fa 0x1134259845a9c37))))) (q (q (q (q (w 0x386c2f688e09c3b 0x387e37d8c689c37 0x23ba710c4cf1685 0x15fc53c48ef80ee) (w 0x10ec4d54e238506 0x96c1f985949c4b 0xfce26d826a84b7 0x310a5fac6eb17e9)) (q (w 0xe145e74e278c9e 0x38a626d8782979f 0x2d4a715c2a31871 0x2b0c1694b538216) (w 0x1182169c90311fa 0xa5406b4ac386be 0x2ade0c98ab681af 0xd52526c40d1499))) (q (q (w 0xd560068de30126 0x31fa716c44b163d 0x1d3a717c7a10df6 0xc44f94e1f9c3e) (w 0x20524f9c5df10b6 0x24a46e08b771a0a 0x1d1437d890711fa 0x38c62f9874f0e8e)) (q (w 0x20544c08ba70f41 0xa0c5e38b76974f 0x38ce4ba8dc0978f 0x25d66e0897507e5) (w 0x1bc437c895f0e79 0x6d60da89ec9c6b 0x241618e8905192d 0x215c4c4884710b2)))) (q (q (q (w 0x31c4428875d109e 0x211e41585ec8ebb 0x1e42427c4ab16f9 0x325a428ccf31596) (w 0xc7419748579c5e 0x2df66d88cd690b3 0xd9e20c83671415 0x16442e14cf3974e)) (q (w 0x1354221895c9c5f 0x38e628586d29c6f 0x2da271dc9a505e1 0x15fc5bb8b699382) (w 0x17cc26d80211b36 0x1b7605686dc8043 0x144a6cdc3590075 0x26f428a4e3d8832))) (q (q (w 0x2d446ba4e3f8956 0xf543074e4188de 0x19921eac4a70a1a 0x129c374450d8636) (w 0x390e25089fc8ccb 0x14b430481cd042d 0x1d763ae88549c8b 0x26a2207c40f107d)) (q (w 0x13cc545483f8caa 0x26a62798d4a90ab 0x30521ecc3d914dd 0xc843614a6f8a5a) (w 0xb92190c5fb0546 0x1b0e09c813b012a 0x3f457f831b1911 0x71435886af0d12)))))))) (q (q (q (q (q (q (q (w 0x247c61c41c5804e 0x2b1a344cc3b09b6 0x13fc29946af8976 0x14ce25f8ac289ff) (w 0x1d72358c11f1751 0x17ac3ae478d8f1a 0x18d62f98634958f 0x369257fc87d1755)) (q (w 0x17345164c3b8daa 0x12724a3c4db128e 0x4844e9449d89d6 0x95e013825689d7) (w 0xeb24bdc4bf12f5 0x30dc3a54c8986fe 0x32a61bd8ca89a97 0xae2723c22f0b29))) (q (q (w 0x386c3ed4245848a 0x392e1e984b09c93 0x732441c4a71105 0x1e9c43041cd8a5a) (w 0x1cdc368838d1252 0x179414d82ab0566 0x84c722844d1366 0x151440d8dc70362)) (q (w 0x305c2cb85b50b46 0x85c438886f10c6 0x73432586510cae 0x200c29682dd0eba) (w 0x206a0e6c5ed0bce 0x2f5c24f845b089a 0x305c2cb85b50b46 0x21c443185f309b6)))) (q (q (q (w 0x14b4430864b0cae 0x2ea210bc86f0bce 0x274214dc38d05e6 0x200c39b80790f86) (w 0x734225829b026a 0x2efc55e41cd8a5a 0x194410b852d039a 0x328c2e341cd8bce)) (q (w 0xaae07c886a842f 0x143a179c44d14e1 0x1e45bd460b8c16 0x29c62e7861090d7) (w 0x1236304848d1869 0x2c42304cac10f89 0x29c415a4b7b9696 0x157c24f89ce94e3))) (q (q (w 0x194318871a8abf 0x20c25d4c0f10252 0x3a423c483180ee 0x3936066875c9c8b) (w 0x218a727c5df090d 0x3343e24e5198e2 0x26244384e538aba 0x78c1418a349cab)) (q (w 0x1e6c6828b2b14d2 0x136c2af86b90e5a 0x39442a68e550be6 0x2ed251ac1cd10ca) (w 0xb8c63b824718c6 0x28d443085ed0896 0x80c1ca81cd055e 0x29a6729875c946b))))) (q (q (q (q (w 0x12845d38e3107ed 0x28c44ba8bc7121a 0xbf21fbc5f309b6 0x282c20b8be9049e) (w 0x26dc5304a0b9006 0x259c53b827d058e 0xd942b381e304e2 0x168403b88031416)) (q (w 0x37e43f249b7862a 0x18ec2f08315136e 0x1e640d18acd09a6 0x17ac3e283f710e2) (w 0x18344328869067a 0x28d43ae81cd14d2 0xcf41fb4a0b9ca2 0x276c2f643f790d2))) (q (q (w 0x192c1fb88709657 0x394451a8a691416 0x33ca1fbc1cd10ca 0x2f1c26d8975121a) (w 0x2ebc4db87e49417 0x2b34269863b0bc2 0x21c43cc864b0346 0x110c59580771416)) (q (w 0xcf4728875d14d2 0x734432860d10d2 0x2afa31dc3f70b9a 0x19dc3ab879519fa) (w 0x262443888090dae 0xfdc2ea863b0376 0x20b21fbc1cd10ca 0x322a304c3f70c12)))) (q (q (q (w 0xc7c18c8d1112d6 0x38d4197463b9532 0x19ac33383bb16e6 0x243431d80f901e2) (w 0x128426d87c90be6 0x2434721463b9462 0x1e9c1f9873d0a1e 0x1e2449485f309b6)) (q (w 0x2ddc1f9c79312be 0x105c650463b8c76 0x1be42bd895f0a26 0x134c18a832f14a6) (w 0x21c43cc864b159a 0x21a419e854d0c76 0x394430481cd10ca 0x20b42f682dd0eba))) (q (q (w 0x38f4612463b87ee 0x129c0e088fd12be 0x29144b186f10df2 0x2b342698315065e) (w 0x17cc2fa88710f32 0x21a419e863b0b9e 0x394430481cd10ca 0x20b42f682dd0eba)) (q (w 0x22c110460987ee 0x31e43d580e9052e 0x287c51084d30846 0x38b422d8bbf093e) (w 0x112c4c488710be6 0xfdc416860910c2 0x3a60e68e51072a 0xfde21484331a55)))))) (q (q (q (q (q (w 0x8644168e5305c5 0xd440998d2b1b02 0x7341fb8c291632 0x217c5c585ed1ca2) (w 0x218458a84fb10c2 0x372a099c0e910be 0x18261db83b506fa 0x105410c804f04e5)) (q (w 0xd4469585a31b02 0xfdc30483ad0bda 0x2572139c0e910be 0x11742308441093e) (w 0x9cc1b283a709b6 0x4cc3cc88710c12 0x3a442f83f71ca2 0x18ee1798bb084e7))) (q (q (w 0x21c42f984db04e6 0x9ce0998e510f32 0x9cc269863b1ca1 0x179c32588710be6) (w 0x1cf672385c28c77 0x13c10c8a4f03fa 0xfdc2d18d810c12 0x192c57b863b0a0e)) (q (w 0x14240e685ed0bce 0x3a442f860d1ca2 0x3a6139813308c6 0x3a4099ca0110dd) (w 0x8bc1478a6081d3 0x9ce32f845a839b 0xa3e2d183870acd 0x31142ef8c4b0cbd)))) (q (q (q (w 0x9cc58f43f79262 0x18ee56587228c13 0x13c3d3c5b70769 0x25ae29689b30f22) (w 0x2f624dbcc9901d1 0xd642234a0b8b6a 0x2a4251acb8b18b6 0x104422d89c30916)) (q (w 0xe0451a82190ace 0x10462f68b150896 0x122c259819f0311 0x113c0a9845b0976) (w 0xd441f283ac946b 0x9e451a8c9f1b1e 0x21c39182190ace 0x26468483150126))) (q (q (w 0x2b0420888b10fba 0x3a42f689370eba 0x2641d3845c8133 0x21c0498723089e) (w 0x10402280a48133 0x3594667857d0cfe 0xb5449986150382 0x241c5648cb10d02)) (q (w 0x1bcc37b8903132e 0x342419a831b0de2 0x106085829d067a 0x9f402082970f71) (w 0x3a42a6872b0442 0x10c6de88c911ba 0x23943ee875d0406 0x24dc20888b104a2))))) (q (q (q (q (w 0x37424f80991582 0x2a4418a8a348083 0x10a421e8d090192 0x1044ca83b50f7a) (w 0x22c43ee80e9001e 0x24dc3ae8ac10822 0x16f41eb40418132 0xed41d983591426)) (q (w 0xd642de83b6808b 0xe143958a130442 0x10c4148041008a 0xd52020c0990bce) (w 0xdf450983591826 0x10404c8829070a 0x179c0218829008a 0x1060208c9f0132))) (q (q (w 0x359c47a849b0f71 0x6ec15989970de6 0x21143ae82e3053a 0xa1c17b40098012) (w 0x9642ca404580e2 0x102c2ad85c28133 0x2961da837d1522 0x10f408580450f71)) (q (w 0x32628c88bf019a 0x2d4c5918d2905a5 0xcd4711873f0de2 0x2a4408584bb0fee) (w 0xe041be827d1162 0x3241da80a506ca 0x270c30d88e50132 0x157415487dd058e)))) (q (q (q (w 0x113c46e833d0012 0x1044228c9f093e 0x17b40218dbd1192 0x159a004c0e90bce) (w 0x38fa052ca4f0b72 0x1be43a78b6d09b2 0x1a5434d869d120e 0x11fc085812f0fee)) (q (w 0x16946c780cd14ee 0x29463885c3117e 0x270c1d583a70132 0xcf42ae89d10fba) (w 0x174227800f1052 0x327c30d88e50012 0x3a42f68041108a 0x2660218dbd0bce))) (q (q (w 0x12ec2668d811521 0x26418682bb03fa 0x10464f800f0c36 0xaa416340998bce) (w 0x1ee414389e8814b 0x23242f682e3012e 0x17402088451b7a 0x264052875d0012)) (q (w 0x1c8a004c0e90086 0x2a4a040c08d0102 0xd6465f4099870a 0x2441480991426) (w 0x105c42788be8133 0x343447285190193 0x197c1f287f71522 0xe141be8a1308c2))))))) (q (q (q (q (q (q (w 0xa1c41483b70766 0x92212cc8450f72 0x23942148a910192 0x183453e40c98a32) (w 0x1ee414380c98192 0xe141da8351108a 0x26412c83591426 0x20a400485e70082)) (q (w 0x10a448a8a908493 0x284c1c283b506a2 0x10404c825906b2 0x92441480090bce) (w 0x11841f280c88133 0x1ee414385e70756 0x211400480990102 0x42c02240c98082))) (q (q (w 0xe1439180910fba 0x3a461483ad1162 0x2043dc8041108a 0x32606480090132) (w 0x1ee402080451089 0x2e2c458810b0102 0x1c8c04287dd009a 0x26400480c906b2)) (q (w 0xbac4c0400981d2 0x179c2da85448083 0x22c47228220808b 0x174080810b04fa) (w 0x1bcc098812d066a 0x326436c89970d36 0x24dc3ae80e90086 0x882040cac10fba)))) (q (q (q (w 0xd7c1a181f91596 0x1d7456e85b91b1e 0x11042ef844f089a 0x20a422d89370bce) (w 0x1f744c388b10086 0xbda042c0e91582 0x26613e829710ee 0x262064c0330c75)) (q (w 0x8fc14440998216 0xacc5a8833501e2 0x265c34d86f11932 0xcf436f86e51206) (w 0xa740858c39062e 0x21604288448493 0xbdc481820505a9 0x42c09786930c2e))) (q (q (w 0x1d7414e87dd00ee 0xf3c6c78d84840b 0x237419e82831302 0x26cc464425981d2) (w 0x11b440481e306ca 0x240c47e899705aa 0x96419a86f10de6 0x30e4618831b062e)) (q (w 0xa7400488a10c62 0x33b45b6425981d2 0x9c1878a5f1b7e 0x265c4af89b70566) (w 0x237419e86f30df2 0x3a414e80091142 0x65406481388513 0x434144849b0f72))))) (q (q (q (q (w 0x360c09382590202 0x3a414e80091142 0x36bc03e83428193 0x32447242598272) (w 0x113c2ef84410eba 0x214102845b089a 0x228445f89871162 0x32650080e90012)) (q (w 0x81616f8cc108b5 0x363c67283cf0dd9 0x113453e8c171862 0xcf422d85e70bbe) (w 0x1a6c37c8d3711ba 0x244508077025e 0x10c10287dd0216 0x32407489871162))) (q (q (w 0x21663888bf010a 0x3261c3850118f1 0x15ec2e58c191409 0x1d5c3ca86150c26) (w 0xa7415a86d70cee 0x297c18d8b00840b 0x33b459b8d231302 0x33446d801b09aa)) (q (w 0x237419e88c9163e 0x1512144c8a100ee 0xa24175c52d1416 0x1d3c28a8419083a) (w 0x241c48186bd0e22 0x1a5434986990d3a 0x1f7403b88ef0262 0x2114102875d05be)))) (q (q (q (w 0x17b445f8a7d0102 0x10c0748c710bce 0x127c1a380091142 0xbaa040c08508ae) (w 0x1be467242058086 0x30c420e869b0dda 0x42c69b885d0ce2 0xb7c3ee8077019a)) (q (w 0xa2646e833d0eba 0x1d5c3ca8b1d1455 0xa7440486d70cee 0x30e2144c8c90512) (w 0x1bb443e82eb9a52 0x15fc2be85f50e36 0xa7419e86150c26 0x69418d86cc861b))) (q (q (w 0x257c19783351a92 0x1e543c986fb0cee 0x1fdc32f83f5061a 0x1f743ae80f7053a) (w 0xa244228ac1126e 0x8144648b1f0036 0x179c2f688bf14fa 0x228446e80e918e2)) (q (w 0x115c24f83470012 0x259a040c081010a 0x26046948ba103ca 0x30c459b88df0dda) (w 0x241c388874f1c46 0x1a5434c869d11ca 0x80c03b8671036e 0x18c446488dd067a)))))) (q (q (q (q (q (w 0x205a042c8a10216 0x1d3c645830d0a16 0x7040df89070df2 0x185c34a869b0d3a) (w 0x78c110805d025e 0x33c416a831b062e 0xa7447282490132 0x1d2a04cc75d04a2)) (q (w 0x24dc04c42058102 0x232446e833d0406 0x49c021808113ba 0x2284074810b0c62) (w 0x22c463888bf0012 0x1f8c0424099840a 0x27740748099108a 0x31c445f80430102))) (q (q (w 0x21600482051162 0x1fe442883f11859 0x305c2d18d8f0b6e 0x117423085df089a) (w 0x1bcc24d87b9032a 0xb7c3ae88450abe 0x22c40db88e50bda 0x81463888bf1582)) (q (w 0x10c4ee88c90bce 0x2143ee80090102 0x3432f8ac28013 0x342418a8acc8103) (w 0x2660748009010b 0x1a6c48386f91709 0xc5c71542498d2a 0x318469f892e8513)))) (q (q (q (w 0xb8427e8505064a 0x16846038799159a 0xc362a687190c96 0x11ba187cdf90f75) (w 0x2e02192c10f06da 0x258c61c8a49004e 0xed21aac29d067a 0x9841ff436d98a6)) (q (w 0x43c12b4261865a 0x1cbc65682b3056a 0x1e843ce86e70cee 0xc7412bcc97143a) (w 0xa74186800909b6 0xc3616e875d01d2 0x13ec64f84cd18c1 0xa3c1398bd50e82))) (q (q (w 0x291c0f187bb176e 0x8142f9831d14ae 0xc343e6844b1312 0xb743ae87bf01d2) (w 0x8145008df6840b 0x31d2102c2e10406 0x78c49485630b2e 0x17cc51f89d70f12)) (q (w 0xcb663887ce861b 0x199a102c2e1040a 0x3524694810f004e 0xb5462382b3056a) (w 0xcf437386771452 0x8142f642d5853a 0x18cc3708cac840b 0x11d423c84d30202))))) (q (q (q (q (w 0xc7400443a7863a 0x16b452043ab81d2 0xeae4c483aa87af 0x160a1ffc29d1a05) (w 0x1dac114827f12ca 0xf7420086ed13fa 0x1844636862f0902 0x1e543d08a3f0453)) (q (w 0x15743ae829d07fe 0xeac196833d0a9a 0x3a41028837116e 0xeae4c480090be6) (w 0xeae1d58a011341 0x1e8451f8b2d0451 0xcf42f983ff0f2a 0x12143394229853a))) (q (q (w 0x1046200877113fa 0xeaa242c9890011 0x15743ae43ab98e2 0x156e6a5875c8a33) (w 0x2cd22b4c04f0ad1 0x16f61c38595823a 0x305a31dcb390f99 0x16bc24f83471996)) (q (w 0x6b453b861514ea 0x18d22d7c9070756 0x192c004831d09b6 0xeac53b85a5039a) (w 0x14c4074860d035a 0x294576892c839b 0xfdc5e781cd0e82 0x14c410285ed05c6)))) (q (q (q (w 0x291c3d187bb087a 0x2418e85f310ae 0x1f041d587cb1312 0x322a0e6c20501d2) (w 0x2f1c3cf8b2712be 0x325c26d897507e6 0x59a1f9c33d0be6 0x16bc24441678302)) (q (w 0x2914197849f0de6 0xeac26983150a62 0x134c18a830f040a 0x301c3cc8acd05c6) (w 0x7341ca83f30012 0x1f043ea83ab0a9a 0x1e8a0c0c20501d2 0x2b320e6c8570322))) (q (q (w 0x5ee1d5879902f6 0x17cc0e68a470f75 0x5ec00481cd863a 0x1f041d5818102f7) (w 0x6063e6820501d2 0x3a43e0817b0755 0x24141d5417b840a 0x59c3dd430f81d2)) (q (w 0x105c13e826f109e 0x16fc17185e10b82 0x68c2d08799159a 0xc3c004864b180e) (w 0x14c40c0857b02f6 0x1f3410281ad0756 0x5ee2478c6082cf 0x168c3e081cd0d5e))))))))) (q (q (q (q (q (q (q (q (w 0x17cc52387bb14ee 0x14b40d18009063a 0x16940d6820501d2 0x8a43ae83ab1846) (w 0x14b40d18009063a 0x1f043e681670fa2 0x183410280e90a9a 0x6060ca8db882cf)) (q (w 0x179c04b85b901b5 0x8142968c230ff2 0xc7411441cd8756 0x1574004875d04df) (w 0x153441c8989061f 0xfce306820501d2 0x59c0ca8181039a 0x15742da8ad6839b))) (q (q (w 0x814611852d0bce 0x50c0af44898756 0x73424483f28b5f 0x19b43ae41cd82ce) (w 0x308c296804487e7 0x24a464b40458756 0xa7415980090da2 0x75c156875d0a92)) (q (w 0x308c29680e90462 0x3e0d8800f0756 0x3c118c55d03b5 0x8c2007c205008a) (w 0xef42968593040a 0x124c4ee42318782 0x8143fc800f0462 0xeac611852d02ce)))) (q (q (q (w 0x8c65658ad8801f 0x54c27e86390319 0xd4c64b8bad0012 0x9543688c1d1252) (w 0x6c40ed81170566 0x9e46de837d0682 0x1d7414e82310f22 0x3a400785e70aba)) (q (w 0x14b40b381ad040a 0x2fba007c3ab1846 0x3c00387f906b6 0xeac102852d1846) (w 0x215c242400f82ce 0x3a410288390463 0x8c43d942558756 0x3a40e6800f1072))) (q (q (w 0x1e62007c3ab040a 0x1c7c18781cd89fa 0x9543d9842f0872 0x814074854d1072) (w 0x3c0b3860d0756 0x308c2db85e68463 0x3e00782310756 0x22118c55d02cd)) (q (w 0x3a42a681a304de 0x14b4118875d0c1a 0x8140078835114a 0x171c2028ba4801f) (w 0x1e640e685a1125e 0x2594004827d0c96 0xeac306854d0452 0xa741028835001e))))) (q (q (q (q (w 0x2b34004423181d2 0xeac0748315063a 0x954118851884ab 0x2894308423182ce) (w 0x1e8437d8260855b 0xcf464b8a570452 0x3a42a684850c1a 0x954118800f0756)) (q (w 0x9ba007c1670a32 0x393c64041678c1a 0x44c01f820e8463 0xb4416b868d054a) (w 0x15f413f81e51756 0x2e4c3078b770ee2 0x15342f988f10c5e 0x1f5412a80e9067a))) (q (q (w 0x24a448182050f82 0x2cdc37a8a1b0de2 0x157431d86f3120e 0x44e1d5800f08c6) (w 0x2f44527873d1a1d 0x168c147842f18c6 0x1e8c4e182f318c2 0x44c5238c690f76)) (q (w 0x17b422580090be6 0x8142ae87c11312 0x95400783ab0c1a 0x95419741138a62) (w 0xf3c134841084c3 0x34bc478862f1a92 0xa3c1238929132e 0x20f43e086f10de6)))) (q (q (q (w 0x295c114826103c6 0xa744c480090be6 0xcf42a681130eba 0x3c30680e9040a) (w 0x16d440d411384aa 0x14b461185e7048e 0x8a40f18839051e 0x15342ae875d14ae)) (q (w 0xeac30680e9040a 0x9860898255001e 0x8ec15389f502f5 0x35cc3ae8c150b4a) (w 0x1f44114852d1846 0x6b42a682610f82 0xeac30680e9040a 0x12140898255001e))) (q (q (w 0x30d415f8624801f 0x44e30084b9089a 0x3c0bdca010fb5 0x6dc2de88a48453) (w 0x8142d18c23118e 0x98611483ab001e 0x1c7c0db8c651149 0x9840078205118e)) (q (w 0x9843e1874a84df 0x15744e342a584de 0xa9470980070026 0x14b41308229040a) (w 0x1864696426184de 0x179c4b5840d01ce 0xeac102852d1846 0x2804463426f801e)))))) (q (q (q (q (q (w 0x3c130826f054b 0x9be00782a484c3 0x984152c44d18ad 0x6043db42bf84de) (w 0x2b7c3d086fb18fe 0x210c0228cdf0b6e 0x179c2ae8a01115e 0x2624004831d001e)) (q (w 0xeac61185970452 0x9bc29682bf1c26 0x3a41028261078e 0x307401c886a808b) (w 0x179c14d85b50a8a 0x14b4611804508a2 0xeac102826104de 0x9544b14045835a))) (q (q (w 0x1d740dd80e9053a 0x81442180451c36 0x3e1148a01001e 0x11605f83270311) (w 0x382a0c4c96b15c9 0x2b2c1d942058be6 0x16dc6834229870a 0x341e642558866)) (q (w 0x67c13c8a2e84c3 0x2360078127011a 0x2343908e290e51 0x3a40928c170b4a) (w 0x236004800f024e 0x2340cfc90f1341 0x9541db8261099a 0x280432580090a0e)))) (q (q (q (w 0x115c114879106fa 0x177c226844b089e 0x127c2f3893701d2 0x1ca433a8ca6811b) (w 0x9561b283410e86 0x4040748d150909 0x9be00789371bfe 0x268413cc90f0909)) (q (w 0x1244336826f057f 0xd5c12a80170972 0xe041c2845d06a2 0x3c074836506fa) (w 0x9be0468931093e 0x127c07484b9057d 0x5c5008c1e857f 0xc3e4e88351057e))) (q (q (w 0x133c4d0827901d1 0x8c2187c49f061e 0x3c06688350242 0xc9e4e88357126e) (w 0x127c242831d128d 0xd6e074800f0216 0xc9a173c76f05cd 0x316a187c30f06b6)) (q (w 0x134245856706da 0x1bbc1188b1517a2 0x3c0c480cd106a 0xd6c49885e7126e) (w 0x31c4187826f011a 0x10a400941898eba 0x4a193c3e50463 0xed41a8804f1b02))))) (q (q (q (q (w 0x1d0c15f8327075a 0x24c4137830f0312 0x236638875d011a 0x8c20c4c6470ac9) (w 0x62402783b5132a 0x177c4984189922a 0x6241a287908463 0x62649b8c45193e)) (q (w 0x6241c0838504a9 0x31c40468c9f188a 0x2363ae800f01d2 0x20dc44988ff1145) (w 0xd1c2068c170313 0x177c2258461071e 0x3a41b2845b0882 0x1e42137c937001e))) (q (q (w 0x9bc49b845b0bbe 0x8dc2cb8e0a84df 0x2415fc5f3063a 0x1dc0db89a10c96) (w 0x3a441b88931146 0xc3e2f38937001e 0x1a4c3388e29113d 0x6dc242810b0ede)) (q (w 0x3c49b80e91bfe 0x38a43258008864f 0x6dc2f383271086 0x24dc074800f1bfe) (w 0x9bc642830f064f 0x168c3e1862c861f 0xdb62f18de686b7 0x2b9422d844d06b5)))) (q (q (q (w 0x1182187c26f061e 0xc9c0c4435b8f86 0xe2c226835b068e 0xc3c1b2826f071a) (w 0x3c07489370882 0x33020c4c45b08c2 0x622137c45b0992 0x236046875d18e2)) (q (w 0x364069824d0171 0x34e6ff88a28173 0x12320c4c4970d25 0x306440d823b057a) (w 0x14b42d285b50352 0x308c0cf424d94de 0x307c24f80e9049a 0x3a215ec64b0012))) (q (q (w 0x243c421430f833e 0xaf418782e7019a 0x28042f3864b0012 0x234638849f0bda) (w 0x3a43ae8937001e 0x28b42698c78857b 0x210c69785f3070e 0xc7417380d3019a)) (q (w 0x2449b80e9001e 0x127c0cf85e70c96 0x192c00480e918e2 0x2f4c61a40cd8bce) (w 0x1d0c11a82a9089e 0x33842d18cf507be 0x3c07488371bd6 0x168c12640d38a5a))))))) (q (q (q (q (q (q (w 0x17b406680d31846 0x31c449b85e70c96 0xaf426784bb099a 0x982046c75d011a) (w 0x128c0bf40cd8026 0x2e743f540d389aa 0x1bec5b8417f915e 0x271454185d6833f)) (q (w 0x119a126c0f900da 0x29220f3c10703ce 0x6ec6674261863a 0x29244b1810301f2) (w 0xa7419e831d1872 0xc9e26989d2857b 0x3a418e8bf30119 0xb9c0bf435b801e))) (q (q (w 0xbcc22d849f061e 0x24500800f01d2 0x25143f642e79312 0xe041734387916e) (w 0x8643d342e788aa 0xb8c17385610aca 0x234157800f024e 0xb9e00b85ed0bce)) (q (w 0x2fc460b830f0011 0x113422c849f0b6e 0x24c0068359076e 0x28041c0838504aa) (w 0x3a417182e70bce 0x49c2f6808d055e 0x3334509430f801e 0x38042b281f90432)))) (q (q (q (w 0x49c17382e3061e 0x17b404682af001e 0x13ec68f42e79896 0x177c1c084751792) (w 0xe1c714817e861f 0x3c074808d05e6 0xc3c68f84851402 0x10a4554417f85ce)) (q (w 0x49c171837d1b02 0x17b404682af001e 0x26c404c417f82fe 0x5fc4d088af0216) (w 0x3c07482e7061e 0x270c04cca01011a 0x12d410c8c6a82ff 0x95422789c285cf))) (q (q (w 0x3a410c80930aca 0xb9c1a88229001e 0xd444e580990bda 0x177c0bf40998132) (w 0x1a4465640998132 0x127c13c417f8be6 0x49c04c8a068433 0x31c4007808d055e)) (q (w 0x1a7c17689be8133 0x40c083801d000a 0x4c409689b502ba 0x12ac36c869b0d52) (w 0x3a414e833d1266 0x16007808d01ee 0x22dc4c489450011 0x268404680e918e2))))) (q (q (q (q (w 0x1445742299402 0x274a13cc2291402 0x3a4337810116c6 0x3c5008005011a) (w 0x16114827906b6 0x1c842da80791035 0x371c6118d7319ba 0x179c50088250a5a)) (q (w 0x17b404682af05c6 0x9ca114c00f024e 0x2c7a064c44b0192 0x9ce064844b0132) (w 0x8a650087f50452 0x1e464f84cd002d 0xf2c1d38d8e84f3 0x165c13c8341077e))) (q (q (w 0x16d40d442798896 0x206c1f78b428353 0x6403c87c31a8e 0x179c09a81a904f2) (w 0x234074844b1b8e 0x334200cccdd0a5a 0x380c0f380f113da 0xcf403b8a030376)) (q (w 0xab203cc29d049a 0x1b5c33b87570f2a 0x8644c341358566 0x6a6002822901d2) (w 0x79e63882730fd9 0x32400c829b04f1 0x14b404680e90896 0x79c2968db117e2)))) (q (q (q (w 0xcfa00cc7ed1026 0x2d0c64f82e319ba 0xc3424f80c90bda 0x204c3f680190012) (w 0x3a414e82af024e 0x23450089a1001e 0x6a463881e70a5a 0x2df40044005800a)) (q (w 0x22bc6118597040a 0x228c04c80e91402 0x347a00cc00518e2 0x141469a82e318ce) (w 0x1e64566864b039a 0x49c0d18c070b42 0x203c04682af001e 0x2660028c711146))) (q (q (w 0x30e413481070579 0xa741028a57063a 0x2342a680990012 0x3c50088af01d2) (w 0x160028019114a 0x23200cc065025d 0x268400280e9010a 0x22042ca01001e)) (q (w 0x2344d080851362 0x3c002810b1402 0x38a4002408581d2 0x266074800f010a) (w 0x28fa064cc71116d 0x241c4fe861107ba 0x1b7c26f84e104ca 0x3314657878302fe)))))) (q (q (q (q (q (w 0x3242f9810b067a 0x3c0468005010a 0x2404c854d01d2 0xb743ae40059312) (w 0x3e2618c9e8013 0x982042c31d1019 0xc5c286408d853a 0x358c00385288133)) (q (w 0x1422e8c090aba 0x116a064cca506ae 0x35c5af40e98972 0x68e02a81fe82ff) (w 0x1d720d4c7c31685 0x14146dd41cd8586 0x7fe1bd859483cf 0x100a090c12108f5))) (q (q (w 0x2b44c980d100a2 0x33dc4924205881e 0x29c5a18dd506be 0x26f210cc1910cbe) (w 0x171431f4229987a 0x140c5dd42618b52 0x9e622589c284e7 0x23e402e8c491509)) (q (w 0x1fec08586b5108a 0x1f843ae80051076 0x2fdc3d480af105a 0x105c4ce883306d6) (w 0x20ec5b685130fc2 0x20b214dc835000a 0x2d2c72042ad8216 0x1d3c3a2869d11fa)))) (q (q (q (w 0xab4618883d0536 0x20d4002883b079e 0x192c11e8ae88537 0x20b419783151a52) (w 0x134c4cc84d90dda 0x20bc1568c310536 0x9e441a87fb107a 0x1f0214dc843079e)) (q (w 0x1d7414d82b38aba 0xace159875c8537 0x3bc6ba84650c25 0xf3c41e87e10956) (w 0x210c002883b1862 0x283215ec279106a 0x267441986311422 0x4b40978b51057a))) (q (q (w 0x198c15982ad1862 0x1bcc37a88fd120e 0x20f4417829b0de2 0x9e441a83cf1086) (w 0x38e214dc0051076 0x119438d861300ca 0x20f4417863108de 0xace508836b079e)) (q (w 0x363434c802b18dd 0x29ec03280f9138a 0x20f441783bb0e36 0x10640f842bd879e) (w 0xdac15982bd11d2 0x20ec4ce88331422 0x128471b41f1800a 0x29ec03289c48567))))) (q (q (q (q (w 0x38f2161c3bb0e36 0xb0c00c42dd89b2 0x1a744af82dd0e36 0x28440f887950f26) (w 0xacc1e7883d105e 0x20ec4ce883306d6 0x2ea40974019800a 0x41415e41f1825a)) (q (w 0x1a743a282dd03e2 0xacc00c873511fa 0x20bc4ce883306d6 0x1441d83cf107a) (w 0x33b400e8a5e8033 0x2db44da8109020a 0x1d1c354812d0262 0x3dc3c582cf0d2a))) (q (q (w 0x98c69e401d8956 0xcbc19a85d5053e 0x1be415a88530942 0x1a6c4cb878b11fa) (w 0x1f820f8c6950d26 0x20f4417801d0032 0x9040204019879e 0x57413184d509b2)) (q (w 0xcbc19a8b6d136a 0xb3c37987470d52 0x1bba00ec4ab0f16 0x20464f8041931e) (w 0x20bc00e87e1099a 0xf041e783bd107a 0x102131c0190f82 0x113c1e083bd0102)))) (q (q (q (w 0x1ea020c7c11386 0x33b433d895d06d6 0x38fa03dca5f0cb6 0x23f437d89070e8a) (w 0x11b426c87350e5a 0xdcc01f82b312ba 0x1f8425580f300f6 0x7c4e184410082)) (q (w 0x20f4417805d04c6 0x64002883b079e 0x20b414e8d7a803f 0x20bc4ae8ced14be) (w 0x106002883b107a 0x35d42fa84d5175d 0x12ac07980fb0082 0x106002883b107a))) (q (q (w 0x841cf8e190e15 0xd741b588390566 0x26742308833068e 0x110402087e1099a) (w 0xf3c41e882f1386 0x10600f80051076 0x276438584d91c75 0xacc0108423073e)) (q (w 0x1f41b588390f52 0x1bbc419834706ba 0x2044ce8c9f08c2 0x7413187e1099a) (w 0x20f4417801f0082 0x20ec1e083cf077a 0x20d400c87c1000a 0x6613c88430536)))))))) (q (q (q (q (q (q (w 0x1a540f884a70f15 0xf1c27c8390803b 0x1d7432585ea803f 0x127c487882c8043) (w 0x26244228843130e 0x141451888448083 0x98e282884480f7 0x210a14dc2a90eb9)) (q (w 0x127c020883500f6 0x1ee00c848b1a5e 0x34bc41686b504c5 0x1441d845b089a) (w 0x4c2131c8470f82 0x128450f41f183e2 0x262442242a98bea 0xb0e25382bd9462))) (q (q (w 0x20b41aa85050731 0x20bc15482c30e36 0x20d41fa84d3107a 0x98c22d844d1a5e) (w 0x20d400c884300f6 0xd54416407b8082 0x192c2d38643062a 0x2a0469783f50e36)) (q (w 0x129c250883d105e 0x37c2131c4ab0fc2 0x98c42289990732 0x20d4002883b1066) (w 0x26643c1882c84c7 0xb0e3e08835108a 0x105c0c88c491aed 0x23e433c805d152a)))) (q (q (q (w 0x9ea171c36b0ff6 0x34406c80ad0346 0xcd418a827d03ce 0x284439a86fb065e) (w 0x1fec417805d00ca 0x1b4c06080051076 0x1441d883306d6 0xdac54a86d28347)) (q (w 0x20d4002883b1066 0x6440d141e78082 0x34bc171850b03ce 0x18c438d82c31502) (w 0x1d7442387c1055a 0x20f4417883304c6 0x1ec00c80051076 0x129c2508041106a))) (q (q (w 0x68e42184ab0fc2 0x165c3e08d171059 0x10a442284151b52 0x34bc062837f1312) (w 0x31141798c9f0dde 0x20d403d80190346 0x12ac3f0849f0082 0x108448440199086)) (q (w 0x192c62e407b8afa 0xcbc16986f08347 0x6415e883483cf 0x292200cc8430082) (w 0x214a020ca470b9e 0xc143ae426381ee 0x7260e4875c84f7 0x1d72156c2df0eb9))))) (q (q (q (q (w 0x7543ae42bd858a 0xb0e163875c83ab 0x1d72162c2c90eb9 0x73c3ae42c785b6) (w 0xa9e153875c839f 0x1d72164c2ff0eb9 0x7443ae42db8602 0x75e0eb875c83a3)) (q (w 0xb920ecc1d90eb9 0xabc0ed42df855e 0x78615781e083b7 0x1d7215dc2af0575) (w 0xc243ae42c18582 0xb9653b875c85c7 0x1d72173ca890eb9 0x2b3c3ae42ed9432))) (q (q (w 0xc0657a875c85ff 0x1d72182cba30eb9 0x30dc3ae430997d6 0xc3e157885a861b) (w 0x1d721aacc490eb9 0x17743ae435b931a 0xe1e698875c86f7 0x1d7217ec2fd0eb9)) (q (w 0x15cc3ae438d9ab2 0xe666d5875c8723 0x25fa1cfcd890eb9 0xabc6ee43a7855e) (w 0xc1e183875c8757 0x9421d9c8eb0eb9 0xabc19c4251855e 0xf064c2875c8673)))) (q (q (q (w 0x1d721e6c5390eb9 0x386c3ae43dd982a 0xfbe15789f287bf 0x1d72202ccc10eb9) (w 0xabc36144119c92 0x296052875c882b 0x1d72157c2af0a51 0x44c3ae442194de)) (q (w 0xdb61b6875c8227 0x36a137c26f0eb9 0x33bc1d044518872 0xa9c2f243a1841e) (w 0xb2416144558c0e 0x112c47d42c9854e 0x23f43318b7a88af 0x2ab4233c6f10dea))) (q (q (w 0x128c26d86ed0e36 0x2c8c48b447b8952 0x2dcc3638aab14be 0x20646e0806b0632) (w 0x11ec71a84b7065e 0xf4c40a406b89b6 0x12dc494874f15fa 0x370440c86930d3a)) (q (w 0x1216077891688f7 0xc546e88a3b119d 0xe5424d832f0e4a 0x235444488c5036e) (w 0x127c2518203110a 0x2384287851307a6 0x26943a788e316da 0x2c44349869d08f6)))))) (q (q (q (q (q (w 0x121444288d508ce 0x11ee2e68bae88cf 0x12264cb890714e1 0xcbc18a864f142d) (w 0x17c407b84890de6 0x12ac45d85f311c6 0x24cc33b87950c2a 0x31c444344898b9e)) (q (w 0x31c46548e06891b 0xa1c1e14493930e 0x3ae25280ea8947 0x2c4a252c193098d) (w 0x12d64d282d10ba6 0x18f225bc2431c11 0x346a263c60509f2 0x173c70544c98366))) (q (q (w 0x218227cc31d1872 0x229c4c488b10fae 0x141e4568835000a 0x143645380051159) (w 0x8e10680231855 0x29cc2e78c930aa5 0x7a418e8a72841b 0x14e656088ac8a53)) (q (w 0x350a2a4c44f163d 0x194456345538132 0x15964c488b08abb 0xadc615802903e5) (w 0x280445641f3853a 0x141e29c8506856f 0xcbc6e0881910fd 0x141c28c88ac8a73)))) (q (q (q (w 0x15ce14d8a6a8a0f 0x32946ef8c090ef9 0x11345608b1a8b27 0x32458d45958b26) (w 0x112c2268ddf0b26 0x12ac3c540c98b2a 0x3260648c568b27 0x134468f85871035)) (q (w 0x16e648788628b2b 0x10a42dec2a50b29 0xd5c1d683e50876 0x24c1f78c568b8b) (w 0x39c1c943ef86ae 0x15ec30a40e7877a 0x86c33b85c30f2a 0x103466c81db135a))) (q (q (w 0x358c1c983a907de 0x32dc2e2849f06ae 0x6c43f980c90fb2 0x381c2de421b91c2) (w 0x1714073821b06fa 0x39e5e68849196e 0x307c2c386510b7d 0xe4c1d4840d18e2)) (q (w 0x32dc07380051ac6 0x1342073c3570b8a 0x177c0438ae30efe 0x239c62b8849055e) (w 0x11841ab80e7000e 0x327400940e786ae 0xc3c1a18ae3010e 0x1e5c64f85df089a))))) (q (q (q (w 0x86e1ab8ddf08b2 0xc3c1a184290761 0xd5c6ef844f019a 0x4c2148c88855f) (w 0x12ec1578c56861f 0xabe073821b099a 0x12ec15783ef103d 0x39e1ab80e70436)) (q (w 0x334187839f0789 0x267462b82f30bbe 0xd5c07389d11bbe 0x116421d85948437) (w 0xefc1e28343075a 0xd5c4e88ddf0682 0x10cc6f0421b8436 0x8c41cf42af861e))) (w 0xd5c157821a8463 0x73c0e70462 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,93702598165064096694992915),(2,2040039),(4,136901614182452),(6,119860593524869),(7,15100780691),(9,119860593524871),(11,119860593524883),(12,1135044006570106920),(14,5699666615676275420161756730138644),(15,1148544363515273416),(16,140204443902004),(17,7221270710536817952140875106910213),(22,71946615422695656987404639681611186180),(23,515044718533180521813973803150),(32,4612122901679660310548),(33,17047003262),(34,9408839372927153684625),(36,1612345298024325127),(43,1148541614467727495),(50,14647043593583743614985),(53,2576128492271973256361501207535641),(60,32040260790883575384055833),(61,4612140935322240917521),(64,119860593139845),(66,69822679785494),(70,69822679785492),(76,1751958533391704108),(81,1207024624592855044),(82,103365100068916),(92,515044717463179285298995593348),(97,837764099563708551),(100,15369576601),(102,981900731069595794),(105,436899197472710678),(107,102266460979345),(113,262472003489930288054682533909),(115,15369715913),(116,16980336850),(117,1416267479735343670697610428981491993435193373),(137,76473265994285508910686260),(138,25994340335139282386731012),(144,122060220711059),(149,1261090910469521416),(153,16711122998),(154,4612172462716038299684),(159,101165338599559),(163,12101501001654058819601),(171,1013423726082072711),(179,4686036000754431860777),(181,9335043388883439165585),(184,7674638251220450508936),(186,1004423673720004748),(189,136899399221272),(191,62871005538427247334113413),(192,936832844864520327),(193,42207532655818064223487422742362464392),(196,1265581320588156950),(207,3547327),(208,9408807865323961450646),(209,140204444344510),(210,1585320401322975249),(211,4686022490505305563183),(212,1031445275578392782),(213,69823399128566814393819289),(214,1335320),(215,140204712960188),(218,24741763153925),(219,1139536063473451095),(225,10773132750418941878293),(226,421967749281364223386256700565464404918293),(227,732948758531360015135107252228),(228,95119098552372),(230,103366442500148),(231,92919806599220),(232,125905424130100),(234,828757449729155124),(235,125905692565556),(236,125905155432500),(237,774711505958502453),(238,1026915284316102788),(239,436899746289098769),(240,1026915284114505781),(243,391851654649405462),(248,170158797820741757707687475583432677031944),(249,7261984144513478249273217291558953),(254,95668787273862),(255,118211393167513),(256,126455515504774),(258,569512871704852527901645709457),(259,16980582584),(262,4685968447310246895654),(267,9445804949459365920953),(268,7933027803180045574277),(273,269902968640626434001976442908),(276,940931148534572090232270340162),(278,1769972931565568044),(281,1153061707439792191),(283,71939609054679745840750600),(285,102266259734690),(290,1387168612170965012),(291,14698602649),(292,154489773064237),(294,3726571094802541256709),(295,140753461969069),(296,1139537709519003701),(298,4685791280266009529418188837019673),(299,21104029974474776529288369846882811928),(300,63776814450411633946804369),(301,138554371768461),(304,9445881521099062771887),(305,11807303344999421419545),(307,999887088273965119),(309,1720444885033271343),(310,77078282337941328869294242),(311,120958628175924),(313,1153061706769203362),(314,140753327480999),(315,1148557008100360354),(316,1761485),(317,103915459944500),(324,3959873558),(327,127008023109798),(332,124826276812127629019258942),(333,12013690932),(338,15369724105),(339,12550823988),(340,68725987065947),(341,2150158270771006118239077379776518),(342,136901614051380),(344,1387138925356941332),(345,563003285842878534),(347,16980295766),(349,138551149953077),(350,101167016476724),(351,69820152118737342933704712),(352,103916265316404),(353,103366039732276),(354,103366442385460),(355,101716168220724),(356,102815344336948),(357,13208332681420103868489),(359,1927609366165757972),(361,15237402456538739040278),(362,130870131137938629398536230),(364,31133049903827740552192025),(365,139100906020916),(366,1585320400987480137),(367,136351858360373),(369,139100905775156),(370,851275997957562420),(371,101167016550452),(373,14905446623357744545814),(374,1139514621251829812),(375,1117010918779699332),(376,59485508650031222213458178638443257922),(377,1794205),(378,1135011021490192539),(379,26389956968456),(380,2535563673064448460006931931799569),(381,628943060570866151695617171481),(382,9408623198495906701364),(383,124806919127092),(384,118208037281844),(385,9445872497402972487837),(386,140204712501300),(387,9445872497402972487732),(388,6789203555527171481652),(390,887312493034127412),(393,279253416688271382),(400,1878070867561734170),(401,38387896273771052065546287),(402,12617996332615961337863),(403,14429634655),(404,139654017310906),(406,136899398991896),(408,436900846270660656),(411,13134644785966536564809),(412,9150490372056238178357),(414,67),(415,887298196832829572),(416,896305396087570564),(417,950348591616016516),(418,124804368744580),(420,572010485298888759),(421,1459208065542299657),(422,77078245336349749439611014),(423,99143871148959455724503044),(426,9408636703796895031348),(429,140754468184116),(433,1026932878649892996),(435,3579091736498683846664),(438,8744788131264694026292),(442,1067478469435760772),(443,807160482324201356930176049158),(444,53332622934064),(445,9408839381174766108724),(449,8043748802220925706402),(451,1148557008099885108),(454,6789185535631103860788),(455,963883583378350214),(456,139100570230836),(459,626464157034187869881665462326),(460,9408979012007419461684),(464,54504352009753514187713982967000145928),(465,1720444882952609847),(466,311992929939422362203222278210),(467,1139537705760907317),(469,9334737104521325355032),(471,936859236700397701),(473,125906430500916),(476,6493974569610130817159),(477,15053020595190753755202),(479,923326993851793540),(480,103366442246196),(481,4685936895723636596744),(482,932334193106534532),(484,1148556458747240655),(485,986377388634980484),(486,8449626711987856973876),(489,193520556818509),(490,114860939934234693262360653),(491,9445881510652964102334),(492,1711436586065436741),(494,125909249400884),(495,138548733771828),(496,126035128835749417312296977),(497,139654687866976),(499,140754468610253),(500,14905446627756126642193),(505,84672462872628),(507,127007083176069),(509,13209454080476299665487),(511,1950092727203307561),(513,1035942826683719814),(514,116010826104884),(516,3800358072196891090951),(517,1017935026518900883),(519,126457260597391),(520,138546787024920),(521,17614238560735380225243086713983975468),(522,9150305720623023923253),(527,140202833838287),(528,127008962355252),(531,1013430876330598560),(536,1153045213423935648),(547,1144032512986611838),(548,1144052860663251130),(552,7563957791725995524232),(553,1040449724912705683),(554,1148542163887808564),(555,140202162643145),(562,1540298698364862486),(563,982999348172499781774869766169),(568,15237433991083321770006),(569,7674552683927042113669),(573,563003286044172317),(577,31133566412661803815411720),(578,423386195674996755),(579,1040449725517078678),(580,74958013056127567571165209),(582,123704857116804),(583,1040457422635385037),(585,15101255881),(586,140203706269883),(587,1860056471401062422),(588,1794203),(589,21475172369),(590,1126023616599310493),(593,4685936895723166638088),(594,1153045214564819101),(599,314468810091802611547632033836),(600,307041169708493860410606764060),(602,1022632168001088806074351689766),(603,1603336999258169389),(606,139102919516317),(610,77380403053827703516528797),(611,1153061708313092311),(612,10920963413135516311560),(625,93393320049403090404974596),(626,1148548762098712766),(629,14899929235),(636,69826370789398),(639,1148554259388358860),(643,14362550358),(646,14362132566),(652,16711360564),(654,9445881507354093740240),(656,140752589643936),(657,12654930343813439741990),(658,1153045214564786336),(659,16980385952),(660,4686022494356817502249),(663,15436906723),(665,15101173893),(666,1477295590097887300),(668,792320012448531250890679009321),(670,990902429813047449),(671,101716101103669),(676,125357748543620),(680,14130701413051953504329),(681,262473513798528459466831339524),(682,31133049917338539434254358),(683,124825649622825273462874167),(685,968377286326796340),(686,139104932274228),(687,1878069770868662313),(690,136903559987286),(692,8781690626611434561671),(696,563008784071827497),(697,86321730314292),(698,1616836251590639624),(699,38388006954235494054682697),(700,454892702778392617),(705,1639370194458083372),(706,210015244607582),(713,15385147560757058314260),(718,1648378493358686254),(719,1648386740299874350),(727,1279107512498626572),(728,1076487318427402390),(729,628945781760990156851004973196),(732,1008876143908749404),(733,932333093527847048),(744,14698602643),(756,16711950520),(766,140202833838225),(769,1261048029516038161),(772,1026936177587454109),(773,4612122919274463797284),(779,3209981195944441618440),(784,1148557008703864884),(787,15101100189),(792,436896997912944662),(795,1747456585514975276),(806,17114800353),(813,1751936540138848260),(814,3407920),(815,121509860581509),(816,906280312266797301755026128942),(817,3449113),(818,973058653721318497156032217154),(819,1823994134176776196),(820,3318039),(821,1842008532686258180),(823,247727118509875222),(824,1261048030589820950),(827,3547445),(828,3579091736498750930966),(830,1040455223410835663),(831,3318029),(832,3481873),(833,1033125766064871907334),(834,3252501),(836,4685909891718998056982),(839,51509329287318229683920247373133037572),(843,176480005865564),(845,3514649),(846,3547417),(848,3318043),(849,3350811),(850,2629917),(851,3394439627832545198100),(852,3514653),(853,3547421),(855,120409141018781),(856,1040449725516685447),(857,3252519),(858,4685936918815998140441),(861,1589797059492626440),(862,3481897),(864,3547433),(866,14352044320389790793794),(867,1783483730447679532),(868,1819512527466643500),(869,1842030525603495980),(871,990879889489027212),(874,169882936098908),(877,1396172513025081391),(878,7674624745370176069774),(883,3547447),(884,14499618272979467206722),(885,14794766178158820032578),(886,14942340130748496445506),(893,3547457),(894,3252549),(895,6652877960071084024494451570294788),(896,3252551),(897,886396201694690895436865437737),(899,421967749342211455522458759613479662010372),(900,279249567927812104),(903,3449161),(904,3481929),(905,38388006882169101574660118),(907,124826092304153396034289690),(909,14610298737421724516418),(910,1896082519909613618),(912,1134987379439861884),(913,1143994578694602878),(914,262470492148165809933201719312),(916,963850593599782998),(919,3449175),(921,3514711),(923,80273342496822),(924,1035908187637710950),(925,6247229765881803170348101124898822),(926,76171108312835801694470319),(928,684627416702812184),(929,1008886589873487968),(932,9371981930072179581093),(933,1761476),(934,1153045214095057056),(936,628943061603883831368224251945),(937,3416421),(938,3449189),(940,2924897),(944,3449191),(945,3481959),(948,32947139744644019507281964),(952,4095636594410358423596),(954,122406174444905658178486278),(955,6247244621162274576897000062631940),(956,69521425950599287018160262),(957,762603103169222970812420751366),(960,136354073264332),(961,4686035996358532849689),(962,1148541615004549255),(963,15089733919008555704326),(965,1878069770264682516),(966,1148555906038071348),(971,15369732229),(978,88520953921552),(993,125908712800453),(995,140204712624301),(996,423386198627786759),(1003,572013781216305193),(1007,1013411082101039257),(1011,120957151789188),(1016,279245718563242001),(1022,125909249663172),(1023,973052910991602402545413726274),(1024,16980582625),(1026,15101255837),(1027,1153060608666992797),(1028,1387164214124494889),(1029,1071983718800367782),(1030,34088551882774),(1032,16980385945),(1034,63473212927221098099327446318045315116),(1035,58492522495126516876928237622786449452),(1036,21475205161),(1037,1062975421309206734),(1038,29140413972516),(1041,139103322087600),(1043,16980386007),(1045,101715093651496),(1048,64987510873690425371467801),(1055,1139541562978214096),(1061,93394131737687874263891990),(1062,9187491968584946090036),(1063,563003285104361501),(1066,1153061707440578720),(1067,38388006895679899986894865),(1068,21475876919),(1070,3579082725450735714312),(1085,932341890627543180),(1086,14647012062339038109700),(1088,1720444883154198590),(1089,2576175538225075449395465035399212),(1091,136349240836228),(1092,140204712960220),(1093,1270064574820999191),(1094,8228184702363708260488),(1095,1139521217516249241),(1101,140752589529248),(1109,1396149973305188390),(1116,14093884496543895789647),(1121,12101960372664676982809),(1126,12618144960200965808201),(1131,124825391327875845084078121),(1133,1333121018059104264),(1135,12987985061900783788040),(1142,2892057),(1143,29319919527911915526496276),(1144,1720444885033271358),(1145,1720444882952806462),(1146,110511187476625),(1147,3468379737509561810964),(1148,3468379737509561810952),(1150,3383639),(1152,31133308234815862963617800),(1153,3383607),(1154,572025878663061559),(1155,3416445),(1156,563009333559525456),(1157,1589839396126687324),(1158,4612235513113774637133),(1159,69827377725495),(1160,130857387319462),(1161,1153061708313116883),(1163,423386195406520339),(1164,2951807851951399550984),(1165,2150098843603716459575852614696964),(1166,1116976829422428209),(1167,1540282755446104086),(1168,2056412),(1169,140754468831452),(1171,17114521753),(1172,3383679),(1173,4686035998008136097847),(1176,14094508165),(1178,1387154318519672857),(1180,1013411082570768519),(1181,1612349146651205702),(1182,3416349),(1183,2892061),(1184,572025878327255088),(1185,10920801280799883444249),(1186,4686036002953455116317),(1188,3137889),(1189,210562987049040),(1190,9445881522749269713084),(1191,9445881510652762488994),(1192,17114833145),(1193,140202162667670),(1194,17114521750),(1195,3800421130838347137049),(1196,14611532850166615474222),(1197,16846127300),(1198,3579091739247999860806),(1199,3514721),(1200,2892097),(1201,34088417640484),(1203,2693503884329522348057),(1204,139103120875677),(1206,139103322087625),(1207,1148554258851373191),(1208,140202162593927),(1209,1720444884831944759),(1211,1992356458997280194564),(1212,7674638264415596716168),(1213,15101173961),(1214,1860020734655873062),(1216,262470492037476332793191841836),(1217,7231862353554427674757),(1219,1802455),(1220,2089209),(1221,13134536684179162431493),(1223,86321931550855),(1224,16980263069),(1227,3416373),(1229,118211594494087),(1230,13758963869),(1231,572025878461530160),(1232,138555176222816),(1233,1013396238090027144),(1234,3383655),(1235,13208364209366676987945),(1236,9445881507354093674656),(1237,140202833739929),(1238,1387137824704405529),(1239,8781690634858846077128),(1240,4685909891718528278550),(1244,1540278906014343187),(1245,2547774),(1248,3121509),(1249,1720525),(1250,1261037034399662085),(1252,196271215165548),(1253,112713432334472),(1254,13758963848),(1255,15385147562958699012137),(1256,1605779),(1257,14899929238),(1258,8781681617762845589669),(1260,3579091732649990455304),(1261,1121498015665127448),(1263,14430027926),(1264,1396185707164614694),(1265,3375166),(1266,69822679760934),(1267,69827377725502),(1269,2629929),(1271,10330568524684251570193),(1272,900803498021822473),(1274,1017933926738911410),(1275,1031446924644434117),(1276,4612235508163019161636),(1277,37783433305389451108974621),(1279,3579082725450735730696),(1280,2072825),(1284,7563957791726800871560),(1287,14905469169393964777511),(1288,12618036865012607426579),(1290,130868544510761266101559304),(1293,3449129),(1295,563017030140936284),(1296,563017030140919888),(1297,169328482099236),(1299,12618144956902162448454),(1304,572025878663102551),(1305,314470321470415540720478142508),(1307,15237474527328594370598),(1308,1396185707164639270),(1310,2072795),(1311,208915733127260),(1313,2891838),(1314,53332622934078),(1315,563017030140674077),(1317,9445804942310728138925),(1318,77380550641284494938177735),(1319,101716705206406),(1320,1148555905367113890),(1321,68727664902206),(1322,69827377856560),(1323,69822679785510),(1324,140203236532443),(1325,436899746759032880),(1326,24181209932205710035435528),(1327,1787965337157812228),(1329,9408839379524223475862),(1330,76771438588954122675101721),(1331,99135717629532080812924953),(1334,34088551882790),(1338,1878069771338817604),(1340,68726725247024),(1341,15089828501747556081668),(1342,141303955308668),(1343,572004985123282969),(1344,17114554525),(1345,2531609),(1347,14698602646),(1349,1153045214564835488),(1350,69825297047590),(1351,1860056471401062438),(1353,110514207334535),(1355,3579082721599223398417),(1357,1771072099553237975048),(1358,2287643984011888607240),(1359,77380403053827704187617437),(1360,16778936483),(1361,887310291930628229),(1362,140203706245310),(1363,1261038134985170951),(1367,1002816059322052934992117514246),(1368,1153045214095073440),(1369,1720413),(1370,125908243038405),(1371,1153045213625295005),(1372,1071983720075149383),(1373,14765072517),(1374,125909249327237),(1378,16711139452),(1379,140754199715892),(1380,1878069770264682532),(1384,62870636617056572025143429),(1385,74961075566961964667256977),(1386,138551150108828),(1389,8117414159882596360325),(1392,16980386002),(1395,1720444885033402430),(1396,9445881505702812680354),(1397,9445881505701738938530),(1399,139104932864184),(1400,122060220711062),(1401,120410953105555),(1404,69827176415294),(1405,69825297104955),(1406,1585336894333083677),(1407,21103644608692608973194863281422131204),(1408,1396149973036507155),(1409,846844682422641374280125177878),(1410,1153061706232332450),(1411,19949194611138482535448580),(1412,1585335794821341201),(1413,1148544913740849359),(1414,16980304029),(1415,139104865722574),(1416,983009019209995691254937231378),(1417,13208332681418425950249),(1419,572025878662856733),(1420,1040449725382860936),(1421,136354073288905),(1422,208915598696540),(1423,125358420066436),(1424,1117010919182401686),(1425,14942159953224739758086),(1426,11437373169107428777991),(1427,208915598770235),(1428,62871559003799854209179781),(1431,68916889231292180689322141),(1432,8781663611061588770958),(1433,15302459539),(1435,208915598639163),(1436,1761373),(1437,1117014218254172317),(1438,1148554258851373213),(1439,136353871487108),(1440,1720550988039798831),(1441,14765711556),(1442,515045625780947561594479673489),(1443,66498852615657145986785288),(1444,76170591772475986719899784),(1445,1540282755445891091),(1446,140204712845519),(1447,3456759802610970293228846808983953707041439748),(1448,153933305790469),(1449,1445703312832929799),(1450,2302014),(1451,1711436584656273453),(1452,14021128846212858519629),(1453,12618036865013211799574),(1454,1765480330611507246),(1455,7674638256168252850309),(1456,1148547662855405744),(1458,1396220891536703526),(1459,1148544913673683120),(1460,1715930838569099332),(1461,8032705751221024315005589015511069),(1462,1585335794821480477),(1463,1153060608197230779),(1465,1819524075560099884),(1466,1010191112170163810792387452994),(1467,1711436586065633325),(1468,21475876923),(1471,21475205137),(1472,14647106643980540108804),(1473,1333088032240345093),(1475,1148555359436914878),(1476,13134536697924534214661),(1478,140203236311206),(1479,14094897809208564785231),(1480,572013783833567273),(1481,14093884496543492988990),(1482,140754602811567),(1483,1135030266031128732),(1484,1153035866635477154),(1485,9445881514501657575622),(1486,572025878662799389),(1487,269902968788186869195566759980),(1488,1819512527466668073),(1490,981902380337037398),(1493,119688342092277903713206338),(1495,563017030140936221),(1496,5755947168027521040438),(1497,1540282755446136851),(1498,1026940575902449864),(1500,2941239),(1502,122408425186410819356295234),(1504,563009331210412054),(1505,4612122901679794528278),(1506,14430052485),(1507,563017030408970281),(1508,118211594543305),(1509,114362699792517),(1515,4686022494356415168604),(1517,1720444885033402462),(1518,1117003217700716560),(1519,8117490733720645378193),(1520,20937876497285489741964483696322510914),(1521,17114833101),(1522,140202431144134),(1523,936844940499099788),(1524,140754603163823),(1526,140203236540614),(1530,17614096554156082120619024945135108102),(1531,1585320401457192977),(1532,905324690909896837),(1533,175926021578769),(1534,16980385988),(1535,1153060609606852828),(1536,31133418946813199999639560),(1537,16980181064),(1538,828750302635237509),(1540,7785431311701242953865),(1541,8486470663288422318214),(1542,101165808427143),(1543,4612122919274464075798),(1544,62870636653085369849487496),(1545,14765744324),(1548,129757876101284),(1549,6789122479188201316485),(1551,1135030266232430748),(1552,12618036868861838041110),(1555,4685936919365754150934),(1559,15369773261),(1560,563003285842878486),(1561,1261055728110739476),(1564,34088551858198),(1565,37783433282871452972195881),(1567,140754602934447),(1568,15237906891035434999890),(1569,1153045214564942025),(1570,14765596805),(1571,1396163716931960851),(1573,127008761307337),(1574,1148544913740783817),(1575,1153061709118496990),(1576,1153061707440578750),(1578,29319919527919614859599897),(1580,1153061708313141438),(1582,140754602811582),(1583,1139548160517439645),(1585,118211594543254),(1590,1720444885033271351),(1592,2040033),(1593,121504558719031),(1594,1720444884832075831),(1596,14899929286),(1597,122060220784775),(1598,14899929223),(1601,1040453574143393927),(1603,139103590695076),(1606,140204377366732),(1607,140752589652175),(1608,1261048029516054545),(1610,479138343962291101425352960164701283926060),(1611,14093884498192760496183),(1612,169328482099220),(1613,139102650998985),(1615,1802387),(1617,1071983720075305137),(1619,15503483006),(1621,1396185707164614678),(1622,1396185707164639254),(1624,15385147558008279416877),(1625,122060489285767),(1626,4685968444013859700798),(1628,139103724937380),(1629,1148555359436914863),(1630,69827377741886),(1633,1387164214258737193),(1635,1365185175439622160390),(1636,172884213794315999365151217887529065201710),(1637,15235514564),(1641,8523427206779433664659),(1642,9298059812248247607377),(1643,9408879935014238273736),(1645,178283314408939000453610389508),(1649,262470492037476332790507159556),(1650,1819630178432114729),(1651,3800421130838347161625),(1652,124833028351988749761298454),(1653,11363649242107862032389),(1654,119687567288493311217205314),(1655,1071983720074371111),(1658,130857387704455),(1659,120407261945996),(1660,2150158273491163044391432973639684),(1661,1035949974515990728),(1663,3800484172986658979881),(1664,15237433991081509568537),(1669,8449347462419258081413),(1673,1013431975908999325),(1676,1387137825308483604),(1678,140203236565190),(1680,140203236565158),(1682,13208364209364596613161),(1683,391843407708004377),(1684,1819512527802261548),(1689,1071983720075501775),(1690,140200551743650),(1691,29319661214948087363190792),(1692,8782530966338594028248931724574726),(1693,6494042131851214160008),(1696,1117002668414541833),(1698,9445881521098123239623),(1700,1387164214124494893),(1702,428359293447726618612752400430),(1703,136349710737540),(1704,127008761045158),(1705,136354543165644),(1706,1139548160047980764),(1707,828750302635130934),(1709,31133418946813199999688726),(1710,1117023562760503398),(1711,125907840344228),(1712,1148554259522642124),(1714,122105418738546643587923990),(1716,3800421132487614603289),(1717,1117016417277452492),(1718,1035951624051941576),(1719,1585335794821341257),(1720,8032705751221024314995693410861085),(1721,127008962699471),(1722,262474421489161483201370275844),(1724,1117024113858846924),(1726,1139536614907412644),(1727,16980377696),(1728,127007486189734),(1731,1117003218775326857),(1733,118210990121105),(1736,9408979010358152020125),(1737,140203236565127),(1738,936844940499099784),(1739,127001042673703),(1740,1153051260939264175),(1741,905313694451302533),(1742,38387195238940657974698025),(1743,1585320401457242129),(1744,31133566489232894025179177),(1745,12618036865012607639574),(1746,1387137825644060713),(1747,9150274191577006022788),(1748,936859236700463239),(1750,1148557008704413871),(1751,720660063086321797),(1753,2072739),(1754,16979787800),(1755,1819630179841818668),(1757,8191286718314249896081),(1759,1585320400316342301),(1760,175930383654953),(1761,3468379728163712974868),(1762,9298010288047657279635),(1764,1026935627428962436),(1766,391843407707971604),(1767,175925551816745),(1769,14020966716627682312237),(1771,936859236566245521),(1772,446468079699696563647250176208109058965570),(1773,7637857366808617689224),(1777,119860794826885),(1778,1033125767164584837124),(1780,121502545199166),(1782,4685909891718528278553),(1783,32038674262801896899411984),(1784,4685936917166730846270),(1785,1010196854899879905402200621122),(1786,8191322731717166416004),(1787,9298280511169976664088),(1789,20937876489859058136833828505528745992),(1790,31133049917337438513209366),(1794,16711442556),(1795,136354543149262),(1797,69827176546359),(1798,138555176239228),(1799,1771072099553237975057),(1800,123708548292741),(1802,279245719435616264),(1803,140754602909886),(1806,1843419),(1807,194067963387921),(1808,139102650925213),(1809,563005484932898857),(1810,140202833682585),(1811,1148541614937571529),(1812,4686035998007800291353),(1814,125358755610756),(1815,1071971074282225837),(1817,210564999929897),(1818,1445725305884565583),(1822,1585320401457242185),(1823,7708187255893969360900892949757981),(1829,58488547095799759462933123253595029532),(1830,8412152194057900466201)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2732746 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x39a10dc9a50ab1 0x113406640e7854a 0x75c2a540cd889e 0x141427242318b16) (w 0x78c0f48d5c854b 0x186c6cc82ec855f 0x17d426a8a1e861f 0x17d430943578942)) (q (w 0x24d423443938942 0x56c01282b8873f 0x3142012c93d132e 0x75c161415b8c9e) (w 0xd54053887a83af 0xea62668bde8573 0x621d6cc711081 0x21041d688371402))) (q (q (w 0xeb60028d6c8033 0x1e02114c3f90451 0x101c69943b189ce 0xfe60048aee87df) (w 0x195426089210c45 0x20841cc88e2880f 0xcbc18e84c107f2 0x11661fc87d88867)) (q (w 0xe6641084c10731 0x13e458184e10b39 0xe64471831d092e 0xfe441082ed04be) (w 0x1dcc47e89030216 0x2d4c3318c331646 0xcf421986f10dea 0x10ce1fc87f28733)))) (q (q (q (w 0xb8c219839908b1 0xfe44564399880e 0x24e41a143998732 0x130422d826f193e) (w 0xe6409381ad058e 0xe6608588f6858f 0x2adc0858dfd0fe5 0x20443c087d9086e)) (q (w 0x28f41d388cf191e 0x200426085090caa 0xe9c40088ac874f 0x323c5d242c7858e) (w 0x28f45fe892307d6 0x13040db88ad0ca6 0x6da163c2c7072a 0x184a1d3c095012e))) (q (q (w 0x1d470a43eb9566 0x40c083865a87f3 0x1b443e8d70880f 0x257c098812d1b7e) (w 0x6546dd44338d36 0x89e113801888b3 0x7320e8c1d10031 0xa6c15e44698bc6)) (q (w 0x13865dc8b12892f 0x13e608c811f110d 0x4f4028846908f1 0x7941894469823e) (w 0xd5460882fc88f3 0x32445945599b2a 0x20e04180188b2b 0xfaa2cec1e914b9))))) (q (q (q (q (w 0x32442f43eb920e 0x12ac30a45bd90ca 0x326c07483828b7f 0xa0c36540e98896) (w 0x370419783350632 0x17160138de48b87 0x263a2e3c5ff1299 0xe5c0db45d780fa)) (q (w 0x118412c873706c2 0x21844478991193e 0x2c342eb819b1006 0x966327851c836f) (w 0xe5e19f8c711041 0x2a8411c89890891 0x2084306833f0896 0x2084702833f0e52))) (q (q (w 0x6b419f4239867e 0x1c8c35a88028893 0x208400289890e72 0xe5c3a18449067e) (w 0x36cc39042398472 0xf145008780867f 0x1c8419f83bf0796 0xe5e2808c7a867f)) (q (w 0x36ba1dfc00519f5 0x66c60d43cb8336 0x147632789a88893 0x5fa247c3bd091d) (w 0x15ac3b4417f8016 0xc8e2cd83228baf 0x2e7a071c33b01c5 0xc74344433b8ad6)))) (q (q (q (w 0xd9e26c83668ad7 0x2d02012c0fb0049 0x2c15c45dd8be6 0xc3e30e830e8573) (w 0x35922f2c243173d 0xb8400c45eb853a 0x622f7c5ef05c3 0xa4c00c42918522)) (q (w 0x72e0e580188527 0x620e4c1c90031 0xa3400c4297852e 0xa2e1458018851b) (w 0x6204ac0950031 0x23c00c409b8136 0x22e0458018811f 0x6203fc07f0031))) (q (q (w 0x73c00c4087810e 0x7d60fa8018839f 0x620fbc1f70031 0x74c00c41f983f2) (w 0x24e049801883a7 0x62109c2130031 0x2400c4215842a 0x87e10f80188013)) (q (w 0x6210ec21d0031 0x88400c4225844a 0x7f610181fc8033 0x76a0eec20303b9) (w 0x80c17441db8406 0x276101809c8443 0xb7a174c2030a7d 0x140c57842038406)))))) (q (q (q (q (q (w 0x14fe0e8854685bf 0x17b2303c2390e95 0x9c40fe460f85c2 0xd0c11c845c8c33) (w 0x15820d6c127035a 0xd142d08ca70682 0x2dfc6db42398e46 0x129c2c089088683)) (q (w 0xeec6948343883a 0x262439143458cce 0x6b43a087371c52 0x1ca419f848d0e86) (w 0x17b20d6c8870c0e 0x22c06d433f8012 0x1142246c0a90522 0x19bc3f94451852e))) (q (q (w 0x1446546078fb2 0xa3411d461d91aa 0x26c1da46238526 0xec627683b08c5b) (w 0x5c009800d0359 0x16241ae854a801b 0x7ac01586fe802f 0x286c50889430422)) (q (w 0x299c03b836b0e5e 0x308442f402b8e1e 0x117a108c86110ce 0x45c0d64589880a) (w 0x262445d411b8236 0x1bb45c085ea8c5f 0x13341ae84608bd7 0x1e5458e8b1286bb)))) (q (q (q (w 0x18d63688677134a 0x165c2e98b650c89 0x240c4d28d251626 0x7e42b3459783d2) (w 0x45c0764385870a 0x2e5c49884990472 0x18a42b189110bbe 0x2af2076c5a1070a)) (q (w 0x1d2a0e9c52d03a6 0x1d240ed449986c2 0xd4e1a989ca8c73 0x78231dc6510bdd) (w 0x16400c80d504a6 0x10f4549829700a6 0x112c6054053800e 0x302c02889de81ab))) (q (q (w 0x1d2a0f0c0050896 0x74415e40338066 0x18f64158b330536 0x89a31fc08f0281) (w 0x30c0d642938526 0x61c0c5814b029a 0x1d8c0f985948187 0x1b8c4cb87530d7a)) (q (w 0xab414e89e10dbe 0x183c2f6886303d2 0x22fa0a6c005116a 0x1ec20a6c14d1312) (w 0x4f40ca805d0946 0x368c2aa41f38276 0xc7429181f30202 0x183c156886303d2))))) (q (q (q (q (w 0x22d40a6889306d6 0x7ce4c488bf000a 0xccc5118209069d 0x32645c1866b0e0a) (w 0x265c35e87110de2 0x1b8c481810f021a 0xa7451c85550dbe 0x21e40f48da1063a)) (q (w 0x218c00288b506d6 0x224c4c488bf03e6 0x85a0a6c60f029a 0x22ea0f9c52d085e) (w 0xff42354209829a 0x139455c421788da 0x34a44554333862a 0xee21a7c2831742))) (q (q (w 0x166c57343b980fe 0x6fc29b43fd863e 0x11ae2bf89c90afe 0x14b46b981131035) (w 0x982089c5871972 0x171c30f82ed07ca 0xe12130c5ff0b1a 0x72411343858b42)) (q (w 0xf960fa804f0476 0x148e3e184cd1685 0x76a29bc1f71aa1 0x7442a5458d8072) (w 0x13bc02b87788a97 0x2d9c127826c8b2b 0x35a443745c78b42 0x10342ca45ff91a2)))) (q (q (q (w 0x13bc2258c790c86 0x87e1f2821e881b 0x321f2c42d0019 0x187e3a685211562) (w 0x13d629084f50019 0x149427984e90019 0x23c0d644318862 0x228a279c08309d3)) (q (w 0x81469a45258412 0x190e504800c840b 0x9cc69a85b50c89 0x14fc2a582310bb2) (w 0x13a411342738a06 0xe34164828d043e 0x87e0e8882b092e 0x193c0ad8e170019))) (q (q (w 0xe36060800c844f 0x5400580110359 0x460e482928017 0x1f3a00ac19d0281) (w 0x10dc00641c98a4a 0x313c2ec85c71616 0xa4e52c864f09de 0x45e0a0811709e5)) (q (w 0x192413084c70019 0x24c11c4261969a 0xa4406d4239810e 0x32ea148c191015a) (w 0x892263c5370bb2 0x292a112c28d03ee 0x12544a78b9b0c46 0x193c52c85a109ee))))))) (q (q (q (q (q (q (w 0x115622a823a89d3 0x75a2a5cadb0585 0xa9c4fa41d784f6 0x4a435681c68b6b) (w 0x32ea094cb83080e 0x364c30c417582ea 0xa746d241c79a42 0x1904302800c880f)) (q (w 0x171e277864f02b6 0x6bc13085a905d9 0xae404486428b53 0x190626c8d9e8c33) (w 0x261c30d84690ab5 0x156e25c800c88d3 0x186e5f18b4d04ee 0x22c0b4814b0359))) (q (q (w 0x282426680af00fe 0xd84139414b852e 0x9ce0e8801882d3 0xe2423e8055009a) (w 0xe260578450809b 0x2e1c272853714a1 0x1152321c00b0b42 0x3484296842103ee)) (q (w 0xcec59346478016 0x5cc206422b8456 0x193c30f89550926 0xa4e0058292881b) (w 0xf3422a440d881a 0x2fc3e1800d0a5a 0x11f40c581a1081e 0x8620d0c00b0896)))) (q (q (q (w 0x68210cc1910572 0x320c091847d040a 0xd540c88219035a 0x2c54083010896) (w 0x8160cd8a088343 0x36210cc09b1399 0xae60c88a09071a 0xf3604a838d852e)) (q (w 0xae422ac42f0019 0x1eaa329c2971412 0x14e20dbc86f036e 0x175a32dc4d7083a) (w 0x30a335cda51012 0x2c05380ad1a6a 0x194e0c886528cdb 0x180c09887b500ba))) (q (q (w 0x10642cc8cb48ce7 0x2e3c1fd467589ba 0x19ee3a787670f42 0x105c21183cd0f69) (w 0x2f741c687b4879b 0x2f8c27f438d9636 0x2d1a344c00b04ee 0x22743da8d410846)) (q (w 0x99613287708d1b 0x1a4642c84330df1 0x19ca012c0250de5 0x2bfa34fcc991506) (w 0x2340428cbd01f2 0x123c3c046c3863a 0x14044fb448f9ae6 0x9de00582768d9b))))) (q (q (q (q (w 0x1764643858d0a85 0x150e328858717fe 0x238a2c6c31d13c5 0x1fc0d646d3881a) (w 0x193c252800c8dc3 0xe2228ec1930a3a 0x25144364389812a 0x3452c801e8dc7)) (q (w 0x96420f843b086e 0x107e49388e284b3 0xaaa377c28b1a75 0x22e2155c36906de) (w 0x4ba1b7c4191296 0x6a237fc06510fa 0xe820d4c4e709da 0x13e21d0c6bd0e22))) (q (q (w 0x13e463144e7811e 0x2c6c5e582ee8e0b 0x326c4c384b901d2 0x1b5464c40e98016) (w 0x133425d800c85df 0xcd41218d288977 0x1bcc34a8489155e 0x164c17781070206)) (q (w 0x186c47086070082 0x2ce434888e30a06 0x1fcc07b888511aa 0x1a22121c00b0fb2) (w 0x12ba177cb4d161e 0x98c197850f1b7e 0x1a744cb86f90e9e 0x1a9a131c6950d36)))) (q (q (q (w 0x1b408a82a101ca 0x98c0968131007e 0x134c30d448981ee 0x164c3a788e10a1e) (w 0x2c59c86950d3a 0x238435482ce895f 0x140c072861b02ba 0x221459c8463022a)) (q (w 0x4c401f806d0016 0x122447184af025a 0x221446a8b3908c6 0x1f643f9824301ee) (w 0x2d5201fc89d1176 0x107428a40e5863a 0x21f437c8bab12be 0xc7461c832f148a))) (q (q (w 0x12f433980f9022b 0x2ce4072890f11c2 0x90e14e888511aa 0x19ca244c4cf0d11) (w 0x181e3c586951502 0x1d3c28782290a29 0x1a6c34e89070df2 0x19b443d42298d2a)) (q (w 0x52c045800d167e 0xa5c54081910572 0x14543da84d3082e 0x52e59c81a50a1e) (w 0x2d3c2818b87119d 0x184c18a831b0be2 0x241c658832f166e 0x1d3c3a386fb0dce)))))) (q (q (q (q (q (w 0x181c07c80f10296 0x90c471848911c2 0x22ec44288d51672 0xfc436889d053a) (w 0x254c471403f8fb2 0x112c337808d0202 0x23820a5c86d01ee 0x21b459c890f01d2)) (q (w 0x1fcc074cb3d11c6 0xfe3ec803f0296 0x4c4257826311c5 0x235459c889d00ee) (w 0x3dc45d803f110a 0x234436414b8fb2 0x1f6407b82ef11c6 0x106c28842438fe6))) (q (q (w 0x28c000814884c7 0xcd45d0867f0d42 0x16fc30985f50936 0x1e540ae8161166e) (w 0xb3c37986770d52 0x90c4708593135a 0x52c07388c50376 0x235459c87f301ee)) (q (w 0x601f88bb0fb2 0x122420c865b11c5 0x1be43a788e10a2a 0x4c434d869d0452) (w 0x2ce444e807711de 0x1f64074888511aa 0x28e000803f1176 0x221446a829d0229)))) (q (q (q (w 0x1224471886d113a 0x1bec32d414b9672 0x288450f87950832 0x320aec5f3147e) (w 0x1e443d88c50a46 0x19b4531886d01ae 0x5744718a810a06 0x77c08087b50322)) (q (w 0x52c47082290ce2 0x227444288d51672 0x28c07c80e90016 0xfc45d87d90002) (w 0xfe543800c8003 0xb9203cc00b0475 0x2c17640a38016 0x52e0058aea81d3))) (q (q (w 0xf120aec00b15d1 0x2c18441618016 0x90e00583828477 0xe1a167c00b06a9) (w 0x2c17e42e58016 0xbf6005830285db 0x223a0b5c00b02d5 0x2c29e43038016)) (q (w 0xc1e00583068613 0x2e621aac00b1be9 0x2c66943838016 0xf160058d34870f) (w 0x9b2244c00b1811 0x2c06b426d8016 0x12be00587e681af 0x1f7a291c00b0c41))))) (q (q (q (q (w 0x2c187453d8016 0x164e0058d90861f 0x2c122acc00b0ab1 0x2c06146078016) (w 0x87e005821e8187 0x98230dc00b0c45 0x2c27442618016 0x16a600585a889d3)) (q (w 0x2005c00b02d1 0x12740064169904e 0x1fcc46a86e2893b 0x5a447080010da6) (w 0x238c487886c8c43 0x459c84c304b2 0x6310816911c2 0x20b4c3870359))) (q (q (w 0x2c821c3c8e3124e 0x2ed2310c44b023a 0x12640b446238896 0x5a622586b1091e) (w 0xa7407980fb0d1d 0x1bc40f78903011a 0x238c18e885913ca 0x49c442846305de)) (q (w 0x196e3f9829d0002 0x446a8945083d 0x107c32d88e0883f 0x107e43688cf0fe6) (w 0x5a41478a870c45 0x238c4f281e3023a 0x107c177829d0002 0x23844a2838682d3)))) (q (q (q (w 0x21b40b487f311aa 0x357c048863882d3 0x122458c428f86a6 0x47454384871636) (w 0x40b4841f08a6 0x177c58d81aa82d3 0x6ae5f68b8d17ca 0xbbe09f8449110d)) (q (w 0x112c4c38c631675 0x408e8169150e 0x5a61c081aa8003 0x31f4275849906a9) (w 0x404193850e8357 0xc9e3c5812d0e8e 0x13ac1a9c39702c1 0x12fc00643558d9a))) (q (q (w 0x6a627681a9070f 0x5860b0811f18c5 0xc741ff8795147d 0x114e2758740883f) (w 0x121e3af85f70e05 0x4aa244c6cd13a5 0x4ae36c89d30d36 0x234c433890f11a1)) (q (w 0x4c4036811489db 0xa7447288d901ca 0x394114832681cb 0xbcc1aa87c281cb) (w 0x12221aac4990fea 0x1d2c1aa890f088e 0xd5607280f70932 0x17cc50f84d30355)))))))) (q (q (q (q (q (q (q (w 0xcf41aa887110de 0x227c487885e8357 0x16e44d043559142 0xd540d58489917e) (w 0x32620d5cc711402 0x19dc69c8cad01be 0x7bc1f587950dbe 0x17cc14e831d147e)) (q (w 0x28046fb87c514ae 0xcf4298844b0bda 0x6ac3ee80050fa6 0x6ae17485ec81bf) (w 0x93408a40df81be 0x231c43788d9053a 0xaac49d4115867a 0xc9c26b862b134a))) (q (q (w 0x21a44328789083a 0x28844f38229143e 0x45448785f3147e 0x45600284ed067a) (w 0x2d240808c910f71 0x1c019865f01aa 0x261c58f87f7006e 0x8a407280f70e96)) (q (w 0xd5408a88e510e2 0x142258a01067a 0x1222072c0df0a12 0x39408aca0118e2) (w 0x22e419b80e2849b 0x1d540e088f30eee 0x1c740f7879b0cee 0xfac3ca878f13f2)))) (q (q (q (w 0xa7418e8a57034e 0x1f142f98a3f08d6 0x112c2f68a011bee 0x14ac3ea833d08c6) (w 0xcb43e580050fa6 0x37c12687dd0fa2 0x69e500800081c7 0x39659c80e50001)) (q (w 0x107c17485e910c5 0x459c81a71342 0x39459c800101c6 0x3dc09589ac834f) (w 0x20144c387f70a2e 0x1dc32b861f0376 0x69c45088bf1192 0x2ce400080e301be))) (q (q (w 0x1f5c3e240df81ca 0x38c3ee80050fa6 0x26240008b3901be 0x17440d640df8002) (w 0x270c1ac84bb09a2 0x266c5e4874b130e 0x45422585091402 0x3965438b9681c7)) (q (w 0x406f8b3901c5 0x4a06fc0011312 0x112c06a8c631386 0x4e123811d000a) (w 0x219c06ac16711a1 0x23443eb88e481c7 0x273c24389f8822b 0x1d44464857f0376))))) (q (q (q (q (w 0x7fc123800d051e 0xa7408a841f11a6 0x183c0098a01000a 0x126c6c587aa822b) (w 0x17cc30987950df6 0x183c08a887110de 0x37c4c480131402 0x344a000cb390002)) (q (w 0x136c45d81930876 0x370a06fc4d30027 0x1f2431883bb0f0e 0x4ae00e812c822b) (w 0xeec032878703e1 0xdac15984d919da 0xef421684c4825b 0x32444768bf682cf))) (q (q (w 0x17241f38d78834f 0x21b2123ca3d0b82 0xa3e6fe824d8216 0x22b43ec82ab913a) (w 0x1ad443642e98002 0x164a196c8ad064f 0x238c1aacbe3191a 0xcb647084cf065a)) (q (w 0x1e1c036801d1389 0x129c1dd811514f6 0x136c518836f0f92 0x18c41a2401d8be6) (w 0x102407c80f10f0e 0xa7434f810b101a 0xacc00e88e31502 0x4456889d06d6)))) (q (q (q (w 0x1fcc3ec888511aa 0x3502036c8cf05d2 0x21b21a2c05d0ca6 0xba43f9832d00da) (w 0x446787d91176 0xba6693886c80db 0xcb600088ad0fb2 0x1f641f3ce2910d9)) (q (w 0x4456825111c2 0x1bb4253822887d7 0x42c4068d29025e 0x22b446a888510da) (w 0x8f420fc7d90002 0x1364263849500f2 0x94447084d309aa 0x121e2d08001115a))) (q (q (w 0x42c60784a70229 0x22b446a888510da 0x1f6400082a9113a 0x2a041a28487022b) (w 0x94447083eb11c6 0x1fcc3ec8001115a 0x1b645d806d065a 0x9444678d6910d9)) (q (w 0x444e88ad11c2 0xbda196c06d0fb2 0x21b420f810b0506 0x22b426c84d50fb2) (w 0x1dc19683eb8002 0x1f6445d889d00da 0x1b645d832d022a 0x22b412882ab119d)))))) (q (q (q (q (q (w 0x2a7a08ac7d90002 0x4543f98969094a 0x134c03686550982 0x23f41cf411591c2) (w 0xaae34a8693132e 0x233c3ec828f0fe5 0x445688e104a2 0x25a43c0428f913a)) (q (w 0xa34411832d9aa6 0x130414782fd02ce 0xa3e470806d0caa 0x1fcc07b82ab0261) (w 0x3de3ec8001115a 0x64c0b3889b0659 0x1dc07b86550982 0x233c1b58115051e))) (q (q (w 0x227445688e104a2 0x3de03687d90002 0x1fca08acdcd10d9 0x1f6400088ad05d2) (w 0x130c540851c82cf 0x42c04288e3051f 0x1f6400088ad10da 0x59c269808580da)) (q (w 0x28fc11186108557 0x1e0c43642238be6 0x22b43ec80f70556 0x13dc04240f78002) (w 0x59c03680f711c6 0x130432a8c4280db 0x37c2c988e2810b 0x134c45688e1099e)))) (q (q (q (w 0x134c00988ac81bf 0x4e000806d02ce 0x445681150fb1 0xa043b9866081ef) (w 0x129c19a86ed1aea 0x1a6c11489a50df2 0x1ea08ac52b0d26 0xba61dd82ab894e)) (q (w 0x233c08a812f14f6 0x2354442838d090e 0x238c54084d909aa 0x39c46288ad0026) (w 0x1b4000816701be 0x1f6407b80f101f2 0x40b380df07d6 0x1e1c174411580da))) (q (q (w 0x129c564405f80be 0x1e1c19a83bb0de6 0xae403181bb04fa 0x17402f87b5071a) (w 0x231458d80f7022a 0x135426c80e71502 0x1f6445688d5110a 0x4036816701be)) (q (w 0x389a031c01311c6 0x18c45d80df8986 0x134c0b3801311c6 0x25b46a9401380da) (w 0x265c1224063810a 0xd0414286f314aa 0x1a452f86670d8e 0x94419388ce80d3))))) (q (q (q (q (w 0x1f644718001115a 0x19e420d805e810b 0x2141f388e0822b 0x1f6400088ad11c6) (w 0x64c6a98d12810b 0x21445d843b12f6 0xd52042c16700da 0x2140b38245899e)) (q (w 0x332c5f688ce84a3 0x19e41a8836506e2 0xba61fa841b0f02 0x1a4c0258d0110d9) (w 0xeec09788f90f0e 0x127c25382e900be 0xaa446a8885181e 0x231400088ad0026))) (q (q (w 0xe3412888e101ce 0x1f6407b8a8100da 0x22b41268167010a 0xae2009c7d90002) (w 0x185c40e805d04fa 0x2a0458d886d053a 0x4c0dd808502ce 0x22b403680e7118a)) (q (w 0x21b2025c7d90002 0x12c3da80710c2e 0x39c46280130376 0x1f6400088ad00da) (w 0xaa408a88f88027 0x25ec6b080de8097 0x59c04280131176 0x30405c401380da)))) (q (q (q (w 0x18441ea866a80bf 0x1b63c486d10e8a 0x30a038c18302d5 0x17e467140859a9e) (w 0x2be471a841d01f6 0x136c42c8349011a 0x26c4087810d063a 0x30e5218bf68173)) (q (w 0x1c2c15886830739 0xc741b582990da2 0xe6c69c871481bf 0x37c467856706ca) (w 0xd8c29880190362 0x105c226845f068e 0x194c1948271014e 0x1c411a86ef1b2a))) (q (q (w 0xa5c0b58389012a 0x136c09380c30f6a 0x434080831d053a 0x238426789b1021e) (w 0x227405c87f3031e 0x22b4284888511aa 0x1c600988e30002 0xe9c11781db1971)) (q (w 0x4dc267816b0892 0x387c5fb40c3831e 0x80c46780c30f6a 0x2e43f980711b3a) (w 0x221444e89b10202 0x22b426d801311aa 0x447088e3063a 0x199c507863280e3))))))) (q (q (q (q (q (q (w 0x3cc02385fb1252 0x2be437881c1037e 0x258c0468a8d101a 0x11e18e829d10b2) (w 0x231402383030fe5 0x2214470807101ce 0x238c26d801311aa 0xc7412b8001115a)) (q (w 0x136c0098127053a 0x1c600088ad11c6 0x4da046c4db1be1 0x3002061c195012a) (w 0x207206fc0750846 0x25dc33481b91742 0x7ac2ea84450222 0x2bf416e83ba81ef))) (q (q (w 0x1bc43a285c31b7e 0x2fdc4b0849a822b 0x5ae0448da682cf 0x4e2038c07110d9) (w 0x67c3a741839b0e 0x127c58781a518ba 0x1c40cfc64904ee 0x154a0d8c89d09a6)) (q (w 0x2b241f0832f01f6 0x17dc4c086fb0f16 0xa14140874f0e8e 0x12ac42781a51442) (w 0x235444281b111c2 0x22b426c84d510da 0x6c644e84230002 0x1f1a0edc0b101b5)))) (q (q (q (w 0x10bc060802f805e 0x2f8c13b8b0f0c0e 0x56403882970c92 0x6c43da819509a6) (w 0x2ac228424d8026 0x9742bd890884a3 0x123405481cb082e 0x2fc0aa80788153)) (q (w 0x11640c581870f02 0x10bc5a24155832a 0x145449f815e8397 0x2d7c0688417013e) (w 0x62068c14302fa 0x57432285b715a2 0x2e1c06880450402 0x5540e587810c0a))) (q (q (w 0x1c12880a9078a 0x12ac04a819502b2 0xcba00cc29711c2 0xc540a1815f0d4a) (w 0xee40c58185013e 0x2c42284045817a 0x5440a980790f02 0x11640c58187017e)) (q (w 0x1cea04fc095032a 0x265c3a98ced066e 0x43c37980fb14be 0xcbc020823d0b96) (w 0xc541e28a471872 0x1140d680dd013e 0x12ac14b80191a9e 0x65412688e10576))))) (q (q (q (q (w 0x221426981b10f6a 0x564038801311aa 0x22b444e886d053a 0xc5462e40418002) (w 0x9dc24f8b0f148a 0x1163248be3191a 0x8fc33b82d50e75 0x1d3c086810f059a)) (q (w 0x303c52283790c16 0x11447084ab16da 0x1c446a88850082 0x4456886d053a) (w 0x30414a802e8083 0x2c3c0ca8607085e 0x2f8c0cf82770f6a 0x30ec209402f8c92))) (q (q (w 0xc6c5c385f11442 0x203414488cf062a 0x1c446a88850aaa 0xa7400088ad113a) (w 0x339204fc8e10956 0x33b43768b81004a 0x5ac0a98781079e 0x11640c38143026e)) (q (w 0x135426988d5110a 0x65400088ad09b2 0x246a012c1010026 0x29b411e85f70372) (w 0xc541e28a4712c6 0x1ed404f810d004a 0xbc47084ab03be 0x221426984d509b2)))) (q (q (q (w 0x564038801311aa 0x22b444e886d053a 0x9602082030002 0x43418d81b90059) (w 0x291430585f70e9e 0x12ac5d78b6d181e 0x104012804511c2 0x22b403888d510da)) (q (w 0x11ec4ae40258002 0xfa419a402d8956 0x2d6c001402f865e 0x9c5c080fd088a) (w 0x23f44cb8c991446 0xbc37886f31206 0x33b437686850d66 0x2b22001c4d909aa))) (q (q (w 0x1604373878b038a 0x24243a787470afa 0x194a013c4a71ade 0xc946634041812a) (w 0x23f464c8a231766 0x144c3a787450cee 0x9c02087b50006 0x23544428a81079a)) (q (w 0x22740388013024e 0x445680250fe6 0x6e42f58cec8007 0x77c40e84a70366) (w 0x136426a829d050e 0x288c2e282ea804f 0x265c59284071932 0x339437886f31206)))))) (q (q (q (q (q (w 0xc540424041853a 0x3041ff84730dba 0x35bc3c0874f085e 0x9c3da86ed079e) (w 0x221426984d509b2 0x104540818f113a 0x1fcc12288e10006 0x49c012886d00e2)) (q (w 0x235400088ad0026 0x2bc36782ee804f 0x18c43c084bb0202 0x1e2a022c18f07ea) (w 0x182c3a3810f0b8a 0x1bb42538d6f181e 0x59c15487b5008a 0x22145408041004e))) (q (q (w 0x2274009812711aa 0x91447080030406 0x1c445680250fe6 0x33a001c86d0002) (w 0x1bdc0c586810176 0xa1c0b3849b09a6 0x181a012c0750846 0x2c3c2d38429049e)) (q (w 0x291a013c64904ee 0x1bb44c08d290bee 0x34a45c0880c8083 0x1bcc4cb8cb119d6) (w 0x1ec67686ed005e 0x136426a84ab053a 0x6546a78414805f 0x221401787b50032)))) (q (q (q (w 0x443688ad11aa 0x9c47080e7118a 0xc0098219191a 0x3cc0a4401980e2) (w 0x19dc35582b502be 0x28435085bf0f2a 0xa740208d290afa 0x1972017c31b0956)) (q (w 0xbc022ccb1050a 0x353a017c4ab053a 0x23d40b88dd7006e 0x2163da8297087a) (w 0x3b436486db119d 0x7042fb86671206 0x43c37881e3037e 0x29b44b18a47021a))) (q (q (w 0x2354442880d065e 0xa7400088ad0a12 0x1fcc07388c510da 0x864646802711c2) (w 0x25603880030026 0x1e241b28b8108e1 0x27ec309862d0382 0x11fc2fa84431636)) (q (w 0xa7400088ad110a 0x39c462801310da 0x1c1a04fc4ab0006 0x1e2c4678ceb01e6) (w 0x1d1c5c386e70cee 0x1e0428886050e9e 0x27c01783f50836 0x1c446a88850d8e))))) (q (q (q (q (w 0x231414e8001115a 0x4c001821901ce 0xc6c18a88e10956 0xa74022886d062e) (w 0x21447084ab10da 0x9c15d8019012a 0x1c404d8219191a 0x663f980130006)) (q (w 0x1ed404b81950281 0x641018579050e 0x2314009886d053a 0xeda00cc00301ce) (w 0x2c6c6a7809106b2 0x640c78a810672 0xe009800300e2 0x6621e83591bad))) (q (q (w 0x353a013c94511c1 0x202a017c13b011e 0x14846b540458b5a 0x65c32789ab1136) (w 0x1c44a288e280e3 0x21b446a881111c2 0x21600980031176 0x354c67b8d6b0a3d)) (q (w 0x130c0ce8533006e 0x3c27940918c4e 0x22ec0488d4f1346 0x2143f980130006) (w 0x2561b5859c810b 0xc45d81970025 0x27c2938026813f 0xc45d88d50fe6)))) (q (q (q (w 0x9c101853c804f 0xc45d886d010a 0x1c445d40278026 0x9c47180130006) (w 0x127c34b849a8007 0x2302009c43b0a3e 0xeac46980c9008e 0xc002833d1196)) (q (w 0x9e001800511a2 0x2163ed80c9118d 0x22ba04fc5070f99 0x10ac00640a19402) (w 0x2c608b813a8153 0x392c28740bb831e 0x34617080ba819f 0x21e04980870359))) (q (q (w 0x88a049ccdb025d 0x1e1c5ba40dd8f12 0xe6420486310cf2 0x1b1a076c29d0216) (w 0x3c452f812d0686 0x102416c828901f2 0x3ce14e810b1b9a 0x129c03d82290125)) (q (w 0x1ee61883731aea 0x7bc2cf821b0da1 0x260452f876d1a92 0x14ac14e8ced0dd2) (w 0x1e5437387068127 0x15f442586151a92 0x27fa07dc29d094e 0x1f4a07ec4a7083a))))))))) (q (q (q (q (q (q (q (q (w 0x1f1208bc00501a2 0xac37a412d8b7a 0x243a015c2870936 0xdba0a1c6c3094e) (w 0x33dc329414989ba 0x2182053c08b014e 0x28445488750286 0x228a0a1c0010006)) (q (w 0xc0a1815398e2 0xc00085650002 0x55604586e08287 0x3b2053c0a70359) (w 0x22fc1b580f31862 0x42c19e88d311ba 0x13646a6815c81db 0x245c03440f389a6))) (q (q (w 0x5762f3800280d3 0x57e4378ded1341 0x50c0028a7f10cd 0xacc00e41678006) (w 0x1a40f8401d86d6 0xc6418f8a31094e 0x332034c4db197a 0x1e1c22d83bb07ea)) (q (w 0xf402987ab00d2 0x327c04381ad139a 0x129c42f80e7188a 0x28c400e82a9093e) (w 0x29fc434886309b6 0x194432b815f067a 0x59c001814302ba 0x19e40258424803b)))) (q (q (q (w 0x3ec37480930e4e 0x2324006807b07ea 0x39c18d899d05e6 0x30e43fb80f901e2) (w 0x4ac61888a10512 0xa7408580ed0cde 0x21c445f88d311ba 0x1419e801d14fa)) (q (w 0xc0ae86570c96 0x2a2c006401d8286 0xf644d852109ea 0x12e00687c30ff9) (w 0x49c00e81ab0005 0x228407388c8803b 0x201c185854280a7 0x161c0018651099e))) (q (q (w 0x15bc2a8858480d3 0x2804001407b8ada 0x132418c85d68127 0x18441ec85dd11e2) (w 0x1bec36089070f3e 0x11bc39a872d0e66 0x3b62f9836b1202 0x162c05685b30b81)) (q (w 0x6b2056c22f052a 0x3c621e83af1526 0x3e60738c711125 0x3ee002898911a5) (w 0x1fba078c36501e1 0x234c08b88670172 0x27c19e80051196 0x45e0018001003a))))) (q (q (q (q (w 0xa7415a8cc71445 0x43408786d10257 0x26c405c81438532 0x1f743e284db063a) (w 0xc19e85ef0faa 0x400e809f022e 0x2ec05c87f482bb 0x1f6c6fb88d910de)) (q (w 0x7404f833d14fa 0x57e00186510002 0xb418e81431361 0x7404f836b09b6) (w 0x3443f241438002 0x136c01681430f8a 0x7404f836b0006 0x183c3ee40d18002))) (q (q (w 0x57c00180d10287 0x34600e811702ba 0x205208bc0bb0fc9 0x15f436884a11252) (w 0xcf409a880913f2 0x400e809f09b6 0x1cb209ac1bb0be6 0xa7c5138883139e)) (q (w 0x14ac23581350baa 0x400e809f067a 0x5762cc859b0be6 0x297c03680e11a31) (w 0x128438d822b0676 0x1d14309861107aa 0x1cb447e8677120e 0x11bc033806f0e6a)))) (q (q (q (w 0x17cc26d833d01da 0x15dc0ae85990b36 0x400e809f06d6 0x1a2c33289f880cf) (w 0xcf44bb81110372 0x1b41ea822a80df 0x7ac51b87890e8a 0x2334513844500de)) (q (w 0x17cc6ce84db067a 0x15dc0ae85990b36 0x400e809f06d6 0xc64478406f80ce) (w 0x23f4399806d0f3e 0x166c2f984db00de 0x400e809f0aee 0x1f4c6ce87c480db))) (q (q (w 0x27c0688003000a 0xdd2037c001003a 0x4e449184611576 0x1fbc03484cf031e) (w 0x219c4d880b90202 0x3441ca833d0ca2 0x1bc000801d013e 0x38c00180051196)) (q (w 0x1a600180d1000a 0x2e643784cf036d 0x28dc10880f7144d 0x23408a831911fa) (w 0xc00280b90fca 0x36741b58395067a 0x27c26d807b01be 0x2fd2046c001003a)))))) (q (q (q (q (q (w 0x28fc1ea80490942 0x23f448387630e8a 0x1664513872d0e62 0x15dc2e985d50542) (w 0x2342f9806700da 0x1a41b58d9d00f6 0x27c26d80d1067a 0x1260378001003a)) (q (w 0x34a2033cac50005 0xc6c203877b0eea 0x7a42558a6d0c6a 0x235c2858dd880d3) (w 0x1b5c31a8711094e 0x43c034812b0da2 0xa746d08555021a 0x234c1b588dd067a))) (q (q (w 0x7404f8003000a 0x34402480670002 0x6b2024c04910e2 0x262402440678a92) (w 0x136c0a140498006 0x400e809f0006 0x1f2c07387d080d3 0x18ec042889e80db)) (q (w 0x2ec3fa406f80da 0x37dc47288d9008e 0x1bc19e80930fb6 0x21ba037c003003a) (w 0x7403787c50c76 0x19dc095406f8006 0x31b4086810f0f42 0x1f7403680471362)))) (q (q (q (w 0x27c024833d0faa 0xc3078001003a 0x11e024806900de 0x17cc1708baf022d) (w 0x1bc02388710f8a 0x74024800300d2 0x2b12023c0031312 0x400e809f09b6)) (q (w 0x740bd40698006 0xc0c3f7406d8006 0x1444b88d1004e 0x400e809f0006) (w 0x40447a87b6804f 0x21467f89b1050e 0x9c049889f11ca 0x1b40348001013e))) (q (q (w 0x9e024801d008e 0x9e013809310dd 0xc00280d511a5 0x1d6c35c802280d3) (w 0x330c16a855f09c6 0x1f5c46e80530376 0x404f806903d2 0x219a011c60d003a)) (q (w 0x44448f4053800a 0x4d41b986690542 0x23c445c815d16e6 0x17cc23585dd17b6) (w 0x400e809f09b6 0x1e6c43885710a56 0x4b42af86f30e5a 0xc013802300a6))))) (q (q (q (q (w 0x2624023801d0092 0x31c40e440238006 0x8c0018001003a 0xe19e84328003) (w 0x1bb200ec43707c9 0x36fc57e8bbd1c7a 0xe6c1ed86148047 0x156a013c41d094e)) (q (w 0x71c1eb40478996 0xa92024c64f19ae 0x2a2029cc4d0b5a 0xa2c4bc4069886a) (w 0x1be05e81ac80db 0x51203dc4a71be5 0x110c2fa87171696 0x1272042c8fd09aa))) (q (q (w 0x25ec2138921019a 0xa3a046c1930986 0x12cc1c3409389ee 0x2a60738e270792) (w 0x14041cb81210359 0x12e402383590486 0x326c225898708ba 0x4740ff803e8173)) (q (w 0x226c42a800c8177 0x33632781970a42 0x2b82068c54f18e9 0x3206acbfd156a) (w 0x6b2070c6af0752 0xbfc64340e380fa 0x3b600081d11056 0x112c064863d02c1)))) (q (q (q (w 0x11a207bc0010932 0x4360008ac7055a 0x261c24c80470e0a 0x43e00083df0896) (w 0x22240748b95008d 0x317a088c649035e 0xdb208ac00105c6 0x55c000811505c6)) (q (w 0x42ae889c822f 0xabc2e68c408243 0x2a3457c85a50de2 0xc7426d80e910b2) (w 0x17c457c412b8002 0x233c6f4812b0c4a 0x367418e858709b6 0x3b607680c90242))) (q (q (w 0x21b2090c0010ab9 0x238a076c12101da 0x407681210222 0x45c25740ed8a0e) (w 0x2ff457089210f2e 0x3b429284c101aa 0x35600083df021e 0x1e4076c0010b69)) (q (w 0x35cc29b853f0f86 0x43e000852d0842 0x74c323844f04a9 0x4460008d931a3a) (w 0xa340fa807f04e5 0x178c16141178002 0x48600082e31322 0x452089c0010225))))))) (q (q (q (q (q (q (w 0xcfa095c4cf1242 0xfc45a141358002 0x318c366888d001a 0x40454389d303c2) (w 0x2a7420b8cd504fa 0x227c03b883112ce 0x234409a81e90896 0x268406a87db000a)) (q (w 0x3834073831d11c2 0x1f620a1c86f11c2 0x1c6a0a2c0d5026a 0x257c4408dbf0dfe) (w 0x3bc07a89290cc6 0x1a4437886f50df2 0x19d408a87f3065e 0x43c64388cf0bb2))) (q (q (w 0x74446a831d0b0e 0x40738c03067a 0x4d443685a911c6 0x5160a181450002) (w 0x5140aec8271175 0x36d20a2c143026a 0x5860a1815f81aa 0x1a4442c89eb0251)) (q (w 0x88454e83910fe6 0x35429881e9063a 0x58403b888511aa 0x44c46785a911c6) (w 0x514073889d0286 0x36fc29c41138002 0x1be43a7867b15fa 0x21b20a2c69b0d3a)))) (q (q (q (w 0x28040a1815d0226 0x32e446741138286 0x50e00081d1064e 0x130400081d11af9) (w 0x3543ec81431176 0x50e4708113115a 0x6bc12382db0c35 0x238400085870c92)) (q (w 0x2bea0a1c14311c6 0x370455786c716e6 0x1d3c37d869d1032 0x1f24233848516d6) (w 0x57644288d509b6 0x3a46b48dad119d 0x57447181af10da 0x22742c3812b0fe6))) (q (q (w 0x3543ec800101ce 0x50c4708113115a 0x10b42d5883e8287 0x176c300845f0f86) (w 0x130432a8d55060e 0x447081431176 0x227a0aec1350287 0x28400280e70bfe)) (q (w 0x3543ed81130286 0x2410340d582ba 0x57c06a41618002 0x224c35a885e82bf) (w 0xb6c5b74167912e 0x35c2e441718002 0x37c60087ab082e 0x19c20bdc0771ad2))))) (q (q (q (q (w 0x5ec433810b0312 0x35a4431417b89b6 0x59c0b8817b116a 0x142c380e70ca2) (w 0x2840af815d1002 0x57606a81430226 0x25444508a6511a5 0x57400280e702c2)) (q (w 0x50c05080d502be 0x122c65940a18226 0x126424b800d035a 0x74441580f7130e) (w 0x27c3ec82790002 0x87c1ee831081ab 0x241405040f78002 0x15409e411381aa))) (q (q (w 0x92c0d68083043a 0x1174153831106c2 0x101415e853d092e 0x284306882b058a) (w 0x7243ec800103a2 0x15606a84630226 0x28406acc73130d 0x15ca0a1c5070227)) (q (w 0x16c40f9415d8002 0x14d42b3415f81c2 0x16940fd8d95068e 0x57c16080a30a8e) (w 0x14b40ca80c9113a 0x40ae816b05de 0x40ec8d0a82bf 0x142432c815e82c3)))) (q (q (q (w 0x6b4050860d0c52 0x1fcc0ae816b02c2 0x257c6ce8b6d119e 0x22743da81010e1e) (w 0x215c389879d0f3e 0x32426d831d192e 0x31cc28f415f8142 0x3421681971aa6)) (q (w 0x82461780a11c3a 0x1f6402a814302be 0x50e14d8af280ab 0xbfc16282a701ed) (w 0x18340e8882b057a 0x115207bc0010142 0x6b403e8559040a 0xb3c30c811b02ba))) (q (q (w 0x1f60008a81031e 0x57e1698cef05ad 0x126427f84f908ed 0x58604f844b04f2) (w 0x108c03a82870129 0x1bc448184b4812b 0x28820b3c1e9065e 0x167c2e5876d0ffe)) (q (w 0xcf44d285571626 0x26020b5c36b0566 0x1e243858819004e 0xc6c18b816b0de2) (w 0xb415984d902ce 0x1ed403e87f30956 0x235419e836b012a 0x76455e402791c6)))))) (q (q (q (q (q (w 0x5745cb41678002 0x176c0b38d4f110e 0x71c66b834d078e 0x233c2968d1d1b26) (w 0x2274050860d004e 0x324231852511c6 0x3dc471816100e2 0x260a02ac7d900aa)) (q (w 0x45c0d683610116 0xb240c880ad00f2 0x1c600081d10602 0x1b22045c5e107b9) (w 0x1bb45bc8dd307fa 0x129c37d89071252 0x135c38a870d0e16 0xa44ec814710ba))) (q (q (w 0x35042118603160e 0xcf408380710f6a 0x52418e862911aa 0x227408788cf0be6) (w 0x1fcc07380550142 0x1c46a040ad8002 0x43c07380ad025e 0x1c63f980550c52)) (q (w 0x22045bc8dd31929 0x24a437c874f07fa 0x1a4c34d869d120e 0x235419e80710d2a) (w 0x233c2f98149063a 0x39c050889d021e 0x183418e8659148e 0x22ec05085f30c52)))) (q (q (q (w 0x221c026878080e3 0x186c180800b1502 0x13fc22587f30592 0x13600081d1002e) (w 0x34a40c682410b5d 0x1aac1978335062a 0x632056c4ab0df6 0x17841e282c305ea)) (q (w 0x15ec2c18545047a 0x1d3c3ca8d6f0c2a 0x2abc207876b015a 0x404081810708fa) (w 0x235419e860d0a62 0x43c073844b113a 0x1540e8801709fe 0x28402684ab02b2))) (q (q (w 0x2b5405240ad8002 0x11f402c88870402 0x112c306800b167e 0x74400b84ff021e) (w 0x2e00080a102b2 0x1746a0829704e5 0x2b409740598002 0x39c026800b00b2)) (q (w 0xc6c2eb400b80aa 0x18541978d6f062e 0x92448386f90e9e 0x2c34a869b0d3a) (w 0x284298804d0956 0x1c447180e7113a 0x44c456400b9176 0x100c1c180a4809b))))) (q (q (q (q (w 0x171c02b8c79110e 0xec402688e30c9e 0x39c0e88017021e 0x22b400584990896) (w 0x2cfc4aa400b8002 0x127c124404d91c6 0x35bc220898108b6 0xb4c3a7846d0636)) (q (w 0x4bc349869d11fa 0xcf43f982f3068a 0x18c4618828911aa 0x22ec02bc89d0216) (w 0x3f4124898080e3 0x78c0f68059025e 0xa2446a833d12ae 0xdac08586311862))) (q (q (w 0xdac03884ab113a 0x238c2318111119e 0x15400580a11c52 0x16645d80e7113a) (w 0x238a052c001092d 0x2b618a831d044e 0x3261b5810b03cd 0x154073800b113a)) (q (w 0x1640e88017015a 0x42c5e040f78002 0x3dc4678c190af6 0x7440508017015a) (w 0x402c80550016 0x26e410b83768017 0x1c0452f8445188e 0x2ef202cc10b067a)))) (q (q (q (w 0x2a3c4af834f1ade 0x4a435b86bf1206 0xf0c5aa8a9d0262 0xc7403b833d03d2) (w 0x150405240ad8002 0x354467a8275110e 0x3b460980790b4a 0x108424784bb0766)) (q (w 0x2b4467852d1ae6 0x183429886290cb2 0x22ec44e88d50142 0x2c11080e7100a) (w 0x3b60008055024e 0x40438a88c308f9 0xa1c54d8967142a 0x140c0d087b50846))) (q (q (w 0x2c44e807703d2 0x201445d80e70896 0x407688e300aa 0x233c179848e81db) (w 0x3392076c7f301da 0xcf43788693155e 0x165a07bc1070206 0xb7c1b280f70f1a)) (q (w 0x428181590202 0x18546b7863681ef 0x924483874f0132 0x4bc54e86950d3a) (w 0x243c11088e301ee 0x227403b88d5024e 0x28429881e90956 0x2c073805501da)))))))) (q (q (q (q (q (q (w 0x320c0a181ac8133 0x112c247816709f6 0x26446780010a5a 0x17945294099915a) (w 0x1c2420084ad0902 0xc74294890f151a 0x3de2f981e9067a 0x13444e807711aa)) (q (w 0x2c02a80a10a62 0x22b424c80ed01ce 0x19f4703845a809b 0x26445d804d119e) (w 0x159a026c8ad0896 0x13e04e804f0716 0x2944e8826d13a9 0x8841f78255069a))) (q (q (w 0x238c6c98d1d038e 0x10842d181671c52 0x35a4467852d0142 0xbcc006889d0016) (w 0x134231850906ba 0x40738055024e 0x158c6ca81fc8133 0x13e4d78cf5009e)) (q (w 0x16942d180a301c1 0x64c3da843f009e 0x42c093831d0fe2 0x124471852d02ce) (w 0x233c04c88bb08c6 0x2c02a804d1ad2 0x12600080e7113a 0x35a44678077057d)))) (q (q (q (w 0x134073889d0016 0xd32027c0a100aa 0x34740e382210f1a 0x49c02788e31b26) (w 0x1346b488cf08c6 0x39c44e800b00aa 0x2e43680010092 0x114a024c00103ad)) (q (w 0x13647884d318fa 0x174c4ef83651625 0x1d8416b82d10202 0x1343d0879d0dce) (w 0x276c3e9831d03d2 0x400285ed0a32 0x2c09a84990142 0x262428c87dc809b))) (q (q (w 0x2c0268001009f 0x31f427581ac809b 0x27a02ac3ad0352 0xd4c25d404d809a) (w 0x4225845b0602 0x2645ce87e88133 0x15b4294409d9126 0x1fba056c5f3015a)) (q (w 0x17cc0568099148e 0x2643f640e1863a 0x38445a88b701ee 0x39204ec09d00ee) (w 0x1f940a286710202 0x219c42f88630132 0x1834298809d10d2 0x39c225833d000a))))) (q (q (q (q (w 0x2840058499026a 0x2c24c80e700aa 0x111c631803e80ab 0x112c4c48043002e) (w 0x5e02a800b0932 0x54a01fc1350015 0x262444888b1015a 0x229c050853101ce)) (q (w 0x218401f800b000a 0x12200bc04d002e 0x12a021c0010116 0xbb43038be90bb2) (w 0x2c3258a810086 0x105c42e40438002 0x8c414a83470b92 0x128a024c0010b16))) (q (q (w 0xf40cc87a313e2 0x72432b8ac70fa6 0x42318005120a 0x7a44dd82d68097) (w 0xa0c132404d8216 0xbdc38982890802 0x13444b80771c16 0x1400b804b0216)) (q (w 0xc7405085f3007e 0x2a025c00b01ce 0x12c027c001009e 0x3cc23d8c5480ab) (w 0x68c70b800d079e 0x1fa418a831b0956 0x30c41448043009a 0x2846b480f91132)))) (q (q (q (w 0xbec325810b067a 0xfc025805501ce 0x3ec0058005002e 0x33a2025c04b0016) (w 0x1e946ab404d9206 0x53426d80df005a 0x28402785e90766 0x14c4096836b13b6)) (q (w 0x2c3e2800510ce 0xfc02580170002 0x2be40da8b72809f 0x23e437683bb14f6) (w 0x136c0a482b301fa 0x1562f9836b00ee 0xf40cc802b0f55 0xcf402a88630cae))) (q (q (w 0x22e002886710d2 0x1eac61f80490295 0x12ac016802b09a6 0x192c43180430fca) (w 0xdac04588710c9a 0x14c4073885f00ee 0xfc00b833d0142 0x2c002804b10ce)) (q (w 0x8c672400b809e 0x8e37d895f002f 0x1d414386bb0349 0x1bc42e7897c8057) (w 0x156201fca47065e 0x6b2021c0010322 0x1260cd8c0d180a 0xaf2025c00104f5)))))) (q (q (q (q (w 0x40ea404f8002 0x27600081cc8117 0xb12050c0010585 0x414d40ad8002) (w 0x39600080fe81c3 0xb8a073c001054d 0x44ed40ed8002 0x28e00080a281e7)) (q (w 0xb9a07bc0010a31 0x407440f98002 0x3f6000830081d3 0xc1207fc0010f19) (w 0x458341038002 0x4460008e4c821f 0xc32089c0010475 0x41f941178002))) (q (q (w 0x4b600082ce8253 0xdea0a1c00106b5 0x417241458002 0x52e00082ec8293) (w 0x21320a6c0010781 0x420241538002 0x59e000841082c3 0x9ba0b5c0010559)) (q (w 0x429141718002 0x5f600082c882f7 0x220c3c001061d 0x441540098002) (w 0x62e00081ce8313 0x42010c0010041 0x42c440118002 0x68600081c2833f)))) (q (q (w 0x152a0d1c00104c1 0xf2c07140018002 0x46c09d40e38272 0x1243da413997f2) (w 0x1a8c4458caa8353 0x26041dd82a30642 0x6be07380788357 0x54e3e581531139)) (q (w 0x4ea0d8c9a111c1 0x6240ce801509ce 0x676625800c802b 0x1fc0c2814f0ca5) (w 0x1fe0c88123017a 0x47455180bb163d 0x2c225874b04f2 0x177)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,8117414167029421940869),(1,8701468188776658315394179276152852),(2,2040039),(4,16711622696),(5,229),(6,14631420108),(7,15100780691),(8,101166680703016),(9,557140120477721497923085475857),(10,9150598488684133294120),(11,58492522500078277034006700630280052765),(12,110511187435653),(14,15101280465),(15,1148544363515273416),(16,17114800281),(17,71953166740047348279233957366008717341),(18,57429880065391748173864977),(19,41209171390000423397837845416104091689),(21,3579082721600297287697),(22,4612122919274128392221),(23,9150413810862572773416),(25,14429528197),(30,17181712544),(31,4612122901679794602013),(32,170158797699029966205144363584085859598365),(33,1148532264726044808),(34,1148544912465666214),(35,16980353230),(36,828748653367804049),(37,12684992669),(38,15237506057471640518678),(39,12349489316),(41,1148544912465666238),(42,21104029996760417688566829072062423065),(43,41210124660767451876622282839847829529),(44,65969876642460020214227671083705745412),(47,515045625780875495203341926532),(49,139104865755337),(50,14647043593583743614985),(51,125357748437124),(52,119860794826897),(53,2576128492271973256361501207535641),(54,7674633752568625430568),(55,80274080784516),(56,41210611624297407890256801212970270745),(60,12483674284),(61,123315045764145496264917058),(62,140198269886609),(63,8191322728968320245800),(64,119860593139845),(65,84121834545192),(66,68627115231418841376800101055399690265),(67,110510717607976),(69,101166680875141),(70,15101141149),(71,84121834528808),(72,1117016413183352965),(73,17114603677),(74,31133418915280304348667921),(76,14429692036),(77,110511187370024),(78,12617973938),(79,14362001432),(80,12617924772),(81,12685000861),(82,12349374611),(83,5903665249002634395688),(84,1148556458545889481),(86,12617973924),(88,101165808427048),(92,16980304073),(93,14429913241),(97,828746454143213608),(100,3800421132488084480025),(102,17114603673),(103,7139715221655244075063428449320988),(104,115457101795687592563761191),(105,436899197472710678),(106,118206023835703),(107,12483698833),(110,8356667231257309706351927527751708),(111,31133418946813199529615377),(112,1466515),(113,5903665252851260735633),(114,1243008891726479364),(115,1532083),(116,16980091054),(117,1416267479735343670697610428981491993435193373),(118,16980091037),(120,110510717673543),(121,136901613240344),(123,2039961),(124,12349489325),(125,16711139430),(126,14429692051),(127,140204578373788),(129,17114833069),(134,139104932782233),(135,2435096331165020241924),(136,1026874047126118425),(137,101167016558749),(138,139105000063133),(139,108314513309830),(141,10268893316),(144,16979886237),(148,10335994003),(149,16980476061),(150,140199612096657),(153,16711122998),(154,2039848),(156,110513267933337),(159,101165338599559),(161,17181941917),(162,1148539963522310316),(163,12101501001654058819601),(164,17114833118),(165,140199410892957),(166,12617973907),(169,123708480487448),(170,80274080735272),(171,1013423726082072711),(173,140202833731774),(174,10537320595),(175,8377402761072106501554490648748054),(176,14161477796),(179,16912449560),(180,9408956497307482267801),(181,16711622809),(184,14765457541),(186,631424986422656504711611605132),(189,17114833127),(190,12550701213),(191,7674683292164526555269),(192,936832844864520327),(193,9150490372056238178450),(195,1139532215719944381),(196,12416393256),(197,11074052136),(206,1040455773367926985),(207,120959433900196),(208,1315075283132653589),(209,140204713033943),(210,1585320401322975249),(211,3579091728798478155793),(212,9150413809213305405456),(213,4650127345132261480061202332826576026830471196),(214,9798992004),(215,12013912236),(216,16912449632),(228,123159664394264),(237,62871706577759590912499848),(238,1026915284114505769),(239,436899746289098769),(251,127005338427432),(252,127004801294376),(254,95668719894569),(259,16980582584),(262,4685968447310246895654),(265,101716034101288),(266,91820295004200),(268,112713431982120),(272,136351858229289),(274,1040432680737505320),(278,1769972931565568044),(281,1153061707439792191),(283,71939609054679745840750600),(284,8523301065852458090536),(300,140202833838295),(301,138554371768461),(305,12986944728738600443921),(307,999887088273965119),(309,1720444885033271343),(315,140204712902876),(316,1761485),(324,3959873558),(328,7674624743720103247912),(329,140203236532439),(332,124826276812127629019258942),(341,563005485268705297),(345,563003285842878534),(347,16980295766),(355,9335079445721493610551),(357,13208332681420103868489),(361,15237402456538739040278),(376,59485508650031222213458178638443257922),(377,1794205),(379,26389956968456),(380,2535563673064448460006931931799569),(381,628943060570866151695617171481),(388,120959769247897),(393,279253416688271382),(401,4686022490508392587311),(408,436900846270660656),(409,77077802691065266488008767),(411,13134644785966536564809),(414,67),(418,74961444497329386017726473),(421,1459208065542299657),(427,68725987041367),(433,1026932878649892996),(435,436896997912944648),(444,53332622934064),(450,1148544912062472232),(455,963883583378350214),(457,208915598680155),(464,8620613410834464142582690921914376),(465,1720444882952609847),(466,311992929939422362203222278210),(467,9335079406134445023319),(479,1121518367436030152),(482,17114325164),(484,1148556458747240655),(489,193520556818509),(497,139654687866976),(499,9150157086438600663065),(507,127007083176069),(508,328796860410282001),(509,13209454080476299665487),(517,1017935026518900883),(518,17114603735),(536,1153061707440529568),(554,119860794851473),(555,140202162643145),(562,1540298698364862486),(563,982999348172499781774869766169),(572,2287643989510923296790),(577,31133566412661803815411720),(578,423386195674996755),(585,15101255881),(586,140203706269883),(589,21475172369),(600,307041169708493860410606764060),(603,1603336999258169389),(605,14832746653),(606,139102919516317),(611,1148544913472086056),(624,11474338738489728098345),(626,1148548762098712766),(628,140203236532264),(636,1117010915356762244),(643,14362550358),(646,14362132566),(663,15436906723),(692,8781690626611434561671),(693,572010484828921878),(698,1616836251590639624),(710,27649892407),(714,77077507516134644034158792),(719,1648386740299874350),(733,932333093527847048),(739,1148541614467678398),(766,140202833838225),(767,76170812696489731849265177),(771,140754602811564),(772,1026936177587454109),(781,12483698728),(782,876646),(783,140752589611168),(784,136353871921305),(787,15101100189),(791,17114595424),(792,436896997912944662),(799,828750302635139112),(800,1585320400987480081),(801,9408879931164336685096),(806,17114800353),(809,981871040161447976),(817,3449113),(819,1823994134176776196),(824,1261048030589820950),(838,614084758338628171746503278617),(845,3514649),(846,3547417),(848,3318043),(858,4685936918815998140441),(862,3481897),(866,14352044320389790793794),(867,1783483730447679532),(869,1842030525603495980),(883,3547447),(885,14794766178158820032578),(893,3547457),(894,3252549),(895,983009018693486864887382687748),(904,3481929),(905,38388006882169101574660118),(909,14610298737421724516418),(914,262470492148165809933201719312),(921,3514711),(926,76171108312835801694470319),(933,1761476),(937,3416421),(938,3449189),(940,2924897),(944,3449191),(952,4095636594410358423596),(961,4686035996358532849689),(962,1148541615004549255),(1016,279245718563242001),(1032,16980385945),(1035,58492522495126516876928237622786449452),(1036,21475205161),(1043,16980386007),(1063,563003285104361501),(1067,38388006895679899986894865),(1068,21475876919),(1070,3579082725450735714312),(1086,14647012062339038109700),(1088,1720444883154198590),(1089,2576175538225075449395465035399212),(1133,1333121018059104264),(1135,12987985061900783788040),(1146,110511187476625),(1150,3383639),(1153,3383607),(1154,572025878663061559),(1155,3416445),(1156,563009333559525456),(1157,1589839396126687324),(1158,4612235513113774637133),(1159,69827377725495),(1161,1153061708313116883),(1164,2951807851951399550984),(1166,1116976829422428209),(1171,17114521753),(1172,3383679),(1173,4686035998008136097847),(1176,14094508165),(1184,572025878327255088),(1185,10920801280799883444249),(1188,3137889),(1194,17114521750),(1196,14611532850166615474222),(1197,16846127300),(1199,3514721),(1207,1148554258851373191),(1208,140202162593927),(1209,1720444884831944759),(1213,15101173961),(1216,262470492037476332793191841836),(1219,1802455),(1220,2089209),(1221,13134536684179162431493),(1224,16980263069),(1230,13758963869),(1231,572025878461530160),(1232,138555176222816),(1233,1013396238090027144),(1234,3383655),(1235,13208364209366676987945),(1248,3121509),(1264,1396185707164614694),(1265,3375166),(1269,2629929),(1271,10330568524684251570193),(1272,900803498021822473),(1279,3579082725450735730696),(1280,2072825),(1284,7563957791726800871560),(1305,314470321470415540720478142508),(1314,53332622934078),(1315,563017030140674077),(1318,77380550641284494938177735),(1319,101716705206406),(1321,68727664902206),(1325,436899746759032880),(1327,1787965337157812228),(1338,1878069771338817604),(1340,68726725247024),(1344,17114554525),(1350,69825297047590),(1355,3579082721599223398417),(1357,1771072099553237975048),(1358,2287643984011888607240),(1362,140203706245310),(1363,1261038134985170951),(1385,74961075566961964667256977),(1395,1720444885033402430),(1404,69827176415294),(1405,69825297104955),(1408,1396149973036507155),(1412,1585335794821341201),(1413,1148544913740849359),(1416,983009019209995691254937231378),(1417,13208332681418425950249),(1419,572025878662856733),(1421,136354073288905),(1423,125358420066436),(1428,62871559003799854209179781),(1431,68916889231292180689322141),(1432,8781663611061588770958),(1433,15302459539),(1435,208915598639163),(1444,76170591772475986719899784),(1448,153933305790469),(1451,1711436584656273453),(1452,14021128846212858519629),(1454,1765480330611507246),(1455,7674638256168252850309),(1456,1148547662855405744),(1460,1715930838569099332),(1462,1585335794821480477),(1465,1819524075560099884),(1467,1711436586065633325),(1471,21475205137),(1475,1148555359436914878),(1476,13134536697924534214661),(1480,572013783833567273),(1481,14093884496543492988990),(1483,1135030266031128732),(1486,572025878662799389),(1495,563017030140936221),(1496,5755947168027521040438),(1505,4612122901679794528278),(1506,14430052485),(1507,563017030408970281),(1509,114362699792517),(1515,4686022494356415168604),(1518,1117003217700716560),(1520,20937876497285489741964483696322510914),(1521,17114833101),(1522,140202431144134),(1523,936844940499099788),(1531,1585320401457192977),(1533,175926021578769),(1543,4612122919274464075798),(1545,14765744324),(1551,1135030266232430748),(1555,4685936919365754150934),(1560,563003285842878486),(1564,34088551858198),(1571,1396163716931960851),(1573,127008761307337),(1575,1153061709118496990),(1580,1153061708313141438),(1585,118211594543254),(1590,1720444885033271351),(1592,2040033),(1596,14899929286),(1601,1040453574143393927),(1606,140204377366732),(1608,1261048029516054545),(1611,14093884498192760496183),(1617,1071983720075305137),(1626,4685968444013859700798),(1629,1148555359436914863),(1630,69827377741886),(1636,172884213794315999365151217887529065201710),(1637,15235514564),(1651,3800421130838347161625),(1660,2150158273491163044391432973639684),(1684,1819512527802261548),(1691,29319661214948087363190792),(1698,9445881521098123239623),(1703,136349710737540),(1705,136354543165644),(1709,31133418946813199999688726),(1716,3800421132487614603289),(1719,1585335794821341257),(1720,8032705751221024314995693410861085),(1727,16980377696),(1728,127007486189734),(1738,936844940499099784),(1739,127001042673703),(1741,905313694451302533),(1748,936859236700463239),(1759,1585320400316342301),(1760,175930383654953),(1762,9298010288047657279635),(1764,1026935627428962436),(1767,175925551816745),(1773,7637857366808617689224),(1777,119860794826885),(1783,32038674262801896899411984),(1789,20937876489859058136833828505528745992),(1795,136354543149262),(1799,1771072099553237975057),(1800,123708548292741),(1806,1843419),(1808,139102650925213),(1809,563005484932898857),(1810,140202833682585),(1811,1148541614937571529),(1812,4686035998007800291353),(1814,125358755610756),(1815,1071971074282225837),(1817,210564999929897),(1818,1445725305884565583),(1823,7708187255893969360900892949757981)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2732746 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x188204ccbc50131 0x366a08ec7d904f2 0x65408d80b70316 0x4e409e8011031e) (w 0x27a05bc09b0432 0x2c5c470411d823a 0x2e604c80b90fe6 0x27840d0898b01c9)) (q (w 0x1ab403282690262 0x1b1438d81ab0d0e 0x2e4c5bb8d6f0dd6 0x257c580888115ce) (w 0x24a43a989070cc6 0x1bcc37a86f91206 0x227446a88590de2 0xc744628a470172))) (q (q (w 0x43a032c00b0be6 0xf3c09883630036 0x1c5425881070d3a 0x135c26e885d1232) (w 0x1ed43468423028e 0x2cbc1a283470322 0x56426784bd1c42 0x238444e88d50896)) (q (w 0x6e47080ed0016 0x36fc07a86ff1ae1 0x1fca001c95f0006 0x198c58080030036) (w 0x1bc437a86f91206 0x2e444e806510b2 0xcf443688d5063a 0x22b4005811d0222)))) (q (q (q (w 0x3b42678b2e8007 0x1fc053401b8016 0xc45d406581fa 0x1fe0c5804e8007) (w 0x45c0d681650c7d 0x12ec631811f0232 0x6243a589870896 0x2e60aa8652814f)) (q (w 0x3963798747002d 0x41e28989490745 0x5340d6818b0159 0xe601c81dc815b) (w 0x43e19b87591add 0x45e2be890b1add 0xefa08cc1350005 0x38b208ec987183e))) (q (q (w 0x3dc3e5411f8016 0xc08c80990222 0x2e743e240998016 0x444091c1670f76) (w 0x4e6005816b0263 0x280400181190bda 0x1e8a04cc0030132 0x2d2418e81e907f2)) (q (w 0x5ac08887d30f8a 0x2c08c8003000a 0x182401980370bda 0x264422d811f0e96) (w 0x2641ca80030896 0x2ec09840338016 0x2c00181190272 0x257c3788016806f))))) (q (q (q (q (w 0x40416b86e51206 0x7a44c3804718c6 0x1f543e987bb063a 0x14088833d01e6) (w 0x81c005810d0896 0xc08c8033006e 0x138416b40178132 0x11dc23a810106ca)) (q (w 0x1e844b9403383d2 0xb5c01986e709a6 0x404431831d03d2 0x12ec4d08c630be6) (w 0x14ac225845b1322 0x1400b88b51166 0xce00581190006 0x834546857d01d5))) (q (q (w 0xc742f98a53121e 0x280445e403783d2 0x22dc43c88b3006e 0x1fb40018005116a) (w 0x2c08c80170066 0x1f32001c01710c6 0x228c08c85070222 0x2312001c00b0006)) (q (w 0x6243ec40178016 0xde1bf81ac8067 0x4fc6ca80e90159 0x105c3da83a7032a) (w 0xa643a2851317ee 0x136c18e80b7113a 0x1f6400580030066 0x2934006409982ce)))) (q (q (q (w 0x26c10c8b1b076a 0x2fdc0d440b78016 0xbcc05b889d1666 0x12ac49540b78016) (w 0x1e7c4af80b70fe6 0xcc05bc4db192e 0x19643ec860d0006 0x1ad431480990c1a)) (q (w 0x39c04e40998006 0x89400880e900f2 0x1dc41fa838e81d7 0x7dc2d282850ace) (w 0x41c65a833104be 0x2b444e842301d2 0xe9c041809b0f6a 0x118c467831d01d6))) (q (q (w 0xc019809909b6 0x2660b387d90016 0x89400881af0225 0x196405b800281d3) (w 0x2643ec86290c1a 0x42c2b540998066 0x26643680030132 0x26205bc6b511a1)) (q (w 0x8bc0ee4099826a 0x36a40c381fd0142 0x41e2c781dc81d7 0x177c22683510339) (w 0x3aa086c45b08c2 0x312c21485e11796 0x4340238d8106fa 0x3ae5c888cf0016)))))) (q (q (q (q (q (w 0x484230858f0071 0xe600584cf0256 0x4540508001020d 0x133c00d85db0bc6) (w 0x6e0c7800b01da 0x30e42548e3519f1 0x17e45c48a45065e 0xc7426d85cf0b96)) (q (w 0x1e7a072c0e50ea6 0x3944b987a10046 0x3ac44e801b0fe6 0xc46288d509b6) (w 0x59c3ec886d0016 0x1c6a00dc099067a 0x8e1e980cf1622 0x136c141806b06f1))) (q (q (w 0xc7c18c86c680d7 0x257c4408022819f 0x1be471a89290cc6 0x1b1c6e086f10dea) (w 0x1ac26d848515f6 0x136c233806b019e 0x1fca011c8d5110a 0xc47080230072)) (q (w 0x38a00dc0990036 0x1c4c0cd810102ba 0x1f6442b831d0f6a 0x17cc26d8baf0fe6) (w 0x6c04c800310da 0x143c04287448047 0xe626d8a331106 0xa035ce3304d5)))) (q (q (q (w 0x6e00d802307ce 0x59a011c0f903b9 0x2da042c01b1402 0x21409980051402) (w 0x1f12042c01b0006 0x3c458940b781ee 0x48c3d1852b02ba 0x1407b87d10fa6)) (q (w 0x1c4c3b0800b0202 0x215c636831d0f3a 0x26400184db016e 0x2de042860d0036) (w 0x1eaa067c9050005 0x217c433804901be 0x2c0028b331762 0x2dc06780f30f8a))) (q (q (w 0x6c04c800309b6 0x2f5a024c0850be6 0x1b2c350807b0072 0xfd465e831916e6) (w 0xbcc4868bc7001a 0x21a44338159133a 0x17cc19e8bb110ca 0x2c26d806b1c52)) (q (w 0x219a01cc003000a 0xcf442f886900aa 0xc02480391c52 0x21400d80050132) (w 0xe62f18b1e8037 0x12600d8d7f1179 0x24a416980d105ad 0x6c0e4810b1206))))) (q (q (q (q (w 0x163418e800308c6 0x17cc00d8005116a 0x6c45d88630092 0x6e2568cc88007) (w 0x42c5538b5100b1 0xc63888c48093 0x65c05840558016 0x1ae001818900b3)) (q (w 0x4f2042cc710005 0x209c0d8409989f2 0x6c415b80030a12 0x2c606a80030a12) (w 0x2c405bcc7110d9 0x21445640b18006 0x1ac3ec40858162 0xb1c031889c80d7))) (q (q (w 0x2c6005886d00c7 0x243c529801b15f1 0x235404287f30512 0x1542f9831d110a) (w 0x137c16980dc8037 0x22743c18c2706d6 0xc8c00d8159011a 0x235400185090a56)) (q (w 0xc74042810b110a 0x2b9a02ac0550be6 0x24a416982d71b2e 0x15446789e31206) (w 0x2c4470831d0216 0x21b4001808508c6 0x3714094405580d6 0x1fc05681ad01f2)))) (q (q (q (w 0x2b62f18b2e80d7 0x4050825303b9 0xa000c00b02da 0x25c6ed40b19022) (w 0x2504009827d0f6a 0xc246a9800d093e 0x65c70e85f312f6 0x24744cf40138006)) (q (w 0x6b428f89a309a6 0x130c3138d4f1b92 0xc59981970122 0x3045af40918016) (w 0x9f414380670f6a 0x127c703894102ae 0x7465e84d30a3e 0x38740cb80130122))) (q (q (w 0x15405881670006 0x21b400587d9063a 0x7600580628027 0xc7400d827f08f1) (w 0x28c05681128037 0x7740cf40638016 0x2f9c0bf80af06c6 0x18c1178235017e)) (q (w 0x130c3f887b5087e 0x6c0058193011a 0xc74110801d11c2 0x49c02a84630006) (w 0x214009886d0216 0x2cbc2f180008027 0x2c011804e8003 0x236c4f588188037))))))) (q (q (q (q (q (q (w 0xc6388012803b 0x4e01781408007 0x8e09d863f09f1 0x24c2004c0090065) (w 0x1f62017c18b02c2 0xce004809f0176 0x238c0a48be31919 0xbc6a7404f8006)) (q (w 0xbe0c4809b027a 0x11c00684fd04ed 0x2f8c32481030c0e 0x13e02788e0808f) (w 0x6945fb83fb17c1 0x2f1404c40558006 0x22b43ec80090136 0x261c00f84d080c7))) (q (q (w 0x14240318279014e 0x238c027860d0a9a 0x18e00188ad0fb2 0x3fc006851b1a89) (w 0x13bc13c898718f2 0x540118493003e 0x1f6445680631176 0xc2a6800911c6)) (q (w 0x7e25d8986802b 0x116c5cb80e10815 0x7c4b88023835a 0x124c5e2844b08ae) (w 0xc47188ad0c1a 0x21618b832e80c7 0x18a046c31b17f5 0x2c027854d0a5e)))) (q (q (q (w 0xda42ba82ca80c7 0x235424f807b0d1a 0x21f4648407b913a 0x21743a780290d3a) (w 0x1b1c03d81a5152e 0x108c5bf808d0d96 0x21444e88d50196 0x1ed40c880648053)) (q (w 0x140c1a2802900cb 0x13c295833d1502 0x5c456886d11c6 0x1ee001801500c6) (w 0x257c02a850300c9 0x1ec37886f9134a 0x22b447188d5067a 0x227400b852b021e))) (q (q (w 0x156001804f00c6 0xa644e80730051 0x37bc25b89c116ad 0xcd404280290636) (w 0x2354295833d065e 0x5c03188ad10da 0x1543f984ab002a 0xfec1d24015809e)) (q (w 0x241c4af839316da 0x1bc437986f9134a 0x1543f980150006 0x13c295833d021e) (w 0x5c031889d11aa 0x165400583c8802b 0x13c306854d0896 0x22b400a88bb00c6))))) (q (q (q (q (w 0x22ea00ac00311c6 0xdc4016402980b2 0x63c009405589b2 0x38fa009c0090fb2) (w 0x1d9437d890712be 0x43c17887670ebe 0x14ac016805509aa 0x1f6202cc00306d6)) (q (w 0x404061402f805e 0x184c0d284650f6a 0x1d94483873312be 0xd5c08782f10ebe) (w 0x4c3f984ab00aa 0x24027852b067a 0xbc44e836b002e 0xa400187d9002a))) (q (q (w 0x2a2014c7d90012 0x3c0d6897b0f0a 0x13dc054400f9c22 0x136420d8d5a805f) (w 0xbdc1a58a7480c7 0x2dfc14286fd0de6 0xaac4c0871b0afe 0x42c17c80630636)) (q (w 0xa44036814a80c7 0x1ed45ee819100d2 0x30c41448a8100c6 0x5c19e800f1176) (w 0x238c46a804f0c1a 0x5443680290216 0x2da2007c003072a 0x15f4484861507a2)))) (q (q (q (w 0x1c942bf890880cb 0x37ba034c4ab0082 0x1d5419a853b047e 0xf443ca878f0df6) (w 0x1a42be89090c2a 0x18c5e1831b0956 0x14ac02a8c310512 0xbc45d40558216)) (q (w 0xcf400787f300aa 0x2354027860d002e 0x54436802911c6 0x37ea007c003072a) (w 0x15a017c00300e6 0x22740ac804f06d6 0x544368029001e 0x15404988ba80ab))) (q (q (w 0x381a02ac00311c6 0xc47185fd02b6 0x1543f980591176 0xbc3da80c9062a) (w 0x21b4085800f113a 0x5c02780150052 0x12ec22d400f867a 0x28c05040159b02)) (q (w 0x113c00a821303ee 0x96c5b0402981c2 0x378c0be803b0c36 0x21c0d6818b06b2) (w 0xa600583850052 0x113c05282150029 0x5600180e90472 0x46c0d680e100d5)))))) (q (q (q (q (q (w 0xbe0c4808f0106 0x2a040bd80290029 0x7e22b801e802b 0x17842c88b0b0019) (w 0x62c05980a104ba 0x6b40a580a30c36 0x3f464184c7092a 0x233c2d085031502)) (q (w 0x22b422588e3001e 0x2f945cb40298006 0x238c2d081a30702 0x2562027c0030896) (w 0x1bec34e89070dfe 0x3bc3a787470502 0x2a5c0d2884f01ea 0x37ba02ac4ab0846))) (q (q (w 0xcbc04283350636 0x145420c83a480af 0x257c1c98b6d1b7e 0x15c37986f9120e) (w 0x125403c823d00aa 0x13c44e8503098e 0xcf401487f30956 0x2384019886d11aa)) (q (w 0xa4c45d85a10346 0x3c46788e3115a 0x7e402d40298006 0x4dc035836502f2) (w 0x1fc2698d4f005a 0x4403c80e7092a 0x11c470802f044a 0x238c2d087d90012)))) (q (q (q (w 0x1fcc014800f119e 0x38ba004c0030026 0x190c58d800d0c36 0x134c5528053092a) (w 0x12ac5e18c0f062a 0x238408580150fe6 0xa400485a1008e 0x238c436800f119e)) (q (w 0x134c5c340118006 0x1ed42ec8315034e 0xd1405c8561046e 0x1fcc0388a8106ca) (w 0x168402388e10216 0x238c436800f119e 0x14240148b33113a 0xc00580110012))) (q (q (w 0x8f408b89808027 0x134c5c386430be2 0x2f0c60783150636 0x227431880130956) (w 0x23841448c310022 0x231446a833d008e 0x42c471800f119e 0xc014800910da)) (q (w 0x13a446740098016 0x2445d88e3001e 0x472004c1350006 0x3dc471400f8a06) (w 0x59a008c0030fba 0x2272009c011008e 0x199a00ac8ad003e 0x83c62381bd00c2))))) (q (q (q (q (w 0x1d9c35b86e70416 0x1db42cf89a7009a 0x127c7118d29045a 0xa2418d818f0612) (w 0xa1c46a81e90626 0x60a00fc0030012 0xa6080818f02ba 0xa400f807d0f69)) (q (w 0xbcc4ce800d07ea 0x5c00a833d113a 0x7f4527873c802b 0xdf42f08da90036) (w 0x341fb8c4b008a 0xbcc4ce85a11636 0x183400a889d119e 0x6a00ac0090016))) (q (q (w 0x543ec401f81c2 0x2f142978022802b 0x22b40b4844b12de 0x2c008860d113a) (w 0x6408d40238fb2 0x79401f401991ea 0x98a014c0090636 0x184c2fa898109b2)) (q (w 0x241c4af857d166e 0xa1c37986f914f2 0x242558e230936 0xb400c87b4805b) (w 0x235444e87f30052 0x8c45d8017067a 0x4400980150fb2 0x4e008898910da)))) (q (q (q (w 0x440098e2502a5 0x564c487d88027 0x383a009c0110026 0x13200bc009050e) (w 0xc6c18b822d16ba 0x4bc54e801d0d26 0x1ee421e83b500ba 0x339c1b28371002e)) (q (w 0x238c00288d303d2 0x237400981110216 0x2400188a11192 0x6600188710016) (w 0xc00c83e311c5 0x2400581108033 0x1ed402e80428047 0x2408589ef025e))) (q (q (w 0x2dfc3208980805f 0x30c41448b09011a 0x1d3c34d86f90216 0x2ca400f40338d3a) (w 0x1ed4096819115a6 0x2a0458d802f0066 0x262402388e111aa 0x23f4024401f8012)) (q (w 0x1e543c486e70d3a 0x1364034857d0c2a 0x388c607802d0d8e 0x7c3f984ab0052) (w 0x11c47082891862 0x235419e81270442 0x8c0858989118a 0x2c00480130032)))))))) (q (q (q (q (q (q (w 0x18bc00c898910da 0x282422a401f8032 0x8e0c8812d0086 0x1d3c4c08b59102d) (w 0x9fc3a989070df2 0x1a5434d869d0506 0x444085812f1536 0x8a016c00b0012)) (q (w 0x19403440239502 0x8c3f484ab0052 0xa24618802d00ba 0xdc43d68047113e) (w 0x42c0f48ce7002e 0x2254439889910be 0x3ec44980130222 0x2400f8019113a))) (q (q (w 0xda009c00b0006 0x244c59881291262 0x169c0b9817702de 0x13dc7138e0702b6) (w 0x6432784311312 0x193444e40178026 0x4e00b80130032 0x238a00bcdcf0011)) (q (w 0x4408882fb000a 0xc43888bf072a 0x66009800b0012 0x19c58f80510ad1) (w 0x332c651401f8016 0x60405e83ed01b2 0x36a011c4390b42 0x54422f80d707da)))) (q (q (q (w 0x8c0d6844f0252 0x8e21c811b026e 0x6b406b81510251 0x8c1f8818101b6) (w 0x1684552800d0872 0x10e40ed40238236 0x1bc0c2402d852a 0x13f460984910252)) (q (w 0xf140168363001a 0x8e005811b0046 0x8c1de842f00bd 0xea00fc5a1003e) (w 0x159a011c35f0156 0x181465d802d83fa 0x16841c7800d09fa 0x5fa017c009000e))) (q (q (w 0x10bc28280c1092a 0x7c0448023005e 0x365401640238b42 0x16841c7802f0872) (w 0xd42dd8009000e 0x7e011801f0062 0x92011c6490285 0x96004804b078a)) (q (w 0x6004800b0001 0x296c64680c504cd 0x424f84cd0976 0x353c0ae81ad004a) (w 0xa1c211818f072a 0x256c0ba402d8012 0xd7c05a80a3004a 0xe5425d800d0002))))) (q (q (q (q (w 0x78c199400d9502 0x1d401589ff14b6 0x9600482870846 0xf1437b84e50741) (w 0x127c000804b0936 0xb40068505004a 0xa1c04a88cf0b42 0x21b404f80750846)) (q (w 0x8449387b51176 0x241ca807d031e 0x65400f4001802a 0x9c0ef88cf0f6a) (w 0x21b43f9809f0956 0xe5401089271176 0xc004804702ce 0x3c02c809e801b))) (q (q (w 0x1eec3ec80050fa6 0x400687d10f9e 0x4c1ca804702ce 0x6005833d0032) (w 0x2400580390035 0x31c0b1818c801b 0xf140a2814b013a 0x20404581250a0a)) (q (w 0xbcc006800702e2 0x24110800b1666 0x237c00b8980800f 0x1c4437c874f11b6) (w 0x1a6434d869d0d7a 0xa24618861d1182 0x42c6b486711a6e 0x2c004811100ee)))) (q (q (q (w 0x1d7c3a98b88801b 0x42438d82f114be 0xd9c08782b3020a 0x219c295836b1bf6) (w 0x17fc006886910ca 0x4442318007000a 0xcf403b8127072a 0x2c00180090046)) (q (w 0x4c00c80010c5e 0x1a743a78d6e800f 0x34c1b386710082 0x1fcc085801d0052) (w 0x2354462886d11c2 0x24088833d00ee 0x16443340158016 0x17fc00688650fca))) (q (q (w 0xcf40888015000a 0x228a006c0090016 0x1400788b51ad2 0x11c00688631176) (w 0x640098395000e 0x171a000c0090002 0x96430f84bf02e6 0x1e327809f12aa)) (q (w 0x6643d189f10905 0x143e9836b007a 0x3343e887c50fb2 0xe54008864f000e) (w 0x2c00480010026 0x1ee41b28482800f 0x187c278819918f2 0x195c46982fb1162)))))) (q (q (q (w 0xe5443888e3000a 0xc00488c900ee 0x1c00080130016 0x269c119832a8007) (w 0x1adc35e89a50dee 0x6643d782871286 0x143445281e9007a 0x24206864f10c2)) (q (w 0x240c0af40058016 0x31642ec8693062a 0x233c2d08c4f025e 0x193427b810b0c9e) (w 0x2dc00480771ad2 0xc0038013000a 0x2 0x0))) (w 0x0 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1.H1 := by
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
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
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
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
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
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
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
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
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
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
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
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
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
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
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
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
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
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
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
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
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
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
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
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
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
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
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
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
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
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
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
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
  intro h16 h28 h30 h32 h44 h52 h58 h59 h64 h74 h79 h91 h96 h106 h108 h116 h120 h122 h123 h188
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2732746 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z3985 u91 91),(R u1 Z5 1),(R u1 Z5 1)⟩,(R Z988 u91 91),(R u37 Z1972 37),(R u121 Z3137 121)⟩,⟨⟨Z174,Z4090,Z174,Z174⟩,(R u32 Z1190 32),(R u37 Z2278 37),Z3395⟩,⟨Z512,Z1533,(R u79 Z2426 79),Z3635⟩,⟨(R u79 Z766 79),Z1799,Z2773,Z3854⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4012 u60 60),(R u1 Z38 1),(R u1 Z38 1)⟩,(R Z1038 u116 116),Z2026,(R Z3206 u122 122)⟩,⟨⟨Z262,Z4113,Z262,Z262⟩,(R u57 Z1245 57),Z2332,Z3447⟩,⟨(R u79 Z551 79),Z1566,(R Z2484 u108 108),Z3670⟩,⟨(R u21 (R u1 Z836 1) 21),(R (R Z1843 u44 44) u52 52),(R u120 Z2837 120),Z3886⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4031 u60 60),(R u1 Z91 1),(R u1 Z91 1)⟩,(R u21 Z1079 21),Z2064,(R Z3260 u123 123)⟩,⟨⟨(R u79 Z335 79),Z4141,(R u79 Z335 79),(R u79 Z335 79)⟩,Z1325,(R u106 Z2367 106),Z3515⟩,⟨(R (R Z617 u74 74) u108 108),(R u101 (R u65 Z1698 65) 101),Z2586,Z3755⟩,⟨Z903,(R u101 Z1891 101),(R u120 (R Z2907 u116 116) 120),Z3922⟩⟩,⟨⟨⟨Z147,(R Z4055 u91 91),Z147,Z147⟩,(R u21 Z1130 21),(R (R (R u106 (R Z2169 u74 74) 106) u108 108) u122 122),Z3321⟩,⟨⟨(R u1 Z414 1),(R Z4165 u60 60),(R u1 Z414 1),(R u1 Z414 1)⟩,Z1440,Z2399,Z3575⟩,⟨(R (R Z697 u16 16) u30 30),(R u106 Z1758 106),(R (R Z2641 u116 116) u123 123),Z3787⟩,⟨Z934,Z1931,(R u121 Z2943 121),Z3943⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3993,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1001,(R u101 Z1988 101),(R u121 Z3150 121)⟩,⟨⟨Z178,Z4099,Z178,Z178⟩,(R Z1205 u56 56),Z2299,Z3418⟩,⟨Z521,Z1545,Z2435,Z3645⟩,⟨(R u79 Z774 79),Z1809,(R u120 Z2791 120),Z3873⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4016,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u21 Z1044 21),(R u120 Z2043 120),Z3211⟩,⟨⟨Z285,Z4127,Z285,Z285⟩,(R u121 Z1271 121),Z2344,Z3456⟩,⟨Z567,(R (R Z1601 u91 91) u96 96),Z2488,Z3703⟩,⟨(R u85 (R u65 Z862 65) 85),Z1851,(R u120 Z2841 120),Z3900⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4036,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1103 85),(R Z2086 u42 42),(R u120 Z3292 120)⟩,⟨⟨(R Z349 u69 69),Z4147,(R Z349 u69 69),(R Z349 u69 69)⟩,(R (R Z1340 u74 74) u122 122),Z2371,Z3524⟩,⟨(R (R Z644 u5 5) u15 15),Z1724,(R Z2592 u122 122),Z3760⟩,⟨Z920,(R u101 Z1896 101),(R u120 (R Z2911 u116 116) 120),Z3927⟩⟩,⟨⟨⟨Z152,(R Z4059 u91 91),Z152,Z152⟩,(R u21 Z1142 21),(R (R Z2191 u44 44) u59 59),Z3326⟩,⟨(R u65 Z449 65),(R (R Z1445 u91 91) u96 96),Z2411,Z3589⟩,⟨(R Z719 u74 74),Z1771,(R Z2646 u123 123),Z3810⟩,⟨Z945,(R u101 Z1936 101),(R (R (R Z3100 u116 116) u122 122) u123 123),Z3949⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3999,(R u65 Z26 65),(R u65 Z26 65)⟩,(R (R Z1015 u28 28) u52 52),(R u101 Z1998 101),(R (R (R Z3180 u30 30) u58 58) u64 64)⟩,⟨⟨Z182,Z4104,Z182,Z182⟩,Z1220,(R u101 Z2311 101),Z3428⟩,⟨(R Z533 u15 15),(R Z1550 u96 96),(R (R Z2459 u16 16) u64 64),Z3656⟩,⟨(R u79 Z805 79),Z1814,(R u120 Z2795 120),Z3877⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4021,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1062 85),Z2048,(R (R Z3234 u59 59) u64 64)⟩,⟨⟨Z289,Z4132,Z289,Z289⟩,(R (R Z1309 u28 28) u30 30),(R Z2354 u42 42),Z3495⟩,⟨(R (R (R Z591 u16 16) u28 28) u44 44),(R (R u32 (R (R Z1630 u16 16) u30 30) 32) u64 64),Z2541,Z3721⟩,⟨Z883,(R Z1867 u116 116),Z2851,Z3909⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4041,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1107 85),(R u121 Z2102 121),(R u120 Z3301 120)⟩,⟨⟨Z400,Z4152,Z400,Z400⟩,(R (R Z1363 u28 28) u59 59),Z2379,Z3563⟩,⟨(R u79 Z656 79),(R u106 Z1749 106),(R (R Z2615 u52 52) u59 59),Z3775⟩,⟨Z924,(R u37 Z1906 37),(R u57 Z2926 57),Z3932⟩⟩,⟨⟨⟨Z158,(R Z4064 u91 91),Z158,Z158⟩,(R u85 Z1166 85),(R Z2196 u59 59),Z3333⟩,⟨Z462,(R u85 Z1475 85),(R u79 Z2415 79),Z3614⟩,⟨(R u79 Z755 79),Z1782,(R u37 (R u21 Z2720 21) 37),Z3823⟩,⟨Z957,(R u101 Z1940 101),Z3105,Z3956⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4003,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1023,Z2016,Z3198⟩,⟨⟨Z186,Z4108,Z186,Z186⟩,(R Z1229 u96 96),(R u101 Z2320 101),Z3436⟩,⟨Z542,(R u32 Z1557 32),Z2475,Z3663⟩,⟨(R u79 Z812 79),Z1825,Z2823,Z3881⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4026,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1069 85),(R u120 Z2053 120),Z3246⟩,⟨⟨(R Z298 u69 69),Z4136,(R Z298 u69 69),(R Z298 u69 69)⟩,(R (R (R Z1314 u28 28) u30 30) u58 58),(R u106 Z2361 106),Z3509⟩,⟨(R (R Z613 u74 74) u108 108),(R u37 (R u1 Z1672 1) 37),(R (R Z2565 u52 52) u58 58),Z3735⟩,⟨Z897,(R u37 Z1875 37),(R u120 Z2894 120),Z3917⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4049,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1111 85),(R (R (R u106 Z2164 106) u108 108) u122 122),(R Z3313 u96 96)⟩,⟨⟨Z404,Z4158,Z404,Z404⟩,(R Z1367 u59 59),Z2387,Z3569⟩,⟨Z671,(R u106 Z1753 106),(R Z2620 u59 59),Z3782⟩,⟨Z929,(R u37 Z1910 37),(R u121 Z2939 121),(R Z3937 u60 60)⟩⟩,⟨⟨⟨Z164,Z4085,Z164,Z164⟩,(R u85 Z1171 85),(R (R Z2220 u108 108) u123 123),Z3341⟩,⟨Z473,(R u85 Z1487 85),Z2420,Z3618⟩,⟨(R u79 Z759 79),Z1791,(R u101 (R u85 Z2746 85) 101),Z3833⟩,⟨Z972,(R u37 Z1960 37),(R u57 Z3117 57),Z3981⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z3986 u91 91),(R u1 Z9 1),(R u1 Z9 1)⟩,Z989,(R u101 Z1985 101),(R u121 Z3138 121)⟩,⟨⟨Z175,Z4092,Z175,Z175⟩,(R u32 Z1193 32),(R u37 Z2287 37),Z3412⟩,⟨Z515,Z1536,(R u79 Z2427 79),Z3639⟩,⟨(R u79 Z771 79),Z1800,(R Z2776 u56 56),Z3861⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4013,(R u1 Z39 1),(R u1 Z39 1)⟩,(R Z1039 u116 116),Z2029,(R Z3207 u122 122)⟩,⟨⟨(R Z270 u5 5),Z4124,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u57 Z1248 57),Z2333,Z3449⟩,⟨(R u79 Z556 79),Z1571,Z2485,Z3672⟩,⟨(R u21 (R u1 Z842 1) 21),(R (R Z1844 u44 44) u52 52),(R u120 Z2838 120),Z3895⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4032,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u21 Z1080 21),(R u57 Z2076 57),(R Z3262 u123 123)⟩,⟨⟨(R u79 Z343 79),Z4143,(R u79 Z343 79),(R u79 Z343 79)⟩,(R (R Z1337 u74 74) u122 122),(R u106 Z2368 106),Z3517⟩,⟨Z618,(R u101 (R u65 Z1703 65) 101),(R (R Z2588 u116 116) u122 122),Z3756⟩,⟨Z904,(R u101 Z1892 101),(R u120 (R Z2908 u116 116) 120),Z3923⟩⟩,⟨⟨⟨Z149,(R Z4056 u91 91),Z149,Z149⟩,(R u21 Z1131 21),Z2170,Z3322⟩,⟨⟨(R u1 Z415 1),(R Z4166 u60 60),(R u1 Z415 1),(R u1 Z415 1)⟩,(R (R Z1441 u91 91) u96 96),(R Z2404 u15 15),Z3577⟩,⟨Z707,Z1761,(R (R Z2642 u116 116) u123 123),Z3789⟩,⟨Z936,(R u101 Z1932 101),(R u121 Z2944 121),Z3944⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3994,(R u65 Z22 65),(R u65 Z22 65)⟩,(R (R Z1011 u28 28) u52 52),(R u101 Z1995 101),Z3155⟩,⟨⟨Z179,Z4100,Z179,Z179⟩,Z1214,(R u101 Z2304 101),Z3424⟩,⟨Z522,Z1546,Z2437,Z3652⟩,⟨(R u79 Z775 79),Z1810,(R u120 Z2792 120),Z3874⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4017,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u21 Z1046 21),Z2044,Z3231⟩,⟨⟨Z286,Z4128,Z286,Z286⟩,(R u121 Z1280 121),Z2345,Z3458⟩,⟨(R (R Z587 u16 16) u44 44),(R u32 (R (R (R Z1627 u16 16) u28 28) u30 30) 32),(R u57 Z2490 57),Z3716⟩,⟨(R u85 (R u65 Z868 65) 85),Z1857,(R u120 Z2842 120),(R Z3902 u91 91)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4037,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1104 85),(R u121 (R u106 Z2093 106) 121),(R u120 Z3295 120)⟩,⟨⟨Z353,Z4148,Z353,Z353⟩,Z1355,(R u106 Z2372 106),Z3525⟩,⟨(R u79 Z645 79),Z1728,(R (R Z2593 u116 116) u122 122),Z3762⟩,⟨Z921,(R u101 Z1898 101),(R u57 Z2923 57),Z3928⟩⟩,⟨⟨⟨Z155,(R Z4060 u91 91),Z155,Z155⟩,(R u21 Z1144 21),(R (R Z2193 u44 44) u59 59),Z3327⟩,⟨(R u65 Z450 65),(R u21 Z1461 21),(R u79 Z2412 79),Z3591⟩,⟨(R Z720 u74 74),Z1773,(R u37 (R u21 Z2710 21) 37),Z3816⟩,⟨Z946,(R u101 Z1937 101),(R (R (R Z3101 u108 108) u122 122) u123 123),Z3951⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4000,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1017,(R u101 Z2000 101),(R (R (R Z3181 u30 30) u58 58) u64 64)⟩,⟨⟨Z183,Z4105,Z183,Z183⟩,(R u120 Z1221 120),(R u101 Z2313 101),Z3432⟩,⟨(R Z534 u15 15),(R Z1552 u96 96),(R (R (R Z2460 u16 16) u44 44) u64 64),Z3658⟩,⟨(R u79 Z807 79),Z1817,Z2798,Z3878⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4022,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1064 85),(R u120 Z2049 120),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z290,Z4133,Z290,Z290⟩,(R (R (R Z1310 u28 28) u30 30) u58 58),(R u106 Z2356 106),Z3501⟩,⟨Z599,(R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64),Z2551,Z3722⟩,⟨Z894,(R (R Z1868 u108 108) u116 116),Z2858,Z3910⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4045,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1108 85),(R u121 Z2106 121),Z3302⟩,⟨⟨Z401,Z4153,Z401,Z401⟩,(R (R Z1364 u28 28) u59 59),Z2382,Z3564⟩,⟨(R u79 Z657 79),Z1750,(R (R Z2616 u52 52) u59 59),Z3776⟩,⟨Z925,(R u37 Z1907 37),(R u57 Z2927 57),Z3933⟩⟩,⟨⟨⟨Z159,Z4079,Z159,Z159⟩,(R u85 Z1167 85),Z2207,Z3334⟩,⟨Z465,(R u85 Z1478 85),Z2416,Z3615⟩,⟨(R u79 Z756 79),Z1785,(R u101 (R u85 Z2736 85) 101),Z3824⟩,⟨Z959,(R u101 Z1941 101),(R u57 Z3106 57),(R Z3958 u60 60)⟩⟩⟩,⟨⟨⟨⟨Z35,Z4004,Z35,Z35⟩,Z1027,Z2020,Z3200⟩,⟨⟨Z187,Z4109,Z187,Z187⟩,Z1235,(R u101 Z2322 101),Z3437⟩,⟨(R u79 Z543 79),(R u32 Z1558 32),Z2477,Z3665⟩,⟨Z814,(R (R Z1839 u44 44) u52 52),Z2824,Z3882⟩⟩,⟨⟨⟨(R Z87 u74 74),Z4027,(R Z87 u74 74),(R Z87 u74 74)⟩,(R u85 (R Z1075 u69 69) 85),(R u120 Z2054 120),Z3253⟩,⟨⟨Z300,(R Z4138 u60 60),Z300,Z300⟩,Z1315,(R u106 Z2362 106),Z3510⟩,⟨(R (R Z614 u74 74) u108 108),(R u37 (R u1 Z1677 1) 37),(R Z2566 u58 58),Z3742⟩,⟨Z898,(R u37 (R Z1888 u5 5) 37),(R u120 Z2899 120),Z3918⟩⟩,⟨⟨⟨Z139,(R Z4051 u91 91),Z139,Z139⟩,(R u85 Z1112 85),(R (R (R u106 (R Z2166 u74 74) 106) u108 108) u122 122),Z3317⟩,⟨⟨Z405,Z4159,Z405,Z405⟩,Z1434,Z2388,Z3570⟩,⟨(R (R Z692 u16 16) u30 30),Z1754,Z2632,Z3783⟩,⟨Z930,(R u37 Z1911 37),(R u121 Z2940 121),Z3938⟩⟩,⟨⟨⟨Z165,Z4086,Z165,Z165⟩,Z1180,(R (R Z2221 u108 108) u123 123),Z3351⟩,⟨Z476,(R u85 Z1488 85),(R u79 Z2421 79),Z3619⟩,⟨(R u79 Z760 79),Z1796,Z2753,Z3835⟩,⟨Z981,(R u37 Z1961 37),(R u57 Z3118 57),Z3982⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3991,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z990,(R u101 Z1986 101),(R u121 Z3143 121)⟩,⟨⟨Z176,(R Z4097 u60 60),Z176,Z176⟩,(R u32 Z1196 32),(R u37 Z2291 37),Z3415⟩,⟨Z516,Z1543,(R u79 Z2428 79),Z3641⟩,⟨(R u79 Z772 79),Z1801,(R Z2777 u56 56),Z3866⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4014,(R u1 Z41 1),(R u1 Z41 1)⟩,(R Z1040 u116 116),(R Z2034 u56 56),(R Z3209 u122 122)⟩,⟨⟨(R Z272 u5 5),Z4125,(R Z272 u5 5),(R Z272 u5 5)⟩,(R u57 Z1251 57),Z2339,Z3452⟩,⟨(R Z562 u91 91),(R u79 Z1595 79),(R Z2486 u108 108),Z3689⟩,⟨(R u21 (R u1 Z847 1) 21),Z1845,(R u120 Z2839 120),Z3896⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4033,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u21 Z1083 21),(R u57 Z2080 57),(R Z3263 u123 123)⟩,⟨⟨(R u79 Z344 79),(R Z4145 u60 60),(R u79 Z344 79),(R u79 Z344 79)⟩,(R (R Z1338 u74 74) u122 122),Z2369,Z3519⟩,⟨(R (R Z639 u5 5) u15 15),(R u101 (R u65 Z1704 65) 101),(R (R Z2589 u116 116) u122 122),Z3758⟩,⟨Z906,(R u101 Z1894 101),(R u120 Z2909 120),(R Z3924 u91 91)⟩⟩,⟨⟨⟨Z150,(R Z4057 u91 91),Z150,Z150⟩,(R u21 Z1133 21),Z2183,Z3323⟩,⟨⟨(R u1 Z417 1),Z4167,(R u1 Z417 1),(R u1 Z417 1)⟩,(R (R Z1442 u91 91) u96 96),(R Z2408 u15 15),Z3578⟩,⟨Z713,Z1765,(R (R Z2644 u116 116) u123 123),Z3791⟩,⟨Z941,(R u101 Z1933 101),(R (R (R u121 Z2945 121) u122 122) u123 123),(R Z3945 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3997,(R u65 Z23 65),(R u65 Z23 65)⟩,(R (R Z1013 u28 28) u52 52),(R u101 Z1996 101),Z3158⟩,⟨⟨Z180,Z4101,Z180,Z180⟩,(R u120 Z1215 120),(R u101 Z2307 101),Z3425⟩,⟨Z528,(R Z1548 u96 96),(R (R Z2456 u44 44) u64 64),Z3653⟩,⟨(R u79 Z776 79),Z1811,(R u120 Z2793 120),Z3875⟩⟩,⟨⟨⟨Z61,(R Z4018 u91 91),Z61,Z61⟩,(R u21 (R Z1059 u5 5) 21),(R u120 Z2045 120),(R (R Z3232 u59 59) u64 64)⟩,⟨⟨Z287,(R Z4130 u60 60),Z287,Z287⟩,(R Z1282 u91 91),Z2349,Z3488⟩,⟨(R (R (R Z588 u16 16) u28 28) u44 44),(R (R u32 (R (R Z1628 u28 28) u30 30) 32) u64 64),(R u121 Z2516 121),Z3718⟩,⟨(R u85 (R u65 Z873 65) 85),(R (R Z1865 u108 108) u116 116),Z2849,Z3906⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4038,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1105 85),(R u121 (R u106 Z2096 106) 121),Z3296⟩,⟨⟨(R Z374 u16 16),Z4149,(R Z374 u16 16),(R Z374 u16 16)⟩,Z1358,(R u106 Z2373 106),Z3545⟩,⟨(R u79 Z647 79),(R Z1734 u42 42),Z2594,Z3763⟩,⟨Z922,(R u101 (R Z1904 u69 69) 101),(R u57 Z2924 57),Z3930⟩⟩,⟨⟨⟨Z156,(R (R Z4062 u60 60) u91 91),Z156,Z156⟩,(R u85 Z1156 85),(R (R Z2194 u44 44) u59 59),Z3328⟩,⟨(R Z455 u74 74),(R u21 Z1467 21),Z2413,Z3596⟩,⟨(R Z723 u74 74),Z1774,(R u37 (R u21 Z2716 21) 37),Z3820⟩,⟨Z954,(R u101 Z1938 101),(R (R (R (R Z3102 u108 108) u116 116) u122 122) u123 123),Z3952⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4001,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1018,Z2009,(R (R (R Z3184 u30 30) u58 58) u64 64)⟩,⟨⟨Z184,Z4106,Z184,Z184⟩,(R u120 Z1224 120),(R u101 Z2316 101),Z3433⟩,⟨(R Z538 u15 15),Z1553,(R (R (R Z2461 u16 16) u44 44) u64 64),Z3660⟩,⟨(R u79 Z808 79),Z1818,Z2804,Z3879⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4024,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1066 85),Z2050,Z3240⟩,⟨⟨Z291,Z4134,Z291,Z291⟩,(R (R (R Z1311 u28 28) u30 30) u58 58),Z2358,Z3505⟩,⟨Z608,(R (R u32 (R (R (R Z1632 u16 16) u28 28) u30 30) 32) u64 64),(R (R Z2562 u52 52) u58 58),Z3724⟩,⟨Z895,(R (R Z1869 u108 108) u116 116),(R u120 Z2887 120),(R Z3915 u60 60)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4047 u60 60),(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1109 85),(R u121 Z2109 121),(R u120 Z3304 120)⟩,⟨⟨Z402,(R Z4156 u60 60),Z402,Z402⟩,(R (R Z1365 u28 28) u59 59),Z2383,Z3566⟩,⟨(R u79 Z660 79),Z1751,(R (R Z2618 u52 52) u59 59),Z3778⟩,⟨Z926,(R u37 Z1908 37),(R u57 Z2928 57),Z3934⟩⟩,⟨⟨⟨Z160,Z4083,Z160,Z160⟩,(R u85 Z1168 85),(R (R Z2217 u108 108) u123 123),Z3337⟩,⟨Z470,(R u85 Z1481 85),(R u79 Z2417 79),Z3616⟩,⟨(R u79 Z757 79),Z1787,(R u101 (R u85 Z2742 85) 101),Z3825⟩,⟨Z968,Z1958,(R u57 Z3111 57),Z3959⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4008,(R u1 Z36 1),(R u1 Z36 1)⟩,Z1036,Z2022,Z3204⟩,⟨⟨Z191,(R Z4111 u60 60),Z191,Z191⟩,(R u57 Z1239 57),Z2325,Z3439⟩,⟨(R u79 Z545 79),(R u32 Z1560 32),(R Z2482 u108 108),Z3666⟩,⟨Z816,(R Z1840 u44 44),(R Z2829 u56 56),Z3883⟩⟩,⟨⟨⟨Z88,Z4028,Z88,Z88⟩,Z1076,(R u120 Z2056 120),(R Z3258 u123 123)⟩,⟨⟨(R u79 Z331 79),Z4139,(R u79 Z331 79),(R u79 Z331 79)⟩,Z1316,Z2365,Z3512⟩,⟨(R (R Z615 u74 74) u108 108),(R u37 (R u1 Z1678 1) 37),(R (R Z2567 u52 52) u58 58),Z3746⟩,⟨Z899,(R u101 Z1889 101),(R u120 Z2905 120),Z3920⟩⟩,⟨⟨⟨Z141,(R Z4052 u91 91),Z141,Z141⟩,Z1128,(R (R (R u106 (R Z2167 u74 74) 106) u108 108) u122 122),Z3318⟩,⟨⟨Z406,Z4160,Z406,Z406⟩,Z1435,Z2390,Z3572⟩,⟨(R (R Z694 u16 16) u30 30),(R u106 Z1755 106),Z2636,Z3784⟩,⟨Z932,(R u37 Z1913 37),(R u121 Z2941 121),Z3939⟩⟩,⟨⟨⟨Z172,Z4088,Z172,Z172⟩,Z1182,(R Z2222 u123 123),Z3352⟩,⟨(R Z481 u42 42),Z1496,(R u79 Z2424 79),Z3620⟩,⟨(R u79 Z761 79),Z1797,Z2770,Z3837⟩,⟨(R Z983 u91 91),(R u37 Z1969 37),(R u57 Z3124 57),Z3983⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3992,(R u65 Z19 65),(R u65 Z19 65)⟩,Z995,(R u101 Z1987 101),(R u121 Z3144 121)⟩,⟨⟨Z177,(R Z4098 u60 60),Z177,Z177⟩,(R u32 Z1199 32),(R u37 Z2296 37),Z3417⟩,⟨Z520,Z1544,Z2429,Z3644⟩,⟨(R u79 Z773 79),Z1808,(R u120 Z2790 120),Z3868⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4015,(R u1 Z43 1),(R u1 Z43 1)⟩,(R Z1041 u116 116),Z2042,(R Z3210 u122 122)⟩,⟨⟨Z284,Z4126,Z284,Z284⟩,(R u121 Z1268 121),Z2343,Z3454⟩,⟨Z565,(R u79 Z1599 79),(R Z2487 u108 108),Z3690⟩,⟨(R u21 (R u1 Z849 1) 21),Z1848,(R u120 Z2840 120),Z3898⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4034 u91 91),(R u1 Z102 1),(R u1 Z102 1)⟩,(R u21 Z1086 21),(R u57 Z2083 57),Z3291⟩,⟨⟨(R u79 Z346 79),Z4146,(R u79 Z346 79),(R u79 Z346 79)⟩,(R (R Z1339 u74 74) u122 122),Z2370,Z3521⟩,⟨(R (R Z640 u5 5) u15 15),Z1712,(R (R Z2591 u116 116) u122 122),Z3759⟩,⟨Z908,(R u101 Z1895 101),(R u120 (R Z2910 u116 116) 120),Z3926⟩⟩,⟨⟨⟨Z151,(R Z4058 u91 91),Z151,Z151⟩,(R u21 Z1140 21),Z2188,Z3325⟩,⟨(R u65 Z446 65),(R (R Z1443 u91 91) u96 96),Z2409,Z3579⟩,⟨(R Z718 u74 74),Z1770,(R (R Z2645 u116 116) u123 123),Z3792⟩,⟨Z944,(R u101 Z1934 101),(R (R (R (R Z3099 u108 108) u116 116) u122 122) u123 123),Z3948⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3998,(R u65 Z25 65),(R u65 Z25 65)⟩,(R (R Z1014 u28 28) u52 52),(R u101 Z1997 101),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z181,Z4102,Z181,Z181⟩,(R u120 Z1218 120),(R u101 Z2310 101),Z3427⟩,⟨Z532,(R Z1549 u96 96),(R (R (R Z2458 u16 16) u44 44) u64 64),Z3654⟩,⟨(R u79 Z804 79),Z1813,(R u120 Z2794 120),Z3876⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4020,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 Z1060 85),(R u120 Z2047 120),(R (R Z3233 u59 59) u64 64)⟩,⟨⟨Z288,Z4131,Z288,Z288⟩,Z1288,(R Z2351 u42 42),Z3491⟩,⟨(R (R (R Z590 u16 16) u28 28) u44 44),(R (R u32 (R (R (R Z1629 u16 16) u28 28) u30 30) 32) u64 64),Z2537,Z3719⟩,⟨(R u85 (R u65 Z875 65) 85),(R Z1866 u108 108),Z2850,Z3908⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4040,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1106 85),(R u121 (R u106 Z2100 106) 121),(R u120 Z3298 120)⟩,⟨⟨(R Z378 u16 16),(R Z4151 u60 60),(R Z378 u16 16),(R Z378 u16 16)⟩,(R Z1362 u28 28),(R u106 Z2374 106),Z3546⟩,⟨(R u79 Z648 79),(R Z1737 u42 42),Z2613,Z3764⟩,⟨Z923,Z1905,(R u57 Z2925 57),Z3931⟩⟩,⟨⟨⟨Z157,(R Z4063 u91 91),Z157,Z157⟩,(R u85 Z1157 85),(R (R Z2195 u44 44) u59 59),Z3331⟩,⟨Z460,(R Z1470 u30 30),Z2414,Z3613⟩,⟨(R u79 Z753 79),Z1775,(R u37 (R u21 Z2719 21) 37),Z3821⟩,⟨Z956,(R u101 Z1939 101),(R (R (R Z3104 u108 108) u116 116) u122 122),Z3954⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4002,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1020,Z2011,Z3187⟩,⟨⟨Z185,Z4107,Z185,Z185⟩,(R u120 Z1227 120),(R u101 Z2317 101),Z3434⟩,⟨(R u79 Z539 79),(R u32 Z1554 32),Z2465,Z3661⟩,⟨(R u79 Z810 79),Z1822,Z2806,Z3880⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4025,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1068 85),(R u120 Z2051 120),Z3241⟩,⟨⟨(R Z297 u69 69),Z4135,(R Z297 u69 69),(R Z297 u69 69)⟩,(R (R Z1312 u28 28) u58 58),Z2359,Z3508⟩,⟨(R Z612 u74 74),(R u37 (R u1 Z1666 1) 37),(R (R Z2563 u52 52) u58 58),Z3733⟩,⟨Z896,(R (R Z1870 u108 108) u116 116),(R u120 Z2893 120),Z3916⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4048,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1110 85),(R u106 Z2148 106),(R u120 Z3307 120)⟩,⟨⟨Z403,(R Z4157 u60 60),Z403,Z403⟩,(R (R Z1366 u28 28) u59 59),Z2385,Z3568⟩,⟨(R Z669 u69 69),(R u106 Z1752 106),(R (R Z2619 u52 52) u59 59),Z3780⟩,⟨Z927,(R u37 Z1909 37),(R (R (R u57 Z2929 57) u58 58) u59 59),Z3935⟩⟩,⟨⟨⟨Z161,Z4084,Z161,Z161⟩,(R u85 Z1170 85),(R (R Z2219 u108 108) u123 123),Z3339⟩,⟨Z471,(R u85 Z1484 85),(R u79 Z2418 79),Z3617⟩,⟨(R u79 Z758 79),Z1788,(R u101 (R u85 Z2745 85) 101),Z3830⟩,⟨Z969,(R u37 Z1959 37),(R u57 Z3112 57),Z3960⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z4011 u60 60),(R u1 Z37 1),(R u1 Z37 1)⟩,(R Z1037 u116 116),Z2024,(R Z3205 u122 122)⟩,⟨⟨Z247,Z4112,Z247,Z247⟩,(R u57 Z1242 57),Z2329,Z3446⟩,⟨Z547,(R u32 Z1562 32),(R Z2483 u108 108),Z3668⟩,⟨(R Z829 u96 96),(R (R Z1842 u44 44) u52 52),(R Z2830 u56 56),Z3885⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4029,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u21 Z1077 21),(R u120 Z2057 120),(R Z3259 u123 123)⟩,⟨⟨(R u79 Z334 79),Z4140,(R u79 Z334 79),(R u79 Z334 79)⟩,Z1319,(R u106 Z2366 106),Z3514⟩,⟨(R Z616 u108 108),(R u101 (R u65 Z1692 65) 101),Z2577,Z3752⟩,⟨Z901,(R u101 Z1890 101),(R u120 (R Z2906 u116 116) 120),Z3921⟩⟩,⟨⟨⟨Z146,(R Z4053 u91 91),Z146,Z146⟩,Z1129,(R (R u106 (R Z2168 u74 74) 106) u122 122),Z3319⟩,⟨⟨(R u1 Z408 1),Z4161,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1436,Z2394,Z3574⟩,⟨(R (R Z695 u16 16) u30 30),(R u106 Z1756 106),Z2639,Z3786⟩,⟨Z933,(R u37 Z1915 37),(R u121 Z2942 121),Z3942⟩⟩,⟨⟨⟨Z173,Z4089,Z173,Z173⟩,(R u32 Z1187 32),Z2276,Z3378⟩,⟨(R Z484 u42 42),Z1532,Z2425,Z3632⟩,⟨(R u79 Z763 79),Z1798,Z2771,Z3841⟩,⟨(R Z986 u91 91),(R u37 Z1970 37),(R u121 Z3132 121),Z3984⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
